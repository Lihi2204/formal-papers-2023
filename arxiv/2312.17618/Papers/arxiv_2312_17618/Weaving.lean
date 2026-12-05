module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara and Khadija Mabrouk,
"Bessel sequences in Hilbert C*-modules", arXiv:2312.17618 (v1),
https://arxiv.org/abs/2312.17618. Original paper copyright (c) 2023 Abdelilah Karara and
Khadija Mabrouk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2312_17618.CompactTight

/-!
# Frame Weaving and Non-Weaving of Compact-Tight Frames in Hilbert `C*`-Modules

This module formalizes frame weaving and Section 3, Theorem 3.8 of Karara and Mabrouk, *Bessel
sequences in Hilbert `C*`-modules* (arXiv:2312.17618v1): complementary subseries decomposition over
`σ` and `σᶜ`, partition index equivalences (`indexedPartitionEquiv`, `twoComplSigmaEquiv`), the
woven frame-operator formula `frameOp_weaving_two_compl_apply`, non-weaving of `(1, K₁)`- and
`(1, K₂)`-compact-tight (and finite-rank-tight) frames admitting orthonormal-basis subfamilies on
an infinite `σ ⊆ ℕ` and `σᶜ`, positive universal weaving bounds for real-rescaled frames, and
non-commutative witnesses on `StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ` over `M₂(ℂ)`.

## Main declarations

* `Papers.arxiv_2312_17618.hasSum_subtype_compl_of_hasSum`,
  `Papers.arxiv_2312_17618.hasSum_subtype_of_hasSum_compl`,
  `Papers.arxiv_2312_17618.indexedPartitionEquiv`,
  `Papers.arxiv_2312_17618.isIndexedPartition_compl_two`,
  `Papers.arxiv_2312_17618.twoComplSigmaEquiv`,
  `Papers.arxiv_2312_17618.frameOp_weaving_two_compl_apply`.
* `Papers.arxiv_2312_17618.not_areTwoWoven_of_compactTight_orthonormalBasis`,
  `Papers.arxiv_2312_17618.not_areTwoWoven_of_finiteRankTight_orthonormalBasis`,
  `Papers.arxiv_2312_17618.isFrameWithBounds_smul`,
  `Papers.arxiv_2312_17618.isWovenWithBounds_two_smul`,
  `Papers.arxiv_2312_17618.areTwoWoven_smul_of_isFrame`.
* `Papers.arxiv_2312_17618.diagonalCompactOp_apply_basis`,
  `Papers.arxiv_2312_17618.exists_noncomm_witness_section3_weaving`.

## Source correspondence

* Section 1, Definition 1.5 (lines 116–118) — `Papers.arxiv_2312_17618.indexedPartitionEquiv`,
  `Papers.arxiv_2312_17618.twoComplSigmaEquiv`,
  `Papers.arxiv_2312_17618.frameOp_weaving_two_compl_apply`,
  `Papers.arxiv_2312_17618.isWovenWithBounds_two_smul`,
  `Papers.arxiv_2312_17618.areTwoWoven_smul_of_isFrame`.
* Section 3, Theorem 3.8 (lines 378–408) —
  `Papers.arxiv_2312_17618.not_areTwoWoven_of_compactTight_orthonormalBasis`,
  `Papers.arxiv_2312_17618.not_areTwoWoven_of_finiteRankTight_orthonormalBasis`,
  `Papers.arxiv_2312_17618.exists_noncomm_witness_section3_weaving`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open Filter Topology CStarModule

namespace Papers.arxiv_2312_17618

/-! ### Subseries Decomposition and Partition Index Equivalences -/
section SubseriesAndPartitions

private lemma hasSum_sum_elim {α β E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {f : α → E} {g : β → E} {a b : E}
    (hf : HasSum f a) (hg : HasSum g b) : HasSum (Sum.elim f g) (a + b) := by
  have h₁ : HasSum (Sum.elim f (0 : β → E)) a := (Function.Injective.hasSum_iff Sum.inl_injective <|
    by rintro (x | _) h; exacts [absurd ⟨x, rfl⟩ h, rfl]).mp hf
  have h₂ : HasSum (Sum.elim (0 : α → E) g) b := (Function.Injective.hasSum_iff Sum.inr_injective <|
    by rintro (_ | y) h; exacts [rfl, absurd ⟨y, rfl⟩ h]).mp hg
  simpa only [show (fun z ↦ Sum.elim f (0 : β → E) z + Sum.elim (0 : α → E) g z) = Sum.elim f g from
    funext fun z ↦ by cases z <;> simp] using h₁.add h₂

/-- Complementary subseries decomposition: in a complete normed additive commutative group `E`, if
`HasSum u s` over `ι` and `HasSum (fun k : σ ↦ u k.1) s₁` over `σ : Set ι`, then the complementary
subseries over `σᶜ` converges unconditionally to `s - s₁`. -/
theorem hasSum_subtype_compl_of_hasSum {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : ι → E} {σ : Set ι} {s s₁ : E} (hu : HasSum u s) (hσ : HasSum (fun k : σ ↦ u k.1) s₁) :
    HasSum (fun k : (σᶜ : Set ι) ↦ u k.1) (s - s₁) := by
  classical
  have hc : Summable (fun k : (σᶜ : Set ι) ↦ u k.1) :=
    hu.summable.comp_injective Subtype.val_injective
  have htot : HasSum u (s₁ + ∑' k : (σᶜ : Set ι), u k.1) := (Equiv.Set.sumCompl σ).hasSum_iff.mp <|
    (show (u ∘ Equiv.Set.sumCompl σ) = Sum.elim (fun k : σ ↦ u k.1) (fun k : (σᶜ : Set ι) ↦ u k.1)
      from funext fun z ↦ by cases z <;> rfl).symm ▸ hasSum_sum_elim hσ hc.hasSum
  exact eq_sub_of_add_eq' (htot.unique hu) ▸ hc.hasSum

/-- Complementary subseries decomposition from `σᶜ` to `σ`: in a complete normed additive
commutative group `E`, if `HasSum u s` over `ι` and `HasSum (fun k : (σᶜ : Set ι) ↦ u k.1) s₂`,
then the subseries over `σ` converges unconditionally to `s - s₂`. -/
theorem hasSum_subtype_of_hasSum_compl {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : ι → E} {σ : Set ι} {s s₂ : E}
    (hu : HasSum u s) (hσc : HasSum (fun k : (σᶜ : Set ι) ↦ u k.1) s₂) :
    HasSum (fun k : σ ↦ u k.1) (s - s₂) := by
  classical
  have hs : Summable (fun k : σ ↦ u k.1) := hu.summable.comp_injective Subtype.val_injective
  have htot : HasSum u ((∑' k : σ, u k.1) + s₂) := (Equiv.Set.sumCompl σ).hasSum_iff.mp <|
    (show (u ∘ Equiv.Set.sumCompl σ) = Sum.elim (fun k : σ ↦ u k.1) (fun k : (σᶜ : Set ι) ↦ u k.1)
      from funext fun z ↦ by cases z <;> rfl).symm ▸ hasSum_sum_elim hs.hasSum hσc
  exact eq_sub_of_add_eq (htot.unique hu) ▸ hs.hasSum

/-- Canonical equivalence `(Σ i : Fin m, σ i) ≃ J` induced by an indexed partition
`hσ : IsIndexedPartition σ`, sending `⟨i, k⟩` to `k.1`. -/
noncomputable def indexedPartitionEquiv {m : ℕ} {J : Type*} {σ : Fin m → Set J}
    (hσ : IsIndexedPartition σ) : (Σ i : Fin m, σ i) ≃ J :=
  Equiv.ofBijective (fun p ↦ p.2.1) <| by
    obtain ⟨hdisj, hunion⟩ := isIndexedPartition_iff.mp hσ
    refine ⟨fun ⟨i₁, _, hk₁⟩ ⟨i₂, _, hk₂⟩ h ↦ ?_, fun k ↦ ?_⟩
    · dsimp at h; subst h
      have hi : i₁ = i₂ := by by_contra hne; exact (hdisj i₁ i₂ hne).le_bot ⟨hk₁, hk₂⟩
      subst hi; rfl
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ k); exact ⟨⟨i, k, hi⟩, rfl⟩
lemma indexedPartitionEquiv_def {m : ℕ} {J : Type*} {σ : Fin m → Set J}
    (hσ : IsIndexedPartition σ) (p : Σ i : Fin m, σ i) : indexedPartitionEquiv hσ p = p.2.1 := rfl
@[simp, grind =] lemma indexedPartitionEquiv_apply {m : ℕ} {J : Type*} {σ : Fin m → Set J}
    (hσ : IsIndexedPartition σ) (p : Σ i : Fin m, σ i) : indexedPartitionEquiv hσ p = p.2.1 := rfl
@[simp, grind =] lemma snd_val_indexedPartitionEquiv_symm {m : ℕ} {J : Type*} {σ : Fin m → Set J}
    (hσ : IsIndexedPartition σ) (k : J) : ((indexedPartitionEquiv hσ).symm k).2.1 = k :=
  (indexedPartitionEquiv hσ).apply_symm_apply k

/-- For any subset `σ : Set ι`, the pair `![σᶜ, σ]` is a two-cell indexed partition of `ι`. -/
theorem isIndexedPartition_compl_two {ι : Type*} (σ : Set ι) :
    IsIndexedPartition (![σᶜ, σ] : Fin 2 → Set ι) := by
  simpa only [compl_compl] using isIndexedPartition_two_compl σᶜ

/-- Explicit equivalence `(σᶜ : Set ι) ⊕ σ ≃ Σ i : Fin 2, (![σᶜ, σ] : Fin 2 → Set ι) i` mapping
`Sum.inl a` to `⟨0, a⟩` and `Sum.inr b` to `⟨1, b⟩`. -/
def twoComplSigmaEquiv {ι : Type*} (σ : Set ι) :
    (σᶜ : Set ι) ⊕ σ ≃ Σ i : Fin 2, (![σᶜ, σ] : Fin 2 → Set ι) i where
  toFun | Sum.inl a => ⟨0, a⟩ | Sum.inr b => ⟨1, b⟩
  invFun | ⟨⟨0, _⟩, a⟩ => Sum.inl a | ⟨⟨1, _⟩, b⟩ => Sum.inr b
  left_inv | Sum.inl _ => rfl | Sum.inr _ => rfl
  right_inv | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, _⟩ => rfl
lemma twoComplSigmaEquiv_def {ι : Type*} (σ : Set ι) (z : (σᶜ : Set ι) ⊕ σ) :
    twoComplSigmaEquiv σ z = match z with | Sum.inl a => ⟨0, a⟩ | Sum.inr b => ⟨1, b⟩ := rfl
@[simp, grind =] lemma twoComplSigmaEquiv_apply_inl {ι : Type*} (σ : Set ι) (a : (σᶜ : Set ι)) :
    twoComplSigmaEquiv σ (Sum.inl a) = ⟨0, a⟩ := rfl
@[simp, grind =] lemma twoComplSigmaEquiv_apply_inr {ι : Type*} (σ : Set ι) (b : σ) :
    twoComplSigmaEquiv σ (Sum.inr b) = ⟨1, b⟩ := rfl
@[simp, grind =] lemma twoComplSigmaEquiv_symm_apply_zero {ι : Type*} (σ : Set ι)
    (a : (σᶜ : Set ι)) : (twoComplSigmaEquiv σ).symm ⟨0, a⟩ = Sum.inl a := rfl
@[simp, grind =] lemma twoComplSigmaEquiv_symm_apply_one {ι : Type*} (σ : Set ι) (b : σ) :
    (twoComplSigmaEquiv σ).symm ⟨1, b⟩ = Sum.inr b := rfl

/-- Pointwise evaluation of the frame operator of the two-family weaving `weaving ![f, g] ![σᶜ, σ]`
as the sum of the complementary subseries limits over `σᶜ` and `σ`. -/
theorem frameOp_weaving_two_compl_apply {A H ι : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [SMul A H] [CStarModule A H]
    {f g : ι → H} {σ : Set ι} (hw : IsBesselSequence A (weaving ![f, g] ![σᶜ, σ])) {x y₁ y₂ : H}
    (hy₁ : HasSum (fun k : (σᶜ : Set ι) ↦ ⟪f k.1, x⟫_A • f k.1) y₁)
    (hy₂ : HasSum (fun k : σ ↦ ⟪g k.1, x⟫_A • g k.1) y₂) :
    frameOp A (weaving ![f, g] ![σᶜ, σ]) hw x = y₁ + y₂ :=
  (hasSum_frameOp hw x).unique <| (twoComplSigmaEquiv σ).hasSum_iff.mp <|
    (show ((fun p ↦ ⟪weaving ![f, g] ![σᶜ, σ] p, x⟫_A • weaving ![f, g] ![σᶜ, σ] p) ∘
          twoComplSigmaEquiv σ) =
        Sum.elim (fun k : (σᶜ : Set ι) ↦ ⟪f k.1, x⟫_A • f k.1) (fun k : σ ↦ ⟪g k.1, x⟫_A • g k.1)
      from funext fun z ↦ by cases z <;> simp).symm ▸ hasSum_sum_elim hy₁ hy₂
end SubseriesAndPartitions

/-! ### Non-Weaving of Compact-Tight and Finite-Rank-Tight Frames -/
section NonWeaving
variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [SMul A H] [CStarModule A H]

/-- Over a nontrivial unital `C*`-algebra `A`, if `f, g : ℕ → H` are `(1, K₁)`- and
`(1, K₂)`-compact-tight frames in a complete Hilbert `A`-module `H`, and `σ ⊆ ℕ` is an infinite
subset such that `{f k}_{k ∈ σ}` and `{g k}_{k ∈ σᶜ}` are module orthonormal bases of `H`, then
`f` and `g` cannot be woven. -/
theorem not_areTwoWoven_of_compactTight_orthonormalBasis
    {f g : ℕ → H} {K₁ K₂ : AdjointableEnd A H} {σ : Set ℕ}
    (hf : IsCompactTightFrameWith A f 1 K₁) (hg : IsCompactTightFrameWith A g 1 K₂)
    (hσ : σ.Infinite) (hf_onb : IsModuleOrthonormalBasis A (fun k : σ ↦ f k.1))
    (hg_onb : IsModuleOrthonormalBasis A (fun k : (σᶜ : Set ℕ) ↦ g k.1)) :
    ¬ AreTwoWoven A f g := by
  intro hwoven
  obtain ⟨_, _, hCD⟩ := areTwoWoven_iff.mp hwoven
  have hw_fr : IsFrame A (weaving ![f, g] ![σᶜ, σ]) :=
    ((isWovenWithBounds_iff.mp hCD).2.2.2 ![σᶜ, σ] (isIndexedPartition_compl_two σ)).isFrame
  obtain ⟨hf_fr, hK₁_mem, hSf⟩ := isCompactTightFrameWith_iff.mp hf
  obtain ⟨hg_fr, hK₂_mem, hSg⟩ := isCompactTightFrameWith_iff.mp hg
  have hSw : frameOp A (weaving ![f, g] ![σᶜ, σ]) hw_fr.isBesselSequence = K₁ + K₂ := by
    ext x
    have hf_tot : HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (K₁ x + x) := by
      simpa only [hSf, map_one, AdjointableMap.add_apply, AdjointableMap.one_apply] using
        hasSum_frameOp hf_fr.isBesselSequence x
    have hg_tot : HasSum (fun k ↦ ⟪g k, x⟫_A • g k) (K₂ x + x) := by
      simpa only [hSg, map_one, AdjointableMap.add_apply, AdjointableMap.one_apply] using
        hasSum_frameOp hg_fr.isBesselSequence x
    have hf_compl : HasSum (fun k : (σᶜ : Set ℕ) ↦ ⟪f k.1, x⟫_A • f k.1) (K₁ x) := by
      simpa only [add_sub_cancel_right] using
        hasSum_subtype_compl_of_hasSum hf_tot ((isModuleOrthonormalBasis_iff.mp hf_onb).2 x)
    have hg_sub : HasSum (fun k : σ ↦ ⟪g k.1, x⟫_A • g k.1) (K₂ x) := by
      simpa only [add_sub_cancel_right] using
        hasSum_subtype_of_hasSum_compl hg_tot ((isModuleOrthonormalBasis_iff.mp hg_onb).2 x)
    rw [AdjointableMap.add_apply]
    exact frameOp_weaving_two_compl_apply hw_fr.isBesselSequence hf_compl hg_sub
  have hSw_mem : frameOp A (weaving ![f, g] ![σᶜ, σ]) hw_fr.isBesselSequence ∈
      AdjointableEnd.compactIdeal A H :=
    hSw ▸ (AdjointableEnd.compactIdeal A H).add_mem hK₁_mem hK₂_mem
  have hone_mem : (1 : AdjointableEnd A H) ∈ AdjointableEnd.compactIdeal A H :=
    frameOp_mul_frameInv hw_fr ▸ (AdjointableEnd.compactIdeal A H).mul_mem_right _ _ hSw_mem
  have _ : Infinite σ := hσ.to_subtype
  obtain ⟨φ⟩ := Function.Embedding.antisymm (Infinite.natEmbedding σ) (Function.Embedding.subtype _)
  exact one_notMem_compactIdeal_of_isModuleOrthonormalBasis_nat (hf_onb.comp_equiv φ) hone_mem

/-- Over a nontrivial unital `C*`-algebra `A`, if `f, g : ℕ → H` are `(1, K₁)`- and
`(1, K₂)`-finite-rank-tight frames and `σ ⊆ ℕ` is an infinite subset such that `{f k}_{k ∈ σ}` and
`{g k}_{k ∈ σᶜ}` are module orthonormal bases of `H`, then `f` and `g` cannot be woven. -/
theorem not_areTwoWoven_of_finiteRankTight_orthonormalBasis
    {f g : ℕ → H} {K₁ K₂ : AdjointableEnd A H} {σ : Set ℕ}
    (hf : IsFiniteRankTightFrameWith A f 1 K₁) (hg : IsFiniteRankTightFrameWith A g 1 K₂)
    (hσ : σ.Infinite) (hf_onb : IsModuleOrthonormalBasis A (fun k : σ ↦ f k.1))
    (hg_onb : IsModuleOrthonormalBasis A (fun k : (σᶜ : Set ℕ) ↦ g k.1)) :
    ¬ AreTwoWoven A f g :=
  not_areTwoWoven_of_compactTight_orthonormalBasis
    hf.isCompactTightFrameWith hg.isCompactTightFrameWith hσ hf_onb hg_onb

end NonWeaving

/-! ### Positive Weaving Criterion for Scalar-Rescaled Frames -/
section PositiveWeaving
section AlgebraOrderHelpers
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma real_smul_nonneg_of_nonneg {r : ℝ} (hr : 0 ≤ r) {a : A} (ha : 0 ≤ a) :
    0 ≤ r • a := by
  refine AddSubmonoid.closure_induction ?_ (by rw [smul_zero])
    (fun _ _ _ _ hx hy ↦ by rw [smul_add]; exact add_nonneg hx hy)
    (StarOrderedRing.nonneg_iff.mp ha)
  rintro _ ⟨s, rfl⟩
  have heq : r • (star s * s) = star ((√r : ℂ) • s) * ((√r : ℂ) • s) := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hr, Complex.coe_smul]
  exact heq ▸ star_mul_self_nonneg _
private lemma real_smul_mono_right {r : ℝ} (hr : 0 ≤ r) {a b : A} (hab : a ≤ b) : r • a ≤ r • b :=
  sub_nonneg.mp (smul_sub r b a ▸ real_smul_nonneg_of_nonneg hr (sub_nonneg.mpr hab))
private lemma real_smul_mul_star_self_mono {c d : ℝ} (hcd : c ≤ d) (b : A) :
    c • (b * star b) ≤ d • (b * star b) :=
  sub_nonneg.mp (sub_smul d c (b * star b) ▸
    real_smul_nonneg_of_nonneg (sub_nonneg.mpr hcd) (mul_star_self_nonneg b))
private lemma hasSum_le_of_pointwise {ι : Type*} {u v : ι → A} {a b : A}
    (hu : HasSum u a) (hv : HasSum v b) (hle : ∀ k, u k ≤ v k) : a ≤ b :=
  sub_nonneg.mp ((hv.sub hu).tsum_eq ▸ tsum_nonneg fun k ↦ sub_nonneg.mpr (hle k))
end AlgebraOrderHelpers

private lemma summable_ite_of_summable {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : ι → E} (hu : Summable u) (P : ι → Prop) [DecidablePred P] :
    Summable (fun k ↦ if P k then u k else 0) := by
  refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hu ε hε
  refine ⟨s, fun t ht ↦ ?_⟩; rw [← Finset.sum_filter]
  exact hs _ (ht.mono_left (Finset.filter_subset P t))
private lemma inner_real_smul_mul_self {A H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [AddCommGroup H] [Module ℂ H] [SMul A H] [Norm H] [CStarModule A H] (c : ℝ) (y x : H) :
    ⟪(c : ℂ) • y, x⟫_A * ⟪x, (c : ℂ) • y⟫_A = (c ^ 2) • (⟪y, x⟫_A * ⟪x, y⟫_A) := by
  rw [inner_smul_left_complex, inner_smul_right_complex, Complex.star_def,
    Complex.conj_ofReal, smul_mul_smul_comm, ← Complex.ofReal_mul, ← sq, Complex.coe_smul]

section RescaledWeaving
variable {A H J : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [AddCommGroup H] [Module ℂ H] [SMul A H] [Norm H] [CStarModule A H]

/-- Rescaling a frame `f : J → H` with bounds `(A₀, B₀)` by a positive real scalar `c > 0` yields a
frame with bounds `(c ^ 2 * A₀, c ^ 2 * B₀)`. -/
theorem isFrameWithBounds_smul {f : J → H} {A₀ B₀ c : ℝ}
    (hf : IsFrameWithBounds A f A₀ B₀) (hc : 0 < c) :
    IsFrameWithBounds A (fun k ↦ (c : ℂ) • f k) (c ^ 2 * A₀) (c ^ 2 * B₀) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  refine isFrameWithBounds_iff.mpr ⟨mul_pos hc2 hf.lower_pos, mul_pos hc2 hf.upper_pos, fun x ↦ ?_⟩
  simp_rw [inner_real_smul_mul_self]
  have hsum := (hf.summable x).hasSum.const_smul (c ^ 2)
  exact ⟨hsum.summable,
    hsum.tsum_eq ▸ mul_smul (c ^ 2) A₀ ⟪x, x⟫_A ▸ real_smul_mono_right hc2.le (hf.le_tsum x),
    hsum.tsum_eq ▸ mul_smul (c ^ 2) B₀ ⟪x, x⟫_A ▸ real_smul_mono_right hc2.le (hf.tsum_le x)⟩

/-- Positive universal weaving bounds for a frame `f` and its positive scalar multiple
`fun k ↦ (c : ℂ) • f k`: if `IsFrameWithBounds A f A₀ B₀` and `0 < c`, then `![f, c • f]` is woven
with universal bounds `(min A₀ (c ^ 2 * A₀), max B₀ (c ^ 2 * B₀))`. -/
theorem isWovenWithBounds_two_smul {f : J → H} {A₀ B₀ c : ℝ}
    (hf : IsFrameWithBounds A f A₀ B₀) (hc : 0 < c) :
    IsWovenWithBounds A ![f, fun k ↦ (c : ℂ) • f k]
      (min A₀ (c ^ 2 * A₀)) (max B₀ (c ^ 2 * B₀)) := by
  classical
  let g : J → H := fun k ↦ (c : ℂ) • f k
  have hC : 0 < min A₀ (c ^ 2 * A₀) := lt_min hf.lower_pos (mul_pos (sq_pos_of_pos hc) hf.lower_pos)
  have hD : 0 < max B₀ (c ^ 2 * B₀) := lt_of_lt_of_le hf.upper_pos (le_max_left _ _)
  refine isWovenWithBounds_iff.mpr ⟨hC, hD, fun i ↦ ?_, fun σ hσ ↦ ?_⟩
  · fin_cases i; exacts [hf.isFrame, (isFrameWithBounds_smul hf hc).isFrame]
  · let e : J ≃ Σ i : Fin 2, σ i := (indexedPartitionEquiv hσ).symm
    refine (isFrameWithBounds_comp_equiv_iff e).mp (isFrameWithBounds_iff.mpr ⟨hC, hD, fun x ↦ ?_⟩)
    let u : J → A := fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A
    let w : J → ℝ := fun k ↦ if (e k).1 = 0 then 1 else c ^ 2
    have hterm : (fun k ↦ ⟪(weaving ![f, g] σ ∘ e) k, x⟫_A *
          ⟪x, (weaving ![f, g] σ ∘ e) k⟫_A) = fun k ↦ w k • u k := funext fun k ↦ by
      have hw_val : (weaving ![f, g] σ ∘ e) k = ![f, g] (e k).1 k := by
        rw [Function.comp_apply, weaving_apply, snd_val_indexedPartitionEquiv_symm hσ k]
      rw [hw_val]
      rcases Fin.eq_zero_or_eq_succ (e k).1 with h0 | ⟨j, hj⟩
      · rw [h0, Matrix.cons_val_zero]; dsimp [w, u]; rw [ite_eq_left h0, one_smul]
      · rw [Fin.eq_zero j] at hj; rw [hj]
        have hw1 : w k = c ^ 2 := by dsimp [w]; rw [hj, ite_eq_right (by decide)]
        rw [hw1]; exact inner_real_smul_mul_self c (f k) x
    rw [hterm]
    have hw_sum : Summable (fun k ↦ w k • u k) := by
      have hsplit : (fun k ↦ w k • u k) = fun k ↦ (if (e k).1 = 0 then u k else 0) +
          (c ^ 2) • (if (e k).1 ≠ 0 then u k else 0) :=
        funext fun k ↦ by by_cases hk : (e k).1 = 0 <;> simp [w, hk]
      rw [hsplit]
      exact (summable_ite_of_summable (hf.summable x) _).add
        ((summable_ite_of_summable (hf.summable x) _).const_smul (c ^ 2))
    refine ⟨hw_sum, ?_, ?_⟩
    · have hlow1 : min A₀ (c ^ 2 * A₀) • ⟪x, x⟫_A ≤ min 1 (c ^ 2) • ∑' k, u k := by
        rw [show min A₀ (c ^ 2 * A₀) = min 1 (c ^ 2) * A₀ by
          rw [min_mul_of_nonneg 1 (c ^ 2) hf.lower_pos.le, one_mul], mul_smul]
        exact real_smul_mono_right (le_min zero_le_one (sq_nonneg c)) (hf.le_tsum x)
      refine hlow1.trans (hasSum_le_of_pointwise ((hf.summable x).hasSum.const_smul (min 1 (c ^ 2)))
        hw_sum.hasSum fun k ↦ ?_)
      have hwk : min 1 (c ^ 2) ≤ w k := by by_cases hk : (e k).1 = 0 <;> simp [w, hk]
      simpa only [u, star_inner] using real_smul_mul_star_self_mono hwk ⟪f k, x⟫_A
    · refine (hasSum_le_of_pointwise hw_sum.hasSum
          ((hf.summable x).hasSum.const_smul (max 1 (c ^ 2))) fun k ↦ ?_).trans ?_
      · have hwk : w k ≤ max 1 (c ^ 2) := by by_cases hk : (e k).1 = 0 <;> simp [w, hk]
        simpa only [u, star_inner] using real_smul_mul_star_self_mono hwk ⟪f k, x⟫_A
      · rw [show max B₀ (c ^ 2 * B₀) = max 1 (c ^ 2) * B₀ by
          rw [max_mul_of_nonneg 1 (c ^ 2) hf.upper_pos.le, one_mul], mul_smul]
        exact real_smul_mono_right (le_trans zero_le_one (le_max_left _ _)) (hf.tsum_le x)

/-- Any frame `f : J → H` and positive real rescaling `fun k ↦ (c : ℂ) • f k` (`0 < c`) are
woven. -/
theorem areTwoWoven_smul_of_isFrame {f : J → H} (hf : IsFrame A f) {c : ℝ} (hc : 0 < c) :
    AreTwoWoven A f (fun k ↦ (c : ℂ) • f k) :=
  let ⟨_, _, hf₀⟩ := isFrame_iff.mp hf; (isWovenWithBounds_two_smul hf₀ hc).isWoven

end RescaledWeaving
end PositiveWeaving

/-! ### Diagonal Compact Action on Basis Vectors and Non-Commutative Witnesses -/
section ConcreteWitnesses

/-- Action of `diagonalCompactOp A e he c hc` on the `m`-th vector of a module-orthonormal sequence
`e : ℕ → H`. -/
@[simp] theorem diagonalCompactOp_apply_basis {A H : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [SMul A H] [CStarModule A H]
    (e : ℕ → H) (he : IsModuleOrthonormal A e) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) (m : ℕ) :
    diagonalCompactOp A e he c hc (e m) = (c m : ℂ) • e m := by
  obtain ⟨hdiag, horth⟩ := isModuleOrthonormal_iff.mp he
  refine (hasSum_diagonalCompactOp e he c hc (e m)).unique ?_
  have heq : (fun k ↦ (c k : ℂ) • (⟪e k, e m⟫_A • e k)) =
      fun k ↦ if k = m then (c m : ℂ) • e m else 0 := funext fun k ↦ by
    by_cases hkm : k = m
    · subst hkm; rw [ite_eq_left rfl, hdiag k, one_op_smul]
    · rw [ite_eq_right hkm, horth k m hkm, zero_op_smul, smul_zero]
  exact heq ▸ hasSum_ite_eq m ((c m : ℂ) • e m)

private lemma even_two_mul_nat (m : ℕ) : Even (2 * m) := ⟨m, by ring⟩
private lemma not_even_two_mul_add_one (m : ℕ) : ¬ Even (2 * m + 1) := by rintro ⟨r, hr⟩; omega
private lemma odd_two_mul_div_add_one {k : ℕ} (hk : ¬ Even k) : 2 * (k / 2) + 1 = k := by
  rcases (by omega : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1) with _ | _
  · exact absurd ⟨k / 2, by omega⟩ hk
  · omega
private def parityEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun | Sum.inl m => 2 * m | Sum.inr m => 2 * m + 1
  invFun k := if Even k then Sum.inl (k / 2) else Sum.inr (k / 2)
  left_inv
    | Sum.inl m => by simp [even_two_mul_nat m]
    | Sum.inr m => by simp [not_even_two_mul_add_one m]; omega
  right_inv k := by
    by_cases hk : Even k
    · obtain ⟨m, rfl⟩ := hk; simp [show Even (m + m) from ⟨m, rfl⟩]; omega
    · simp [hk, odd_two_mul_div_add_one hk]
private def evenSetEquiv : ℕ ≃ ({k : ℕ | Even k} : Set ℕ) where
  toFun m := ⟨2 * m, even_two_mul_nat m⟩
  invFun k := k.1 / 2
  left_inv m := by dsimp; omega
  right_inv := fun ⟨_, m, rfl⟩ ↦ Subtype.ext (by dsimp; omega)
private def oddSetEquiv : ℕ ≃ (({k : ℕ | Even k} : Set ℕ)ᶜ : Set ℕ) where
  toFun m := ⟨2 * m + 1, not_even_two_mul_add_one m⟩
  invFun k := k.1 / 2
  left_inv m := by dsimp; omega
  right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (odd_two_mul_div_add_one hk)

private lemma isCompactTightFrameWith_of_sum_equiv {A H : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [SMul A H] [CStarModule A H]
    {e : ℕ → H} (he : IsModuleOrthonormalBasis A e) (φ : ℕ ⊕ ℕ ≃ ℕ) {h : ℕ → H} {c d : ℕ → ℝ}
    (hd_eq : ∀ m, (c m) ^ 2 = d m) (hd_le : ∀ m, d m ≤ 1) (hd_lim : Tendsto d atTop (𝓝 0))
    (hinl : ∀ m, h (φ (Sum.inl m)) = e m) (hinr : ∀ m, h (φ (Sum.inr m)) = (c m : ℂ) • e m) :
    IsFrameWithBounds A h 1 2 ∧
      IsCompactTightFrameWith A h 1
        (diagonalCompactOp A e (isModuleOrthonormalBasis_iff.mp he).1 d hd_lim) := by
  obtain ⟨he_orth, he_sum⟩ := isModuleOrthonormalBasis_iff.mp he
  let K : AdjointableEnd A H := diagonalCompactOp A e he_orth d hd_lim
  have hd_nonneg : ∀ m, 0 ≤ d m := fun m ↦ hd_eq m ▸ sq_nonneg (c m)
  have hK_inner : ∀ x : H, HasSum (fun m ↦ d m • (⟪e m, x⟫_A * ⟪x, e m⟫_A)) ⟪x, K x⟫_A := fun x ↦ by
    have hmap := (hasSum_diagonalCompactOp e he_orth d hd_lim x).map
      (innerSL (A := A) x) (innerSL (A := A) x).continuous
    have hfun : (⇑(innerSL (A := A) x) ∘ fun m ↦ (d m : ℂ) • (⟪e m, x⟫_A • e m)) =
        fun m ↦ d m • (⟪e m, x⟫_A * ⟪x, e m⟫_A) := funext fun m ↦ by
      rw [Function.comp_apply, innerSL_apply, inner_smul_right_complex, inner_op_smul_right,
        Complex.coe_smul]
    rwa [hfun] at hmap
  have hfwb : IsFrameWithBounds A h 1 2 := by
    refine isFrameWithBounds_iff.mpr ⟨one_pos, two_pos, fun x ↦ ?_⟩
    have htot : HasSum (fun k ↦ ⟪h k, x⟫_A * ⟪x, h k⟫_A) (⟪x, x⟫_A + ⟪x, K x⟫_A) := by
      refine φ.hasSum_iff.mp ?_
      have heq : ((fun k ↦ ⟪h k, x⟫_A * ⟪x, h k⟫_A) ∘ φ) =
          Sum.elim (fun m ↦ ⟪e m, x⟫_A * ⟪x, e m⟫_A)
            (fun m ↦ d m • (⟪e m, x⟫_A * ⟪x, e m⟫_A)) := funext fun z ↦ by
        rcases z with m | m
        · simp [hinl m]
        · simp only [Function.comp_apply, Sum.elim_inr, hinr m, inner_real_smul_mul_self, hd_eq m]
      exact heq ▸ hasSum_sum_elim (he.hasSum_inner_mul_inner x) (hK_inner x)
    have hK_nonneg : 0 ≤ ⟪x, K x⟫_A := (hK_inner x).tsum_eq ▸ tsum_nonneg fun m ↦
      star_inner (A := A) (e m) x ▸
        real_smul_nonneg_of_nonneg (hd_nonneg m) (mul_star_self_nonneg _)
    have hK_le : ⟪x, K x⟫_A ≤ ⟪x, x⟫_A :=
      hasSum_le_of_pointwise (hK_inner x) (he.hasSum_inner_mul_inner x) fun m ↦ by
        simpa only [one_smul, star_inner] using real_smul_mul_star_self_mono (hd_le m) ⟪e m, x⟫_A
    refine ⟨htot.summable, ?_, ?_⟩
    · rw [htot.tsum_eq, one_smul]; exact le_add_of_nonneg_right hK_nonneg
    · rw [htot.tsum_eq, two_smul]; exact add_le_add_right hK_le _
  refine ⟨hfwb, isCompactTightFrameWith_iff.mpr
    ⟨hfwb.isFrame, diagonalCompactOp_mem_compactIdeal e he_orth d hd_lim, ?_⟩⟩
  ext x
  have hvec : HasSum (fun k ↦ ⟪h k, x⟫_A • h k) (K x + x) := by
    rw [add_comm]; refine φ.hasSum_iff.mp ?_
    have heq : ((fun k ↦ ⟪h k, x⟫_A • h k) ∘ φ) =
        Sum.elim (fun m ↦ ⟪e m, x⟫_A • e m) (fun m ↦ (d m : ℂ) • (⟪e m, x⟫_A • e m)) :=
      funext fun z ↦ by
        rcases z with m | m
        · simp [hinl m]
        · simp only [Function.comp_apply, Sum.elim_inr, hinr m]
          rw [inner_smul_left_complex, Complex.star_def, Complex.conj_ofReal,
            complex_smul_op_smul, op_smul_comm_complex, smul_smul, ← Complex.ofReal_mul, ← sq,
            hd_eq m]
    exact heq ▸ hasSum_sum_elim (he_sum x) (hasSum_diagonalCompactOp e he_orth d hd_lim x)
  rw [map_one, AdjointableMap.add_apply, AdjointableMap.one_apply]
  exact (hasSum_frameOp _ x).unique hvec

open scoped Matrix.Norms.L2Operator MatrixOrder in
private lemma diagonalCompactOp_notMem_finiteRankIdeal_matrixTwo
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (hc_ne : ∀ m, c m ≠ 0) :
    diagonalCompactOp (Matrix (Fin 2) (Fin 2) ℂ)
        (StandardModule.stdBasis (Matrix (Fin 2) (Fin 2) ℂ) ℕ)
        (isModuleOrthonormalBasis_iff.mp
          (isModuleOrthonormalBasis_stdBasis (Matrix (Fin 2) (Fin 2) ℂ) ℕ)).1 c hc ∉
      AdjointableEnd.finiteRankIdeal (Matrix (Fin 2) (Fin 2) ℂ)
        (StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ) := by
  let A := Matrix (Fin 2) (Fin 2) ℂ; let H := StandardModule A ℕ
  let e := StandardModule.stdBasis A ℕ
  have he_orth := (isModuleOrthonormalBasis_iff.mp (isModuleOrthonormalBasis_stdBasis A ℕ)).1
  let K : AdjointableEnd A H := diagonalCompactOp A e he_orth c hc
  intro hK_fin
  let ev : StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ → ℕ → ℂ := fun x m ↦ x m 0 0
  have hfin : ∀ F ∈ AdjointableEnd.finiteRankSubmodule A H,
      ∃ S : Finset (ℕ → ℂ), ∀ x : H, ev (F x) ∈ Submodule.span ℂ (S : Set (ℕ → ℂ)) := fun F hF ↦ by
    classical
    refine Submodule.span_induction ?_ ⟨∅, fun _ ↦ Submodule.zero_mem _⟩
      (fun _ _ _ _ ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ ↦ ⟨S₁ ∪ S₂, fun x ↦ Submodule.add_mem _
        (Submodule.span_mono (by simp) (hS₁ x)) (Submodule.span_mono (by simp) (hS₂ x))⟩)
      (fun z _ _ ⟨S₁, hS₁⟩ ↦ ⟨S₁, fun x ↦ Submodule.smul_mem _ z (hS₁ x)⟩) hF
    rintro _ ⟨⟨ξ, η⟩, rfl⟩
    refine ⟨Finset.univ.image fun j : Fin 2 ↦ ev ((Matrix.single 0 j (1 : ℂ) : A) • ξ), fun x ↦ ?_⟩
    have hev : ev (AdjointableMap.rankOne A ξ η x) =
        ∑ j : Fin 2, ⟪η, x⟫_A 0 j • ev ((Matrix.single 0 j (1 : ℂ) : A) • ξ) := by
      ext m; rw [AdjointableMap.rankOne_apply, Finset.sum_apply, Fin.sum_univ_two]
      change (⟪η, x⟫_A • ξ) m 0 0 = ⟪η, x⟫_A 0 0 * ((Matrix.single 0 0 (1 : ℂ) : A) • ξ) m 0 0 +
        ⟪η, x⟫_A 0 1 * ((Matrix.single 0 1 (1 : ℂ) : A) • ξ) m 0 0
      rw [StandardModule.op_smul_apply, StandardModule.op_smul_apply, StandardModule.op_smul_apply,
        Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [Matrix.single]
    exact hev ▸ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  obtain ⟨S, hS⟩ := hfin K (AdjointableEnd.mem_finiteRankIdeal.mp hK_fin)
  let W : Submodule ℂ (ℕ → ℂ) := Submodule.span ℂ (S : Set (ℕ → ℂ))
  have _ : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ S.finite_toSet
  let N : ℕ := Module.finrank ℂ W + 1
  have he_mem : ∀ m : ℕ, ev (e m) ∈ W := fun m ↦
    (show K (((c m)⁻¹ : ℂ) • e m) = e m by
      rw [map_smul, diagonalCompactOp_apply_basis, smul_smul, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (hc_ne m), Complex.ofReal_one, one_smul]) ▸
      hS (((c m)⁻¹ : ℂ) • e m)
  have hli : LinearIndependent ℂ (fun j : Fin N ↦ (⟨ev (e j.1), he_mem j.1⟩ : W)) :=
    Fintype.linearIndependent_iff.mpr fun z hz j ↦ by
      have heval : (∑ i : Fin N, z i • ev (e i.1)) j.1 = 0 := by
        simpa using congrFun (congrArg Subtype.val hz) j.1
      rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ by
        change z i * (StandardModule.stdBasis (Matrix (Fin 2) (Fin 2) ℂ) ℕ i.1 j.1) 0 0 = 0
        rw [StandardModule.stdBasis_apply_of_ne (Fin.val_ne_of_ne hij.symm),
          Matrix.zero_apply, mul_zero]) (fun hj ↦ absurd (Finset.mem_univ j) hj)] at heval
      change z j * (StandardModule.stdBasis (Matrix (Fin 2) (Fin 2) ℂ) ℕ j.1 j.1) 0 0 = 0 at heval
      rwa [StandardModule.stdBasis_apply_self, Matrix.one_apply_eq, mul_one] at heval
  have hle : N ≤ Module.finrank ℂ W := by simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- Joint non-vacuity witness on `StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ` over the
non-commutative unital `C*`-algebra `M₂(ℂ)`: exhibits non-commutativity of the scalar `C*`-algebra,
a positive woven pair `AreTwoWoven A e (fun k ↦ (2 : ℂ) • e k)`, and explicit sequences
`f, g : ℕ → H`, `σ = {k : ℕ | Even k}`, and non-zero, distinct, infinite-rank compact operators
`K₁, K₂` satisfying all hypotheses of `not_areTwoWoven_of_compactTight_orthonormalBasis`
simultaneously together with `¬ AreTwoWoven A f g`. -/
theorem exists_noncomm_witness_section3_weaving :
    (∃ a b : Matrix (Fin 2) (Fin 2) ℂ, a * b ≠ b * a) ∧
      AreTwoWoven (Matrix (Fin 2) (Fin 2) ℂ)
        (StandardModule.stdBasis (Matrix (Fin 2) (Fin 2) ℂ) ℕ)
        (fun k ↦ (2 : ℂ) • StandardModule.stdBasis (Matrix (Fin 2) (Fin 2) ℂ) ℕ k) ∧
      ∃ (f g : ℕ → StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ)
        (K₁ K₂ : AdjointableEnd (Matrix (Fin 2) (Fin 2) ℂ)
          (StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ)) (σ : Set ℕ),
        K₁ ≠ 0 ∧ K₂ ≠ 0 ∧ K₁ ≠ K₂ ∧
        K₁ ∉ AdjointableEnd.finiteRankIdeal (Matrix (Fin 2) (Fin 2) ℂ)
          (StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ) ∧
        K₂ ∉ AdjointableEnd.finiteRankIdeal (Matrix (Fin 2) (Fin 2) ℂ)
          (StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ) ∧
        IsCompactTightFrameWith (Matrix (Fin 2) (Fin 2) ℂ) f 1 K₁ ∧
        IsCompactTightFrameWith (Matrix (Fin 2) (Fin 2) ℂ) g 1 K₂ ∧ σ.Infinite ∧
        IsModuleOrthonormalBasis (Matrix (Fin 2) (Fin 2) ℂ) (fun k : σ ↦ f k.1) ∧
        IsModuleOrthonormalBasis (Matrix (Fin 2) (Fin 2) ℂ) (fun k : (σᶜ : Set ℕ) ↦ g k.1) ∧
        ¬ AreTwoWoven (Matrix (Fin 2) (Fin 2) ℂ) f g := by
  let A := Matrix (Fin 2) (Fin 2) ℂ; let H := StandardModule A ℕ
  let a : A := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let b : A := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hnoncomm : ∃ x y : A, x * y ≠ y * x := ⟨a, b, fun h ↦ by
    have h00 := congrArg (fun M : A ↦ M 0 0) h
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    norm_num [a, b] at h00⟩
  let e : ℕ → H := StandardModule.stdBasis A ℕ
  have he : IsModuleOrthonormalBasis A e := isModuleOrthonormalBasis_stdBasis A ℕ
  have he_orth : IsModuleOrthonormal A e := (isModuleOrthonormalBasis_iff.mp he).1
  let σ : Set ℕ := {k : ℕ | Even k}
  have hσ_inf : σ.Infinite := Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m)
    (fun m₁ m₂ (h : 2 * m₁ = 2 * m₂) ↦ by omega) even_two_mul_nat
  let f : ℕ → H := fun k ↦
    if Even k then e (k / 2) else (((2⁻¹ : ℝ) ^ (k / 2 + 1) : ℝ) : ℂ) • e (k / 2)
  let g : ℕ → H := fun k ↦
    if Even k then (((3⁻¹ : ℝ) ^ (k / 2 + 1) : ℝ) : ℂ) • e (k / 2) else e (k / 2)
  have hc₁ : Tendsto (fun m : ℕ ↦ (4⁻¹ : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hc₂ : Tendsto (fun m : ℕ ↦ (9⁻¹ : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  let K₁ : AdjointableEnd A H := diagonalCompactOp A e he_orth (fun m ↦ (4⁻¹ : ℝ) ^ (m + 1)) hc₁
  let K₂ : AdjointableEnd A H := diagonalCompactOp A e he_orth (fun m ↦ (9⁻¹ : ℝ) ^ (m + 1)) hc₂
  have hK₁_inf : K₁ ∉ AdjointableEnd.finiteRankIdeal A H :=
    diagonalCompactOp_notMem_finiteRankIdeal_matrixTwo hc₁ fun _ ↦ by positivity
  have hK₂_inf : K₂ ∉ AdjointableEnd.finiteRankIdeal A H :=
    diagonalCompactOp_notMem_finiteRankIdeal_matrixTwo hc₂ fun _ ↦ by positivity
  have hK₁₂_ne : K₁ ≠ K₂ := fun heq ↦ by
    have happ : K₁ (e 0) = K₂ (e 0) := DFunLike.congr_fun heq (e 0)
    rw [diagonalCompactOp_apply_basis, diagonalCompactOp_apply_basis] at happ
    have h0 : (((((4⁻¹ : ℝ) ^ (0 + 1) : ℝ) : ℂ) • e 0) 0) 0 0 =
        (((((9⁻¹ : ℝ) ^ (0 + 1) : ℝ) : ℂ) • e 0) 0) 0 0 :=
      congrArg (fun M : A ↦ M 0 0) (congrArg (fun w : H ↦ w 0) happ)
    rw [StandardModule.smul_apply, StandardModule.smul_apply, StandardModule.stdBasis_apply_self,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at h0
    have h0_real : (4⁻¹ : ℝ) ^ (0 + 1) = (9⁻¹ : ℝ) ^ (0 + 1) := Complex.ofReal_injective h0
    norm_num at h0_real
  have hf_ct : IsCompactTightFrameWith A f 1 K₁ :=
    (isCompactTightFrameWith_of_sum_equiv he parityEquiv
      (c := fun m ↦ (2⁻¹ : ℝ) ^ (m + 1)) (d := fun m ↦ (4⁻¹ : ℝ) ^ (m + 1))
      (fun m ↦ by rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num)
      (fun m ↦ pow_le_one₀ (by positivity) (by norm_num)) hc₁
      (fun m ↦ by simp [parityEquiv, f, even_two_mul_nat m, show 2 * m / 2 = m by omega])
      (fun m ↦ by
        simp [parityEquiv, f, not_even_two_mul_add_one m, show (2 * m + 1) / 2 = m by omega])).2
  have hg_ct : IsCompactTightFrameWith A g 1 K₂ :=
    (isCompactTightFrameWith_of_sum_equiv he ((Equiv.sumComm ℕ ℕ).trans parityEquiv)
      (c := fun m ↦ (3⁻¹ : ℝ) ^ (m + 1)) (d := fun m ↦ (9⁻¹ : ℝ) ^ (m + 1))
      (fun m ↦ by rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num)
      (fun m ↦ pow_le_one₀ (by positivity) (by norm_num)) hc₂
      (fun m ↦ by
        simp [parityEquiv, g, not_even_two_mul_add_one m, show (2 * m + 1) / 2 = m by omega])
      (fun m ↦ by simp [parityEquiv, g, even_two_mul_nat m, show 2 * m / 2 = m by omega])).2
  have hf_onb : IsModuleOrthonormalBasis A (fun k : σ ↦ f k.1) :=
    (isModuleOrthonormalBasis_comp_equiv_iff evenSetEquiv).mp <|
      (show ((fun k : σ ↦ f k.1) ∘ evenSetEquiv) = e from
        funext fun m ↦ by simp [evenSetEquiv, f, even_two_mul_nat m, show 2 * m / 2 = m by omega]) ▸
        he
  have hg_onb : IsModuleOrthonormalBasis A (fun k : (σᶜ : Set ℕ) ↦ g k.1) :=
    (isModuleOrthonormalBasis_comp_equiv_iff oddSetEquiv).mp <|
      (show ((fun k : (σᶜ : Set ℕ) ↦ g k.1) ∘ oddSetEquiv) = e from funext fun m ↦ by
        simp [oddSetEquiv, g, not_even_two_mul_add_one m, show (2 * m + 1) / 2 = m by omega]) ▸ he
  exact ⟨hnoncomm, areTwoWoven_smul_of_isFrame he.isParsevalFrame.isFrame two_pos,
    f, g, K₁, K₂, σ,
    fun h0 ↦ hK₁_inf (h0 ▸ (AdjointableEnd.finiteRankIdeal A H).zero_mem),
    fun h0 ↦ hK₂_inf (h0 ▸ (AdjointableEnd.finiteRankIdeal A H).zero_mem),
    hK₁₂_ne, hK₁_inf, hK₂_inf, hf_ct, hg_ct, hσ_inf, hf_onb, hg_onb,
    not_areTwoWoven_of_compactTight_orthonormalBasis hf_ct hg_ct hσ_inf hf_onb hg_onb⟩

end ConcreteWitnesses
end Papers.arxiv_2312_17618
