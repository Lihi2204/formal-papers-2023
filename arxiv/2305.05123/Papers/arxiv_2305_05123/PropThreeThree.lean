module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, Peter Å emrl, "Nonexpansive
   and noncontractive mappings on the set of quantum pure states", arXiv:2305.05123,
   https://arxiv.org/abs/2305.05123, DOI: https://doi.org/10.1017/prm.2023.133. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05123.Defs
public import Papers.arxiv_2305_05123.MetricAndFiniteDim
public import Papers.arxiv_2305_05123.FiniteDimDiagonal

/-!
# Proposition 3.3: Nonexpansive Maps Sending an OSP onto a COSP

Formalization of Proposition 3.3 and its subspace/Hilbert-basis prerequisites
from Section 3 of Michiya Mori and Peter Šemrl, *"Nonexpansive and noncontractive mappings on the
set of quantum pure states"* (`arXiv:2305.05123v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_05123.subspacePureStateEmbed`,
  `Papers.arxiv_2305_05123.nonempty_equiv_of_hilbertBasis`,
  `Papers.arxiv_2305_05123.closedSpanPureState`,
  `Papers.arxiv_2305_05123.equivOfEqTop`.
- `Papers.arxiv_2305_05123.prop_nonexpansive_cosp_image_of_basis`,
  `Papers.arxiv_2305_05123.prop_nonexpansive_cosp_image` (Proposition 3.3).

## Source correspondence

- `main.tex` (`arXiv:2305.05123v1`): Proposition 3.3
  (`\label{Phicor}`, lines 652–702).

## Formalization Notes

None.
-/

public section

open scoped ComplexConjugate InnerProductSpace ENNReal
open ContinuousLinearMap InnerProductSpace PaperLib.ContinuousLinearMap PaperLib.LinearIsometryEquiv

namespace Papers.arxiv_2305_05123

/-! ### Subspace Embedding and Hilbert-Basis Cardinality -/

section SubspaceAndBasis

/-- Natural isometric embedding of `PureState K` into `PureState H` for a complete submodule
`K : Submodule ℂ H`. -/
noncomputable def subspacePureStateEmbed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) [CompleteSpace K]
    (P : PureState K) : PureState H :=
  ⟨K.subtypeₗᵢ.toContinuousLinearMap ∘L P.1 ∘L K.subtypeₗᵢ.toContinuousLinearMap.adjoint, by
    rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
    convert isRankOneProjection_rankOne_self ((K.subtypeₗᵢ.norm_map v).trans hv) using 1
    ext x
    simp only [coe_pureStateVec, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      rankOne_apply, map_smul, adjoint_inner_right]⟩

@[simp]
theorem coe_subspacePureStateEmbed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Submodule ℂ H) [CompleteSpace K] (P : PureState K) :
    ((subspacePureStateEmbed K P : PureState H) : H →L[ℂ] H) =
      K.subtypeₗᵢ.toContinuousLinearMap ∘L P.1 ∘L K.subtypeₗᵢ.toContinuousLinearMap.adjoint := by
  rfl

@[simp]
theorem subspacePureStateEmbed_pureStateVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) [CompleteSpace K]
    {v : K} (hv : ‖v‖ = 1) :
    subspacePureStateEmbed K (pureStateVec v hv) =
      pureStateVec (v : H) (show ‖(v : H)‖ = 1 from hv) := by
  refine Subtype.ext ?_
  rw [coe_subspacePureStateEmbed]
  ext x
  simp only [coe_pureStateVec, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    rankOne_apply, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, map_smul]
  congr 1
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem isometry_subspacePureStateEmbed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) [CompleteSpace K] :
    Isometry (subspacePureStateEmbed K) := by
  rw [isometry_iff_dist_eq]
  intro P Q
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rcases exists_pureStateVec Q with ⟨w, hw, rfl⟩
  rw [subspacePureStateEmbed_pureStateVec, subspacePureStateEmbed_pureStateVec,
    dist_pureStateVec, dist_pureStateVec]
  rfl

private lemma span_eq_top_of_finite_hilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Finite ι] (b : HilbertBasis ι ℂ H) :
    Submodule.span ℂ (Set.range b) = ⊤ := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  have hcl : IsClosed ((Submodule.span ℂ (Set.range b) : Submodule ℂ H) : Set H) :=
    (Submodule.span ℂ (Set.range b)).isClosed_of_finiteDimensional
  rw [← hcl.submodule_topologicalClosure_eq, b.dense_span]

private lemma finiteDimensional_of_finite_hilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Finite ι] (b : HilbertBasis ι ℂ H) :
    FiniteDimensional ℂ H := by
  have hfin_top : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := by
    rw [← span_eq_top_of_finite_hilbertBasis b]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  exact LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℂ) (M := H))

private lemma finrank_eq_card_hilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] (b : HilbertBasis ι ℂ H) :
    Fintype.card ι = Module.finrank ℂ H := by
  have : FiniteDimensional ℂ H := finiteDimensional_of_finite_hilbertBasis b
  let b_lin : Module.Basis ι ℂ H := Module.Basis.mk b.orthonormal.linearIndependent
    (le_of_eq (span_eq_top_of_finite_hilbertBasis b).symm)
  exact (Module.finrank_eq_card_basis b_lin).symm

universe u₁ u₂

private lemma cardinal_lift_le_of_hilbertBasis {ι : Type u₁} {κ : Type u₂} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Infinite ι]
    (b₁ : HilbertBasis ι ℂ H) (b₂ : HilbertBasis κ ℂ H) :
    Cardinal.lift.{u₁} (Cardinal.mk κ) ≤ Cardinal.lift.{u₂} (Cardinal.mk ι) := by
  let S : ι → Set κ := fun i ↦ {k : κ | ⟪b₂ k, b₁ i⟫_ℂ ≠ 0}
  have hS_cnt : ∀ i : ι, (S i).Countable := fun i ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hs : Summable fun k : κ ↦ ‖b₂.repr (b₁ i) k‖ ^ (2 : ℝ≥0∞).toReal :=
      (memℓp_gen_iff h2).mp (lp.memℓp (b₂.repr (b₁ i)))
    refine hs.countable_support.mono fun k hk ↦ ?_
    simp only [S, Set.mem_ofPred_eq] at hk
    rw [Function.mem_support, b₂.repr_apply_apply]
    positivity
  have hcover : ∀ k : κ, ∃ i : ι, k ∈ S i := fun k ↦ by
    by_contra hk
    push Not at hk
    have hzero : b₁.repr (b₂ k) = 0 := by
      ext i
      rw [lp.coeFn_zero, Pi.zero_apply, b₁.repr_apply_apply, inner_eq_zero_symm]
      simpa [S] using hk i
    have hb0 : b₂ k = 0 := b₁.repr.injective (hzero.trans (map_zero _).symm)
    have hnorm := b₂.orthonormal.1 k
    rw [hb0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let f : (Σ i : ι, S i) → ULift.{u₁} κ := fun x ↦ ULift.up x.2.1
  have hf_surj : Function.Surjective f := fun ⟨k⟩ ↦ by
    obtain ⟨i, hi⟩ := hcover k
    exact ⟨⟨i, ⟨k, hi⟩⟩, rfl⟩
  have hle1 : Cardinal.lift.{u₁} (Cardinal.mk κ) ≤ Cardinal.mk (Σ i : ι, S i) := by
    rw [← @Cardinal.mk_uLift.{u₂, u₁} κ]
    exact Cardinal.mk_le_of_surjective hf_surj
  have hle2 : Cardinal.mk (Σ i : ι, S i) ≤
      Cardinal.lift.{u₂} (Cardinal.mk ι) * Cardinal.aleph0 := by
    rw [Cardinal.mk_sigma]
    calc Cardinal.sum (fun i : ι ↦ Cardinal.mk (S i))
        ≤ Cardinal.sum (fun _ : ι ↦ Cardinal.aleph0.{u₂}) :=
          Cardinal.sum_le_sum _ _ fun i ↦ (hS_cnt i).le_aleph0
      _ = Cardinal.lift.{u₂} (Cardinal.mk ι) * Cardinal.lift.{u₁} Cardinal.aleph0.{u₂} := by
          rw [Cardinal.sum_const]
      _ = Cardinal.lift.{u₂} (Cardinal.mk ι) * Cardinal.aleph0.{max u₁ u₂} := by
          rw [Cardinal.lift_aleph0]
  have hmul : Cardinal.lift.{u₂} (Cardinal.mk ι) * Cardinal.aleph0 =
      Cardinal.lift.{u₂} (Cardinal.mk ι) := by
    have : Infinite (ULift.{u₂} ι) := Equiv.infinite_iff Equiv.ulift |>.mpr inferInstance
    rw [← @Cardinal.mk_uLift.{u₁, u₂} ι]
    exact Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk (ULift.{u₂} ι))
  exact hle1.trans (hle2.trans_eq hmul)

/-- Any two Hilbert bases of the same complex inner product space have equipotent index types. -/
theorem nonempty_equiv_of_hilbertBasis {ι : Type u₁} {κ : Type u₂} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b₁ : HilbertBasis ι ℂ H) (b₂ : HilbertBasis κ ℂ H) : Nonempty (ι ≃ κ) := by
  by_cases hfin : Finite ι
  · have : FiniteDimensional ℂ H := finiteDimensional_of_finite_hilbertBasis b₁
    have hfin2 : Finite κ := b₂.orthonormal.linearIndependent.finite
    have : Fintype ι := Fintype.ofFinite ι
    have : Fintype κ := Fintype.ofFinite κ
    exact ⟨Fintype.equivOfCardEq
      ((finrank_eq_card_hilbertBasis b₁).trans (finrank_eq_card_hilbertBasis b₂).symm)⟩
  · have : Infinite ι := not_finite_iff_infinite.mp hfin
    have hinf2 : ¬ Finite κ := fun _ ↦ by
      have : FiniteDimensional ℂ H := finiteDimensional_of_finite_hilbertBasis b₂
      exact hfin b₁.orthonormal.linearIndependent.finite
    have : Infinite κ := not_finite_iff_infinite.mp hinf2
    have h1 := cardinal_lift_le_of_hilbertBasis b₂ b₁
    have h2 := cardinal_lift_le_of_hilbertBasis b₁ b₂
    exact Cardinal.lift_mk_eq'.mp (le_antisymm h1 h2)

end SubspaceAndBasis

/-! ### Closed Span of Pure States, Basis Operators, and Finite-Coordinate Embeddings -/

section PropThreeThreeHelpers

/-- The closed linear span `(\bigvee_i Q_i) H` of a family of pure states `Q : ι → PureState H`. -/
noncomputable def closedSpanPureState {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Q : ι → PureState H) : Submodule ℂ H :=
  (⨆ i : ι, LinearMap.range ((Q i : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure

theorem isClosed_closedSpanPureState {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Q : ι → PureState H) :
    IsClosed (closedSpanPureState Q : Set H) :=
  Submodule.isClosed_topologicalClosure _

theorem completeSpace_closedSpanPureState {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Q : ι → PureState H) :
    CompleteSpace (closedSpanPureState Q) :=
  (isClosed_closedSpanPureState Q).completeSpace_coe

theorem closedSpanPureState_eq_span_topologicalClosure {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q : ι → PureState H} {f : ι → H} (hf : ∀ i, ‖f i‖ = 1)
    (hQf : ∀ i, Q i = pureStateVec (f i) (hf i)) :
    closedSpanPureState Q = (Submodule.span ℂ (Set.range f)).topologicalClosure := by
  have hrange : ∀ i : ι,
      LinearMap.range ((Q i : H →L[ℂ] H) : H →ₗ[ℂ] H) = Submodule.span ℂ {f i} := by
    intro i
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hQf i, coe_pureStateVec,
      rankOne_apply, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟪f i, y⟫_ℂ, rfl⟩
    · rintro ⟨c, rfl⟩
      refine ⟨c • f i, ?_⟩
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hf i, RCLike.ofReal_one, one_pow,
        mul_one]
  simp_rw [closedSpanPureState, hrange, ← Submodule.span_iUnion, Set.iUnion_singleton_eq_range]

theorem closedSpanPureState_eq_top_of_isCOSP {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Q : ι → PureState H} (hQ : IsCOSP Q) :
    closedSpanPureState Q = ⊤ := by
  by_contra hne
  have hbot : (closedSpanPureState Q)ᗮ ≠ ⊥ := by
    intro h0
    have : IsClosed (closedSpanPureState Q : Set H) := isClosed_closedSpanPureState Q
    have hbb := Submodule.orthogonal_orthogonal (closedSpanPureState Q)
    rw [h0, Submodule.bot_orthogonal_eq_top] at hbb
    exact hne hbb.symm
  obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hw_norm : ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  let R : PureState H := pureStateVec (((‖w‖⁻¹ : ℝ) : ℂ) • w) hw_norm
  refine ((isCOSP_iff Q).mp hQ).2 R fun i ↦ ?_
  rcases exists_pureStateVec (Q i) with ⟨v, hv, hQi⟩
  have hv_mem : v ∈ closedSpanPureState Q := by
    apply Submodule.le_topologicalClosure
    apply Submodule.mem_iSup_of_mem i
    refine ⟨v, ?_⟩
    change (Q i : H →L[ℂ] H) v = v
    rw [hQi, coe_pureStateVec, rankOne_apply, inner_self_eq_norm_sq_to_K, hv,
      RCLike.ofReal_one, one_pow, one_smul]
  have hvw : ⟪v, w⟫_ℂ = 0 := (Submodule.mem_orthogonal _ w).mp hw_mem v hv_mem
  rw [hQi, isOrthogonal_iff, pureStateVec_mul_eq_zero_iff hw_norm hv, inner_smul_left,
    inner_eq_zero_symm.mp hvw, mul_zero]

theorem three_distinct_of_hilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hrank : 3 ≤ Module.rank ℂ H) (b : HilbertBasis ι ℂ H) :
    ∃ α₁ α₂ α₃ : ι, α₁ ≠ α₂ ∧ α₁ ≠ α₃ ∧ α₂ ≠ α₃ := by
  classical
  by_contra hnone
  have hinj : ∃ f : ι ↪ Fin 2, True := by
    by_cases he : IsEmpty ι
    · exact ⟨⟨fun i ↦ IsEmpty.elim he i, fun i ↦ IsEmpty.elim he i⟩, trivial⟩
    · rw [not_isEmpty_iff] at he
      obtain ⟨a⟩ := he
      by_cases hall : ∀ x : ι, x = a
      · exact ⟨⟨fun _ ↦ 0, fun x y _ ↦ (hall x).trans (hall y).symm⟩, trivial⟩
      · push Not at hall
        obtain ⟨c, hca⟩ := hall
        have hor : ∀ x : ι, x = a ∨ x = c := fun x ↦ by
          by_contra hx
          push Not at hx
          exact hnone ⟨a, c, x, hca.symm, fun h ↦ hx.1 h.symm, fun h ↦ hx.2 h.symm⟩
        refine ⟨⟨fun x ↦ if x = a then 0 else 1, fun x y hxy ↦ ?_⟩, trivial⟩
        rcases hor x with rfl | rfl <;> rcases hor y with rfl | rfl
        · rfl
        · simp [hca] at hxy
        · simp [hca] at hxy
        · rfl
  rcases hinj with ⟨f, -⟩
  have hfin : Finite ι := Finite.of_injective f f.injective
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional ℂ H := finiteDimensional_of_finite_hilbertBasis b
  have hle_fin : Module.finrank ℂ H ≤ 2 := by
    rw [← finrank_eq_card_hilbertBasis b]
    exact (Fintype.card_le_of_injective f f.injective).trans_eq (Fintype.card_fin 2)
  have hle_rank : Module.rank ℂ H ≤ 2 := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hle_fin
  have hle3 : (3 : Cardinal) ≤ 2 := hrank.trans hle_rank
  norm_num at hle3

private lemma norm_lp_eq_of_norm_eq {ι : Type*} (f g : lp (fun _ : ι ↦ ℂ) 2)
    (h : ∀ i, ‖g i‖ = ‖f i‖) : ‖g‖ = ‖f‖ := by
  have hsq : ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
    have hl : ((‖g‖ ^ 2 : ℝ) : ℂ) = ⟪g, g⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    have hr : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [lp.inner_eq_tsum] at hl hr
    have heq : (∑' i : ι, ⟪g i, g i⟫_ℂ) = ∑' i : ι, ⟪f i, f i⟫_ℂ := by
      refine tsum_congr fun i ↦ ?_
      rw [RCLike.inner_apply, RCLike.inner_apply, mul_comm (g i), mul_comm (f i),
        Complex.conj_mul', Complex.conj_mul', h i]
    rw [heq, ← hr] at hl
    exact Complex.ofReal_injective hl
  nlinarith [norm_nonneg g, norm_nonneg f]

private lemma memℓp_circle_mul {ι : Type*} (z : ι → Circle) {f : lp (fun _ : ι ↦ ℂ) 2} :
    Memℓp (fun i ↦ (z i : ℂ) * f i) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hs := (memℓp_gen_iff h2).mp (lp.memℓp f)
  refine hs.congr fun i ↦ ?_
  rw [norm_mul, Circle.norm_coe, one_mul]

private noncomputable def lpDiagEquiv {ι : Type*} (z : ι → Circle) :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun f := ⟨fun i ↦ (z i : ℂ) * f i, memℓp_circle_mul z⟩
  invFun g := ⟨fun i ↦ ((z i)⁻¹ : Circle) * g i, memℓp_circle_mul (fun i ↦ (z i)⁻¹)⟩
  left_inv f := by
    ext i
    change (((z i)⁻¹ : Circle) : ℂ) * ((z i : ℂ) * f i) = f i
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  right_inv g := by
    ext i
    change (z i : ℂ) * ((((z i)⁻¹ : Circle) : ℂ) * g i) = g i
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  map_add' f g := by ext i; exact mul_add (z i : ℂ) (f i) (g i)
  map_smul' c f := by ext i; exact mul_left_comm (z i : ℂ) c (f i)
  norm_map' f := norm_lp_eq_of_norm_eq f _ fun i ↦ by
    change ‖(z i : ℂ) * f i‖ = ‖f i‖
    rw [norm_mul, Circle.norm_coe, one_mul]

private noncomputable def diagUnitaryOp {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (z : ι → Circle) : H ≃ₗᵢ[ℂ] H :=
  (b.repr.trans (lpDiagEquiv z)).trans b.repr.symm

private lemma diagUnitaryOp_apply {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (z : ι → Circle) (i : ι) :
    diagUnitaryOp b z (b i) = (z i : ℂ) • b i := by
  classical
  apply b.repr.injective
  ext j
  rw [diagUnitaryOp, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    b.repr.apply_symm_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change (z j : ℂ) * b.repr (b i) j = (z i : ℂ) * b.repr (b i) j
  rw [b.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

private lemma isDiagonalUnitary_diagUnitaryOp {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (z : ι → Circle) :
    IsDiagonalUnitary b (diagUnitaryOp b z) :=
  (isDiagonalUnitary_iff b _).mpr fun i ↦ ⟨z i, diagUnitaryOp_apply b z i⟩

private lemma memℓp_conj {ι : Type*} {f : lp (fun _ : ι ↦ ℂ) 2} :
    Memℓp (fun i ↦ conj (f i)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hs := (memℓp_gen_iff h2).mp (lp.memℓp f)
  refine hs.congr fun i ↦ ?_
  rw [Complex.norm_conj]

private noncomputable def lpConjEquiv (ι : Type*) :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ⋆[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun f := ⟨fun i ↦ conj (f i), memℓp_conj⟩
  invFun g := ⟨fun i ↦ conj (g i), memℓp_conj⟩
  left_inv f := by ext i; change conj (conj (f i)) = f i; exact Complex.conj_conj _
  right_inv g := by ext i; change conj (conj (g i)) = g i; exact Complex.conj_conj _
  map_add' f g := by ext i; change conj (f i + g i) = _; exact map_add _ _ _
  map_smul' c f := by
    ext i; change conj (c * f i) = conj c * conj (f i); exact map_mul _ _ _
  norm_map' f := norm_lp_eq_of_norm_eq f _ fun i ↦ by
    change ‖conj (f i)‖ = ‖f i‖
    exact Complex.norm_conj _

private noncomputable def basisConjEquiv {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) : H ≃ₗᵢ⋆[ℂ] H :=
  (b.repr.trans (lpConjEquiv ι)).trans b.repr.symm

private lemma basisConjEquiv_apply {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (i : ι) : basisConjEquiv b (b i) = b i := by
  classical
  apply b.repr.injective
  ext j
  rw [basisConjEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    b.repr.apply_symm_apply]
  change conj (b.repr (b i) j) = b.repr (b i) j
  rw [b.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

private noncomputable def orthoEmbed {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} (hv : Orthonormal ℂ v) {m : ℕ} (g : Fin m ↪ ι) :
    EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H where
  toFun x := ∑ j : Fin m, x.ofLp j • v (g j)
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
  norm_map' x := by
    have hsq : ‖∑ j : Fin m, x.ofLp j • v (g j)‖ ^ 2 = ‖x‖ ^ 2 := by
      have hl : ((‖∑ j : Fin m, x.ofLp j • v (g j)‖ ^ 2 : ℝ) : ℂ) =
          ⟪∑ j : Fin m, x.ofLp j • v (g j), ∑ k : Fin m, x.ofLp k • v (g k)⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      rw [sum_inner] at hl
      have hinner : (∑ j : Fin m, ⟪x.ofLp j • v (g j), ∑ k : Fin m, x.ofLp k • v (g k)⟫_ℂ) =
          ((∑ j : Fin m, ‖x.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single j]
        · have hj1 : ⟪v (g j), v (g j)⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hv.1 (g j), RCLike.ofReal_one, one_pow]
          rw [inner_smul_left, inner_smul_right, hj1, mul_one, mul_comm (conj (x.ofLp j)),
            Complex.mul_conj', ← Complex.ofReal_pow]
        · intro k _ hkj
          rw [inner_smul_left, inner_smul_right, hv.2 (g.injective.ne hkj.symm),
            mul_zero, mul_zero]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      rw [hinner, ← EuclideanSpace.norm_sq_eq] at hl
      exact Complex.ofReal_injective hl
    change ‖∑ j : Fin m, x.ofLp j • v (g j)‖ = ‖x‖
    nlinarith [norm_nonneg (∑ j : Fin m, x.ofLp j • v (g j)), norm_nonneg x]

private lemma orthoEmbed_single {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : ι → H} (hv : Orthonormal ℂ v) {m : ℕ} (g : Fin m ↪ ι) (j : Fin m) :
    orthoEmbed hv g (EuclideanSpace.single j (1 : ℂ)) = v (g j) := by
  classical
  change ∑ k : Fin m, (EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ (Fin m)).ofLp k •
    v (g k) = v (g j)
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private noncomputable def orthoPureStateEmbed {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : ι → H} (hv : Orthonormal ℂ v)
    {m : ℕ} (g : Fin m ↪ ι) (P : PureState (EuclideanSpace ℂ (Fin m))) : PureState H :=
  ⟨(orthoEmbed hv g).toContinuousLinearMap ∘L P.1 ∘L
    (orthoEmbed hv g).toContinuousLinearMap.adjoint, by
    rcases exists_pureStateVec P with ⟨x, hx, rfl⟩
    convert isRankOneProjection_rankOne_self (((orthoEmbed hv g).norm_map x).trans hx) using 1
    ext y
    simp only [coe_pureStateVec, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      rankOne_apply, map_smul, adjoint_inner_right]⟩

private lemma orthoPureStateEmbed_pureStateVec {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : ι → H} (hv : Orthonormal ℂ v)
    {m : ℕ} (g : Fin m ↪ ι) {x : EuclideanSpace ℂ (Fin m)} (hx : ‖x‖ = 1) :
    orthoPureStateEmbed hv g (pureStateVec x hx) =
      pureStateVec (orthoEmbed hv g x) (((orthoEmbed hv g).norm_map x).trans hx) := by
  refine Subtype.ext ?_
  ext y
  simp only [orthoPureStateEmbed, coe_pureStateVec, comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, rankOne_apply, map_smul]
  congr 1
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

private lemma orthoPureStateEmbed_stdProj {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : ι → H} (hv : Orthonormal ℂ v)
    {m : ℕ} (g : Fin m ↪ ι) (j : Fin m) :
    orthoPureStateEmbed hv g (stdProj m j) = pureStateVec (v (g j)) (hv.1 (g j)) := by
  have h1 : ‖(EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ (Fin m))‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have hstd : stdProj m j = pureStateVec (EuclideanSpace.single j (1 : ℂ)) h1 := by
    apply pureStateMatrix_injective
    rw [pureStateMatrix_stdProj]
    ext a b
    rw [pureStateMatrix_pureStateVec]
    by_cases ha : a = j <;> by_cases hb : b = j
    · subst ha hb; simp [EuclideanSpace.single]
    · subst ha; simp [hb, Ne.symm, EuclideanSpace.single]
    · subst hb; simp [ha, Ne.symm, EuclideanSpace.single]
    · simp [ha, hb, Ne.symm, EuclideanSpace.single]
  rw [hstd, orthoPureStateEmbed_pureStateVec]
  exact Subtype.ext (by simp [orthoEmbed_single])

private lemma isometry_orthoPureStateEmbed {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : ι → H} (hv : Orthonormal ℂ v)
    {m : ℕ} (g : Fin m ↪ ι) : Isometry (orthoPureStateEmbed hv g) := by
  rw [isometry_iff_dist_eq]
  intro P Q
  rcases exists_pureStateVec P with ⟨x, hx, rfl⟩
  rcases exists_pureStateVec Q with ⟨y, hy, rfl⟩
  rw [orthoPureStateEmbed_pureStateVec, orthoPureStateEmbed_pureStateVec, dist_pureStateVec,
    dist_pureStateVec, (orthoEmbed hv g).inner_map_map]

private lemma orthoPureStateEmbed_embedPureState {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : ι → H} (hv : Orthonormal ℂ v)
    {k m : ℕ} (h : Fin k ↪ Fin m) (g : Fin m ↪ ι) (P : PureState (EuclideanSpace ℂ (Fin k))) :
    orthoPureStateEmbed hv g (embedPureState h P) = orthoPureStateEmbed hv (h.trans g) P := by
  rcases exists_pureStateVec P with ⟨x, hx, rfl⟩
  have h1 : ‖LinearIsometry.piLpExtendByZero 2 ℂ ℂ h x‖ = 1 :=
    ((LinearIsometry.piLpExtendByZero 2 ℂ ℂ h).norm_map x).trans hx
  have hemb : embedPureState h (pureStateVec x hx) =
      pureStateVec (LinearIsometry.piLpExtendByZero 2 ℂ ℂ h x) h1 := by
    let Q := embedPureState h (pureStateVec x hx)
    have hdiag_sum : (∑ i : Fin k, pureStateMatrix Q (h i) (h i)) = 1 := by
      have h1' : (∑ i : Fin k, pureStateMatrix (pureStateVec x hx) i i) = 1 :=
        pureStateMatrix_trace _
      simpa only [Q, pureStateMatrix_embedPureState_apply] using h1'
    have hdiag_all : (∑ r : Fin m, pureStateMatrix Q r r) = 1 := pureStateMatrix_trace Q
    have hdiag_zero : ∀ r : Fin m, r ∉ Set.range h → pureStateMatrix Q r r = 0 := by
      classical
      intro r hr
      have hsplit : (∑ r' : Fin m, (pureStateMatrix Q r' r').re) =
          (∑ i : Fin k, (pureStateMatrix Q (h i) (h i)).re) +
          ∑ r' ∈ (Finset.univ.map h)ᶜ, (pureStateMatrix Q r' r').re := by
        rw [← Finset.sum_map Finset.univ h (fun x ↦ (pureStateMatrix Q x x).re),
          Finset.sum_add_sum_compl]
      have hall_re : (∑ r' : Fin m, (pureStateMatrix Q r' r').re) = 1 := by
        have := congrArg Complex.re hdiag_all
        simpa using this
      have hsub_re : (∑ i : Fin k, (pureStateMatrix Q (h i) (h i)).re) = 1 := by
        have := congrArg Complex.re hdiag_sum
        simpa using this
      have hsum_compl : (∑ r' ∈ (Finset.univ.map h)ᶜ,
          (pureStateMatrix Q r' r').re) = 0 := by linarith
      have hr_mem : r ∈ (Finset.univ.map h)ᶜ := Finset.mem_compl.mpr (by simpa using hr)
      have hre0 : (pureStateMatrix Q r r).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦
          (pureStateMatrix_diag_nonneg Q r').2).mp hsum_compl r hr_mem
      exact Complex.ext hre0 (pureStateMatrix_diag_nonneg Q r).1
    have hrow_zero : ∀ r s : Fin m, r ∉ Set.range h → pureStateMatrix Q r s = 0 := by
      intro r s hr
      have hidem := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ (M r r).re)
        (pureStateMatrix_idem Q)
      rw [hdiag_zero r hr, Complex.zero_re, Matrix.mul_apply, Complex.re_sum] at hidem
      have hterm : ∀ j : Fin m, (pureStateMatrix Q r j * pureStateMatrix Q j r).re =
          ‖pureStateMatrix Q r j‖ ^ 2 := fun j ↦ by
        rw [← (pureStateMatrix_isHermitian Q).apply j r]
        change (pureStateMatrix Q r j * conj (pureStateMatrix Q r j)).re = _
        rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp_rw [hterm] at hidem
      have hsum0 : (∑ j : Fin m, ‖pureStateMatrix Q r j‖ ^ 2) = 0 := hidem
      have hsq : ‖pureStateMatrix Q r s‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (‖pureStateMatrix Q r j‖)).mp hsum0
          s (Finset.mem_univ s)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (pureStateMatrix Q r s)])
    have hcol_zero : ∀ r s : Fin m, s ∉ Set.range h → pureStateMatrix Q r s = 0 := by
      intro r s hs
      rw [← (pureStateMatrix_isHermitian Q).apply r s]
      change conj (pureStateMatrix Q s r) = 0
      rw [hrow_zero s r hs, map_zero]
    apply pureStateMatrix_injective
    ext a b
    rw [pureStateMatrix_pureStateVec]
    by_cases ha : a ∈ Set.range h
    · rcases ha with ⟨i, rfl⟩
      by_cases hb : b ∈ Set.range h
      · rcases hb with ⟨j, rfl⟩
        rw [pureStateMatrix_embedPureState_apply, pureStateMatrix_pureStateVec,
          LinearIsometry.piLpExtendByZero_apply_apply,
          LinearIsometry.piLpExtendByZero_apply_apply]
      · rw [hcol_zero _ _ hb, LinearIsometry.piLpExtendByZero_apply_eq_zero hb x, map_zero,
          mul_zero]
    · rw [hrow_zero _ _ ha, LinearIsometry.piLpExtendByZero_apply_eq_zero ha x, zero_mul]
  rw [hemb, orthoPureStateEmbed_pureStateVec, orthoPureStateEmbed_pureStateVec]
  refine Subtype.ext ?_
  have hvec : orthoEmbed hv g (LinearIsometry.piLpExtendByZero 2 ℂ ℂ h x) =
      orthoEmbed hv (h.trans g) x := by
    classical
    change ∑ r : Fin m, (LinearIsometry.piLpExtendByZero 2 ℂ ℂ h x).ofLp r • v (g r) =
      ∑ i : Fin k, x.ofLp i • v (g (h i))
    have hrest : ∀ r : Fin m, r ∉ Finset.univ.map h →
        (LinearIsometry.piLpExtendByZero 2 ℂ ℂ h x).ofLp r • v (g r) = 0 := fun r hr ↦ by
      rw [LinearIsometry.piLpExtendByZero_apply_eq_zero
        (fun ⟨i, hi⟩ ↦ hr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)) x, zero_smul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map h)) (fun r _ hr ↦ hrest r hr),
      Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [LinearIsometry.piLpExtendByZero_apply_apply]
  simp [hvec]

private lemma restrictOrthoMap {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {φ : PureState H → PureState H} (hφ : IsNonexpansive φ)
    {v e : ι → H} (hv : Orthonormal ℂ v) (he : Orthonormal ℂ e) {m : ℕ} (g : Fin m ↪ ι)
    (hmap : ∀ j : Fin m,
      φ (pureStateVec (v (g j)) (hv.1 (g j))) = pureStateVec (e (g j)) (he.1 (g j))) :
    ∃ ψ : PureState (EuclideanSpace ℂ (Fin m)) → PureState (EuclideanSpace ℂ (Fin m)),
      IsNonexpansive ψ ∧ (∀ j : Fin m, ψ (stdProj m j) = stdProj m j) ∧
        ∀ P, orthoPureStateEmbed he g (ψ P) = φ (orthoPureStateEmbed hv g P) := by
  let Qv : Fin m → PureState H := fun j ↦ pureStateVec (v (g j)) (hv.1 (g j))
  let Pe : Fin m → PureState H := fun j ↦ pureStateVec (e (g j)) (he.1 (g j))
  have hPe_osp : IsOSP Pe := (isOSP_pureStateVec_iff _).mpr (he.comp g g.injective)
  have hQv_osp : IsOSP Qv := (isOSP_pureStateVec_iff _).mpr (hv.comp g g.injective)
  have hS_proj : ∀ {R : Fin m → PureState H}, IsOSP R →
      IsStarProjection (∑ j : Fin m, (R j : H →L[ℂ] H)) := fun {R} hR ↦ by
    classical
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => exact ⟨by simp [IsIdempotentElem], by simp⟩
    | @insert a s has ih =>
        rw [Finset.sum_insert has]
        refine (R a).2.isStarProjection.add ih ?_
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun j hj ↦ (isOrthogonal_iff _ _).mp
          ((isOSP_iff R).mp hR (fun h ↦ has (h ▸ hj)))
  have hSv := hS_proj hQv_osp
  have hSe := hS_proj hPe_osp
  have hle_in : ∀ P : PureState (EuclideanSpace ℂ (Fin m)),
      (orthoPureStateEmbed hv g P : H →L[ℂ] H) ≤ ∑ j : Fin m, (Qv j : H →L[ℂ] H) := by
    intro P
    rw [IsStarProjection.le_iff_mul_eq_right hSv (orthoPureStateEmbed hv g P).2.isStarProjection]
    rcases exists_pureStateVec P with ⟨x, hx, rfl⟩
    rw [orthoPureStateEmbed_pureStateVec]
    ext y
    change (∑ j : Fin m, (Qv j : H →L[ℂ] H))
      ((pureStateVec (orthoEmbed hv g x) (((orthoEmbed hv g).norm_map x).trans hx) : H →L[ℂ] H)
        y) = _
    rw [coe_pureStateVec, rankOne_apply, map_smul]
    congr 1
    rw [sum_apply]
    simp only [Qv, coe_pureStateVec, rankOne_apply]
    change (∑ j : Fin m, ⟪v (g j), ∑ k : Fin m, x.ofLp k • v (g k)⟫_ℂ • v (g j)) =
      ∑ k : Fin m, x.ofLp k • v (g k)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · have hj1 : ⟪v (g j), v (g j)⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hv.1 (g j), RCLike.ofReal_one, one_pow]
      rw [inner_smul_right, hj1, mul_one]
    · intro k _ hkj
      rw [inner_smul_right, hv.2 (g.injective.ne hkj.symm), mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have himg : ∀ P : PureState (EuclideanSpace ℂ (Fin m)),
      ∃ R : PureState (EuclideanSpace ℂ (Fin m)),
        orthoPureStateEmbed he g R = φ (orthoPureStateEmbed hv g P) := by
    intro P
    have hle_out : (φ (orthoPureStateEmbed hv g P) : H →L[ℂ] H) ≤
        ∑ j : Fin m, (Pe j : H →L[ℂ] H) :=
      le_sum_of_isNonexpansive_of_le_sum hφ hPe_osp (fun j ↦ hmap j) (hle_in P)
    have hmul_out := (IsStarProjection.le_iff_mul_eq_right hSe
      (φ (orthoPureStateEmbed hv g P)).2.isStarProjection).mp hle_out
    rcases exists_pureStateVec (φ (orthoPureStateEmbed hv g P)) with ⟨y, hy, hy_eq⟩
    have hSy : (∑ j : Fin m, (Pe j : H →L[ℂ] H)) y = y := by
      have h1 := congrArg (fun T : H →L[ℂ] H ↦ T y) hmul_out
      have hself : (φ (orthoPureStateEmbed hv g P) : H →L[ℂ] H) y = y := by
        rw [hy_eq, coe_pureStateVec, rankOne_apply, inner_self_eq_norm_sq_to_K, hy,
          RCLike.ofReal_one, one_pow, one_smul]
      simpa [mul_apply_eq_comp, comp_apply, hself] using h1
    let x : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun j ↦ ⟪e (g j), y⟫_ℂ
    have hx_eq : orthoEmbed he g x = y := by
      change (∑ j : Fin m, ⟪e (g j), y⟫_ℂ • e (g j)) = y
      simpa [Pe, coe_pureStateVec, rankOne_apply, sum_apply] using hSy
    have hx_norm : ‖x‖ = 1 := by
      rw [← (orthoEmbed he g).norm_map x, hx_eq, hy]
    refine ⟨pureStateVec x hx_norm, ?_⟩
    rw [orthoPureStateEmbed_pureStateVec, hy_eq]
    exact Subtype.ext (by simp [hx_eq])
  let ψ : PureState (EuclideanSpace ℂ (Fin m)) → PureState (EuclideanSpace ℂ (Fin m)) :=
    fun P ↦ Classical.choose (himg P)
  have hψ_eq : ∀ P, orthoPureStateEmbed he g (ψ P) = φ (orthoPureStateEmbed hv g P) :=
    fun P ↦ Classical.choose_spec (himg P)
  have hψ_ne : IsNonexpansive ψ := (isNonexpansive_iff ψ).mpr fun P Q ↦ by
    rw [← (isometry_orthoPureStateEmbed he g).dist_eq (ψ P) (ψ Q), hψ_eq P, hψ_eq Q]
    exact ((isNonexpansive_iff φ).mp hφ _ _).trans_eq
      ((isometry_orthoPureStateEmbed hv g).dist_eq P Q)
  refine ⟨ψ, hψ_ne, fun j ↦ (isometry_orthoPureStateEmbed he g).injective ?_, hψ_eq⟩
  rw [hψ_eq, orthoPureStateEmbed_stdProj, orthoPureStateEmbed_stdProj, hmap j]

theorem dist_pureStateVec_le_two_norm_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (pureStateVec u hu) (pureStateVec v hv) ≤ 2 * ‖u - v‖ := by
  rw [Subtype.dist_eq, dist_eq_norm, coe_pureStateVec, coe_pureStateVec]
  refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hdiff : (rankOne ℂ u u - rankOne ℂ v v) x = ⟪u - v, x⟫_ℂ • u + ⟪v, x⟫_ℂ • (u - v) := by
    simp only [sub_apply, rankOne_apply, inner_sub_left, sub_smul, smul_sub]; abel
  calc ‖(rankOne ℂ u u - rankOne ℂ v v) x‖
      ≤ ‖⟪u - v, x⟫_ℂ • u‖ + ‖⟪v, x⟫_ℂ • (u - v)‖ := by rw [hdiff]; exact norm_add_le _ _
    _ ≤ ‖u - v‖ * ‖x‖ + 1 * ‖x‖ * ‖u - v‖ := by
        rw [norm_smul, norm_smul, hu, mul_one]; gcongr
        · exact norm_inner_le_norm (𝕜 := ℂ) (u - v) x
        · simpa [hv] using norm_inner_le_norm (𝕜 := ℂ) v x
    _ = 2 * ‖u - v‖ * ‖x‖ := by ring

private lemma embedPureState_injective {k n : ℕ} (f : Fin k ↪ Fin n) :
    Function.Injective (embedPureState f) := fun P Q h ↦ by
  apply pureStateMatrix_injective; ext i j
  have hm := congrArg (fun R ↦ pureStateMatrix R (f i) (f j)) h
  rwa [pureStateMatrix_embedPureState_apply, pureStateMatrix_embedPureState_apply] at hm

private lemma diagUnitary_injective {n : ℕ} : Function.Injective (diagUnitary (n := n)) :=
  fun _ _ h ↦ funext fun i ↦ Circle.coe_injective <| by
    have := congrArg (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
      (U : Matrix (Fin n) (Fin n) ℂ) i i) h
    simpa using this

/-- Canonical linear isometric equivalence `K ≃ₗᵢ[ℂ] H` when `K = ⊤`. -/
noncomputable def equivOfEqTop {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Submodule ℂ H} (hK : K = ⊤) : K ≃ₗᵢ[ℂ] H where
  toFun x := (x : H)
  invFun x := ⟨x, hK.symm ▸ Submodule.mem_top⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem equivOfEqTop_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Submodule ℂ H} (hK : K = ⊤) (x : K) : equivOfEqTop hK x = (x : H) := by rfl

@[simp]
theorem equivOfEqTop_symm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Submodule ℂ H} (hK : K = ⊤) (x : H) :
    ((equivOfEqTop hK).symm x : H) = x := by rfl

theorem subspacePureStateEmbed_unitaryConj_equivOfEqTop {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : Submodule ℂ H} [CompleteSpace K]
    (hK : K = ⊤) (P : PureState H) :
    subspacePureStateEmbed K (unitaryConjPureState (equivOfEqTop hK).symm P) = P := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rw [unitaryConjPureState_pureStateVec, subspacePureStateEmbed_pureStateVec]
  rfl

private noncomputable def finsetPerm {ι : Type*} (α₁ : ι) (s : Finset ι) (hα₁ : α₁ ∈ s) :
    Fin s.card ≃ s :=
  let e : s ≃ Fin s.card := s.equivFin
  let j₀ : Fin s.card := ⟨0, Finset.card_pos.mpr ⟨α₁, hα₁⟩⟩
  (Equiv.swap j₀ (e ⟨α₁, hα₁⟩)).trans e.symm

private noncomputable def embOfFinset {ι : Type*} (α₁ : ι) (s : Finset ι) (hα₁ : α₁ ∈ s) :
    Fin s.card ↪ ι :=
  (finsetPerm α₁ s hα₁).toEmbedding.trans (Function.Embedding.subtype _)

private lemma finsetPerm_zero {ι : Type*} (α₁ : ι) (s : Finset ι) (hα₁ : α₁ ∈ s) :
    finsetPerm α₁ s hα₁ ⟨0, Finset.card_pos.mpr ⟨α₁, hα₁⟩⟩ = ⟨α₁, hα₁⟩ := by
  simp [finsetPerm]

private noncomputable def subFinsetEmb {ι : Type*} (α₁ : ι) {s₁ s₂ : Finset ι}
    (h₁ : α₁ ∈ s₁) (h₁₂ : s₁ ⊆ s₂) : Fin s₁.card ↪ Fin s₂.card :=
  let h₂ : α₁ ∈ s₂ := h₁₂ h₁
  let incl : s₁ ↪ s₂ :=
    ⟨fun x ↦ ⟨x.1, h₁₂ x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : s₂ ↦ z.1) h)⟩
  ((finsetPerm α₁ s₁ h₁).toEmbedding.trans incl).trans (finsetPerm α₁ s₂ h₂).symm.toEmbedding

private lemma subFinsetEmb_zero {ι : Type*} (α₁ : ι) {s₁ s₂ : Finset ι}
    (h₁ : α₁ ∈ s₁) (h₁₂ : s₁ ⊆ s₂) :
    subFinsetEmb α₁ h₁ h₁₂ ⟨0, Finset.card_pos.mpr ⟨α₁, h₁⟩⟩ =
      ⟨0, Finset.card_pos.mpr ⟨α₁, h₁₂ h₁⟩⟩ := by
  dsimp only [subFinsetEmb]
  simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
  rw [finsetPerm_zero]
  exact (finsetPerm α₁ s₂ (h₁₂ h₁)).symm_apply_eq.mpr (finsetPerm_zero α₁ s₂ (h₁₂ h₁)).symm

private lemma subFinsetEmb_trans {ι : Type*} (α₁ : ι) {s₁ s₂ : Finset ι}
    (h₁ : α₁ ∈ s₁) (h₁₂ : s₁ ⊆ s₂) :
    (subFinsetEmb α₁ h₁ h₁₂).trans (embOfFinset α₁ s₂ (h₁₂ h₁)) = embOfFinset α₁ s₁ h₁ := by
  ext k
  dsimp [subFinsetEmb, embOfFinset]
  simp
  rfl

private def HasDiagMode {m : ℕ}
    (ψ : PureState (EuclideanSpace ℂ (Fin m)) → PureState (EuclideanSpace ℂ (Fin m)))
    (d : Fin m → Circle) : Fin 3 → Prop
  | 0 => ∀ P, ψ P = unitaryConjPureState
      (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d)) P
  | 1 => ∀ P, ψ P = unitaryConjPureState
      (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d)) (transposePureState P)
  | 2 => ∀ P, ψ P = unitaryConjPureState
      (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d)) (entryAbsMap m P)

private lemma finset_diag_exists {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {φ : PureState H → PureState H} (hφ : IsNonexpansive φ)
    {f e : ι → H} (hf_orth : Orthonormal ℂ f) (he_orth : Orthonormal ℂ e)
    (hmap : ∀ i : ι, φ (pureStateVec (f i) (hf_orth.1 i)) = pureStateVec (e i) (he_orth.1 i))
    {α₁ : ι} {s : Finset ι} (hα₁ : α₁ ∈ s) (hs3 : 3 ≤ s.card) :
    ∃ (ψ : PureState (EuclideanSpace ℂ (Fin s.card)) →
        PureState (EuclideanSpace ℂ (Fin s.card)))
      (d : Fin s.card → Circle) (mode : Fin 3),
      (∀ P, orthoPureStateEmbed he_orth (embOfFinset α₁ s hα₁) (ψ P) =
        φ (orthoPureStateEmbed hf_orth (embOfFinset α₁ s hα₁) P)) ∧
      d ⟨0, Finset.card_pos.mpr ⟨α₁, hα₁⟩⟩ = 1 ∧
      HasDiagMode ψ d mode ∧
      (∀ (d' : Fin s.card → Circle) (mode' : Fin 3),
        d' ⟨0, Finset.card_pos.mpr ⟨α₁, hα₁⟩⟩ = 1 →
        HasDiagMode ψ d' mode' → mode' = mode ∧ d' = d) := by
  have : NeZero s.card := ⟨by omega⟩
  let g := embOfFinset α₁ s hα₁
  obtain ⟨ψ, hψ_ne, hψ_fix, hψ_eq⟩ :=
    restrictOrthoMap hφ hf_orth he_orth g (fun j ↦ hmap (g j))
  obtain ⟨U, hU_diag, hU0, hcases, huniq⟩ :=
    prop_finite_dim_diagonal_unique_disjoint hs3 hψ_ne hψ_fix
  obtain ⟨d, rfl⟩ := exists_diagUnitary_of_isDiag U hU_diag
  have hd0 : d ⟨0, Finset.card_pos.mpr ⟨α₁, hα₁⟩⟩ = 1 :=
    Circle.coe_injective (by simpa using hU0)
  have mk_uniq : ∀ (mode : Fin 3) (hnot : ∀ m' ≠ mode, ∀ d', ¬ HasDiagMode ψ d' m'),
      ∀ (d' : Fin s.card → Circle) (mode' : Fin 3),
        d' ⟨0, Finset.card_pos.mpr ⟨α₁, hα₁⟩⟩ = 1 →
        HasDiagMode ψ d' mode' → mode' = mode ∧ d' = d := by
    intro mode hnot d' mode' hd'0 hmode'
    have hm_eq : mode' = mode := by_contra fun hne ↦ hnot mode' hne d' hmode'
    refine ⟨hm_eq, diagUnitary_injective (huniq (diagUnitary d') (diagUnitary_isDiag d')
      (by simpa using congrArg (fun x : Circle ↦ (x : ℂ)) hd'0) ?_)⟩
    fin_cases mode' <;> [exact Or.inl hmode'; exact Or.inr (Or.inl hmode');
      exact Or.inr (Or.inr hmode')]
  rcases hcases with ⟨h0, hn1, hn2⟩ | ⟨h1, hn0, hn2⟩ | ⟨h2, hn0, hn1⟩
  · refine ⟨ψ, d, 0, hψ_eq, hd0, h0, mk_uniq 0 fun m' hm' d' hd' ↦ ?_⟩
    fin_cases m' <;> [exact (hm' rfl).elim;
      exact hn1 ⟨diagUnitary d', diagUnitary_isDiag d', hd'⟩;
      exact hn2 ⟨diagUnitary d', diagUnitary_isDiag d', hd'⟩]
  · refine ⟨ψ, d, 1, hψ_eq, hd0, h1, mk_uniq 1 fun m' hm' d' hd' ↦ ?_⟩
    fin_cases m' <;> [exact hn0 ⟨diagUnitary d', diagUnitary_isDiag d', hd'⟩;
      exact (hm' rfl).elim; exact hn2 ⟨diagUnitary d', diagUnitary_isDiag d', hd'⟩]
  · refine ⟨ψ, d, 2, hψ_eq, hd0, h2, mk_uniq 2 fun m' hm' d' hd' ↦ ?_⟩
    fin_cases m' <;> [exact hn0 ⟨diagUnitary d', diagUnitary_isDiag d', hd'⟩;
      exact hn1 ⟨diagUnitary d', diagUnitary_isDiag d', hd'⟩; exact (hm' rfl).elim]

private lemma finset_diag_consistent {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {φ : PureState H → PureState H}
    {f e : ι → H} (hf_orth : Orthonormal ℂ f) (he_orth : Orthonormal ℂ e)
    {α₁ : ι} {s₁ s₂ : Finset ι} (h₁ : α₁ ∈ s₁) (h₁₂ : s₁ ⊆ s₂)
    {ψ₁ : PureState (EuclideanSpace ℂ (Fin s₁.card)) → PureState (EuclideanSpace ℂ (Fin s₁.card))}
    {ψ₂ : PureState (EuclideanSpace ℂ (Fin s₂.card)) → PureState (EuclideanSpace ℂ (Fin s₂.card))}
    {d₁ : Fin s₁.card → Circle} {d₂ : Fin s₂.card → Circle} {m₁ m₂ : Fin 3}
    (hψ₁ : ∀ P, orthoPureStateEmbed he_orth (embOfFinset α₁ s₁ h₁) (ψ₁ P) =
      φ (orthoPureStateEmbed hf_orth (embOfFinset α₁ s₁ h₁) P))
    (hψ₂ : ∀ P, orthoPureStateEmbed he_orth (embOfFinset α₁ s₂ (h₁₂ h₁)) (ψ₂ P) =
      φ (orthoPureStateEmbed hf_orth (embOfFinset α₁ s₂ (h₁₂ h₁)) P))
    (hm₂ : HasDiagMode ψ₂ d₂ m₂)
    (huniq₁ : ∀ (d' : Fin s₁.card → Circle) (mode' : Fin 3),
      d' ⟨0, Finset.card_pos.mpr ⟨α₁, h₁⟩⟩ = 1 →
      HasDiagMode ψ₁ d' mode' → mode' = m₁ ∧ d' = d₁)
    (hd₂0 : d₂ ⟨0, Finset.card_pos.mpr ⟨α₁, h₁₂ h₁⟩⟩ = 1) :
    m₂ = m₁ ∧ d₂ ∘ ⇑(subFinsetEmb α₁ h₁ h₁₂) = d₁ := by
  let h := subFinsetEmb α₁ h₁ h₁₂
  have hcomm : ∀ P : PureState (EuclideanSpace ℂ (Fin s₁.card)),
      ψ₂ (embedPureState h P) = embedPureState h (ψ₁ P) := fun P ↦ by
    apply (isometry_orthoPureStateEmbed he_orth (embOfFinset α₁ s₂ (h₁₂ h₁))).injective
    rw [hψ₂, orthoPureStateEmbed_embedPureState, orthoPureStateEmbed_embedPureState,
      subFinsetEmb_trans, hψ₁]
  have hd'0 : (d₂ ∘ ⇑h) ⟨0, Finset.card_pos.mpr ⟨α₁, h₁⟩⟩ = 1 := by
    dsimp [Function.comp_apply]
    rw [show h ⟨0, Finset.card_pos.mpr ⟨α₁, h₁⟩⟩ =
      ⟨0, Finset.card_pos.mpr ⟨α₁, h₁₂ h₁⟩⟩ from subFinsetEmb_zero α₁ h₁ h₁₂]
    exact hd₂0
  have hmode' : HasDiagMode ψ₁ (d₂ ∘ ⇑h) m₂ := by
    fin_cases m₂ <;> intro P <;> apply embedPureState_injective h <;>
      rw [← hcomm, hm₂ (embedPureState h P)] <;>
      simp [embedPureState_transposePureState, embedPureState_entryAbsMap,
        embedPureState_unitaryConj_diagUnitary]
  exact huniq₁ (d₂ ∘ ⇑h) m₂ hd'0 hmode'

private lemma diagAbsVec_orthoEmbed {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b_e : HilbertBasis ι ℂ H) {m : ℕ} (g : Fin m ↪ ι) (x : EuclideanSpace ℂ (Fin m)) :
    diagAbsVec b_e (orthoEmbed b_e.orthonormal g x) =
      orthoEmbed b_e.orthonormal g (WithLp.toLp 2 fun j ↦ (‖x.ofLp j‖ : ℂ)) := by
  classical
  have hrepr : ∀ (y : EuclideanSpace ℂ (Fin m)) (i : ι),
      b_e.repr (orthoEmbed b_e.orthonormal g y) i =
        if h : i ∈ Set.range g then y.ofLp (Classical.choose h) else 0 := by
    intro y i
    change b_e.repr (∑ j : Fin m, y.ofLp j • b_e (g j)) i = _
    rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b_e.repr_self,
      lp.single_apply, Pi.single_apply]
    split_ifs with hi
    · have hj₀' : g (Classical.choose hi) = i := Classical.choose_spec hi
      rw [Finset.sum_eq_single (Classical.choose hi)]
      · simp [hj₀']
      · intro j _ hjj₀
        have : g j ≠ i := fun h ↦ hjj₀ (g.injective (h.trans hj₀'.symm))
        simp [this.symm]
      · intro hj₀_mem
        exact (hj₀_mem (Finset.mem_univ (Classical.choose hi))).elim
    · exact Finset.sum_eq_zero fun j _ ↦ by
        have : g j ≠ i := fun h ↦ hi ⟨j, h⟩
        simp [this.symm]
  apply b_e.repr.injective
  ext i
  rw [diagAbsVec_repr, hrepr, hrepr]
  split_ifs with hi
  · rfl
  · simp

private lemma eq_top_and_isWignerSymmetry_of_eq_on_subspace
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {φ : PureState H → PureState H} (hφ : IsNonexpansive φ)
    {Q : ι → PureState H} (b_K : HilbertBasis ι ℂ (closedSpanPureState Q))
    (α₁ α₂ : ι) (hα : α₁ ≠ α₂)
    (G : PureState (closedSpanPureState Q) → PureState H)
    (hG_surj : Function.Surjective G)
    (hG_orth : ∀ P₁ P₂, IsOrthogonal P₁ P₂ → IsOrthogonal (G P₁) (G P₂))
    (hG_eq : ∀ P : PureState (closedSpanPureState Q),
      φ (@subspacePureStateEmbed H _ _ _ (closedSpanPureState Q)
        (completeSpace_closedSpanPureState Q) P) = G P)
    (hG_wig : ∀ (eK : closedSpanPureState Q ≃ₗᵢ[ℂ] H),
      (∀ x, eK x = (x : H)) → IsWignerSymmetry (G ∘ unitaryConjPureState eK.symm)) :
    closedSpanPureState Q = ⊤ ∧ IsWignerSymmetry φ := by
  have : CompleteSpace (closedSpanPureState Q) := completeSpace_closedSpanPureState Q
  have hK_top : closedSpanPureState Q = ⊤ := by
    by_contra hK_ne
    have hbot : (closedSpanPureState Q)ᗮ ≠ ⊥ := by
      intro h0
      have hcl : IsClosed (closedSpanPureState Q : Set H) := isClosed_closedSpanPureState Q
      have hbb := Submodule.orthogonal_orthogonal (closedSpanPureState Q)
      rw [h0, Submodule.bot_orthogonal_eq_top] at hbb
      exact hK_ne hbb.symm
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let w : H := ((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀
    have hw_mem : w ∈ (closedSpanPureState Q)ᗮ := Submodule.smul_mem _ _ hw₀_mem
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
    have hconst : ∀ (v : closedSpanPureState Q) (hv : ‖v‖ = 1),
        φ (pureStateVec w hw_norm) = φ (subspacePureStateEmbed _ (pureStateVec v hv)) := by
      intro v hv
      let c : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by dsimp [c]; positivity
      have hc_le : ∀ n : ℕ, c n ≤ 1 := fun n ↦ by
        dsimp [c]; rw [div_le_one (by positivity)]; linarith
      let s : ℕ → ℝ := fun n ↦ √(1 - c n ^ 2)
      have hvw_orth : ⟪(v : H), w⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ w).mp hw_mem (v : H) v.2
      let x : ℕ → H := fun n ↦ (c n : ℂ) • (v : H) + (s n : ℂ) • w
      have hx_norm : ∀ n : ℕ, ‖x n‖ = 1 := fun n ↦ by
        have h1c : 0 ≤ 1 - c n ^ 2 := by nlinarith [hc_pos n, hc_le n]
        have horth_terms : ⟪(c n : ℂ) • (v : H), (s n : ℂ) • w⟫_ℂ = 0 := by
          rw [inner_smul_left, inner_smul_right, hvw_orth, mul_zero, mul_zero]
        have hsq : ‖x n‖ ^ 2 = 1 := by
          dsimp only [x]
          rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_terms,
            ← sq, ← sq, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (hc_pos n).le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            show ‖(v : H)‖ = 1 from hv, hw_norm, mul_one, mul_one,
            Real.sq_sqrt h1c]
          ring
        nlinarith [norm_nonneg (x n)]
      have hconst_n : ∀ n : ℕ,
          φ (pureStateVec (x n) (hx_norm n)) =
            φ (subspacePureStateEmbed _ (pureStateVec v hv)) := fun n ↦ by
        obtain ⟨R, hR⟩ := hG_surj (φ (pureStateVec (x n) (hx_norm n)))
        rcases exists_pureStateVec R with ⟨r, hr, rfl⟩
        have horth_imp : ∀ {u : closedSpanPureState Q} (hu : ‖u‖ = 1),
            ⟪r, u⟫_ℂ = 0 → ⟪u, v⟫_ℂ = 0 := fun {u} hu hru ↦ by
          have hG_o : IsOrthogonal (G (pureStateVec u hu)) (G (pureStateVec r hr)) :=
            hG_orth _ _ ((isOrthogonal_iff _ _).mpr
              ((pureStateVec_mul_eq_zero_iff hu hr).mpr (inner_eq_zero_symm.mp hru)))
          rw [← hG_eq, hR] at hG_o
          have hdist1 : ‖(φ (subspacePureStateEmbed _ (pureStateVec u hu)) : H →L[ℂ] H) -
              (φ (pureStateVec (x n) (hx_norm n)) : H →L[ℂ] H)‖ = 1 :=
            (isOrthogonal_iff_norm_sub_eq_one _ _).mp hG_o
          have hle := (isNonexpansive_pureState_iff φ).mp hφ
            (subspacePureStateEmbed _ (pureStateVec u hu)) (pureStateVec (x n) (hx_norm n))
          rw [hdist1] at hle
          have hdist_sub : IsOrthogonal (subspacePureStateEmbed _ (pureStateVec u hu))
              (pureStateVec (x n) (hx_norm n)) :=
            (isOrthogonal_iff_norm_sub_eq_one _ _).mpr
              (le_antisymm ((subspacePureStateEmbed _ _).2.norm_sub_le_one
                (pureStateVec (x n) (hx_norm n)).2) hle)
          rw [subspacePureStateEmbed_pureStateVec, isOrthogonal_iff,
            pureStateVec_mul_eq_zero_iff (show ‖(u : H)‖ = 1 from hu) (hx_norm n)] at hdist_sub
          have huw : ⟪(u : H), w⟫_ℂ = 0 :=
            (Submodule.mem_orthogonal _ w).mp hw_mem (u : H) u.2
          have hexp : ⟪(u : H), x n⟫_ℂ = (c n : ℂ) * ⟪u, v⟫_ℂ := by
            dsimp only [x]
            rw [inner_add_right, inner_smul_right, inner_smul_right, huw, mul_zero, add_zero]
            rfl
          rw [hexp] at hdist_sub
          exact mul_eq_zero.mp hdist_sub |>.resolve_left
            (Complex.ofReal_ne_zero.mpr (hc_pos n).ne')
        let u₀ : closedSpanPureState Q := v - ⟪r, v⟫_ℂ • r
        have hu₀_orth : ⟪r, u₀⟫_ℂ = 0 := by
          dsimp only [u₀]
          rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hr,
            RCLike.ofReal_one, one_pow, mul_one, sub_self]
        have hu₀_zero : u₀ = 0 := by
          by_contra hu₀_ne
          have hu_norm : ‖((‖u₀‖⁻¹ : ℝ) : ℂ) • u₀‖ = 1 := by
            rw [norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
          have h1 := horth_imp hu_norm (by rw [inner_smul_right, hu₀_orth, mul_zero])
          rw [inner_smul_left, mul_eq_zero] at h1
          have h2 : ⟪u₀, v⟫_ℂ = 0 := h1.resolve_left
            (star_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
              (inv_ne_zero (norm_ne_zero_iff.mpr hu₀_ne))))
          have hu₀_norm : ⟪u₀, u₀⟫_ℂ = 0 := by
            have hv_split : v = u₀ + ⟪r, v⟫_ℂ • r := by dsimp [u₀]; abel
            rw [hv_split] at h2
            rw [inner_add_right, inner_smul_right, inner_eq_zero_symm.mp hu₀_orth,
              mul_zero, add_zero] at h2
            exact h2
          exact hu₀_ne (inner_self_eq_zero.mp hu₀_norm)
        have hvr : v = ⟪r, v⟫_ℂ • r := sub_eq_zero.mp hu₀_zero
        have hrv_norm : ‖⟪r, v⟫_ℂ‖ = 1 := by
          have hnv := congrArg norm hvr
          rw [norm_smul, hr, mul_one, hv] at hnv
          exact hnv.symm
        have hPv : pureStateVec v hv = pureStateVec r hr :=
          ((pureStateVec_eq_iff hr hv).mpr ⟨⟪r, v⟫_ℂ, hrv_norm, hvr⟩).symm
        rw [hG_eq, ← hR, hPv]
      have hc0 : Filter.Tendsto (fun n ↦ (c n : ℂ)) Filter.atTop (nhds 0) := by
        rw [← Complex.ofReal_zero]
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n ↦ by simp [c]
      have hs1 : Filter.Tendsto (fun n ↦ (s n : ℂ)) Filter.atTop (nhds 1) := by
        rw [← Complex.ofReal_one]
        refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
        rw [← Real.sqrt_one]
        refine (Real.continuous_sqrt.continuousAt.tendsto).comp ?_
        have hc0r : Filter.Tendsto c Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hc0r.pow 2)
      have hx_tend : Filter.Tendsto x Filter.atTop (nhds w) := by
        simpa [x] using (hc0.smul (tendsto_const_nhds (x := (v : H)))).add
          (hs1.smul (tendsto_const_nhds (x := w)))
      have hPx_tend : Filter.Tendsto (fun n ↦ pureStateVec (x n) (hx_norm n)) Filter.atTop
          (nhds (pureStateVec w hw_norm)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ ↦ dist_nonneg)
          (fun n ↦ dist_pureStateVec_le_two_norm_sub (hx_norm n) hw_norm) ?_
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_iff_norm_sub_tendsto_zero.mp hx_tend)
      exact tendsto_nhds_unique (hφ.continuous.continuousAt.tendsto.comp hPx_tend)
        (tendsto_const_nhds.congr fun n ↦ (hconst_n n).symm)
    have h1 := hconst (b_K α₁) (b_K.orthonormal.1 α₁)
    have h2 := hconst (b_K α₂) (b_K.orthonormal.1 α₂)
    have heq : G (pureStateVec (b_K α₁) (b_K.orthonormal.1 α₁)) =
        G (pureStateVec (b_K α₂) (b_K.orthonormal.1 α₂)) := by
      rw [← hG_eq, ← hG_eq, ← h1, h2]
    have horth : IsOrthogonal (G (pureStateVec (b_K α₁) (b_K.orthonormal.1 α₁)))
        (G (pureStateVec (b_K α₂) (b_K.orthonormal.1 α₂))) :=
      hG_orth _ _ ((isOrthogonal_iff _ _).mpr
        ((pureStateVec_mul_eq_zero_iff (b_K.orthonormal.1 α₁) (b_K.orthonormal.1 α₂)).mpr
          (b_K.orthonormal.2 hα)))
    rw [heq, isOrthogonal_iff_norm_sub_eq_one, sub_self, norm_zero] at horth
    exact zero_ne_one horth
  refine ⟨hK_top, ?_⟩
  let eK := equivOfEqTop hK_top
  have hφ_eq : φ = G ∘ unitaryConjPureState eK.symm := funext fun P ↦ by
    conv_lhs => rw [← subspacePureStateEmbed_unitaryConj_equivOfEqTop hK_top P]
    exact hG_eq _
  rw [hφ_eq]
  exact hG_wig eK (fun _ ↦ rfl)

end PropThreeThreeHelpers

/-! ### Proposition 3.3 -/

section PropThreeThree

local instance instCompleteSpaceClosedSpan {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Q : ι → PureState H) :
    CompleteSpace (closedSpanPureState Q) :=
  completeSpace_closedSpanPureState Q

/-- For `3 ≤ Module.rank ℂ H`, if a nonexpansive map `φ : PureState H → PureState H` carries an
OSP `Q` (with unit vector representatives `f`) onto the COSP associated to a Hilbert basis `b_e`,
then either `closedSpanPureState Q = ⊤` and `φ` is a Wigner symmetry, or there exist a unitary
`U : closedSpanPureState Q ≃ₗᵢ[ℂ] H` sending `⟨f i, _⟩ ↦ b_e i` and a `b_e`-diagonal unitary
`V : H ≃ₗᵢ[ℂ] H` realizing `φ` on `PureState (closedSpanPureState Q)` via `diagAbsMap b_e`. -/
theorem prop_nonexpansive_cosp_image_of_basis {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hrank : 3 ≤ Module.rank ℂ H)
    {φ : PureState H → PureState H} (hφ : IsNonexpansive φ) {Q : ι → PureState H}
    (hQ : IsOSP Q) {f : ι → H} (hf : ∀ i, ‖f i‖ = 1) (hQf : ∀ i, Q i = pureStateVec (f i) (hf i))
    (b_e : HilbertBasis ι ℂ H) (hPe : ∀ i, φ (Q i) = pureStateVec (b_e i) (b_e.orthonormal.1 i)) :
    (closedSpanPureState Q = ⊤ ∧ IsWignerSymmetry φ) ∨
      ∃ (U : closedSpanPureState Q ≃ₗᵢ[ℂ] H) (V : H ≃ₗᵢ[ℂ] H),
        (∀ (i : ι) (hfi : f i ∈ closedSpanPureState Q), U ⟨f i, hfi⟩ = b_e i) ∧
        IsDiagonalUnitary b_e V ∧
        ∀ P : PureState (closedSpanPureState Q),
          φ (subspacePureStateEmbed (closedSpanPureState Q) P) =
            unitaryConjPureState V (diagAbsMap b_e (unitaryConjPureState U P)) := by
  classical
  let K := closedSpanPureState Q
  have hK_eq : K = (Submodule.span ℂ (Set.range f)).topologicalClosure :=
    closedSpanPureState_eq_span_topologicalClosure hf hQf
  have hf_orth : Orthonormal ℂ f :=
    (isOSP_pureStateVec_iff hf).mp (by simpa [funext hQf] using hQ)
  have hmap_all : ∀ i : ι,
      φ (pureStateVec (f i) (hf_orth.1 i)) = pureStateVec (b_e i) (b_e.orthonormal.1 i) :=
    fun i ↦ by rw [← hQf i, hPe i]
  have hf_mem : ∀ i : ι, f i ∈ K := fun i ↦
    hK_eq ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  let fK : ι → K := fun i ↦ ⟨f i, hf_mem i⟩
  have hfK_orth : Orthonormal ℂ fK :=
    orthonormal_iff_ite.mpr fun i j ↦ orthonormal_iff_ite.mp hf_orth i j
  have hbot : (Submodule.span ℂ (Set.range fK))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hy_orth : (y : H) ∈ (Submodule.span ℂ (Set.range f))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨i, rfl⟩
        exact (Submodule.mem_orthogonal _ y).mp hy (fK i) (Submodule.subset_span ⟨i, rfl⟩)
      | zero => simp
      | add _ _ _ _ hx1 hx2 => rw [inner_add_left, hx1, hx2, add_zero]
      | smul c _ _ hx1 => rw [inner_smul_left, hx1, mul_zero]
    rw [← Submodule.orthogonal_closure, ← hK_eq] at hy_orth
    have hbot_pt : (y : H) ∈ (K ⊓ Kᗮ : Submodule ℂ H) := ⟨y.2, hy_orth⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot_pt
    exact Subtype.ext hbot_pt
  let b_K : HilbertBasis ι ℂ K := HilbertBasis.mkOfOrthogonalEqBot hfK_orth hbot
  have hb_K_coe : ∀ i : ι, (b_K i : H) = f i := fun i ↦ by
    change (HilbertBasis.mkOfOrthogonalEqBot hfK_orth hbot i : H) = f i
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  let U : K ≃ₗᵢ[ℂ] H := unitaryBasisEquiv b_K b_e (Equiv.refl ι)
  have hU_apply : ∀ (i : ι) (hfi : f i ∈ K), U ⟨f i, hfi⟩ = b_e i := fun i hfi ↦ by
    have hbf : (⟨f i, hfi⟩ : K) = b_K i := Subtype.ext (hb_K_coe i).symm
    rw [hbf]
    simp [U]
  obtain ⟨α₁, α₂, α₃, h12, h13, h23⟩ := three_distinct_of_hilbertBasis hrank b_e
  let s₀ : Finset ι := {α₁, α₂, α₃}
  have hs₀_card : s₀.card = 3 := by
    dsimp [s₀]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hα₁_s₀ : α₁ ∈ s₀ := by simp [s₀]
  obtain ⟨ψ₀, d₀, mode₀, hψ₀, hd₀0, hmode₀, huniq₀⟩ :=
    finset_diag_exists hφ hf_orth b_e.orthonormal hmap_all hα₁_s₀ (by omega)
  choose ψ_i d_i mode_i hψ_i hd_i0 hmode_i huniq_i using fun i : ι ↦
    finset_diag_exists hφ hf_orth b_e.orthonormal hmap_all (Finset.mem_insert_of_mem hα₁_s₀)
      (by rw [← hs₀_card]; exact Finset.card_le_card (Finset.subset_insert i s₀))
  let idx_i : ∀ i : ι, Fin (insert i s₀).card := fun i ↦
    (finsetPerm α₁ (insert i s₀) (Finset.mem_insert_of_mem hα₁_s₀)).symm
      ⟨i, Finset.mem_insert_self i s₀⟩
  have hidx_i : ∀ i : ι,
      embOfFinset α₁ (insert i s₀) (Finset.mem_insert_of_mem hα₁_s₀) (idx_i i) = i := fun i ↦ by
    simp [embOfFinset, idx_i]
  let z : ι → Circle := fun i ↦ d_i i (idx_i i)
  let V : H ≃ₗᵢ[ℂ] H := diagUnitaryOp b_e z
  let W_unit : K ≃ₗᵢ[ℂ] H := U.trans V
  let W_anti : K ≃ₗᵢ⋆[ℂ] H := (U.trans (basisConjEquiv b_e)).trans V
  let target : PureState K → PureState H := fun P ↦
    if mode₀ = 0 then unitaryConjPureState W_unit P
    else if mode₀ = 1 then antiunitaryConjPureState W_anti P
    else unitaryConjPureState V (diagAbsMap b_e (unitaryConjPureState U P))
  have htarget_cont : Continuous target := by
    fin_cases mode₀
    · exact (isometry_unitaryConjPureState W_unit).continuous
    · exact (isometry_antiunitaryConjPureState W_anti).continuous
    · exact (isometry_unitaryConjPureState V).continuous.comp
        ((isNonexpansive_diagAbsMap b_e).continuous.comp
          (isometry_unitaryConjPureState U).continuous)
  have hfin_supp : ∀ (s : Finset ι) (hs : s₀ ⊆ s) (v : K) (hv : ‖v‖ = 1)
      (hsupp : v = ∑ i ∈ s, b_K.repr v i • b_K i),
      φ (subspacePureStateEmbed K (pureStateVec v hv)) = target (pureStateVec v hv) := by
    intro s hs v hv hsupp
    have hα₁_s : α₁ ∈ s := hs hα₁_s₀
    have hs3 : 3 ≤ s.card := by rw [← hs₀_card]; exact Finset.card_le_card hs
    obtain ⟨ψ_s, d_s, mode_s, hψ_s, hd_s0, hmode_s, huniq_s⟩ :=
      finset_diag_exists hφ hf_orth b_e.orthonormal hmap_all hα₁_s hs3
    have hm_eq : mode_s = mode₀ := (finset_diag_consistent hf_orth b_e.orthonormal hα₁_s₀ hs
      hψ₀ hψ_s hmode_s huniq₀ hd_s0).1
    have hd_eq : ∀ k : Fin s.card, d_s k = z (embOfFinset α₁ s hα₁_s k) := fun k ↦ by
      let i := embOfFinset α₁ s hα₁_s k
      have hi_mem : i ∈ s := (finsetPerm α₁ s hα₁_s k).2
      have his : insert i s₀ ⊆ s := Finset.insert_subset_iff.mpr ⟨hi_mem, hs⟩
      have hd_cons := (finset_diag_consistent hf_orth b_e.orthonormal
        (Finset.mem_insert_of_mem hα₁_s₀) his (hψ_i i) hψ_s hmode_s (huniq_i i) hd_s0).2
      have hidx_eq : subFinsetEmb α₁ (Finset.mem_insert_of_mem hα₁_s₀) his (idx_i i) = k := by
        apply (embOfFinset α₁ s hα₁_s).injective
        have ht := congrArg (fun f : Fin (insert i s₀).card ↪ ι ↦ f (idx_i i))
          (subFinsetEmb_trans α₁ (Finset.mem_insert_of_mem hα₁_s₀) his)
        simpa [hidx_i i, i] using ht
      have := congrFun hd_cons (idx_i i)
      simpa [Function.comp_apply, hidx_eq, z] using this
    let g := embOfFinset α₁ s hα₁_s
    let σ := finsetPerm α₁ s hα₁_s
    let x : EuclideanSpace ℂ (Fin s.card) := WithLp.toLp 2 fun j ↦ b_K.repr v (g j)
    have hsum_K : ∑ j : Fin s.card, x.ofLp j • b_K (g j) = v := by
      have hsub : ∑ j : Fin s.card, b_K.repr v (σ j).1 • b_K (σ j).1 =
          ∑ y : s, b_K.repr v y.1 • b_K y.1 :=
        Equiv.sum_comp σ fun y : s ↦ b_K.repr v y.1 • b_K y.1
      rw [Finset.sum_coe_sort s (fun y : ι ↦ b_K.repr v y • b_K y)] at hsub
      exact hsub.trans hsupp.symm
    have h_ortho_x : orthoEmbed hf_orth g x = (v : H) := by
      calc orthoEmbed hf_orth g x
          = ∑ j : Fin s.card, x.ofLp j • (b_K (g j) : H) := by
              simp only [orthoEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk,
                AddHom.coe_mk, hb_K_coe]
        _ = ((∑ j : Fin s.card, x.ofLp j • b_K (g j) : K) : H) := by simp
        _ = (v : H) := congrArg Subtype.val hsum_K
    have hx_norm : ‖x‖ = 1 := by rw [← (orthoEmbed hf_orth g).norm_map x, h_ortho_x]; exact hv
    have h_in : subspacePureStateEmbed K (pureStateVec v hv) =
        orthoPureStateEmbed hf_orth g (pureStateVec x hx_norm) := by
      rw [subspacePureStateEmbed_pureStateVec, orthoPureStateEmbed_pureStateVec]
      exact Subtype.ext (by simp [h_ortho_x])
    have hU_x : U v = orthoEmbed b_e.orthonormal g x := by
      conv_lhs => rw [← hsum_K]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      simp [U]
    have hV_embed : ∀ (y : EuclideanSpace ℂ (Fin s.card)),
        V (orthoEmbed b_e.orthonormal g y) = orthoEmbed b_e.orthonormal g
          (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d_s) y) := by
      intro y
      change diagUnitaryOp b_e z (∑ j : Fin s.card, y.ofLp j • b_e (g j)) =
        ∑ j : Fin s.card, (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d_s) y).ofLp j •
          b_e (g j)
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, diagUnitaryOp_apply, toLinearIsometryEquiv_diagUnitary_apply, smul_smul,
        mul_comm (y.ofLp j), hd_eq j]
    rw [h_in, ← hψ_s (pureStateVec x hx_norm)]
    rw [hm_eq] at hmode_s
    fin_cases mode₀
    · rw [hmode_s (pureStateVec x hx_norm), unitaryConjPureState_pureStateVec,
        orthoPureStateEmbed_pureStateVec]
      have hvec : W_unit v = orthoEmbed b_e.orthonormal g
          (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d_s) x) := by
        change V (U v) = _
        rw [hU_x, hV_embed]
      rw [show target (pureStateVec v hv) = unitaryConjPureState W_unit (pureStateVec v hv) by
          simp [target],
        unitaryConjPureState_pureStateVec]
      dsimp only [g] at hvec
      exact Subtype.ext (by simp [hvec])
    · let x_conj : EuclideanSpace ℂ (Fin s.card) := WithLp.toLp 2 fun j ↦ conj (x.ofLp j)
      have hx_conj_norm : ‖x_conj‖ = 1 := by
        have hsq : ‖x_conj‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [x_conj, Complex.norm_conj]
          rw [← EuclideanSpace.norm_sq_eq, hx_norm, one_pow]
        nlinarith [norm_nonneg x_conj]
      have htr : transposePureState (pureStateVec x hx_norm) =
          pureStateVec x_conj hx_conj_norm := by
        apply pureStateMatrix_injective
        ext a b
        rw [pureStateMatrix_transposePureState, Matrix.transpose_apply,
          pureStateMatrix_pureStateVec, pureStateMatrix_pureStateVec]
        simp [x_conj, mul_comm]
      have hvec : W_anti v = orthoEmbed b_e.orthonormal g
          (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d_s) x_conj) := by
        change V (basisConjEquiv b_e (U v)) = _
        rw [hU_x]
        have hconj : basisConjEquiv b_e (orthoEmbed b_e.orthonormal g x) =
            orthoEmbed b_e.orthonormal g x_conj := by
          change basisConjEquiv b_e (∑ j : Fin s.card, x.ofLp j • b_e (g j)) =
            ∑ j : Fin s.card, x_conj.ofLp j • b_e (g j)
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smulₛₗ, basisConjEquiv_apply]
        rw [hconj, hV_embed]
      rw [hmode_s (pureStateVec x hx_norm), htr, unitaryConjPureState_pureStateVec,
        orthoPureStateEmbed_pureStateVec]
      have hW_p : antiunitaryConjPureState W_anti (pureStateVec v hv) =
          pureStateVec (W_anti v) ((W_anti.norm_map v).trans hv) :=
        Subtype.ext (by simp)
      rw [show target (pureStateVec v hv) = antiunitaryConjPureState W_anti (pureStateVec v hv) by
          simp [target],
        hW_p]
      dsimp only [g] at hvec
      exact Subtype.ext (by simp [hvec])
    · rw [hmode_s (pureStateVec x hx_norm), entryAbsMap_pureStateVec,
        unitaryConjPureState_pureStateVec, orthoPureStateEmbed_pureStateVec]
      have hvec : V (diagAbsVec b_e (U v)) = orthoEmbed b_e.orthonormal g
          (Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d_s)
            (WithLp.toLp 2 fun j ↦ (‖x.ofLp j‖ : ℂ))) := by
        rw [hU_x, diagAbsVec_orthoEmbed, hV_embed]
      rw [show target (pureStateVec v hv) =
          unitaryConjPureState V (diagAbsMap b_e (unitaryConjPureState U (pureStateVec v hv))) by
          simp [target],
        unitaryConjPureState_pureStateVec, diagAbsMap_pureStateVec,
        unitaryConjPureState_pureStateVec]
      dsimp only [g] at hvec
      exact Subtype.ext (by simp [hvec])
  have hall_K : ∀ P : PureState K, φ (subspacePureStateEmbed K P) = target P := by
    intro P
    rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
    let v_trunc : Finset ι → K := fun s ↦ ∑ i ∈ s, b_K.repr v i • b_K i
    have hv_tend : Filter.Tendsto v_trunc Filter.atTop (nhds v) := b_K.hasSum_repr v
    have hnorm_tend : Filter.Tendsto (fun s ↦ ‖v_trunc s‖) Filter.atTop (nhds 1) := by
      have hn : Filter.Tendsto (fun y : K ↦ ‖y‖) (nhds v) (nhds ‖v‖) :=
        continuous_norm.continuousAt.tendsto
      rw [hv] at hn
      exact hn.comp hv_tend
    have hevent : ∀ᶠ s in Filter.atTop, s₀ ⊆ s ∧ v_trunc s ≠ 0 := by
      refine (Filter.eventually_ge_atTop s₀).and ?_
      filter_upwards [hnorm_tend.eventually (Ioi_mem_nhds zero_lt_one)] with s hs
      exact norm_ne_zero_iff.mp hs.ne'
    let u_vec : Finset ι → K := fun s ↦
      if h : v_trunc s ≠ 0 then ((‖v_trunc s‖⁻¹ : ℝ) : ℂ) • v_trunc s else v
    have hu_norm : ∀ s : Finset ι, ‖u_vec s‖ = 1 := fun s ↦ by
      dsimp only [u_vec]
      split_ifs with h
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
      · exact hv
    have hu_tend : Filter.Tendsto u_vec Filter.atTop (nhds v) := by
      have hscale : Filter.Tendsto (fun s ↦ ((‖v_trunc s‖⁻¹ : ℝ) : ℂ) • v_trunc s)
          Filter.atTop (nhds v) := by
        have hinv := Complex.continuous_ofReal.continuousAt.tendsto.comp
          (hnorm_tend.inv₀ one_ne_zero)
        rw [inv_one, Complex.ofReal_one] at hinv
        simpa using hinv.smul hv_tend
      refine hscale.congr' ?_
      filter_upwards [hevent] with s hs
      simp [u_vec, hs.2]
    have hP_tend : Filter.Tendsto (fun s ↦ pureStateVec (u_vec s) (hu_norm s)) Filter.atTop
        (nhds (pureStateVec v hv)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun s ↦ dist_pureStateVec_le_two_norm_sub (hu_norm s) hv) ?_
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_iff_norm_sub_tendsto_zero.mp hu_tend)
    have heq_ev : ∀ᶠ s in Filter.atTop,
        φ (subspacePureStateEmbed K (pureStateVec (u_vec s) (hu_norm s))) =
          target (pureStateVec (u_vec s) (hu_norm s)) := by
      filter_upwards [hevent] with s ⟨hs, hne⟩
      have hrepr_trunc : ∀ i ∈ s, b_K.repr (v_trunc s) i = b_K.repr v i := fun i hi ↦ by
        dsimp only [v_trunc]
        rw [map_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i]
        · rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b_K.repr_self, lp.single_apply,
            Pi.single_apply]
          simp
        · intro j _ hji
          rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b_K.repr_self, lp.single_apply,
            Pi.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hji.symm), mul_zero]
        · intro hi_mem; exact (hi_mem hi).elim
      refine hfin_supp s hs (u_vec s) (hu_norm s) ?_
      have hu_eq : u_vec s = ((‖v_trunc s‖⁻¹ : ℝ) : ℂ) • v_trunc s := by simp [u_vec, hne]
      conv_lhs => rw [hu_eq]
      dsimp only [v_trunc]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hu_eq, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hrepr_trunc i hi, smul_smul]
    have hL_cont : Continuous (fun P : PureState K ↦ φ (subspacePureStateEmbed K P)) :=
      hφ.continuous.comp (isometry_subspacePureStateEmbed K).continuous
    exact tendsto_nhds_unique (hL_cont.continuousAt.tendsto.comp hP_tend)
      ((htarget_cont.continuousAt.tendsto.comp hP_tend).congr' (heq_ev.mono fun _ h ↦ h.symm))
  have isOrth_isom : ∀ {G : PureState K → PureState H},
      Isometry G → ∀ P₁ P₂, IsOrthogonal P₁ P₂ → IsOrthogonal (G P₁) (G P₂) := by
    intro G hG P₁ P₂ hP
    have hd : ‖(G P₁ : H →L[ℂ] H) - (G P₂ : H →L[ℂ] H)‖ =
        ‖(P₁ : K →L[ℂ] K) - (P₂ : K →L[ℂ] K)‖ := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hG.dist_eq P₁ P₂
    exact (isOrthogonal_iff_norm_sub_eq_one _ _).mpr
      (hd.trans ((isOrthogonal_iff_norm_sub_eq_one _ _).mp hP))
  fin_cases mode₀
  · refine Or.inl (eq_top_and_isWignerSymmetry_of_eq_on_subspace hφ b_K α₁ α₂ h12
      (unitaryConjPureState W_unit)
      (fun R ↦ ⟨unitaryConjPureState W_unit.symm R, by
        rcases exists_pureStateVec R with ⟨_, _, rfl⟩; exact Subtype.ext (by simp)⟩)
      (isOrth_isom (isometry_unitaryConjPureState W_unit))
      (fun P ↦ by simpa [target] using hall_K P)
      (fun eK _ ↦ (isWignerSymmetry_iff _).mpr (Or.inl ⟨eK.symm.trans W_unit, fun P ↦ by
        rcases exists_pureStateVec P with ⟨_, _, rfl⟩; simp⟩)))
  · refine Or.inl (eq_top_and_isWignerSymmetry_of_eq_on_subspace hφ b_K α₁ α₂ h12
      (antiunitaryConjPureState W_anti)
      (fun R ↦ ⟨antiunitaryConjPureState W_anti.symm R, by
        rcases exists_pureStateVec R with ⟨_, _, rfl⟩; exact Subtype.ext (by simp)⟩)
      (isOrth_isom (isometry_antiunitaryConjPureState W_anti))
      (fun P ↦ by simpa [target] using hall_K P)
      (fun eK _ ↦ (isWignerSymmetry_iff _).mpr (Or.inr ⟨eK.symm.trans W_anti, fun P ↦ by
        rcases exists_pureStateVec P with ⟨_, _, rfl⟩; simp⟩)))
  · exact Or.inr ⟨U, V, hU_apply, isDiagonalUnitary_diagUnitaryOp b_e z,
      fun P ↦ by simpa [target] using hall_K P⟩

/-- Let `3 ≤ Module.rank ℂ H`, let `φ : PureState H → PureState H` be nonexpansive, and let
`Q : ι → PureState H` be an OSP such that `φ ∘ Q` is a COSP. Setting
`K := closedSpanPureState Q`, either `K = ⊤` and `φ` is a Wigner symmetry, or there exist a
Hilbert basis `b_e` whose projections equal `φ ∘ Q`, a unitary `U : K ≃ₗᵢ[ℂ] H`, and a
`b_e`-diagonal unitary `V : H ≃ₗᵢ[ℂ] H` such that
`φ (subspacePureStateEmbed K P) =`
`unitaryConjPureState V (diagAbsMap b_e (unitaryConjPureState U P))` for all `P : PureState K`. -/
theorem prop_nonexpansive_cosp_image {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hrank : 3 ≤ Module.rank ℂ H)
    {φ : PureState H → PureState H} (hφ : IsNonexpansive φ) {Q : ι → PureState H}
    (hQ : IsOSP Q) (hφQ : IsCOSP (φ ∘ Q)) :
    (closedSpanPureState Q = ⊤ ∧ IsWignerSymmetry φ) ∨
      ∃ (b_e : HilbertBasis ι ℂ H) (U : closedSpanPureState Q ≃ₗᵢ[ℂ] H) (V : H ≃ₗᵢ[ℂ] H),
        (∀ i, φ (Q i) = pureStateVec (b_e i) (b_e.orthonormal.1 i)) ∧
        IsDiagonalUnitary b_e V ∧
        ∀ P : PureState (closedSpanPureState Q),
          φ (subspacePureStateEmbed (closedSpanPureState Q) P) =
            unitaryConjPureState V (diagAbsMap b_e (unitaryConjPureState U P)) := by
  choose f hf hQf using fun i ↦ exists_pureStateVec (Q i)
  choose e he hPe using fun i ↦ exists_pureStateVec (φ (Q i))
  have hcosp_e : IsCOSP (fun i ↦ pureStateVec (e i) (he i)) := by
    have heq : (fun i ↦ pureStateVec (e i) (he i)) = φ ∘ Q := funext fun i ↦ (hPe i).symm
    rwa [heq]
  let b_e : HilbertBasis ι ℂ H := hilbertBasisOfIsCOSP he hcosp_e
  have hPe_b : ∀ i, φ (Q i) = pureStateVec (b_e i) (b_e.orthonormal.1 i) := fun i ↦ by
    rw [hPe i]
    exact Subtype.ext (by simp [b_e])
  rcases prop_nonexpansive_cosp_image_of_basis hrank hφ hQ hf hQf b_e hPe_b with h1 |
      ⟨U, V, _, hdiag, hrep⟩
  · exact Or.inl h1
  · exact Or.inr ⟨b_e, U, V, hPe_b, hdiag, hrep⟩

end PropThreeThree

end Papers.arxiv_2305_05123
