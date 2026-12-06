module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Plastic pairs of
   metric spaces", arXiv:2301.06589, https://arxiv.org/abs/2301.06589v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127435. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Papers.arxiv_2301_06589.FinitePairs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.Monotone

/-!
# Plasticity and Uniform Strong Plasticity for Totally Bounded Metric Spaces

This module formalizes Subsections 3.1 and 3.2 of `arXiv:2301.06589v1`, establishing qualitative
and quantitative plasticity theorems for pairs of totally bounded metric spaces via finite
open-ball `ε`-nets (`netDistInf`) and finite `ε`-separated subsets (`sepDistSup`, `maxSepCard`).
All results are proved under standard Lean axioms.

## Main declarations

- `IsOpenBallNet`, `netDistInf`, `isometry_of_lipschitzWith_one_surjective_of_netDistInf_le`,
  `isECPlasticPair_of_netDistInf_le`: open-ball `ε`-nets, infimum distance sum `α(X, ε)`, and
  EC-plasticity of `(Y, X)` when `α(X, ε) ≤ α(Y, ε)`.
- `sepDistSup`, `maxSepCard`, `isSeparatedBy_finite_of_totallyBounded`: supremum separated
  distance sum `s(X, ε)`, maximum `ε`-separated cardinality `N(X, ε)`, and finiteness of separated
  subsets.
- `maximal_isSeparatedBy_image_of_sepDistSup_sub_lt`,
  `isStronglyPlasticPair_of_exists_sepDistSup_gt`, `isStronglyPlasticPair_of_sepDistSup_ge`,
  `isStronglyPlasticSpace_of_totallyBounded`: strong plasticity of totally bounded pairs.
- `maximal_isSeparatedBy_image_of_almost_noncontractive`, `exists_dist_le_sub_of_sepDistSup_ge`,
  `exists_dist_le_sub_of_sepDistSup_ge_of_four_le_maxSepCard`,
  `isUniformlyStronglyPlasticPair_of_sepDistSup_ge`,
  `isUniformlyStronglyPlasticSpace_of_totallyBounded`,
  `infinite_witness_isUniformlyStronglyPlasticPair_Icc`: quantitative uniform strong plasticity
  and infinite-space non-vacuity witness on `([0, 2], [0, 1])`.

## Source correspondence

- Section 3, Subsection 3.1 (`main.tex`, lines 403–418): `IsOpenBallNet`, `netDistInf`
- Theorem 3.1 (`main.tex`, lines 419–451):
  `isometry_of_lipschitzWith_one_surjective_of_netDistInf_le`, `isECPlasticPair_of_netDistInf_le`
- Subsection 3.2 (`main.tex`, lines 455–462): `sepDistSup`, `maxSepCard`,
  `isSeparatedBy_finite_of_totallyBounded`, `isOpenBallNet_of_maximal_isSeparatedBy`
- Lemma 3.2 (`main.tex`, lines 463–475): `maximal_isSeparatedBy_image_of_sepDistSup_sub_lt`
- Theorem 3.3 (unlabelled theorem, `main.tex`, lines 478–507):
  `isStronglyPlasticPair_of_exists_sepDistSup_gt`
- Corollary 3.4 and remark (`main.tex`, lines 511–518): `isStronglyPlasticPair_of_sepDistSup_ge`,
  `isStronglyPlasticSpace_of_totallyBounded`
- Lemma 3.5 and internal Claim (`main.tex`, lines 527–583):
  `maximal_isSeparatedBy_image_of_almost_noncontractive`, `exists_dist_le_sub_of_sepDistSup_ge`,
  `exists_dist_le_sub_of_sepDistSup_ge_of_four_le_maxSepCard`
- Theorem 3.6 (`main.tex`, lines 587–603): `isUniformlyStronglyPlasticPair_of_sepDistSup_ge`,
  `isUniformlyStronglyPlasticSpace_of_totallyBounded`,
  `infinite_witness_isUniformlyStronglyPlasticPair_Icc`

## Formalization Notes

- Both `netDistInf` (`α(X, ε)`) and `sepDistSup` (`s(X, ε)`) use the unordered pairwise distance
  sum `finsetPairwiseDistSum A = (∑ a ∈ A, ∑ b ∈ A, dist a b) / 2`, matching `main.tex`
  (lines 446, 473, 503–506, 555–575).
- In Lemma 3.5 (`main.tex`, line 529), the displayed bound `δ < ε / (N(N - 1) - 6)` requires
  `4 ≤ N = maxSepCard X (ε / 9)` for positivity of `N(N - 1) - 6`. We prove the
  cleared-denominator form `exists_dist_le_sub_of_sepDistSup_ge` for all `maxSepCard X (ε / 9)`
  and the divided form `exists_dist_le_sub_of_sepDistSup_ge_of_four_le_maxSepCard` under
  `4 ≤ maxSepCard X (ε / 9)`, while `isUniformlyStronglyPlasticPair_of_sepDistSup_ge` (Theorem 3.6)
  guards the denominator via `max (N * (N - 1) - 6) 1`.
-/

public section

namespace Papers.arxiv_2301_06589

open Function Set
open scoped ENNReal NNReal

/-! ### Open-ball nets and EC-plasticity of totally bounded pairs -/

section OpenBallNets

/-- A subset `A : Set X` is an open-ball `ε`-net if every `x : X` lies within `< ε` of `A`. -/
def IsOpenBallNet {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (A : Set X) : Prop :=
  ∀ x : X, ∃ a ∈ A, dist x a < ε

theorem isOpenBallNet_def {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (A : Set X) :
    IsOpenBallNet ε A ↔ ∀ x : X, ∃ a ∈ A, dist x a < ε := by rfl

@[simp, grind =] theorem isOpenBallNet_iff {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {A : Set X} :
    IsOpenBallNet ε A ↔ ∀ x : X, ∃ a ∈ A, dist x a < ε := by rfl

/-- The image of an `ε`-net under a `1`-Lipschitz surjection is an `ε`-net. -/
theorem IsOpenBallNet.image_of_lipschitzWith_one_surjective {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {ε : ℝ} {A : Set X} (hA : IsOpenBallNet ε A)
    {f : X → Y} (hf_lip : LipschitzWith 1 f) (hf_surj : Surjective f) :
    IsOpenBallNet ε (f '' A) := fun y ↦ by
  obtain ⟨x, rfl⟩ := hf_surj y
  obtain ⟨a, ha, hdist⟩ := hA x
  exact ⟨f a, mem_image_of_mem f ha,
    (by simpa using hf_lip.dist_le_mul x a : dist (f x) (f a) ≤ dist x a).trans_lt hdist⟩

/-- Every totally bounded pseudometric space admits a finite open-ball `ε`-net for `ε > 0`. -/
theorem exists_finset_isOpenBallNet_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset X, IsOpenBallNet ε (A : Set X) := by
  obtain ⟨t, htfin, hcov⟩ := Metric.totallyBounded_iff.mp hX ε hε
  refine ⟨htfin.toFinset, fun x ↦ ?_⟩
  rcases mem_iUnion₂.mp (hcov (mem_univ x)) with ⟨a, ha, hxa⟩
  exact ⟨a, htfin.mem_toFinset.mpr ha, Metric.mem_ball.mp hxa⟩

/-- The infimum `α(X, ε)` of `finsetPairwiseDistSum A` over finite open-ball `ε`-nets `A` in `X`.
-/
noncomputable def netDistInf (X : Type*) [PseudoMetricSpace X] (ε : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ A : Finset X, IsOpenBallNet ε (A : Set X) ∧ r = finsetPairwiseDistSum A}

theorem netDistInf_def (X : Type*) [PseudoMetricSpace X] (ε : ℝ) :
    netDistInf X ε = sInf {r : ℝ | ∃ A : Finset X,
      IsOpenBallNet ε (A : Set X) ∧ r = finsetPairwiseDistSum A} := by rfl

/-- The set of pairwise distance sums of finite `ε`-nets is bounded below by `0`. -/
theorem bddBelow_netDistInf_set (X : Type*) [PseudoMetricSpace X] (ε : ℝ) :
    BddBelow {r : ℝ | ∃ A : Finset X, IsOpenBallNet ε (A : Set X) ∧
      r = finsetPairwiseDistSum A} :=
  ⟨0, by rintro _ ⟨A, -, rfl⟩; exact finsetPairwiseDistSum_nonneg A⟩

/-- On a totally bounded space, the set defining `netDistInf X ε` is nonempty for `ε > 0`. -/
theorem nonempty_netDistInf_set_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) {ε : ℝ} (hε : 0 < ε) :
    {r : ℝ | ∃ A : Finset X, IsOpenBallNet ε (A : Set X) ∧
      r = finsetPairwiseDistSum A}.Nonempty :=
  let ⟨A, hA⟩ := exists_finset_isOpenBallNet_of_totallyBounded hX hε
  ⟨finsetPairwiseDistSum A, A, hA, rfl⟩

/-- `netDistInf X ε` is nonnegative. -/
theorem netDistInf_nonneg (X : Type*) [PseudoMetricSpace X] (ε : ℝ) : 0 ≤ netDistInf X ε :=
  Real.sInf_nonneg fun _ ⟨A, _, hr⟩ ↦ hr ▸ finsetPairwiseDistSum_nonneg A

/-- Every finite open-ball `ε`-net `A` satisfies `netDistInf X ε ≤ finsetPairwiseDistSum A`. -/
theorem netDistInf_le_of_isOpenBallNet {X : Type*} [PseudoMetricSpace X] {ε : ℝ} {A : Finset X}
    (hA : IsOpenBallNet ε (A : Set X)) : netDistInf X ε ≤ finsetPairwiseDistSum A :=
  csInf_le (bddBelow_netDistInf_set X ε) ⟨A, hA, rfl⟩

/-- Every `1`-Lipschitz surjection `f : X → Y` between totally bounded metric spaces satisfying
`netDistInf X ε ≤ netDistInf Y ε` for all `ε > 0` is an isometry. -/
theorem isometry_of_lipschitzWith_one_surjective_of_netDistInf_le {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (hX : TotallyBounded (Set.univ : Set X))
    (_hY : TotallyBounded (Set.univ : Set Y))
    (hα : ∀ ε > 0, netDistInf X ε ≤ netDistInf Y ε)
    {f : X → Y} (hf_lip : LipschitzWith 1 f) (hf_surj : Surjective f) :
    Isometry f := by
  classical
  have hle : ∀ u v : X, dist (f u) (f v) ≤ dist u v :=
    fun u v ↦ by simpa using hf_lip.dist_le_mul u v
  by_contra hni
  have hnot_nc : ¬ Metric.IsNoncontractive f := fun hnc ↦
    hni (Metric.isometry_iff_isNoncontractive_and_lipschitzWith_one.mpr ⟨hnc, hf_lip⟩)
  rw [Metric.isNoncontractive_iff] at hnot_nc; push Not at hnot_nc
  obtain ⟨x₁, x₂, hstrict⟩ := hnot_nc
  let ε : ℝ := (dist x₁ x₂ - dist (f x₁) (f x₂)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hineq1 : dist (f x₁) (f x₂) < dist x₁ x₂ - ε := by dsimp [ε]; linarith
  have hε6 : 0 < ε / 6 := by linarith
  obtain ⟨r, ⟨A, hAnet, rfl⟩, hAsum⟩ := exists_lt_of_csInf_lt
    (nonempty_netDistInf_set_of_totallyBounded hX hε6)
    (lt_add_of_pos_right (netDistInf X (ε / 6)) hε6)
  have hfAnet : IsOpenBallNet (ε / 6) ((A.image f : Finset Y) : Set Y) := by
    rw [Finset.coe_image]; exact hAnet.image_of_lipschitzWith_one_surjective hf_lip hf_surj
  obtain ⟨a₁, ha₁, hxa₁⟩ := hAnet x₁
  obtain ⟨a₂, ha₂, hxa₂⟩ := hAnet x₂
  have hfxa₁ : dist (f x₁) (f a₁) < ε / 6 := (hle x₁ a₁).trans_lt hxa₁
  have hfxa₂ : dist (f x₂) (f a₂) < ε / 6 := (hle x₂ a₂).trans_lt hxa₂
  have hfa_lt : dist (f a₁) (f a₂) + ε / 3 < dist a₁ a₂ := by
    have ht1 := dist_triangle4 (f a₁) (f x₁) (f x₂) (f a₂)
    have ht2 := dist_triangle4 x₁ a₁ a₂ x₂
    rw [dist_comm (f a₁) (f x₁)] at ht1; rw [dist_comm a₂ x₂] at ht2
    linarith
  have ha_ne : a₁ ≠ a₂ := by
    rintro rfl; simp only [dist_self] at hfa_lt; linarith
  have hprod_lt :
      (∑ a ∈ A, ∑ b ∈ A, dist (f a) (f b)) / 2 + ε / 3 < finsetPairwiseDistSum A := by
    rw [finsetPairwiseDistSum_def, ← Finset.sum_product', ← Finset.sum_product']
    let P : Finset (X × X) := {(a₁, a₂), (a₂, a₁)}
    have hp_ne : (a₁, a₂) ≠ (a₂, a₁) := fun h ↦ ha_ne (Prod.mk.inj h).1
    have hPA : P ⊆ A ×ˢ A := fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact Finset.mem_product.mpr ⟨ha₁, ha₂⟩
      · rw [Finset.mem_singleton.mp hp']; exact Finset.mem_product.mpr ⟨ha₂, ha₁⟩
    have hsplit_f :
        ∑ p ∈ A ×ˢ A, dist (f p.1) (f p.2) =
          ∑ p ∈ P, dist (f p.1) (f p.2) + ∑ p ∈ A ×ˢ A \ P, dist (f p.1) (f p.2) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hPA]
    have hsplit_id :
        ∑ p ∈ A ×ˢ A, dist p.1 p.2 =
          ∑ p ∈ P, dist p.1 p.2 + ∑ p ∈ A ×ˢ A \ P, dist p.1 p.2 := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hPA]
    have hP_lt : ∑ p ∈ P, dist (f p.1) (f p.2) + 2 * (ε / 3) < ∑ p ∈ P, dist p.1 p.2 := by
      simp only [P, Finset.sum_pair hp_ne, dist_comm (f a₂) (f a₁), dist_comm a₂ a₁]; linarith
    have hR_le : ∑ p ∈ A ×ˢ A \ P, dist (f p.1) (f p.2) ≤ ∑ p ∈ A ×ˢ A \ P, dist p.1 p.2 :=
      Finset.sum_le_sum fun p _ ↦ hle p.1 p.2
    linarith
  linarith [finsetPairwiseDistSum_image_le_sum A f, netDistInf_le_of_isOpenBallNet hfAnet,
    hα (ε / 6) hε6]

/-- If `X` and `Y` are totally bounded metric spaces satisfying `netDistInf X ε ≤ netDistInf Y ε`
for every `ε > 0`, then `(Y, X)` is expand-contract plastic. -/
theorem isECPlasticPair_of_netDistInf_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : TotallyBounded (Set.univ : Set X)) (hY : TotallyBounded (Set.univ : Set Y))
    (hα : ∀ ε > 0, netDistInf X ε ≤ netDistInf Y ε) :
    Metric.IsECPlasticPair Y X := by
  rw [Metric.isECPlasticPair_iff]
  intro g hbij hgnc
  let e : Y ≃ X := Equiv.ofBijective g hbij
  have hnc := Metric.isNoncontractive_iff.mp hgnc
  have hf_lip : LipschitzWith 1 e.symm := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    have h := hnc (e.symm x₁) (e.symm x₂)
    rw [show g (e.symm x₁) = x₁ from e.apply_symm_apply x₁,
      show g (e.symm x₂) = x₂ from e.apply_symm_apply x₂] at h
    simpa using h
  have hf_iso := isometry_of_lipschitzWith_one_surjective_of_netDistInf_le hX hY hα hf_lip
    e.symm.surjective
  refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
  have h := hf_iso.dist_eq (g y₁) (g y₂)
  rwa [show e.symm (g y₁) = y₁ from e.symm_apply_apply y₁,
    show e.symm (g y₂) = y₂ from e.symm_apply_apply y₂, eq_comm] at h

end OpenBallNets

/-! ### Separated subsets, strong plasticity, and uniform strong plasticity -/

section SeparatedSubsets

/-- The supremum `s(X, ε)` of `finsetPairwiseDistSum B` over nonempty finite `ε`-separated subsets
`B` of `X`. -/
noncomputable def sepDistSup (X : Type*) [PseudoMetricSpace X] (ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ B : Finset X, B.Nonempty ∧ Metric.IsSeparatedBy ε (B : Set X) ∧
    r = finsetPairwiseDistSum B}

theorem sepDistSup_def (X : Type*) [PseudoMetricSpace X] (ε : ℝ) :
    sepDistSup X ε = sSup {r : ℝ | ∃ B : Finset X,
      B.Nonempty ∧ Metric.IsSeparatedBy ε (B : Set X) ∧ r = finsetPairwiseDistSum B} := by rfl

/-- The maximum cardinality `N(X, ε)` of a finite `ε`-separated subset of `X`. -/
noncomputable def maxSepCard (X : Type*) [PseudoMetricSpace X] (ε : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset X, Metric.IsSeparatedBy ε (A : Set X) ∧ k = A.card}

theorem maxSepCard_def (X : Type*) [PseudoMetricSpace X] (ε : ℝ) :
    maxSepCard X ε =
      sSup {k : ℕ | ∃ A : Finset X, Metric.IsSeparatedBy ε (A : Set X) ∧ k = A.card} := by rfl

private lemma exists_cover_inj_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ A : Set X, Metric.IsSeparatedBy ε A → ∃ φ : A → Fin M, Injective φ := by
  obtain ⟨t, htfin, hcov⟩ := Metric.totallyBounded_iff.mp hX (ε / 2) (half_pos hε)
  let T : Finset X := htfin.toFinset
  let eT : T ≃ Fin T.card := T.equivFin
  refine ⟨T.card, fun A hAsep ↦ ?_⟩
  have hmem : ∀ a : A, ∃ c ∈ T, a.1 ∈ Metric.ball c (ε / 2) := fun a ↦ by
    rcases mem_iUnion₂.mp (hcov (mem_univ a.1)) with ⟨c, hc, hac⟩
    exact ⟨c, htfin.mem_toFinset.mpr hc, hac⟩
  let cOf : A → T := fun a ↦ ⟨(hmem a).choose, (hmem a).choose_spec.1⟩
  refine ⟨eT ∘ cOf, eT.injective.comp fun a₁ a₂ h ↦ Subtype.ext ?_⟩
  have hc : (cOf a₁ : X) = (cOf a₂ : X) := congrArg Subtype.val h
  have hb₁ : (cOf a₁ : X) ∈ Metric.ball a₁.1 (ε / 2) :=
    Metric.mem_ball_comm.mp (hmem a₁).choose_spec.2
  have hb₂ : (cOf a₁ : X) ∈ Metric.ball a₂.1 (ε / 2) := by
    rw [hc]; exact Metric.mem_ball_comm.mp (hmem a₂).choose_spec.2
  exact hAsep.eq_of_mem_ball a₁.2 a₂.2 hb₁ hb₂ (by linarith)

/-- Every `ε`-separated subset (`ε > 0`) of a totally bounded pseudometric space is finite. -/
theorem isSeparatedBy_finite_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) {ε : ℝ} (hε : 0 < ε) {A : Set X}
    (hA : Metric.IsSeparatedBy ε A) : A.Finite := by
  obtain ⟨_, hM⟩ := exists_cover_inj_of_totallyBounded hX hε
  obtain ⟨φ, hφ⟩ := hM A hA
  have : Finite A := Finite.of_injective φ hφ
  exact Set.toFinite A

/-- The set of cardinalities of finite `ε`-separated subsets (`ε > 0`) is bounded above. -/
theorem bddAbove_maxSepCard_set {X : Type*} [PseudoMetricSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) {ε : ℝ} (hε : 0 < ε) :
    BddAbove {k : ℕ | ∃ A : Finset X, Metric.IsSeparatedBy ε (A : Set X) ∧ k = A.card} := by
  obtain ⟨M, hM⟩ := exists_cover_inj_of_totallyBounded hX hε
  refine ⟨M, fun _ ⟨A, hA, hr⟩ ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hM (A : Set X) hA
  simpa [hr] using Fintype.card_le_of_injective φ hφ

/-- Every finite `ε`-separated subset (`ε > 0`) in a totally bounded space has `A.card ≤ N(X, ε)`.
-/
theorem card_le_maxSepCard {X : Type*} [PseudoMetricSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) {ε : ℝ} (hε : 0 < ε) {A : Finset X}
    (hA : Metric.IsSeparatedBy ε (A : Set X)) : A.card ≤ maxSepCard X ε :=
  le_csSup (bddAbove_maxSepCard_set hX hε) ⟨A, hA, rfl⟩

/-- Every `ε`-separated subset (`ε > 0`) in a totally bounded space has `A.ncard ≤ N(X, ε)`. -/
theorem ncard_le_maxSepCard {X : Type*} [PseudoMetricSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) {ε : ℝ} (hε : 0 < ε) {A : Set X}
    (hA : Metric.IsSeparatedBy ε A) : A.ncard ≤ maxSepCard X ε := by
  have hAfin := isSeparatedBy_finite_of_totallyBounded hX hε hA
  rw [Set.ncard_eq_toFinset_card A hAfin]
  exact card_le_maxSepCard hX hε (by simpa using hA)

/-- On a totally bounded space, the set defining `sepDistSup X ε` is bounded above for `ε > 0`. -/
theorem bddAbove_sepDistSup_set {X : Type*} [PseudoMetricSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) {ε : ℝ} (hε : 0 < ε) :
    BddAbove {r : ℝ | ∃ B : Finset X, B.Nonempty ∧ Metric.IsSeparatedBy ε (B : Set X) ∧
      r = finsetPairwiseDistSum B} := by
  refine ⟨(maxSepCard X ε : ℝ) * ((maxSepCard X ε : ℝ) * Metric.diam (Set.univ : Set X)), ?_⟩
  rintro _ ⟨B, -, hBsep, rfl⟩
  have hBcard : (B.card : ℝ) ≤ (maxSepCard X ε : ℝ) := by
    exact_mod_cast card_le_maxSepCard hX hε hBsep
  have hsum : finsetPairwiseDistSum B ≤
      (B.card : ℝ) * ((B.card : ℝ) * Metric.diam (Set.univ : Set X)) := by
    rw [finsetPairwiseDistSum_def]
    refine (div_le_self (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
      (by norm_num)).trans ?_
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      Metric.dist_le_diam_of_mem hX.isBounded (mem_univ a) (mem_univ b)).trans (by simp)
  exact hsum.trans (mul_le_mul hBcard (mul_le_mul_of_nonneg_right hBcard Metric.diam_nonneg)
    (mul_nonneg (Nat.cast_nonneg _) Metric.diam_nonneg) (Nat.cast_nonneg _))

/-- `sepDistSup X ε` is nonnegative. -/
theorem sepDistSup_nonneg (X : Type*) [PseudoMetricSpace X] (ε : ℝ) : 0 ≤ sepDistSup X ε :=
  Real.sSup_nonneg fun _ ⟨B, _, _, hr⟩ ↦ hr ▸ finsetPairwiseDistSum_nonneg B

/-- Every nonempty `ε`-separated `B : Finset X` (`ε > 0`) satisfies `σ(B) ≤ sepDistSup X ε`. -/
theorem finsetPairwiseDistSum_le_sepDistSup {X : Type*} [PseudoMetricSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) {ε : ℝ} (hε : 0 < ε) {B : Finset X}
    (hBne : B.Nonempty) (hBsep : Metric.IsSeparatedBy ε (B : Set X)) :
    finsetPairwiseDistSum B ≤ sepDistSup X ε :=
  le_csSup (bddAbove_sepDistSup_set hX hε) ⟨B, hBne, hBsep, rfl⟩

/-- Every nonempty `ε`-separated `A : Set X` (`ε > 0`) satisfies `σ(A) ≤ sepDistSup X ε`. -/
theorem setPairwiseDistSum_le_sepDistSup {X : Type*} [PseudoMetricSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) {ε : ℝ} (hε : 0 < ε) {A : Set X}
    (hAne : A.Nonempty) (hAsep : Metric.IsSeparatedBy ε A) :
    setPairwiseDistSum A ≤ sepDistSup X ε := by
  have hAfin := isSeparatedBy_finite_of_totallyBounded hX hε hAsep
  rw [setPairwiseDistSum_of_finite hAfin]
  exact finsetPairwiseDistSum_le_sepDistSup hX hε (hAfin.toFinset_nonempty.mpr hAne)
    (by simpa using hAsep)

/-- Every maximal `ε`-separated set (`ε > 0`) in a pseudometric space is an open-ball `ε`-net. -/
theorem isOpenBallNet_of_maximal_isSeparatedBy {X : Type*} [PseudoMetricSpace X] {ε : ℝ}
    (hε : 0 < ε) {S : Set X} (hmax : Maximal (Metric.IsSeparatedBy ε) S) :
    IsOpenBallNet ε S := by
  rw [Set.maximal_iff_forall_insert fun _ _ h hsub ↦ h.subset hsub] at hmax
  intro x
  by_cases hx : x ∈ S
  · exact ⟨x, hx, by simpa using hε⟩
  · have hnot := hmax.2 x hx
    rw [Metric.isSeparatedBy_insert_of_notMem hx] at hnot; push Not at hnot
    exact hnot hmax.1

/-- When `0 < δ < Metric.diam (Set.univ : Set Y)` on a totally bounded space `Y`,
`Metric.diam (Set.univ : Set Y) ≤ sepDistSup Y δ`. -/
theorem diam_le_sepDistSup_of_lt_diam {Y : Type*} [PseudoMetricSpace Y]
    (hY : TotallyBounded (Set.univ : Set Y)) {δ : ℝ} (hδ : 0 < δ)
    (hδD : δ < Metric.diam (Set.univ : Set Y)) :
    Metric.diam (Set.univ : Set Y) ≤ sepDistSup Y δ := by
  classical
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  let t : ℝ := max δ (Metric.diam (Set.univ : Set Y) - η / 2)
  have ht_pos : 0 < t := lt_max_of_lt_left hδ
  have ht_lt : t < Metric.diam (Set.univ : Set Y) := max_lt hδD (by linarith)
  have hex : ∃ y₁ y₂ : Y, t < dist y₁ y₂ := by
    by_contra! hle
    exact ht_lt.not_ge (Metric.diam_le_of_forall_dist_le ht_pos.le fun y₁ _ y₂ _ ↦ hle y₁ y₂)
  obtain ⟨y₁, y₂, hy⟩ := hex
  have hδ_lt : δ < dist y₁ y₂ := (le_max_left _ _).trans_lt hy
  have hne : y₁ ≠ y₂ := fun h ↦ by simp [h] at hδ_lt; linarith
  let B : Finset Y := {y₁, y₂}
  have hBsep : Metric.IsSeparatedBy δ (B : Set Y) := fun a ha b hb hab ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · rw [Finset.mem_singleton.mp hb']; exact hδ_lt.le
    · rw [Finset.mem_singleton.mp ha', dist_comm]; exact hδ_lt.le
    · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab; exact (hab rfl).elim
  have hBsum : Metric.diam (Set.univ : Set Y) < finsetPairwiseDistSum B + η := by
    rw [finsetPairwiseDistSum_pair hne]
    linarith [(le_max_right δ (Metric.diam (Set.univ : Set Y) - η / 2)).trans_lt hy]
  linarith [finsetPairwiseDistSum_le_sepDistSup hY hδ ⟨y₁, by simp [B]⟩ hBsep]

/-- When `0 < 2 * δ < Metric.diam (Set.univ : Set Y)` on a totally bounded preconnected space `Y`,
`Metric.diam (Set.univ : Set Y) < sepDistSup Y δ`. -/
theorem diam_lt_sepDistSup_of_lt_diam {Y : Type*} [PseudoMetricSpace Y] [PreconnectedSpace Y]
    (hY : TotallyBounded (Set.univ : Set Y)) {δ : ℝ} (hδ : 0 < δ)
    (hδD : 2 * δ < Metric.diam (Set.univ : Set Y)) :
    Metric.diam (Set.univ : Set Y) < sepDistSup Y δ := by
  classical
  let D : ℝ := Metric.diam (Set.univ : Set Y)
  let t : ℝ := max (2 * δ) (D - δ)
  have ht_pos : 0 < t := lt_max_of_lt_left (by linarith)
  have ht_lt : t < D := max_lt hδD (by linarith)
  have hex : ∃ y₁ y₂ : Y, t < dist y₁ y₂ := by
    by_contra! hle
    exact ht_lt.not_ge (Metric.diam_le_of_forall_dist_le ht_pos.le fun y₁ _ y₂ _ ↦ hle y₁ y₂)
  obtain ⟨y₁, y₂, hy⟩ := hex
  have h2δ_lt : 2 * δ < dist y₁ y₂ := (le_max_left _ _).trans_lt hy
  have hDδ_lt : D - δ < dist y₁ y₂ := (le_max_right _ _).trans_lt hy
  have hne₁₂ : y₁ ≠ y₂ := fun h ↦ by simp [h] at h2δ_lt; linarith
  have himg_pre : IsPreconnected ((fun y : Y ↦ dist y₁ y) '' Set.univ) :=
    isPreconnected_univ.image (fun y ↦ dist y₁ y) (continuous_const.dist continuous_id).continuousOn
  have hδ_mem : δ ∈ Set.Icc (dist y₁ y₁) (dist y₁ y₂) := by
    simp only [dist_self, Set.mem_Icc]
    exact ⟨hδ.le, by linarith⟩
  have hδ_img : δ ∈ (fun y : Y ↦ dist y₁ y) '' Set.univ :=
    himg_pre.ordConnected.out (Set.mem_image_of_mem _ (Set.mem_univ y₁))
      (Set.mem_image_of_mem _ (Set.mem_univ y₂)) hδ_mem
  obtain ⟨y₃, -, hy₃⟩ := hδ_img
  dsimp only at hy₃
  have hdist₂₃ : δ < dist y₂ y₃ := by
    have htri := dist_triangle y₁ y₃ y₂
    rw [hy₃, dist_comm y₃ y₂] at htri
    linarith
  have hne₁₃ : y₁ ≠ y₃ := fun h ↦ by simp [h] at hy₃; linarith
  have hne₂₃ : y₂ ≠ y₃ := fun h ↦ by simp [h] at hdist₂₃; linarith
  let B : Finset Y := {y₁, y₂, y₃}
  have hBsep : Metric.IsSeparatedBy δ (B : Set Y) := fun a ha b hb hab ↦ by
    simp only [B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · linarith
    · linarith
    · rw [dist_comm]; linarith
    · exact (hab rfl).elim
    · linarith
    · rw [dist_comm]; linarith
    · rw [dist_comm]; linarith
    · exact (hab rfl).elim
  have hy₁_notMem : y₁ ∉ ({y₂, y₃} : Finset Y) := by simp [hne₁₂, hne₁₃]
  have hBsum : D < finsetPairwiseDistSum B := by
    change D < finsetPairwiseDistSum (insert y₁ {y₂, y₃})
    rw [finsetPairwiseDistSum_insert_of_notMem hy₁_notMem, finsetPairwiseDistSum_pair hne₂₃,
      Finset.sum_pair hne₂₃, dist_comm y₂ y₁, dist_comm y₃ y₁]
    linarith
  exact hBsum.trans_le (finsetPairwiseDistSum_le_sepDistSup hY hδ ⟨y₁, by simp [B]⟩ hBsep)

/-- On `(0, +∞)`, `t ↦ sepDistSup Y t` is antitone for any totally bounded space `Y`. -/
theorem antitoneOn_sepDistSup {Y : Type*} [PseudoMetricSpace Y]
    (hY : TotallyBounded (Set.univ : Set Y)) :
    Antitone fun t : Set.Ioi (0 : ℝ) ↦ sepDistSup Y t.1 := fun t₁ t₂ hle ↦ by
  dsimp only
  let S₂ := {r : ℝ | ∃ B : Finset Y, B.Nonempty ∧ Metric.IsSeparatedBy t₂.1 (B : Set Y) ∧
    r = finsetPairwiseDistSum B}
  by_cases hne : S₂.Nonempty
  · exact csSup_le hne fun _ ⟨B, hBne, hBsep, hr⟩ ↦
      hr ▸ finsetPairwiseDistSum_le_sepDistSup hY t₁.2 hBne (hBsep.anti hle)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change sSup S₂ ≤ sepDistSup Y t₁.1
    rw [hne, Real.sSup_empty]; exact sepDistSup_nonneg Y t₁.1

private lemma exists_finset_isSeparatedBy_gt_sub {X : Type*} [PseudoMetricSpace X] (x₀ : X)
    {ε μ : ℝ} (hμ : 0 < μ) (hs_pos : 0 < sepDistSup X ε) :
    ∃ B : Finset X, B.Nonempty ∧ 2 ≤ B.card ∧ Metric.IsSeparatedBy ε (B : Set X) ∧
      sepDistSup X ε - μ < finsetPairwiseDistSum B := by
  have hSne : {r : ℝ | ∃ B : Finset X, B.Nonempty ∧ Metric.IsSeparatedBy ε (B : Set X) ∧
      r = finsetPairwiseDistSum B}.Nonempty :=
    ⟨0, {x₀}, Finset.singleton_nonempty x₀, by simp, (finsetPairwiseDistSum_singleton x₀).symm⟩
  obtain ⟨r, ⟨B, hBne, hBsep, rfl⟩, hBgt⟩ := exists_lt_of_lt_csSup hSne
    (max_lt (sub_lt_self (sepDistSup X ε) hμ) hs_pos)
  exact ⟨B, hBne, two_le_card_of_finsetPairwiseDistSum_pos ((le_max_right _ _).trans_lt hBgt),
    hBsep, (le_max_left _ _).trans_lt hBgt⟩

/-- Noncontractive image of a nearly extremal `ε`-separated subset of cardinality `≥ 2` is maximal
`ε`-separated in `Y`. -/
theorem maximal_isSeparatedBy_image_of_sepDistSup_sub_lt {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (hX : TotallyBounded (Set.univ : Set X))
    (hY : TotallyBounded (Set.univ : Set Y)) {ε : ℝ} (hε : 0 < ε)
    (hs : sepDistSup Y ε - ε < sepDistSup X ε) {f : X → Y} (hf : Metric.IsNoncontractive f)
    {A : Set X} (hAcard : 2 ≤ A.ncard) (hAsep : Metric.IsSeparatedBy ε A)
    (hAsum : sepDistSup X ε - ε < setPairwiseDistSum A) :
    Maximal (Metric.IsSeparatedBy ε) (f '' A) := by
  classical
  have hnc := Metric.isNoncontractive_iff.mp hf
  have hfsep : Metric.IsSeparatedBy ε (f '' A) := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne
    exact (hAsep ha₁ ha₂ fun h ↦ hne (congrArg f h)).trans (hnc a₁ a₂)
  rw [Set.maximal_iff_forall_insert fun _ _ h hsub ↦ h.subset hsub]
  refine ⟨hfsep, fun y hy hins ↦ ?_⟩
  have hAfin := isSeparatedBy_finite_of_totallyBounded hX hε hAsep
  have hfAfin : (f '' A).Finite := hAfin.image f
  have hfcard : (2 : ℝ) ≤ (hfAfin.toFinset.card : ℝ) := by
    have h1 : hfAfin.toFinset.card = A.ncard := by
      rw [← Set.ncard_eq_toFinset_card _ hfAfin, Set.ncard_image_of_injective _ hf.injective]
    exact_mod_cast h1 ▸ hAcard
  have hsum_far : 2 * ε ≤ ∑ z ∈ hfAfin.toFinset, dist z y :=
    (mul_le_mul_of_nonneg_right hfcard hε.le).trans <|
      (by simp : (hfAfin.toFinset.card : ℝ) * ε = ∑ _ ∈ hfAfin.toFinset, ε).trans_le <|
        Finset.sum_le_sum fun z hz ↦ by
          rw [dist_comm]
          exact ((Metric.isSeparatedBy_insert_of_notMem hy).mp hins).2 z
            (hfAfin.mem_toFinset.mp hz)
  linarith [setPairwiseDistSum_insert_of_notMem hfAfin hy,
    setPairwiseDistSum_le_image_of_isNoncontractive hAfin hf,
    setPairwiseDistSum_le_sepDistSup hY hε (insert_nonempty y _) hins]

/-- If `X` and `Y` are totally bounded metric spaces such that for every `ε > 0` there exists
`δ ∈ (0, ε)` with `sepDistSup X δ > sepDistSup Y δ - δ > 0`, then `(X, Y)` is strongly plastic. -/
theorem isStronglyPlasticPair_of_exists_sepDistSup_gt {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (hX : TotallyBounded (Set.univ : Set X))
    (hY : TotallyBounded (Set.univ : Set Y))
    (hs : ∀ ε > 0, ∃ δ ∈ Set.Ioo 0 ε,
      sepDistSup X δ > sepDistSup Y δ - δ ∧ sepDistSup Y δ - δ > 0) :
    Metric.IsStronglyPlasticPair X Y := by
  classical
  rw [Metric.isStronglyPlasticPair_iff]
  intro f hf
  have hnc := Metric.isNoncontractive_iff.mp hf
  by_contra hni
  obtain ⟨x₁, x₂, hexp⟩ := (hf.not_isometry_iff_isMetricExpansion.mp hni).exists_lt
  let ε : ℝ := (dist (f x₁) (f x₂) - dist x₁ x₂) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hexpε : dist x₁ x₂ + ε < dist (f x₁) (f x₂) := by dsimp [ε]; linarith
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hsX, hsY⟩ := hs (ε / 6) (by linarith)
  obtain ⟨B, hBne, hBcard, hBsep, hBsum⟩ :=
    exists_finset_isSeparatedBy_gt_sub x₁ hδ_pos (hsY.trans hsX)
  have hmax := maximal_isSeparatedBy_image_of_sepDistSup_sub_lt hX hY hδ_pos hsX hf
    (by rwa [Set.ncard_coe_finset]) hBsep (by rwa [setPairwiseDistSum_coe_finset])
  have hnet := isOpenBallNet_of_maximal_isSeparatedBy hδ_pos hmax
  obtain ⟨_, ⟨b₁, hb₁, rfl⟩, hfb₁⟩ := hnet (f x₁)
  obtain ⟨_, ⟨b₂, hb₂, rfl⟩, hfb₂⟩ := hnet (f x₂)
  have hxb₁ : dist x₁ b₁ < δ := (hnc x₁ b₁).trans_lt hfb₁
  have hxb₂ : dist x₂ b₂ < δ := (hnc x₂ b₂).trans_lt hfb₂
  have hb_ne : b₁ ≠ b₂ := by
    rintro rfl
    have htri := dist_triangle (f x₁) (f b₁) (f x₂)
    rw [dist_comm (f b₁) (f x₂)] at htri
    linarith [dist_nonneg (x := x₁) (y := x₂)]
  have hpair : dist b₁ b₂ < dist (f b₁) (f b₂) - (ε - 4 * δ) := by
    have ht1 := dist_triangle4 b₁ x₁ x₂ b₂
    have ht2 := dist_triangle4 (f x₁) (f b₁) (f b₂) (f x₂)
    rw [dist_comm b₁ x₁] at ht1; rw [dist_comm (f b₂) (f x₂)] at ht2
    linarith
  have hlt := finsetPairwiseDistSum_lt_of_pair_lt_of_forall_le_add (A := B) (f := f)
    (c := ε - 4 * δ) (δ := 0) hb₁ hb₂ hb_ne hpair (fun a _ b _ ↦ by simpa using hnc a b)
  rw [← finsetPairwiseDistSum_image_eq_of_injOn hf.injective.injOn] at hlt
  have hfBsep : Metric.IsSeparatedBy δ ((B.image f : Finset Y) : Set Y) := by
    simpa [Finset.coe_image] using hmax.prop
  linarith [finsetPairwiseDistSum_le_sepDistSup hY hδ_pos (hBne.image f) hfBsep]

/-- If `X` and `Y` are totally bounded metric spaces satisfying `sepDistSup Y δ ≤ sepDistSup X δ`
for every `δ > 0`, then `(X, Y)` is a strongly plastic pair. -/
theorem isStronglyPlasticPair_of_sepDistSup_ge {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : TotallyBounded (Set.univ : Set X)) (hY : TotallyBounded (Set.univ : Set Y))
    (hs : ∀ δ > 0, sepDistSup Y δ ≤ sepDistSup X δ) :
    Metric.IsStronglyPlasticPair X Y := by
  rcases subsingleton_or_nontrivial Y with _ | hntY
  · exact Metric.isStronglyPlasticPair_of_subsingleton_right
  · obtain ⟨y₁, y₂, hy⟩ := hntY.exists_pair_ne
    have hD_pos : 0 < Metric.diam (Set.univ : Set Y) := (dist_pos.mpr hy).trans_le
      (Metric.dist_le_diam_of_mem hY.isBounded (mem_univ _) (mem_univ _))
    refine isStronglyPlasticPair_of_exists_sepDistSup_gt hX hY fun ε hε ↦ ?_
    let δ : ℝ := min ε (Metric.diam (Set.univ : Set Y)) / 2
    have hδ_pos : 0 < δ := half_pos (lt_min hε hD_pos)
    have hδ_eps : δ < ε := (half_lt_self (lt_min hε hD_pos)).trans_le (min_le_left _ _)
    have hδ_diam : δ < Metric.diam (Set.univ : Set Y) :=
      (half_lt_self (lt_min hε hD_pos)).trans_le (min_le_right _ _)
    have hdiam_le := diam_le_sepDistSup_of_lt_diam hY hδ_pos hδ_diam
    exact ⟨δ, ⟨hδ_pos, hδ_eps⟩, by linarith [hs δ hδ_pos], by linarith⟩

/-- Every totally bounded metric space is strongly plastic. -/
theorem isStronglyPlasticSpace_of_totallyBounded {X : Type*} [MetricSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) : Metric.IsStronglyPlasticSpace X :=
  Metric.isStronglyPlasticSpace_iff_isStronglyPlasticPair.mpr
    (isStronglyPlasticPair_of_sepDistSup_ge hX hX fun _ _ ↦ le_rfl)

/-- Image of a nearly extremal `(ε/9)`-separated set of size `≥ 2` under a map contracting every
pair by strictly less than `δ < ε / (9 (N_{ε/9} + 1))` is maximal `(ε/9 - δ)`-separated in `Y`. -/
theorem maximal_isSeparatedBy_image_of_almost_noncontractive {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (hX : TotallyBounded (Set.univ : Set X))
    (hY : TotallyBounded (Set.univ : Set Y)) {ε δ ν : ℝ} (hε : 0 < ε)
    (hδ2 : δ < ε / (9 * ((maxSepCard X (ε / 9) : ℝ) + 1)))
    (hs1 : sepDistSup Y (ε / 9 - δ) - ν ≤ sepDistSup X (ε / 9))
    {f : X → Y} (hcontr : ∀ x₁ x₂ : X, dist x₁ x₂ - δ < dist (f x₁) (f x₂))
    {A : Set X} (hAcard : 2 ≤ A.ncard) (hAsep : Metric.IsSeparatedBy (ε / 9) A)
    (hAsum : sepDistSup X (ε / 9) - (ε / 18 - ν) < setPairwiseDistSum A) :
    Maximal (Metric.IsSeparatedBy (ε / 9 - δ)) (f '' A) := by
  classical
  have hN_nonneg : (0 : ℝ) ≤ (maxSepCard X (ε / 9) : ℝ) := Nat.cast_nonneg _
  have hδ_mul : δ * ((maxSepCard X (ε / 9) : ℝ) + 1) < ε / 9 := by
    have h1 := (lt_div_iff₀ (by linarith : 0 < 9 * ((maxSepCard X (ε / 9) : ℝ) + 1))).mp hδ2
    linarith
  have hsep_pos : 0 < ε / 9 - δ :=
    (le_or_gt δ 0).elim (fun _ ↦ by linarith) (fun _ ↦ by nlinarith)
  have hf_inj : Set.InjOn f A := fun a₁ ha₁ a₂ ha₂ hfa ↦ by
    by_contra hne
    have h2 := hcontr a₁ a₂; simp only [hfa, dist_self] at h2; linarith [hAsep ha₁ ha₂ hne]
  have hfsep : Metric.IsSeparatedBy (ε / 9 - δ) (f '' A) := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne
    linarith [hAsep ha₁ ha₂ fun h ↦ hne (congrArg f h), hcontr a₁ a₂]
  rw [Set.maximal_iff_forall_insert fun _ _ h hsub ↦ h.subset hsub]
  refine ⟨hfsep, fun y hy hins ↦ ?_⟩
  have hAfin := isSeparatedBy_finite_of_totallyBounded hX (by linarith) hAsep
  have hBsep : Metric.IsSeparatedBy (ε / 9) (hAfin.toFinset : Set X) := by
    rwa [Set.Finite.coe_toFinset]
  have hBcard_nat : 2 ≤ hAfin.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card A hAfin]
  have hn_ge : (2 : ℝ) ≤ (hAfin.toFinset.card : ℝ) := by exact_mod_cast hBcard_nat
  have hn_le : (hAfin.toFinset.card : ℝ) ≤ (maxSepCard X (ε / 9) : ℝ) := by
    exact_mod_cast card_le_maxSepCard hX (by linarith) hBsep
  have hfAfin : (f '' A).Finite := hAfin.image f
  have hto : hfAfin.toFinset = hAfin.toFinset.image f := by ext; simp
  have hfB_card : hfAfin.toFinset.card = hAfin.toFinset.card := by
    rw [hto, Finset.card_image_of_injOn (by rwa [Set.Finite.coe_toFinset])]
  have hfar : (hAfin.toFinset.card : ℝ) * (ε / 9 - δ) ≤ ∑ z ∈ hfAfin.toFinset, dist z y := by
    have hsum : (hfAfin.toFinset.card : ℝ) * (ε / 9 - δ) ≤ ∑ z ∈ hfAfin.toFinset, dist z y := by
      have hc : (hfAfin.toFinset.card : ℝ) * (ε / 9 - δ) =
          ∑ _ ∈ hfAfin.toFinset, (ε / 9 - δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      exact hc.trans_le <| Finset.sum_le_sum fun z hz ↦ by
        rw [dist_comm]
        exact ((Metric.isSeparatedBy_insert_of_notMem hy).mp hins).2 z (hfAfin.mem_toFinset.mp hz)
    rwa [hfB_card] at hsum
  obtain ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < hAfin.toFinset.card)
  have hlt_sum := finsetPairwiseDistSum_lt_of_pair_lt_of_forall_le_add
    (A := hAfin.toFinset) (f := f) (c := -δ) (δ := δ) ha₁ ha₂ ha_ne (by linarith [hcontr a₁ a₂])
    (fun a _ b _ ↦ by linarith [hcontr a b])
  rw [← finsetPairwiseDistSum_image_eq_of_injOn (by rwa [Set.Finite.coe_toFinset]), ← hto,
    ← setPairwiseDistSum_of_finite hAfin, ← setPairwiseDistSum_of_finite hfAfin] at hlt_sum
  have hδ_n : δ * ((hAfin.toFinset.card : ℝ) + 1) < ε / 9 :=
    (le_or_gt δ 0).elim (fun _ ↦ by nlinarith) (fun _ ↦ by nlinarith)
  have hgain : ε / 18 < (hAfin.toFinset.card : ℝ) * (ε / 9 - δ) -
      (hAfin.toFinset.card : ℝ) * ((hAfin.toFinset.card : ℝ) - 1) / 2 * δ := by
    have hid : (hAfin.toFinset.card : ℝ) * (ε / 9 - δ) -
        (hAfin.toFinset.card : ℝ) * ((hAfin.toFinset.card : ℝ) - 1) / 2 * δ =
        (hAfin.toFinset.card : ℝ) * (2 * ε / 9 - δ * ((hAfin.toFinset.card : ℝ) + 1)) / 2 := by
      ring
    rw [hid]; nlinarith
  linarith [setPairwiseDistSum_insert_of_notMem hfAfin hy,
    setPairwiseDistSum_le_sepDistSup hY hsep_pos (insert_nonempty y _) hins]

/-- Quantitative uniform expansion-contraction balance for pairs of totally bounded metric spaces:
if `f : X → Y` expands some pairwise distance by `≥ ε > 0`, then `f` contracts some pairwise
distance by `≥ δ`. -/
theorem exists_dist_le_sub_of_sepDistSup_ge {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (hX : TotallyBounded (Set.univ : Set X))
    (hY : TotallyBounded (Set.univ : Set Y)) {ε δ ν : ℝ} (hε : 0 < ε)
    (hδ1 : δ * ((maxSepCard X (ε / 9) : ℝ) * ((maxSepCard X (ε / 9) : ℝ) - 1) - 6) < ε)
    (hδ2 : δ < ε / (9 * ((maxSepCard X (ε / 9) : ℝ) + 1)))
    (hν : ν < ε / 18)
    (hs1 : sepDistSup Y (ε / 9 - δ) - ν ≤ sepDistSup X (ε / 9))
    (hs2 : 0 < sepDistSup Y (ε / 9 - δ) - ν)
    {f : X → Y} (hexp : ∃ x y : X, dist x y + ε ≤ dist (f x) (f y)) :
    ∃ x' y' : X, dist (f x') (f y') ≤ dist x' y' - δ := by
  classical
  obtain ⟨x, y, hxy⟩ := hexp
  by_cases hδ_nonpos : δ ≤ 0
  · exact ⟨x, x, by simp; linarith⟩
  push Not at hδ_nonpos
  by_contra! hcontr
  have hN_nonneg : (0 : ℝ) ≤ (maxSepCard X (ε / 9) : ℝ) := Nat.cast_nonneg _
  have hsep_pos : 0 < ε / 9 - δ := by
    have h1 := (lt_div_iff₀ (by linarith : 0 < 9 * ((maxSepCard X (ε / 9) : ℝ) + 1))).mp hδ2
    nlinarith
  obtain ⟨A, hAne, hAcard, hAsep, hAsum⟩ :=
    exists_finset_isSeparatedBy_gt_sub x (by linarith : 0 < ε / 18 - ν) (hs2.trans_le hs1)
  have hmax := maximal_isSeparatedBy_image_of_almost_noncontractive hX hY hε hδ2 hs1 hcontr
    (by rwa [Set.ncard_coe_finset]) hAsep (by rwa [setPairwiseDistSum_coe_finset])
  have hnet := isOpenBallNet_of_maximal_isSeparatedBy hsep_pos hmax
  obtain ⟨_, ⟨a₁, ha₁, rfl⟩, hfa₁⟩ := hnet (f x)
  obtain ⟨_, ⟨a₂, ha₂, rfl⟩, hfa₂⟩ := hnet (f y)
  have hxa₁ : dist x a₁ < ε / 9 := by linarith [hcontr x a₁]
  have hya₂ : dist y a₂ < ε / 9 := by linarith [hcontr y a₂]
  have ha_ne : a₁ ≠ a₂ := by
    rintro rfl
    have htri := dist_triangle (f x) (f a₁) (f y)
    rw [dist_comm (f a₁) (f y)] at htri; linarith [dist_nonneg (x := x) (y := y)]
  have hpair : dist a₁ a₂ < dist (f a₁) (f a₂) - (5 * ε / 9 + 2 * δ) := by
    have ht1 := dist_triangle4 a₁ x y a₂
    have ht2 := dist_triangle4 (f x) (f a₁) (f a₂) (f y)
    rw [dist_comm a₁ x] at ht1; rw [dist_comm (f a₂) (f y)] at ht2; linarith
  have hlt := finsetPairwiseDistSum_lt_of_pair_lt_of_forall_le_add (A := A) (f := f)
    (c := 5 * ε / 9 + 2 * δ) (δ := δ) ha₁ ha₂ ha_ne hpair (fun a _ b _ ↦ by linarith [hcontr a b])
  have hf_inj : Set.InjOn f (A : Set X) := fun u hu v hv hfu ↦ by
    by_contra hne
    have h2 := hcontr u v; simp only [hfu, dist_self] at h2; linarith [hAsep hu hv hne]
  rw [← finsetPairwiseDistSum_image_eq_of_injOn hf_inj] at hlt
  have hn_ge : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hAcard
  have hn_le : (A.card : ℝ) ≤ (maxSepCard X (ε / 9) : ℝ) := by
    exact_mod_cast card_le_maxSepCard hX (by linarith) hAsep
  have hquad : ((A.card : ℝ) * ((A.card : ℝ) - 1) - 6) * δ < ε := by
    have hq_le : (A.card : ℝ) * ((A.card : ℝ) - 1) ≤
        (maxSepCard X (ε / 9) : ℝ) * ((maxSepCard X (ε / 9) : ℝ) - 1) := by nlinarith
    exact (by nlinarith : ((A.card : ℝ) * ((A.card : ℝ) - 1) - 6) * δ ≤
      δ * ((maxSepCard X (ε / 9) : ℝ) * ((maxSepCard X (ε / 9) : ℝ) - 1) - 6)).trans_lt hδ1
  have hfAsep : Metric.IsSeparatedBy (ε / 9 - δ) ((A.image f : Finset Y) : Set Y) := by
    simpa [Finset.coe_image] using hmax.prop
  linarith [finsetPairwiseDistSum_le_sepDistSup hY hsep_pos (hAne.image f) hfAsep]

/-- Divided-form quantitative balance when `4 ≤ maxSepCard X (ε / 9)`. -/
theorem exists_dist_le_sub_of_sepDistSup_ge_of_four_le_maxSepCard {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (hX : TotallyBounded (Set.univ : Set X))
    (hY : TotallyBounded (Set.univ : Set Y)) {ε δ ν : ℝ} (hε : 0 < ε)
    (hN4 : 4 ≤ maxSepCard X (ε / 9))
    (hδ : δ < min
      (ε / ((maxSepCard X (ε / 9) : ℝ) * ((maxSepCard X (ε / 9) : ℝ) - 1) - 6))
      (ε / (9 * ((maxSepCard X (ε / 9) : ℝ) + 1))))
    (hν : ν < ε / 18)
    (hs1 : sepDistSup Y (ε / 9 - δ) - ν ≤ sepDistSup X (ε / 9))
    (hs2 : 0 < sepDistSup Y (ε / 9 - δ) - ν)
    {f : X → Y} (hexp : ∃ x y : X, dist x y + ε ≤ dist (f x) (f y)) :
    ∃ x' y' : X, dist (f x') (f y') ≤ dist x' y' - δ := by
  have hNreal : (4 : ℝ) ≤ (maxSepCard X (ε / 9) : ℝ) := by exact_mod_cast hN4
  have hden_pos : 0 < (maxSepCard X (ε / 9) : ℝ) * ((maxSepCard X (ε / 9) : ℝ) - 1) - 6 := by
    nlinarith
  exact exists_dist_le_sub_of_sepDistSup_ge hX hY hε
    ((lt_div_iff₀ hden_pos).mp (hδ.trans_le (min_le_left _ _)))
    (hδ.trans_le (min_le_right _ _)) hν hs1 hs2 hexp

/-- If `X` and `Y` are totally bounded metric spaces satisfying `sepDistSup Y δ ≤ sepDistSup X δ`
for every `δ > 0`, then `(X, Y)` is uniformly strongly plastic. -/
theorem isUniformlyStronglyPlasticPair_of_sepDistSup_ge {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (hX : TotallyBounded (Set.univ : Set X))
    (hY : TotallyBounded (Set.univ : Set Y))
    (hs : ∀ δ > 0, sepDistSup Y δ ≤ sepDistSup X δ) :
    Metric.IsUniformlyStronglyPlasticPair X Y := by
  rw [Metric.isUniformlyStronglyPlasticPair_iff]
  intro ε hε
  by_cases hdiam : Metric.diam (Set.univ : Set Y) ≤ ε
  · have htop : Metric.strongPlasticityModulus X Y ε = ⊤ :=
      Metric.strongPlasticityModulus_eq_top_of_forall_le fun f x y ↦ by
        have hfy := Metric.dist_le_diam_of_mem hY.isBounded (mem_univ (f x)) (mem_univ (f y))
        linarith [dist_nonneg (x := x) (y := y)]
    simp [htop]
  · push Not at hdiam
    let g : Set.Ioi (0 : ℝ) → ℝ := fun t ↦ sepDistSup Y t.1
    have hcount_disc :
        (Subtype.val '' {t : Set.Ioi (0 : ℝ) | ¬ ContinuousAt g t}).Countable :=
      (antitoneOn_sepDistSup hY).countable_not_continuousAt.image Subtype.val
    have huncount_Ioo : ¬ (Set.Ioo (0 : ℝ) (ε / 9)).Countable := fun hc ↦
      (by linarith : ¬ ε / 9 ≤ 0) (Cardinal.Real.Ioo_countable_iff.mp hc)
    have hex_cont : ∃ t₀_val ∈ Set.Ioo (0 : ℝ) (ε / 9),
        t₀_val ∉ Subtype.val '' {t : Set.Ioi (0 : ℝ) | ¬ ContinuousAt g t} := by
      by_contra! hsub; exact huncount_Ioo (hcount_disc.mono hsub)
    obtain ⟨t₀_val, ⟨ht₀_pos, ht₀_lt⟩, ht₀_not⟩ := hex_cont
    let t₀ : Set.Ioi (0 : ℝ) := ⟨t₀_val, ht₀_pos⟩
    have hcont : ContinuousAt g t₀ := by by_contra hnc; exact ht₀_not ⟨t₀, hnc, rfl⟩
    let ε₀ : ℝ := 9 * t₀_val
    have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith
    have hε₀_lt : ε₀ < ε := by dsimp [ε₀]; linarith
    have hε₀_div : ε₀ / 9 = t₀_val := by dsimp [ε₀]; ring
    obtain ⟨Δ, hΔ_pos, hΔ⟩ := Metric.continuousAt_iff.mp hcont (ε₀ / 18) (by linarith)
    let N : ℝ := (maxSepCard X (ε₀ / 9) : ℝ)
    have hN_nonneg : 0 ≤ N := Nat.cast_nonneg _
    let M : ℝ := max (N * (N - 1) - 6) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ₀ : ℝ := min (min (Δ / 2) (t₀_val / 2)) (min (ε₀ / (2 * M)) (ε₀ / (18 * (N + 1))))
    have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (half_pos hΔ_pos) (half_pos ht₀_pos))
      (lt_min (div_pos hε₀_pos (by linarith)) (div_pos hε₀_pos (by linarith)))
    have hδ₀_Δ : δ₀ < Δ :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hΔ_pos)
    have hδ₀_t : δ₀ ≤ t₀_val / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ₀_M : δ₀ ≤ ε₀ / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
    have hδ₀_N : δ₀ ≤ ε₀ / (18 * (N + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    let s₀ : Set.Ioi (0 : ℝ) := ⟨ε₀ / 9 - δ₀, Set.mem_Ioi.mpr (by linarith)⟩
    have hs₀_dist : dist s₀ t₀ < Δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(ε₀ / 9 - δ₀) - t₀_val| < Δ
      rw [hε₀_div, show t₀_val - δ₀ - t₀_val = -δ₀ by ring, abs_neg, abs_of_pos hδ₀_pos]
      exact hδ₀_Δ
    have hν_abs : |sepDistSup Y (ε₀ / 9 - δ₀) - sepDistSup Y (ε₀ / 9)| < ε₀ / 18 := by
      simpa [g, t₀, s₀, Real.dist_eq, hε₀_div] using hΔ hs₀_dist
    let ν₀ : ℝ := sepDistSup Y (ε₀ / 9 - δ₀) - sepDistSup Y (ε₀ / 9)
    have hν₀_lt : ν₀ < ε₀ / 18 := (le_abs_self ν₀).trans_lt hν_abs
    have hs1 : sepDistSup Y (ε₀ / 9 - δ₀) - ν₀ ≤ sepDistSup X (ε₀ / 9) := by
      dsimp [ν₀]; linarith [hs (ε₀ / 9) (by linarith)]
    have hs2 : 0 < sepDistSup Y (ε₀ / 9 - δ₀) - ν₀ := by
      dsimp [ν₀]; linarith [diam_le_sepDistSup_of_lt_diam hY (δ := ε₀ / 9) (by linarith)
        (by linarith)]
    have hδ1 : δ₀ * (N * (N - 1) - 6) < ε₀ := by
      have h2 : δ₀ * (N * (N - 1) - 6) ≤ δ₀ * M :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hδ₀_pos.le
      linarith [(le_div_iff₀ (by linarith : 0 < 2 * M)).mp hδ₀_M]
    have hδ2 : δ₀ < ε₀ / (9 * (N + 1)) :=
      hδ₀_N.trans_lt (div_lt_div_of_pos_left hε₀_pos (by linarith) (by linarith))
    rw [Metric.strongPlasticityModulus_pos_iff]
    refine ⟨δ₀ / 2, half_pos hδ₀_pos,
      Metric.isAdmissibleStrongPlasticityDefect_iff.mpr
        ⟨(half_pos hδ₀_pos).le, fun f ⟨x, y, h⟩ ↦ ?_⟩⟩
    obtain ⟨x', y', hle⟩ := exists_dist_le_sub_of_sepDistSup_ge hX hY hε₀_pos hδ1 hδ2 hν₀_lt hs1
      hs2 ⟨x, y, by linarith⟩
    exact ⟨x', y', by linarith⟩

/-- Every totally bounded metric space is uniformly strongly plastic. -/
theorem isUniformlyStronglyPlasticSpace_of_totallyBounded {X : Type*} [MetricSpace X]
    (hX : TotallyBounded (Set.univ : Set X)) : Metric.IsUniformlyStronglyPlasticSpace X :=
  Metric.isUniformlyStronglyPlasticSpace_iff_isUniformlyStronglyPlasticPair.mpr
    (isUniformlyStronglyPlasticPair_of_sepDistSup_ge hX hX fun _ _ ↦ le_rfl)

/-- Any isometric embedding `ι : X → Y` from a metric space `X` into a totally bounded space `Y`
satisfies `sepDistSup X δ ≤ sepDistSup Y δ` for every `δ > 0`. -/
theorem sepDistSup_le_of_isometry {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    (hY : TotallyBounded (Set.univ : Set Y)) {ι : X → Y} (hι : Isometry ι) {δ : ℝ} (hδ : 0 < δ) :
    sepDistSup X δ ≤ sepDistSup Y δ := by
  classical
  let SX := {r : ℝ | ∃ B : Finset X, B.Nonempty ∧ Metric.IsSeparatedBy δ (B : Set X) ∧
    r = finsetPairwiseDistSum B}
  by_cases hne : SX.Nonempty
  · refine csSup_le hne fun _ ⟨B, hBne, hBsep, hr⟩ ↦ ?_
    have hfsep : Metric.IsSeparatedBy δ ((B.image ι : Finset Y) : Set Y) := by
      rw [Finset.coe_image]
      rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne'
      rw [hι.dist_eq]; exact hBsep ha₁ ha₂ fun h ↦ hne' (congrArg ι h)
    have hsum : finsetPairwiseDistSum (B.image ι) = finsetPairwiseDistSum B := by
      rw [finsetPairwiseDistSum_image_eq_of_injOn hι.injective.injOn, finsetPairwiseDistSum_def]
      congr 1
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hι.dist_eq a b
    rw [hr, ← hsum]; exact finsetPairwiseDistSum_le_sepDistSup hY hδ (hBne.image ι) hfsep
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change sSup SX ≤ sepDistSup Y δ
    rw [hne, Real.sSup_empty]; exact sepDistSup_nonneg Y δ

/-- Non-vacuity witness on infinite totally bounded metric spaces: `X = [0, 2]` and `Y = [0, 1]`
are both infinite and totally bounded, satisfy `sepDistSup [0, 1] δ ≤ sepDistSup [0, 2] δ` for
every `δ > 0`, and form a uniformly strongly plastic pair. -/
theorem infinite_witness_isUniformlyStronglyPlasticPair_Icc :
    Infinite (Set.Icc (0 : ℝ) 2) ∧
      Infinite (Set.Icc (0 : ℝ) 1) ∧
      TotallyBounded (Set.univ : Set (Set.Icc (0 : ℝ) 2)) ∧
      TotallyBounded (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ∧
      (∀ δ > 0, sepDistSup (Set.Icc (0 : ℝ) 1) δ ≤ sepDistSup (Set.Icc (0 : ℝ) 2) δ) ∧
      Metric.IsUniformlyStronglyPlasticPair (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 1) := by
  have hTB2 : TotallyBounded (Set.univ : Set (Set.Icc (0 : ℝ) 2)) :=
    (isCompact_iff_isCompact_univ.mp isCompact_Icc).totallyBounded
  have hTB1 : TotallyBounded (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
    (isCompact_iff_isCompact_univ.mp isCompact_Icc).totallyBounded
  let ι : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 2 :=
    fun x ↦ ⟨x.1, x.2.1, x.2.2.trans (by norm_num)⟩
  have hι_iso : Isometry ι := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hInf1 : Infinite (Set.Icc (0 : ℝ) 1) :=
    Set.infinite_coe_iff.mpr <|
      Set.Infinite.mono (s := Set.Ioo (0 : ℝ) 1) Ioo_subset_Icc_self fun hfin ↦
        (by norm_num : ¬ (1 : ℝ) ≤ 0) (Cardinal.Real.Ioo_countable_iff.mp hfin.countable)
  have hInf2 : Infinite (Set.Icc (0 : ℝ) 2) :=
    @Infinite.of_injective _ _ hInf1 ι hι_iso.injective
  have hs : ∀ δ > 0, sepDistSup (Set.Icc (0 : ℝ) 1) δ ≤ sepDistSup (Set.Icc (0 : ℝ) 2) δ :=
    fun _ hδ ↦ sepDistSup_le_of_isometry hTB2 hι_iso hδ
  exact ⟨hInf2, hInf1, hTB2, hTB1, hs,
    isUniformlyStronglyPlasticPair_of_sepDistSup_ge hTB2 hTB1 hs⟩

end SeparatedSubsets

end Papers.arxiv_2301_06589
