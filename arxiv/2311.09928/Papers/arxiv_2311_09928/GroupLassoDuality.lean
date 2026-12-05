module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09928.Defs
public import PaperLib.Optimization.GameTheory.VariationalInequality

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Group-Lasso Convex Duality and Precertificate Convergence

Convex duality, primal KKT optimality conditions, existence of primal minimizers, minimal-norm
characterization of the dual precertificate `p_0`, and strong convergence `p_λ → p_0` as `λ → 0⁺`
for the general group-Lasso problem over an arbitrary real Hilbert space `H`.

## Main declarations

- `dualSolution`, `isDualMaximizer_dualSolution`, `isDualMaximizer_iff_eq_dualSolution`,
  `eq_dualSolution_of_isDualMaximizer`, `norm_dualSolution_sub_le`: unique dual solution as the
  Hilbert projection of `λ⁻¹ y` onto `dualFeasibleSet Γ` and its `1/λ`-Lipschitz stability.
- `IsGroupLassoSubgrad`, `isGroupLassoMinimizer_iff_kkt`, `exists_isGroupLassoMinimizer`,
  `dualSolution_eq_of_isGroupLassoMinimizer`: primal KKT subgradient characterization, existence
  of primal minimizers by coercivity on finite-dimensional `GroupSpace n`, and primal-dual link
  `p_λ = λ⁻¹ (y - Γ z)`.
- `preCertificate_mem_dualFeasibleSet`, `isGroupLassoMinimizer_zero_of_satisfiesIC`,
  `preCertificate_minimal_norm`, `preCertificate_minimal_norm_of_dualFeasible`,
  `tendsto_dualSolution_nhdsWithin_zero`: minimal-norm dual characterization of `p_0` and strong
  norm convergence `p_λ → p_0` as `λ → 0⁺`.

## Source correspondence

- `arXiv:2311.09928`, Section 3 (`sections/sparsitency-group-lasso.tex`): Remark 1
  (`eq:c-BP-unconstr-dual`, `eq:mnc`, `eq:mnc2`).
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace

public section

variable {ι : Type*} {n : ι → ℕ}

/-! ### Dual Problem and Hilbert Projection -/

section DualSolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The unique dual solution `p_λ(y)` to the group-Lasso dual problem, realized as the Hilbert
projection of `λ⁻¹ y` onto `dualFeasibleSet Γ`. -/
noncomputable def dualSolution (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) (lam : ℝ) : H :=
  GameTheory.hilbertProjection (dualFeasibleSet Γ) (nonempty_dualFeasibleSet Γ)
    (isComplete_dualFeasibleSet Γ) (convex_dualFeasibleSet Γ) (lam⁻¹ • y)

lemma dualSolution_def (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (y : H) (lam : ℝ) :
    dualSolution Γ y lam =
      GameTheory.hilbertProjection (dualFeasibleSet Γ) (nonempty_dualFeasibleSet Γ)
        (isComplete_dualFeasibleSet Γ) (convex_dualFeasibleSet Γ) (lam⁻¹ • y) := by
  rfl

/-- `dualSolution Γ y lam` belongs to `dualFeasibleSet Γ`. -/
theorem dualSolution_mem_dualFeasibleSet (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) (lam : ℝ) : dualSolution Γ y lam ∈ dualFeasibleSet Γ :=
  GameTheory.hilbertProjection_mem (dualFeasibleSet Γ) (nonempty_dualFeasibleSet Γ)
    (isComplete_dualFeasibleSet Γ) (convex_dualFeasibleSet Γ) (lam⁻¹ • y)

omit [CompleteSpace H] in
private lemma dualObj_sub_eq (y : H) {lam : ℝ} (hlam : lam ≠ 0) (p q : H) :
    dualObj y lam q - dualObj y lam p =
      lam * ⟪lam⁻¹ • y - p, q - p⟫ - (lam / 2) * ‖q - p‖ ^ 2 := by
  have hnorm : ‖q‖ ^ 2 - ‖p‖ ^ 2 = ‖q - p‖ ^ 2 + 2 * ⟪p, q - p⟫ := by
    have hq : q = (q - p) + p := by abel
    conv_lhs => rw [hq, norm_add_sq_real]
    rw [real_inner_comm (q - p) p]
    ring
  rw [dualObj_def, dualObj_def, inner_sub_left, inner_smul_left, conj_trivial]
  have h1 : lam * (lam⁻¹ * ⟪y, q - p⟫ - ⟪p, q - p⟫) =
      ⟪y, q⟫ - ⟪y, p⟫ - lam * ⟪p, q - p⟫ := by
    rw [inner_sub_right]
    field_simp [hlam]
  rw [h1]
  linear_combination -(lam / 2) * hnorm

/-- `p` maximizes the dual group-Lasso objective over `dualFeasibleSet Γ` if and only if
`p = dualSolution Γ y lam`. -/
theorem isDualMaximizer_iff_eq_dualSolution (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) {lam : ℝ} (hlam : 0 < lam) {p : H} :
    IsDualMaximizer Γ y lam p ↔ p = dualSolution Γ y lam := by
  rw [isDualMaximizer_iff, dualSolution_def, GameTheory.eq_hilbertProjection_iff]
  constructor
  · rintro ⟨hp, hmax⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    set c : ℝ := ⟪lam⁻¹ • y - p, q - p⟫
    set t : ℝ := min 1 (c / (‖q - p‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hlt (by positivity))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ c / (‖q - p‖ ^ 2 + 1) := min_le_right _ _
    set qt : H := (1 - t) • p + t • q
    have hqt_mem : qt ∈ dualFeasibleSet Γ :=
      convex_dualFeasibleSet Γ hp hq (by linarith) (le_of_lt ht_pos) (by ring)
    have hqt_sub : qt - p = t • (q - p) := by
      simp only [qt, sub_smul, one_smul, smul_sub]
      abel
    have hdiff : dualObj y lam qt - dualObj y lam p ≤ 0 := sub_nonpos.mpr (hmax qt hqt_mem)
    rw [dualObj_sub_eq y (ne_of_gt hlam) p qt, hqt_sub, inner_smul_right, norm_smul,
      Real.norm_of_nonneg (le_of_lt ht_pos)] at hdiff
    have hbound : t * ‖q - p‖ ^ 2 ≤ c := by
      have hpos : 0 < ‖q - p‖ ^ 2 + 1 := by positivity
      have hmul : t * (‖q - p‖ ^ 2 + 1) ≤ c := (le_div_iff₀ hpos).mp ht_le_div
      nlinarith
    have hstrict : 0 < lam * (t * c) - (lam / 2) * (t * ‖q - p‖) ^ 2 := by
      have hsq : (t * ‖q - p‖) ^ 2 = t * (t * ‖q - p‖ ^ 2) := by ring
      rw [hsq]
      nlinarith [mul_pos hlam ht_pos]
    linarith
  · rintro ⟨hp, hproj⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    have hsub := dualObj_sub_eq y (ne_of_gt hlam) p q
    have hle1 : lam * ⟪lam⁻¹ • y - p, q - p⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam) (hproj q hq)
    have hle2 : 0 ≤ (lam / 2) * ‖q - p‖ ^ 2 := by positivity
    linarith

/-- For `0 < lam`, `dualSolution Γ y lam` maximizes the dual objective over
`dualFeasibleSet Γ`. -/
theorem isDualMaximizer_dualSolution (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) {lam : ℝ} (hlam : 0 < lam) : IsDualMaximizer Γ y lam (dualSolution Γ y lam) :=
  (isDualMaximizer_iff_eq_dualSolution Γ y hlam).mpr rfl

/-- Uniqueness of the dual maximizer: every dual maximizer equals `dualSolution Γ y lam`. -/
theorem eq_dualSolution_of_isDualMaximizer (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) {lam : ℝ} (hlam : 0 < lam) {p : H} (hp : IsDualMaximizer Γ y lam p) :
    p = dualSolution Γ y lam :=
  (isDualMaximizer_iff_eq_dualSolution Γ y hlam).mp hp

/-- The dual solution map `y ↦ dualSolution Γ y lam` is `1/λ`-Lipschitz. -/
theorem norm_dualSolution_sub_le (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y₁ y₂ : H) {lam : ℝ} (hlam : 0 < lam) :
    ‖dualSolution Γ y₁ lam - dualSolution Γ y₂ lam‖ ≤ ‖y₁ - y₂‖ / lam := by
  have hlip :=
    (GameTheory.lipschitzWith_one_hilbertProjection (dualFeasibleSet Γ)
      (nonempty_dualFeasibleSet Γ) (isComplete_dualFeasibleSet Γ)
      (convex_dualFeasibleSet Γ)).dist_le_mul (lam⁻¹ • y₁) (lam⁻¹ • y₂)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlam)), inv_mul_eq_div] at hlip
  exact hlip

end DualSolution

/-! ### Primal KKT Conditions, Existence, and Primal-Dual Relation -/

section PrimalKKT

/-- Subgradient membership `η ∈ ∂‖z‖_{1,2}` for the group `ℓ_{1,2}` norm. -/
def IsGroupLassoSubgrad (z η : GroupSpace n) : Prop :=
  (∀ i : ι, z i ≠ 0 → η i = groupSign z i) ∧ ∀ i : ι, ‖η i‖ ≤ 1

lemma isGroupLassoSubgrad_iff (z η : GroupSpace n) :
    IsGroupLassoSubgrad z η ↔
      (∀ i : ι, z i ≠ 0 → η i = groupSign z i) ∧ ∀ i : ι, ‖η i‖ ≤ 1 := by
  rfl

/-- Every block of `groupSign z` has Euclidean norm at most `1`. -/
theorem norm_groupSign_apply_le (z : GroupSpace n) (i : ι) : ‖groupSign z i‖ ≤ 1 := by
  by_cases hzi : z i = 0
  · simp [groupSign_apply, hzi]
  · rw [norm_groupSign_apply hzi]

/-- A vector `b` with `‖b‖ ≤ 1` attaining `⟪a, b⟫ = ‖a‖` for `a ≠ 0` equals `‖a‖⁻¹ • a`. -/
theorem eq_groupSign_of_inner_eq_norm {m : ℕ} {a b : EuclideanSpace ℝ (Fin m)}
    (ha : a ≠ 0) (hb : ‖b‖ ≤ 1) (hinner : ⟪a, b⟫ = ‖a‖) : b = (‖a‖)⁻¹ • a := by
  have hsq : ‖b - (‖a‖)⁻¹ • a‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm a b, hinner, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a))]
    have ha_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have h1 : (‖a‖)⁻¹ * ‖a‖ = 1 := inv_mul_cancel₀ ha_ne
    rw [h1]
    nlinarith [norm_nonneg b]
  have hzero : ‖b - (‖a‖)⁻¹ • a‖ = 0 := by nlinarith [norm_nonneg (b - (‖a‖)⁻¹ • a)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma inner_groupSign_self {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) :
    ⟪(‖a‖)⁻¹ • a, a⟫ = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, sq]
    field_simp [norm_ne_zero_iff.mpr ha]

private lemma norm_block_add_smul_sub_le {m : ℕ} {a v : EuclideanSpace ℝ (Fin m)} (ha : a ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht_small : 2 * t * |⟪a, v⟫| ≤ ‖a‖ ^ 2) :
    ‖a + t • v‖ - ‖a‖ ≤ t * (⟪a, v⟫ / ‖a‖) + t ^ 2 * ‖v‖ ^ 2 / (2 * ‖a‖) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set u : ℝ := 2 * t * ⟪a, v⟫ + t ^ 2 * ‖v‖ ^ 2
  have hu_nonneg : 0 ≤ ‖a‖ + u / (2 * ‖a‖) := by
    have h1 : -(‖a‖ ^ 2) ≤ 2 * t * ⟪a, v⟫ := by
      have habs : |2 * t * ⟪a, v⟫| ≤ ‖a‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ht]
        exact ht_small
      exact neg_le_of_abs_le habs
    have h2 : 0 ≤ 2 * ‖a‖ ^ 2 + u := by
      have hsq : 0 ≤ t ^ 2 * ‖v‖ ^ 2 := by positivity
      nlinarith [sq_nonneg ‖a‖]
    have h3 : ‖a‖ + u / (2 * ‖a‖) = (2 * ‖a‖ ^ 2 + u) / (2 * ‖a‖) := by
      field_simp [ne_of_gt ha_pos]
    rw [h3]
    exact div_nonneg h2 (by positivity)
  have hsq_le : ‖a + t • v‖ ^ 2 ≤ (‖a‖ + u / (2 * ‖a‖)) ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
    have hexp : (‖a‖ + u / (2 * ‖a‖)) ^ 2 = ‖a‖ ^ 2 + u + (u / (2 * ‖a‖)) ^ 2 := by
      field_simp [ne_of_gt ha_pos]
      ring
    rw [hexp]
    have hnonneg : 0 ≤ (u / (2 * ‖a‖)) ^ 2 := sq_nonneg _
    simp only [u]
    nlinarith [mul_pow t ‖v‖ 2]
  have hnorm_le : ‖a + t • v‖ ≤ ‖a‖ + u / (2 * ‖a‖) :=
    le_of_sq_le_sq hsq_le hu_nonneg
  have hrhs : u / (2 * ‖a‖) = t * (⟪a, v⟫ / ‖a‖) + t ^ 2 * ‖v‖ ^ 2 / (2 * ‖a‖) := by
    simp only [u]
    field_simp [ne_of_gt ha_pos]
  linarith

variable [Fintype ι]

/-- The Euclidean norm on `GroupSpace n` is bounded above by the group `ℓ_{1,2}` norm. -/
theorem norm_le_groupNorm12 (z : GroupSpace n) : ‖z‖ ≤ groupNorm12 z := by
  have hsq : ‖z‖ ^ 2 ≤ (groupNorm12 z) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, groupNorm12_def]
    calc
      ∑ i : ι, ⟪z i, z i⟫ = ∑ i : ι, ‖z i‖ * ‖z i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_self_eq_norm_sq, sq]
      _ ≤ ∑ i : ι, ‖z i‖ * (∑ j : ι, ‖z j‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        gcongr
        exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (z j)) (Finset.mem_univ i)
      _ = (∑ i : ι, ‖z i‖) ^ 2 := by
        rw [← Finset.sum_mul, sq]
  exact le_of_sq_le_sq hsq (groupNorm12_nonneg z)

/-- The group `ℓ_{1,2}` norm is continuous on `GroupSpace n`. -/
theorem continuous_groupNorm12 : Continuous (groupNorm12 (n := n)) := by
  have h : (groupNorm12 (n := n)) = fun z ↦ ∑ i : ι, ‖groupProj n i z‖ := by
    funext z
    rw [groupNorm12_def]
    simp only [groupProj_apply]
  rw [h]
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
  · simpa using (continuous_const : Continuous (fun _ : GroupSpace n ↦ (0 : ℝ)))
  · intro a s has hs
    have hins : (fun z : GroupSpace n ↦ ∑ i ∈ insert a s, ‖groupProj n i z‖) =
        fun z ↦ ‖groupProj n a z‖ + ∑ i ∈ s, ‖groupProj n i z‖ := by
      funext z
      exact Finset.sum_insert has
    rw [hins]
    exact ((groupProj n a).continuous.norm).add hs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For every `lam > 0` and `y : H`, the group-Lasso problem admits a global minimizer. -/
theorem exists_isGroupLassoMinimizer (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) {lam : ℝ} (hlam : 0 < lam) :
    ∃ z : GroupSpace n, IsGroupLassoMinimizer Γ y lam z := by
  set f : GroupSpace n → ℝ := groupLassoObj Γ y lam
  have hf_cont : Continuous f := by
    have h : f = fun z ↦ lam * groupNorm12 z + (1 / 2 : ℝ) * ‖groupOp Γ z - y‖ ^ 2 := by
      funext z
      exact groupLassoObj_def Γ y lam z
    rw [h]
    exact (continuous_const.mul continuous_groupNorm12).add
      (continuous_const.mul (((groupOp Γ).continuous.sub continuous_const).norm.pow 2))
  set R : ℝ := f 0 / lam + 1
  have hR_nonneg : 0 ≤ R := by
    have hf0 : 0 ≤ f 0 := by
      simp only [f, groupLassoObj_def, groupNorm12_zero, mul_zero, zero_add]
      positivity
    have : 0 ≤ f 0 / lam := div_nonneg hf0 (le_of_lt hlam)
    linarith
  have hcomp : IsCompact (Metric.closedBall (0 : GroupSpace n) R) := isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : GroupSpace n) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨z, hz_mem, hz_min⟩ := hcomp.exists_isMinOn hne hf_cont.continuousOn
  refine ⟨z, (isGroupLassoMinimizer_iff Γ y lam z).mpr fun z' ↦ ?_⟩
  by_cases hball : z' ∈ Metric.closedBall (0 : GroupSpace n) R
  · exact hz_min hball
  · have hgt : R < ‖z'‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have hf0_le : f 0 ≤ f z' := by
      have h1 : lam * R < lam * ‖z'‖ := mul_lt_mul_of_pos_left hgt hlam
      have h2 : lam * ‖z'‖ ≤ lam * groupNorm12 z' :=
        mul_le_mul_of_nonneg_left (norm_le_groupNorm12 z') (le_of_lt hlam)
      have h3 : lam * groupNorm12 z' ≤ f z' := by
        simp only [f, groupLassoObj_def]
        linarith [sq_nonneg ‖groupOp Γ z' - y‖]
      have h4 : lam * R = f 0 + lam := by
        simp only [R]
        field_simp [ne_of_gt hlam]
      linarith
    exact le_trans (hz_min (Metric.mem_closedBall_self hR_nonneg)) hf0_le

variable [CompleteSpace H]

/-- First-order KKT characterization of group-Lasso minimizers: for `0 < lam`, `z` minimizes
`groupLassoObj Γ y lam` if and only if `Γ^*(λ⁻¹(y - Γ z)) ∈ ∂‖z‖_{1,2}`. -/
theorem isGroupLassoMinimizer_iff_kkt (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (y : H) {lam : ℝ} (hlam : 0 < lam) (z : GroupSpace n) :
    IsGroupLassoMinimizer Γ y lam z ↔
      IsGroupLassoSubgrad z ((groupOp Γ).adjoint (lam⁻¹ • (y - groupOp Γ z))) := by
  classical
  set η : GroupSpace n := (groupOp Γ).adjoint (lam⁻¹ • (y - groupOp Γ z))
  constructor
  · intro hz
    have hpert : ∀ (i : ι) (v : EuclideanSpace ℝ (Fin (n i))) {t : ℝ}, 0 < t →
        lam * ⟪η i, v⟫ ≤
          lam * ((‖z i + t • v‖ - ‖z i‖) / t) + (t / 2) * ‖Γ i v‖ ^ 2 := by
      intro i v t ht
      let w : GroupSpace n := WithLp.toLp 2 (fun j ↦ if h : j = i then h ▸ v else 0)
      have hGw : groupOp Γ w = Γ i v := by
        rw [groupOp_apply, Finset.sum_eq_single i]
        · simp [w]
        · intro j _ hji
          simp [w, hji]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hnorm12 : groupNorm12 (z + t • w) - groupNorm12 z = ‖z i + t • v‖ - ‖z i‖ := by
        rw [groupNorm12_def, groupNorm12_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [w]
        · intro j _ hji
          simp [w, hji]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      have hinner : ⟪groupOp Γ z - y, Γ i v⟫ = -(lam * ⟪η i, v⟫) := by
        have h1 : ⟪η i, v⟫ = ⟪(Γ i).adjoint (lam⁻¹ • (y - groupOp Γ z)), v⟫ := by
          rw [show η i = (Γ i).adjoint (lam⁻¹ • (y - groupOp Γ z)) from
            groupOp_adjoint_apply Γ _ i]
        rw [h1, ContinuousLinearMap.adjoint_inner_left, inner_smul_left, conj_trivial,
          show groupOp Γ z - y = -(y - groupOp Γ z) by abel, inner_neg_left]
        field_simp [ne_of_gt hlam]
      have hobj : 0 ≤ groupLassoObj Γ y lam (z + t • w) - groupLassoObj Γ y lam z :=
        sub_nonneg.mpr ((isGroupLassoMinimizer_iff Γ y lam z).mp hz (z + t • w))
      rw [groupLassoObj_def, groupLassoObj_def] at hobj
      have hfit : ‖groupOp Γ (z + t • w) - y‖ ^ 2 - ‖groupOp Γ z - y‖ ^ 2 =
          2 * t * ⟪groupOp Γ z - y, Γ i v⟫ + t ^ 2 * ‖Γ i v‖ ^ 2 := by
        have hrewrite : groupOp Γ (z + t • w) - y = (groupOp Γ z - y) + t • Γ i v := by
          rw [map_add, map_smul, hGw]
          abel
        rw [hrewrite, norm_add_sq_real, inner_smul_right, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht)]
        ring
      have hcomb_eq : lam * (‖z i + t • v‖ - ‖z i‖) - t * (lam * ⟪η i, v⟫) +
          (t ^ 2 / 2) * ‖Γ i v‖ ^ 2 =
          lam * groupNorm12 (z + t • w) + (1 / 2 : ℝ) * ‖groupOp Γ (z + t • w) - y‖ ^ 2 -
            (lam * groupNorm12 z + (1 / 2 : ℝ) * ‖groupOp Γ z - y‖ ^ 2) := by
        linear_combination -lam * hnorm12 - (1 / 2 : ℝ) * hfit - t * hinner
      have hcomb : 0 ≤ lam * (‖z i + t • v‖ - ‖z i‖) - t * (lam * ⟪η i, v⟫) +
          (t ^ 2 / 2) * ‖Γ i v‖ ^ 2 := by
        linarith
      have hdiv : lam * ⟪η i, v⟫ ≤
          (lam * (‖z i + t • v‖ - ‖z i‖) + (t ^ 2 / 2) * ‖Γ i v‖ ^ 2) / t := by
        rw [le_div_iff₀ ht]
        linarith
      have hsimp : (lam * (‖z i + t • v‖ - ‖z i‖) + (t ^ 2 / 2) * ‖Γ i v‖ ^ 2) / t =
          lam * ((‖z i + t • v‖ - ‖z i‖) / t) + (t / 2) * ‖Γ i v‖ ^ 2 := by
        field_simp [ne_of_gt ht]
      linarith
    refine ⟨?_, ?_⟩
    · intro i hzi
      have hle_all : ∀ v : EuclideanSpace ℝ (Fin (n i)), ⟪η i, v⟫ ≤ ⟪groupSign z i, v⟫ := by
        intro v
        have hzi_pos : 0 < ‖z i‖ := norm_pos_iff.mpr hzi
        by_contra hlt
        push Not at hlt
        set d : ℝ := ⟪η i, v⟫ - ⟪groupSign z i, v⟫
        have hd : 0 < d := sub_pos.mpr hlt
        set M : ℝ := lam * ‖v‖ ^ 2 / (2 * ‖z i‖) + (1 / 2 : ℝ) * ‖Γ i v‖ ^ 2 + 1
        have hM : 0 < M := by positivity
        set t : ℝ := min (‖z i‖ ^ 2 / (2 * |⟪z i, v⟫| + 1)) (lam * d / (2 * M))
        have ht : 0 < t := lt_min (div_pos (sq_pos_of_pos hzi_pos) (by positivity))
          (div_pos (mul_pos hlam hd) (by positivity))
        have ht_small : 2 * t * |⟪z i, v⟫| ≤ ‖z i‖ ^ 2 := by
          have ht1 : t ≤ ‖z i‖ ^ 2 / (2 * |⟪z i, v⟫| + 1) := min_le_left _ _
          have hpos : 0 < 2 * |⟪z i, v⟫| + 1 := by positivity
          have hmul : t * (2 * |⟪z i, v⟫| + 1) ≤ ‖z i‖ ^ 2 := (le_div_iff₀ hpos).mp ht1
          nlinarith
        have hstep1 := hpert i v ht
        have hstep2 := norm_block_add_smul_sub_le hzi ht ht_small
        have hstep3 : (‖z i + t • v‖ - ‖z i‖) / t ≤
            ⟪z i, v⟫ / ‖z i‖ + t * ‖v‖ ^ 2 / (2 * ‖z i‖) := by
          rw [div_le_iff₀ ht]
          have : (⟪z i, v⟫ / ‖z i‖ + t * ‖v‖ ^ 2 / (2 * ‖z i‖)) * t =
              t * (⟪z i, v⟫ / ‖z i‖) + t ^ 2 * ‖v‖ ^ 2 / (2 * ‖z i‖) := by ring
          linarith
        have hsign_inner : ⟪groupSign z i, v⟫ = ⟪z i, v⟫ / ‖z i‖ := by
          rw [groupSign_apply, inner_smul_left, conj_trivial, inv_mul_eq_div]
        have hstep4 : lam * d ≤ t * M := by
          have h4a : lam * ⟪η i, v⟫ ≤
              lam * (⟪groupSign z i, v⟫ + t * ‖v‖ ^ 2 / (2 * ‖z i‖)) +
                (t / 2) * ‖Γ i v‖ ^ 2 := by
            rw [hsign_inner]
            nlinarith
          have h4b : lam * (t * ‖v‖ ^ 2 / (2 * ‖z i‖)) + (t / 2) * ‖Γ i v‖ ^ 2 ≤ t * M := by
            have heq : t * M =
                lam * (t * ‖v‖ ^ 2 / (2 * ‖z i‖)) + (t / 2) * ‖Γ i v‖ ^ 2 + t := by
              simp only [M]
              ring
            linarith
          linarith
        have ht2 : t * M ≤ lam * d / 2 := by
          have : t ≤ lam * d / (2 * M) := min_le_right _ _
          have hmul := (le_div_iff₀ (by positivity : 0 < 2 * M)).mp this
          linarith
        linarith [mul_pos hlam hd]
      apply ext_inner_right ℝ
      intro v
      have h1 := hle_all v
      have h2 := hle_all (-v)
      rw [inner_neg_right, inner_neg_right] at h2
      linarith
    · intro i
      have hle_norm : ∀ v : EuclideanSpace ℝ (Fin (n i)), ⟪η i, v⟫ ≤ ‖v‖ := by
        intro v
        by_contra hlt
        push Not at hlt
        set d : ℝ := ⟪η i, v⟫ - ‖v‖
        have hd : 0 < d := sub_pos.mpr hlt
        set t : ℝ := lam * d / (‖Γ i v‖ ^ 2 + 1)
        have ht : 0 < t := div_pos (mul_pos hlam hd) (by positivity)
        have hstep := hpert i v ht
        have htri : (‖z i + t • v‖ - ‖z i‖) / t ≤ ‖v‖ := by
          rw [div_le_iff₀ ht]
          have h1 := norm_add_le (z i) (t • v)
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht)] at h1
          linarith
        have hbound : lam * d ≤ (t / 2) * ‖Γ i v‖ ^ 2 := by nlinarith
        have ht_bound : t * ‖Γ i v‖ ^ 2 ≤ lam * d := by
          have hpos : 0 < ‖Γ i v‖ ^ 2 + 1 := by positivity
          have hmul : t * (‖Γ i v‖ ^ 2 + 1) = lam * d := by
            simp only [t]
            field_simp [ne_of_gt hpos]
          nlinarith
        nlinarith [mul_pos hlam hd]
      have hself := hle_norm (η i)
      rw [real_inner_self_eq_norm_sq] at hself
      by_cases h0 : ‖η i‖ = 0
      · linarith
      · have hpos : 0 < ‖η i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
  · rintro ⟨hsign, hnorm⟩
    rw [isGroupLassoMinimizer_iff]
    intro z'
    have hsubgrad : ⟪η, z' - z⟫ ≤ groupNorm12 z' - groupNorm12 z := by
      rw [PiLp.inner_apply, groupNorm12_def, groupNorm12_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [PiLp.sub_apply, inner_sub_right]
      have h1 : ⟪η i, z' i⟫ ≤ ‖z' i‖ := by
        calc
          ⟪η i, z' i⟫ ≤ ‖η i‖ * ‖z' i‖ := real_inner_le_norm _ _
          _ ≤ 1 * ‖z' i‖ := by gcongr; exact hnorm i
          _ = ‖z' i‖ := one_mul _
      have h2 : ⟪η i, z i⟫ = ‖z i‖ := by
        by_cases hzi : z i = 0
        · simp [hzi]
        · rw [hsign i hzi, groupSign_apply]
          exact inner_groupSign_self (z i)
      linarith
    have hinner_eq : ⟪groupOp Γ z - y, groupOp Γ (z' - z)⟫ = -(lam * ⟪η, z' - z⟫) := by
      simp only [η]
      rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, conj_trivial,
        show groupOp Γ z - y = -(y - groupOp Γ z) by abel, inner_neg_left]
      field_simp [ne_of_gt hlam]
    have hfit : ‖groupOp Γ z - y‖ ^ 2 - 2 * lam * ⟪η, z' - z⟫ ≤ ‖groupOp Γ z' - y‖ ^ 2 := by
      have hrewrite : groupOp Γ z' - y = (groupOp Γ z - y) + groupOp Γ (z' - z) := by
        rw [map_sub]
        abel
      rw [hrewrite, norm_add_sq_real, hinner_eq]
      nlinarith [sq_nonneg ‖groupOp Γ (z' - z)‖]
    rw [groupLassoObj_def, groupLassoObj_def]
    nlinarith

/-- Primal-dual relation: for `0 < lam`, every primal minimizer `z` satisfies
`dualSolution Γ y lam = λ⁻¹ (y - Γ z)`. -/
theorem dualSolution_eq_of_isGroupLassoMinimizer
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (y : H) {lam : ℝ} (hlam : 0 < lam)
    {z : GroupSpace n} (hz : IsGroupLassoMinimizer Γ y lam z) :
    dualSolution Γ y lam = lam⁻¹ • (y - groupOp Γ z) := by
  symm
  set p : H := lam⁻¹ • (y - groupOp Γ z)
  obtain ⟨hsign, hnorm⟩ := (isGroupLassoMinimizer_iff_kkt Γ y hlam z).mp hz
  rw [dualSolution_def, GameTheory.eq_hilbertProjection_iff]
  refine ⟨(mem_dualFeasibleSet Γ p).mpr fun i ↦ ?_, fun q hq ↦ ?_⟩
  · simpa only [groupOp_adjoint_apply] using hnorm i
  · have hsub : lam⁻¹ • y - p = lam⁻¹ • groupOp Γ z := by
      simp only [p, smul_sub]
      abel
    rw [hsub, inner_smul_left, conj_trivial]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hlam)) ?_
    rw [← ContinuousLinearMap.adjoint_inner_right, map_sub, PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [PiLp.sub_apply, groupOp_adjoint_apply, groupOp_adjoint_apply, inner_sub_right]
    have hq_le : ⟪z i, (Γ i).adjoint q⟫ ≤ ‖z i‖ := by
      calc
        ⟪z i, (Γ i).adjoint q⟫ ≤ ‖z i‖ * ‖(Γ i).adjoint q‖ := real_inner_le_norm _ _
        _ ≤ ‖z i‖ * 1 := by gcongr; exact (mem_dualFeasibleSet Γ q).mp hq i
        _ = ‖z i‖ := mul_one _
    have hp_eq : ⟪z i, (Γ i).adjoint p⟫ = ‖z i‖ := by
      by_cases hzi : z i = 0
      · simp [hzi]
      · have hpi : (Γ i).adjoint p = groupSign z i := by
          simpa only [groupOp_adjoint_apply] using hsign i hzi
        rw [hpi, groupSign_apply, real_inner_comm]
        exact inner_groupSign_self (z i)
    linarith

end PrimalKKT

/-! ### Minimal-Norm Precertificate and Strong Convergence as `λ → 0⁺` -/

section PrecertificateAndConvergence

variable [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under `(IC)`, the precertificate `p_0` lies in `dualFeasibleSet Γ`. -/
theorem preCertificate_mem_dualFeasibleSet (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {zStar : GroupSpace n} (hIC : SatisfiesIC Γ I zStar) :
    preCertificate Γ I zStar ∈ dualFeasibleSet Γ := by
  obtain ⟨hIC1, hIC2⟩ := (satisfiesIC_iff Γ I zStar).mp hIC
  rw [mem_dualFeasibleSet]
  intro i
  by_cases hi : i ∈ I
  · rw [hIC1 i hi]
    exact norm_groupSign_apply_le zStar i
  · exact le_of_lt (hIC2 i hi)

private lemma inner_groupOp_le_groupNorm12 (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (z : GroupSpace n) {p : H} (hp : p ∈ dualFeasibleSet Γ) :
    ⟪groupOp Γ z, p⟫ ≤ groupNorm12 z := by
  rw [← ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, groupNorm12_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [groupOp_adjoint_apply]
  calc
    ⟪z i, (Γ i).adjoint p⟫ ≤ ‖z i‖ * ‖(Γ i).adjoint p‖ := real_inner_le_norm _ _
    _ ≤ ‖z i‖ * 1 := by gcongr; exact (mem_dualFeasibleSet Γ p).mp hp i
    _ = ‖z i‖ := mul_one _

/-- Under `(IC)`, the inner product `⟪Γ z^*, p_0⟫` attains `‖z^*‖_{1,2}`. -/
theorem inner_groupOp_preCertificate (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {zStar : GroupSpace n} (hSupp : groupSupport zStar = I)
    (hIC : SatisfiesIC Γ I zStar) :
    ⟪groupOp Γ zStar, preCertificate Γ I zStar⟫ = groupNorm12 zStar := by
  obtain ⟨hIC1, _⟩ := (satisfiesIC_iff Γ I zStar).mp hIC
  rw [← ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, groupNorm12_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [groupOp_adjoint_apply]
  by_cases hzi : zStar i = 0
  · simp [hzi]
  · have hi : i ∈ I := hSupp ▸ mem_groupSupport.mpr hzi
    rw [hIC1 i hi, groupSign_apply, real_inner_comm]
    exact inner_groupSign_self (zStar i)

/-- Under `(IC)`, `zStar` minimizes `groupNorm12` subject to `groupOp Γ z = groupOp Γ zStar`. -/
theorem isGroupLassoMinimizer_zero_of_satisfiesIC
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) (hIC : SatisfiesIC Γ I zStar) {z : GroupSpace n}
    (hz : groupOp Γ z = groupOp Γ zStar) : groupNorm12 zStar ≤ groupNorm12 z := by
  have hp0 := preCertificate_mem_dualFeasibleSet Γ hIC
  calc
    groupNorm12 zStar = ⟪groupOp Γ zStar, preCertificate Γ I zStar⟫ :=
      (inner_groupOp_preCertificate Γ hSupp hIC).symm
    _ = ⟪groupOp Γ z, preCertificate Γ I zStar⟫ := by rw [hz]
    _ ≤ groupNorm12 z := inner_groupOp_le_groupNorm12 Γ z hp0

/-- Minimal-norm characterization of `preCertificate Γ I zStar`: among all `p : H` satisfying
`Γ_i^* p = sign(z^*)_i` for `i ∈ I`, `preCertificate Γ I zStar` uniquely minimizes `‖p‖`. -/
theorem preCertificate_minimal_norm (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {zStar : GroupSpace n} (hIC : SatisfiesIC Γ I zStar) {p : H}
    (hp : ∀ i ∈ I, (Γ i).adjoint p = groupSign zStar i) :
    ‖preCertificate Γ I zStar‖ ≤ ‖p‖ ∧
      (‖p‖ ≤ ‖preCertificate Γ I zStar‖ → p = preCertificate Γ I zStar) := by
  obtain ⟨hIC1, _⟩ := (satisfiesIC_iff Γ I zStar).mp hIC
  set p₀ : H := preCertificate Γ I zStar
  set u : GroupSubspace n I :=
    (gramRestrict Γ I).moorePenrose (gramRestrict_isClosed_range Γ I)
      (groupSignOn (restrictToSupport I zStar))
  have hp₀_eq : p₀ = groupOpRestrict Γ I u := preCertificate_def Γ I zStar
  have hadj : (groupOpRestrict Γ I).adjoint (p - p₀) = 0 := by
    ext i k
    simp only [map_sub, PiLp.sub_apply, groupOpRestrict_adjoint_apply, hp i.1 i.2,
      hIC1 i.1 i.2, sub_self, PiLp.zero_apply]
  have horth : ⟪p₀, p - p₀⟫ = 0 := by
    calc
      ⟪p₀, p - p₀⟫ = ⟪groupOpRestrict Γ I u, p - p₀⟫ := by rw [hp₀_eq]
      _ = ⟪u, (groupOpRestrict Γ I).adjoint (p - p₀)⟫ :=
        (ContinuousLinearMap.adjoint_inner_right (groupOpRestrict Γ I) u (p - p₀)).symm
      _ = 0 := by rw [hadj, inner_zero_right]
  have hpyth : ‖p‖ ^ 2 = ‖p₀‖ ^ 2 + ‖p - p₀‖ ^ 2 := by
    have hdecomp : p = p₀ + (p - p₀) := by abel
    conv_lhs => rw [hdecomp, norm_add_sq_real]
    rw [horth]
    ring
  refine ⟨le_of_sq_le_sq (by linarith [sq_nonneg ‖p - p₀‖]) (norm_nonneg p), fun hle ↦ ?_⟩
  have hle_sq : ‖p‖ ^ 2 ≤ ‖p₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg p) hle 2
  have hsq : ‖p - p₀‖ ^ 2 ≤ 0 := by linarith
  have hzero : ‖p - p₀‖ = 0 := by nlinarith [norm_nonneg (p - p₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Any dual-feasible `p` attaining `⟪Γ z^*, p⟫ = ‖z^*‖_{1,2}` matches `sign(z^*)` on `I` and has
norm at least `‖p_0‖`, with equality only for `p = p_0`. -/
theorem preCertificate_minimal_norm_of_dualFeasible
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) (hIC : SatisfiesIC Γ I zStar) {p : H}
    (hp : p ∈ dualFeasibleSet Γ) (hinner : ⟪groupOp Γ zStar, p⟫ = groupNorm12 zStar) :
    (∀ i ∈ I, (Γ i).adjoint p = groupSign zStar i) ∧ ‖preCertificate Γ I zStar‖ ≤ ‖p‖ ∧
      (‖p‖ ≤ ‖preCertificate Γ I zStar‖ → p = preCertificate Γ I zStar) := by
  have hp' : ∀ i : ι, ‖(Γ i).adjoint p‖ ≤ 1 := (mem_dualFeasibleSet Γ p).mp hp
  have hsum_eq : ∑ i : ι, ⟪zStar i, (Γ i).adjoint p⟫ = ∑ i : ι, ‖zStar i‖ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, groupNorm12_def] at hinner
    simpa [groupOp_adjoint_apply] using hinner
  have hterm_le : ∀ i ∈ (Finset.univ : Finset ι), ⟪zStar i, (Γ i).adjoint p⟫ ≤ ‖zStar i‖ := by
    intro i _
    calc
      ⟪zStar i, (Γ i).adjoint p⟫ ≤ ‖zStar i‖ * ‖(Γ i).adjoint p‖ := real_inner_le_norm _ _
      _ ≤ ‖zStar i‖ * 1 := by gcongr; exact hp' i
      _ = ‖zStar i‖ := mul_one _
  have hterm_eq : ∀ i : ι, ⟪zStar i, (Γ i).adjoint p⟫ = ‖zStar i‖ := fun i ↦
    (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq i (Finset.mem_univ i)
  have hmatch : ∀ i ∈ I, (Γ i).adjoint p = groupSign zStar i := by
    intro i hi
    have hzi : zStar i ≠ 0 := mem_groupSupport.mp (hSupp.symm ▸ hi)
    rw [groupSign_apply]
    exact eq_groupSign_of_inner_eq_norm hzi (hp' i) (hterm_eq i)
  exact ⟨hmatch, preCertificate_minimal_norm Γ hIC hmatch⟩

private lemma dualSolution_mem_range_and_bounds
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) (hIC : SatisfiesIC Γ I zStar) {lam : ℝ} (hlam : 0 < lam) :
    dualSolution Γ (groupOp Γ zStar) lam ∈ (groupOp Γ).range ∧
      ‖dualSolution Γ (groupOp Γ zStar) lam‖ ≤ ‖preCertificate Γ I zStar‖ ∧
      0 ≤ ⟪groupOp Γ zStar, preCertificate Γ I zStar⟫ -
          ⟪groupOp Γ zStar, dualSolution Γ (groupOp Γ zStar) lam⟫ ∧
      ⟪groupOp Γ zStar, preCertificate Γ I zStar⟫ -
          ⟪groupOp Γ zStar, dualSolution Γ (groupOp Γ zStar) lam⟫ ≤
        (lam / 2) * ‖preCertificate Γ I zStar‖ ^ 2 := by
  set yStar : H := groupOp Γ zStar
  set p₀ : H := preCertificate Γ I zStar
  set p : H := dualSolution Γ yStar lam
  obtain ⟨z, hz⟩ := exists_isGroupLassoMinimizer Γ yStar hlam
  have hp_mem_range : p ∈ (groupOp Γ).range := by
    refine ⟨lam⁻¹ • (zStar - z), ?_⟩
    rw [map_smul, map_sub]
    exact (dualSolution_eq_of_isGroupLassoMinimizer Γ yStar hlam hz).symm
  have hp₀_mem : p₀ ∈ dualFeasibleSet Γ := preCertificate_mem_dualFeasibleSet Γ hIC
  have hp_mem : p ∈ dualFeasibleSet Γ := dualSolution_mem_dualFeasibleSet Γ yStar lam
  have hdual_opt : dualObj yStar lam p₀ ≤ dualObj yStar lam p :=
    ((isDualMaximizer_iff Γ yStar lam p).mp
      (isDualMaximizer_dualSolution Γ yStar hlam)).2 p₀ hp₀_mem
  rw [dualObj_def, dualObj_def] at hdual_opt
  have hinner_le : ⟪yStar, p⟫ ≤ ⟪yStar, p₀⟫ := by
    rw [inner_groupOp_preCertificate Γ hSupp hIC]
    exact inner_groupOp_le_groupNorm12 Γ zStar hp_mem
  have hnorm_sq_le : ‖p‖ ^ 2 ≤ ‖p₀‖ ^ 2 := by
    have h1 : (lam / 2) * (‖p‖ ^ 2 - ‖p₀‖ ^ 2) ≤ 0 := by linarith
    have h2 : ‖p‖ ^ 2 - ‖p₀‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 (by positivity)
    linarith
  have hnorm_le : ‖p‖ ≤ ‖p₀‖ := le_of_sq_le_sq hnorm_sq_le (norm_nonneg p₀)
  have hgap : ⟪yStar, p₀⟫ - ⟪yStar, p⟫ ≤ (lam / 2) * ‖p₀‖ ^ 2 := by
    have hnonneg : 0 ≤ (lam / 2) * ‖p‖ ^ 2 := by positivity
    linarith
  exact ⟨hp_mem_range, hnorm_le, sub_nonneg.mpr hinner_le, hgap⟩

/-- Strong norm convergence of the dual solution `p_λ` with noiseless observation `y^* = Γ z^*`
to the minimal-norm precertificate `p_0` as `λ → 0⁺`. -/
theorem tendsto_dualSolution_nhdsWithin_zero
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) (hIC : SatisfiesIC Γ I zStar) :
    Filter.Tendsto (fun lam ↦ dualSolution Γ (groupOp Γ zStar) lam)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (preCertificate Γ I zStar)) := by
  set yStar : H := groupOp Γ zStar
  set p₀ : H := preCertificate Γ I zStar
  rw [Metric.tendsto_nhdsWithin_nhds]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hcontra⟩ := hnot
  have hex : ∀ k : ℕ, ∃ lam : ℝ, 0 < lam ∧ lam < 1 / ((k : ℝ) + 1) ∧
      ε ≤ ‖dualSolution Γ yStar lam - p₀‖ := by
    intro k
    obtain ⟨lam, hlam_pos, hlam_dist, hdist_ge⟩ := hcontra (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨lam, hlam_pos, ?_, by simpa [dist_eq_norm] using hdist_ge⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] at hlam_dist
    exact hlam_dist
  choose lam hlam_pos hlam_lt hdist_ge using hex
  let seq : ℕ → (groupOp Γ).range := fun k ↦
    ⟨dualSolution Γ yStar (lam k),
      (dualSolution_mem_range_and_bounds Γ hSupp hIC (hlam_pos k)).1⟩
  have hseq_mem : ∀ k : ℕ, seq k ∈ Metric.closedBall (0 : (groupOp Γ).range) ‖p₀‖ := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (dualSolution_mem_range_and_bounds Γ hSupp hIC (hlam_pos k)).2.1
  have hcomp : IsCompact (Metric.closedBall (0 : (groupOp Γ).range) ‖p₀‖) :=
    isCompact_closedBall _ _
  obtain ⟨pBar, hpBar_ball, φ, hφ_mono, hφ_tendsto⟩ := hcomp.tendsto_subseq hseq_mem
  have hval_tendsto :
      Filter.Tendsto (fun k ↦ dualSolution Γ yStar (lam (φ k))) Filter.atTop (nhds pBar.1) :=
    (continuous_subtype_val.tendsto pBar).comp hφ_tendsto
  have hpBar_feas : pBar.1 ∈ dualFeasibleSet Γ :=
    (isClosed_dualFeasibleSet Γ).mem_of_tendsto hval_tendsto
      (Filter.Eventually.of_forall fun k ↦ dualSolution_mem_dualFeasibleSet Γ yStar (lam (φ k)))
  have hpBar_norm : ‖pBar.1‖ ≤ ‖p₀‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hpBar_ball
  have hlam_tendsto : Filter.Tendsto (fun k ↦ lam (φ k)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ le_of_lt (hlam_pos (φ k))) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hle : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      exact add_le_add_left (Nat.cast_le.mpr (hφ_mono.id_le k)) 1
    exact le_trans (le_of_lt (hlam_lt (φ k))) (one_div_le_one_div_of_le (by positivity) hle)
  have hinner_tendsto :
      Filter.Tendsto (fun k ↦ ⟪yStar, dualSolution Γ yStar (lam (φ k))⟫)
        Filter.atTop (nhds ⟪yStar, pBar.1⟫) :=
    (Continuous.tendsto (continuous_const.inner continuous_id) pBar.1).comp hval_tendsto
  have hgap_tendsto :
      Filter.Tendsto (fun k ↦ ⟪yStar, p₀⟫ - ⟪yStar, dualSolution Γ yStar (lam (φ k))⟫)
        Filter.atTop (nhds 0) := by
    refine squeeze_zero
      (fun k ↦ (dualSolution_mem_range_and_bounds Γ hSupp hIC (hlam_pos (φ k))).2.2.1)
      (fun k ↦ (dualSolution_mem_range_and_bounds Γ hSupp hIC (hlam_pos (φ k))).2.2.2) ?_
    have h0 : Filter.Tendsto (fun k ↦ (lam (φ k) / 2) * ‖p₀‖ ^ 2) Filter.atTop
        (nhds ((0 / 2) * ‖p₀‖ ^ 2)) :=
      (hlam_tendsto.div_const 2).mul_const (‖p₀‖ ^ 2)
    simpa using h0
  have hgap_lim : ⟪yStar, p₀⟫ - ⟪yStar, pBar.1⟫ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.sub hinner_tendsto) hgap_tendsto
  have hinner_eq : ⟪yStar, pBar.1⟫ = groupNorm12 zStar := by
    rw [← inner_groupOp_preCertificate Γ hSupp hIC]
    linarith
  have hpBar_eq : pBar.1 = p₀ :=
    (preCertificate_minimal_norm_of_dualFeasible Γ hSupp hIC hpBar_feas hinner_eq).2.2 hpBar_norm
  have hnorm_tendsto :
      Filter.Tendsto (fun k ↦ ‖dualSolution Γ yStar (lam (φ k)) - p₀‖) Filter.atTop (nhds 0) := by
    simpa [hpBar_eq] using (hval_tendsto.sub (tendsto_const_nhds (x := p₀))).norm
  have hge_lim : ε ≤ 0 :=
    ge_of_tendsto' hnorm_tendsto (fun k ↦ hdist_ge (φ k))
  linarith

end PrecertificateAndConvergence

end

end Papers.arxiv_2311_09928
