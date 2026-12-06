module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Miao Yu, Shiyi Zheng, "On the
   calculation of upper variance under multiple probabilities", arXiv:2311.12413,
   https://arxiv.org/abs/2311.12413. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2311_12413.Envelope

/-!
# Exact Closed-Form Algorithm for Upper Variance under Finite Probability Families

This module formalizes Section 3 of Li, Yu, and Zheng (`arXiv:2311.12413`), establishing the
finite-candidate characterization of the optimal mean parameter and exact closed-form formulas for
computing upper variance under `K` probability measures.

## Main declarations

* `Papers.«arxiv-2311.12413».parabolaObj`, `Papers.«arxiv-2311.12413».pairMidpoint`,
  `Papers.«arxiv-2311.12413».closedFormUpperVariance`,
  `Papers.«arxiv-2311.12413».sortedClosedFormUpperVariance`,
  `Papers.«arxiv-2311.12413».closedFormLowerVariance`: quadratic parabola objectives
  `f_i(μ) = μ^2 - 2 μ_i μ + κ_i`, clamped intersection midpoints `μ_{ij}`, and the closed-form
  upper and lower variance expressions (`variance.tex:274, 292-300, 347-355, 380-399`).
* `Papers.«arxiv-2311.12413».optimal_minimizer_vertex_or_intersection`: Lemma 3.1
  (`variance.tex:271`), proving that the unique minimizer `μ* ∈ M_X` is either a parabola vertex
  `μ_i` or an intersection point `f_i(μ*) = f_j(μ*)`.
* `Papers.«arxiv-2311.12413».upperVariance_fin2`: Lemma 3.2 (`variance.tex:289`), proving
  `V̄(X) = max {κ_1 - μ_1^2, κ_2 - μ_2^2, h(μ_{12})}` for two probability measures.
* `Papers.«arxiv-2311.12413».upperVariance_eq_closedForm` and
  `Papers.«arxiv-2311.12413».upperVariance_eq_sortedClosedForm`: Theorem 3.3 (`variance.tex:344`)
  and the sorting algorithm (`variance.tex:380-399`) for `K` probability measures.
* `Papers.«arxiv-2311.12413».upperVariance_eq_sup'_pairUpperVariance`: Corollary 3.4
  (`variance.tex:372-376`), proving `V̄(X) = max_{1 ≤ i < j ≤ K} V̄_{ij}(X)`.

## Source correspondence

Reference: `variance.tex` (`arXiv:2311.12413`, Section 3).

* Lemma 3.1 (`variance.tex:271-287`): `optimal_minimizer_vertex_or_intersection`.
* Lemma 3.2 (`variance.tex:289-341`): `upperVariance_fin2`,
  `parabolaObj_intersection_algebraic_eq`, `clamped_parabola_min_le_max_variance`.
* Theorem 3.3 (`variance.tex:344-370`): `upperVariance_eq_closedForm`.
* Corollary 3.4 (`variance.tex:372-376`): `upperVariance_eq_sup'_pairUpperVariance`.
* Algorithm (`variance.tex:378-399`): `sortedClosedFormUpperVariance`,
  `upperVariance_eq_sortedClosedForm`, `closedFormLowerVariance`, `lowerVariance_eq_closedForm`.

## Formalization notes

 * Proof of Lemma 3.2 (`variance.tex:334-336`): when `(κ_2 - κ_1)/(2(μ_2 - μ_1)) ∉ [μ_1, μ_2]`, the
   paper writes `h(μ_1) ∨ h(μ_2) ≤ max {κ_1 - μ_1^2, κ_2 - μ_2^2}` (which fails when
   `(κ_2 - κ_1)/(2(μ_2 - μ_1)) < μ_1`, e.g. `μ_1 = 0, μ_2 = 1, κ_1 = 2, κ_2 = 1` gives
   `h(μ_2) = 3 > 2`). Since `h(μ_2) = (κ_1 - μ_1^2) + (μ_2 - μ_1)^2 > h(μ_1)` whenever
   `μ_1 < μ_2`, the true bound holds specifically at the clamped parameter
   `μ_{12} = pairMidpoint μ_1 μ_2 κ_1 κ_2` (`h(μ_{12}) ≤ max {κ_1 - μ_1^2, κ_2 - μ_2^2}`:
   `h(μ_1) = κ_1 - μ_1^2` if `x* < μ_1`, and `h(μ_2) < κ_2 - μ_2^2` if `x* > μ_2`), recorded in
   `clamped_parabola_min_le_max_variance` and refuted for `h(μ_1) ∨ h(μ_2)` in
   `errata_line335_counterexample`. Lemma 3.2's conclusion is unaffected.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12413

section DefinitionsAndAlgebra

/-- Quadratic objective parabola `f_i(x) = x^2 - 2 μ_i x + κ_i` (`variance.tex:274`). -/
@[expose, nolint defsWithUnderscore]
def parabolaObj (μi κi x : ℝ) : ℝ :=
  x ^ 2 - 2 * μi * x + κi

theorem parabolaObj_def (μi κi x : ℝ) :
    parabolaObj μi κi x = x ^ 2 - 2 * μi * x + κi := by rfl

@[simp] theorem parabolaObj_vertex (μi κi : ℝ) :
    parabolaObj μi κi μi = κi - μi ^ 2 := by
  dsimp only [parabolaObj]
  ring

theorem parabolaObj_eq_vertex_add (μi κi x : ℝ) :
    parabolaObj μi κi x = (κi - μi ^ 2) + (x - μi) ^ 2 := by
  dsimp only [parabolaObj]
  ring

theorem vertex_le_parabolaObj (μi κi x : ℝ) :
    κi - μi ^ 2 ≤ parabolaObj μi κi x := by
  rw [parabolaObj_eq_vertex_add]
  linarith [sq_nonneg (x - μi)]

theorem continuous_parabolaObj (μi κi : ℝ) : Continuous (parabolaObj μi κi) := by
  unfold parabolaObj
  fun_prop

/-- Clamped intersection midpoint `μ_{ij}` of two parabolas (`variance.tex:293-298, 348-353`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def pairMidpoint (μi μj κi κj : ℝ) : ℝ :=
  if μi < μj then min (max μi ((κj - κi) / (2 * (μj - μi)))) μj else μi

theorem pairMidpoint_of_lt {μi μj : ℝ} (h : μi < μj) (κi κj : ℝ) :
    pairMidpoint μi μj κi κj = min (max μi ((κj - κi) / (2 * (μj - μi)))) μj := by
  simp [pairMidpoint, h]

theorem pairMidpoint_of_not_lt {μi μj : ℝ} (h : ¬ μi < μj) (κi κj : ℝ) :
    pairMidpoint μi μj κi κj = μi := by
  simp [pairMidpoint, h]

theorem pairMidpoint_mem_Icc {μi μj : ℝ} (hij : μi ≤ μj) (κi κj : ℝ) :
    pairMidpoint μi μj κi κj ∈ Set.Icc μi μj := by
  by_cases hlt : μi < μj
  · rw [pairMidpoint_of_lt hlt]
    exact ⟨le_min (le_max_left _ _) hij, min_le_right _ _⟩
  · rw [pairMidpoint_of_not_lt hlt]
    exact ⟨le_rfl, hij⟩

/-- Algebraic identity for parabola intersection height (`variance.tex:313`). -/
theorem parabolaObj_intersection_algebraic_eq {μi μj : ℝ} (hne : μi ≠ μj) (κi κj : ℝ) :
    let xStar := (κj - κi) / (2 * (μj - μi))
    parabolaObj μi κi xStar =
      (μj * κi - μi * κj) / (μj - μi) + (κi - κj) ^ 2 / (4 * (μi - μj) ^ 2) := by
  intro xStar
  have hdiff : μj - μi ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  dsimp only [parabolaObj, xStar]
  field_simp [hdiff]
  ring

/-- At `xStar = (κj - κi) / (2 * (μj - μi))` (`μi ≠ μj`), `f_i(xStar) = f_j(xStar)`. -/
theorem parabolaObj_eq_at_intersection {μi μj : ℝ} (hne : μi ≠ μj) (κi κj : ℝ) :
    let xStar := (κj - κi) / (2 * (μj - μi))
    parabolaObj μi κi xStar = parabolaObj μj κj xStar := by
  intro xStar
  have hdiff : μj - μi ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  dsimp only [parabolaObj, xStar]
  field_simp [hdiff]
  ring

/-- Sharp clamped-endpoint inequality (`variance.tex:334-336` repaired): when `μ_1 < μ_2` and
`x* = (κ_2 - κ_1) / (2(μ_2 - μ_1)) ∉ [μ_1, μ_2]`, the clamped midpoint
`μ_{12} = pairMidpoint μ_1 μ_2 κ_1 κ_2` satisfies `h(μ_{12}) ≤ max {κ_1 - μ_1^2, κ_2 - μ_2^2}`
(where `h(x) = f_1(x)`): specifically `μ_{12} = μ_1` with `h(μ_1) = κ_1 - μ_1^2` when
`x* < μ_1`, and `μ_{12} = μ_2` with `h(μ_2) < κ_2 - μ_2^2` when `x* > μ_2`. -/
theorem clamped_parabola_min_le_max_variance {μ1 μ2 κ1 κ2 : ℝ} (hlt : μ1 < μ2)
    (hout : (κ2 - κ1) / (2 * (μ2 - μ1)) ∉ Set.Icc μ1 μ2) :
    parabolaObj μ1 κ1 (pairMidpoint μ1 μ2 κ1 κ2) ≤
      max (κ1 - μ1 ^ 2) (κ2 - μ2 ^ 2) := by
  rw [pairMidpoint_of_lt hlt]
  have hdiff : 0 < μ2 - μ1 := sub_pos.mpr hlt
  simp only [Set.mem_Icc, not_and_or, not_le] at hout
  rcases hout with hlow | hhigh
  · rw [max_eq_left hlow.le, min_eq_left hlt.le, parabolaObj_vertex]
    exact le_max_left _ _
  · rw [max_eq_right (hlt.le.trans hhigh.le), min_eq_right hhigh.le]
    have hmul : μ2 * (2 * (μ2 - μ1)) < κ2 - κ1 := (lt_div_iff₀ (by linarith)).mp hhigh
    calc
      parabolaObj μ1 κ1 μ2
        ≤ κ2 - μ2 ^ 2 := by
            dsimp only [parabolaObj]
            nlinarith
      _ ≤ max (κ1 - μ1 ^ 2) (κ2 - μ2 ^ 2) := le_max_right _ _

/-- Counterexample refuting `h(μ_1) ∨ h(μ_2) ≤ max {κ_1 - μ_1^2, κ_2 - μ_2^2}` in the proof of
Lemma 3.2 (`variance.tex:335`): for `μ_1 = 0, μ_2 = 1, κ_1 = 2, κ_2 = 1` (realized by
`P_1 = N(0, 2)` and `P_2 = N(1, 0)`), `(κ_2 - κ_1)/(2(μ_2 - μ_1)) = -1/2 ∉ [0, 1]`, yet
`max (h(μ_1)) (h(μ_2)) = 3 > 2 = max {κ_1 - μ_1^2, κ_2 - μ_2^2}`. -/
theorem errata_line335_counterexample :
    let P1 : Measure ℝ := gaussianReal 0 2
    let P2 : Measure ℝ := gaussianReal 1 0
    let μ1 : ℝ := ∫ x : ℝ, x ∂P1
    let μ2 : ℝ := ∫ x : ℝ, x ∂P2
    let κ1 : ℝ := ∫ x : ℝ, x ^ 2 ∂P1
    let κ2 : ℝ := ∫ x : ℝ, x ^ 2 ∂P2
    IsProbabilityMeasure P1 ∧ IsProbabilityMeasure P2 ∧
      μ1 < μ2 ∧
      (κ2 - κ1) / (2 * (μ2 - μ1)) ∉ Set.Icc μ1 μ2 ∧
      max (κ1 - μ1 ^ 2) (κ2 - μ2 ^ 2) < max (parabolaObj μ1 κ1 μ1) (parabolaObj μ1 κ1 μ2) := by
  intro P1 P2 μ1 μ2 κ1 κ2
  have hP1 : IsProbabilityMeasure P1 := instIsProbabilityMeasureGaussianReal _ _
  have hP2 : IsProbabilityMeasure P2 := instIsProbabilityMeasureGaussianReal _ _
  have hm1 : μ1 = 0 := integral_id_gaussianReal
  have hm2 : μ2 = 1 := integral_id_gaussianReal
  have hv1 : Var[fun x : ℝ ↦ x; P1] = 2 := by simp [P1]
  have hv2 : Var[fun x : ℝ ↦ x; P2] = 0 := by simp [P2]
  have hk1 : κ1 = 2 := by
    have h0 := integral_sub_sq_eq_variance_add (memLp_id_gaussianReal (μ := 0) (v := 2) 2) 0
    simp only [sub_zero] at h0
    change κ1 = Var[fun x : ℝ ↦ x; P1] + μ1 ^ 2 at h0
    rw [hm1, hv1] at h0
    linarith
  have hk2 : κ2 = 1 := by
    have h0 := integral_sub_sq_eq_variance_add (memLp_id_gaussianReal (μ := 1) (v := 0) 2) 0
    simp only [sub_zero] at h0
    change κ2 = Var[fun x : ℝ ↦ x; P2] + μ2 ^ 2 at h0
    rw [hm2, hv2] at h0
    linarith
  refine ⟨hP1, hP2, ?_, ?_, ?_⟩
  · rw [hm1, hm2]; norm_num
  · rw [hm1, hm2, hk1, hk2, Set.mem_Icc]
    norm_num
  · rw [hm1, hm2, hk1, hk2]
    dsimp only [parabolaObj]
    norm_num

/-- Closed-form upper variance expression (`variance.tex:346, 394`) for sorted means
`μ_1 ≤ μ_2 ≤ ⋯ ≤ μ_K`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def closedFormUpperVariance {K : ℕ} [NeZero K] (μ κ : Fin K → ℝ) : ℝ :=
  let singleMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ κ i - μ i ^ 2)
  let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin K × Fin K ↦ p.1 < p.2)
  if hp : pairs.Nonempty then
    max singleMax (pairs.sup' hp fun p ↦
      parabolaObj (μ p.1) (κ p.1) (pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2)))
  else
    singleMax

theorem closedFormUpperVariance_def {K : ℕ} [NeZero K] (μ κ : Fin K → ℝ) :
    closedFormUpperVariance μ κ =
      let singleMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ κ i - μ i ^ 2)
      let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin K × Fin K ↦ p.1 < p.2)
      if hp : pairs.Nonempty then
        max singleMax (pairs.sup' hp fun p ↦
          parabolaObj (μ p.1) (κ p.1) (pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2)))
      else
        singleMax := by rfl

/-- Sorting-based algorithm for upper variance on arbitrary unsorted moment vectors `(μ, κ)`
(`variance.tex:380-396`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def sortedClosedFormUpperVariance {K : ℕ} [NeZero K]
    (μ κ : Fin K → ℝ) : ℝ :=
  let σ : Equiv.Perm (Fin K) := Tuple.sort μ
  closedFormUpperVariance (μ ∘ σ) (κ ∘ σ)

/-- Closed-form lower variance `min_{1 ≤ i ≤ K} (κ_i - μ_i^2)` (`variance.tex:398`). -/
@[expose, nolint defsWithUnderscore]
def closedFormLowerVariance {K : ℕ} [NeZero K] (μ κ : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ κ i - μ i ^ 2)

end DefinitionsAndAlgebra

section FiniteFamilyUpperVariance

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem upperExpectation_range_eq_sup'_parabola {K : ℕ} [NeZero K]
    (P : Fin K → Measure Ω) (hprob : ∀ i, IsProbabilityMeasure (P i))
    {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (x : ℝ) :
    upperExpectation (Set.range P) (fun ω ↦ (X ω - x) ^ 2) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ parabolaObj (∫ ω, X ω ∂(P i)) (∫ ω, X ω ^ 2 ∂(P i)) x) := by
  rw [upperExpectation_range_eq_sup']
  congr 1
  ext i
  have := hprob i
  exact integral_sub_sq_eq_quadratic (hX i) x

private theorem isProbabilityMeasure_range {K : ℕ} (P : Fin K → Measure Ω)
    (hprob : ∀ i, IsProbabilityMeasure (P i)) :
    ∀ Q ∈ Set.range P, IsProbabilityMeasure Q := by
  rintro _ ⟨i, rfl⟩
  exact hprob i

private theorem upperExpectation_minimizer_le {K : ℕ} [NeZero K]
    (P : Fin K → Measure Ω) (hprob : ∀ i, IsProbabilityMeasure (P i))
    {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) {μStar : ℝ}
    (hopt : upperVariance (Set.range P) X =
      upperExpectation (Set.range P) (fun ω ↦ (X ω - μStar) ^ 2)) (x : ℝ) :
    upperExpectation (Set.range P) (fun ω ↦ (X ω - μStar) ^ 2) ≤
      upperExpectation (Set.range P) (fun ω ↦ (X ω - x) ^ 2) := by
  have hPset_ne : (Set.range P).Nonempty := ⟨P 0, 0, rfl⟩
  have hprob_set := isProbabilityMeasure_range P hprob
  have hX_set := (hasFiniteUpperSecondMoment_range_iff P X).mpr hX
  rw [← hopt, upperVariance_eq_sInf_univ hPset_ne hprob_set hX_set]
  refine csInf_le ⟨0, ?_⟩ ⟨x, rfl⟩
  rintro _ ⟨v, rfl⟩
  exact upperExpectation_sub_sq_nonneg hPset_ne hprob_set hX_set v

/-- **Lemma 3.1 (Optimal Mean Parameter)** (`variance.tex:271-287`):
the unique optimal `μ* ∈ M_X` minimizing `μ ↦ 𝔼^𝒫[(X - μ)^2]` is either the minimum `μ_i` of some
parabola `f_i` or an intersection point `f_i(μ*) = f_j(μ*)` of two distinct-index parabolas. -/
theorem optimal_minimizer_vertex_or_intersection {K : ℕ} [NeZero K]
    (P : Fin K → Measure Ω) (hprob : ∀ i, IsProbabilityMeasure (P i))
    {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) {μStar : ℝ}
    (hopt : upperVariance (Set.range P) X =
      upperExpectation (Set.range P) (fun ω ↦ (X ω - μStar) ^ 2)) :
    let μ : Fin K → ℝ := fun i ↦ ∫ ω, X ω ∂(P i)
    let κ : Fin K → ℝ := fun i ↦ ∫ ω, X ω ^ 2 ∂(P i)
    (∃ i : Fin K, μStar = μ i) ∨
      (∃ i j : Fin K, i ≠ j ∧ parabolaObj (μ i) (κ i) μStar = parabolaObj (μ j) (κ j) μStar) := by
  intro μ κ
  by_contra hneither
  push Not at hneither
  obtain ⟨hno_vert, hno_inter⟩ := hneither
  let f : Fin K → ℝ → ℝ := fun i x ↦ parabolaObj (μ i) (κ i) x
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ f i μStar) Finset.univ_nonempty
  have hstrict_lt : ∀ j : Fin K, j ≠ i₀ → f j μStar < f i₀ μStar := by
    intro j hj
    exact lt_of_le_of_ne (hi₀_max j (Finset.mem_univ j)) (hno_inter j i₀ hj)
  have hex_δ : ∀ j : Fin K, ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - μStar| < δ → f j x ≤ f i₀ x := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      exact ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩
    · have hlt := hstrict_lt j hj
      have hcont : Continuous (fun x ↦ f i₀ x - f j x) :=
        (continuous_parabolaObj _ _).sub (continuous_parabolaObj _ _)
      rw [Metric.continuous_iff] at hcont
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont μStar ((f i₀ μStar - f j μStar) / 2) (by linarith)
      refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
      have hdist := hδ x (by simpa [Real.dist_eq] using hx)
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
  choose δ hδ_pos hδ_le using hex_δ
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδ_pos j
  have hlocal_eq : ∀ x : ℝ, |x - μStar| < δ₀ →
      upperExpectation (Set.range P) (fun ω ↦ (X ω - x) ^ 2) = f i₀ x := by
    intro x hx
    rw [upperExpectation_range_eq_sup'_parabola P hprob hX x]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      exact hδ_le j x (lt_of_lt_of_le hx (Finset.inf'_le _ (Finset.mem_univ j)))
    · exact Finset.le_sup' (fun j ↦ f j x) (Finset.mem_univ i₀)
  have hmin_global := upperExpectation_minimizer_le P hprob hX hopt
  have hne_vert := hno_vert i₀
  let t : ℝ := min (δ₀ / 2) (|μStar - μ i₀| / 2)
  have ht_pos : 0 < t :=
    lt_min (by linarith) (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne_vert)) two_pos)
  have ht_lt_δ₀ : t < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  rcases lt_trichotomy μStar (μ i₀) with hlt_m | heq_m | hgt_m
  · have ht_le : t ≤ (μ i₀ - μStar) / 2 := by
      calc
        t ≤ |μStar - μ i₀| / 2 := min_le_right _ _
        _ = (μ i₀ - μStar) / 2 := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt_m)]
    have hx_dist : |(μStar + t) - μStar| < δ₀ := by
      simpa [abs_of_pos ht_pos] using ht_lt_δ₀
    have h0_dist : |μStar - μStar| < δ₀ := by simpa using hδ₀_pos
    have hle := hmin_global (μStar + t)
    rw [hlocal_eq μStar h0_dist, hlocal_eq (μStar + t) hx_dist] at hle
    dsimp only [f, parabolaObj] at hle
    nlinarith
  · exact hne_vert heq_m
  · have ht_le : t ≤ (μStar - μ i₀) / 2 := by
      calc
        t ≤ |μStar - μ i₀| / 2 := min_le_right _ _
        _ = (μStar - μ i₀) / 2 := by rw [abs_of_pos (sub_pos.mpr hgt_m)]
    have hx_dist : |(μStar - t) - μStar| < δ₀ := by
      have : (μStar - t) - μStar = -t := by ring
      rw [this, abs_neg, abs_of_pos ht_pos]
      exact ht_lt_δ₀
    have h0_dist : |μStar - μStar| < δ₀ := by simpa using hδ₀_pos
    have hle := hmin_global (μStar - t)
    rw [hlocal_eq μStar h0_dist, hlocal_eq (μStar - t) hx_dist] at hle
    dsimp only [f, parabolaObj] at hle
    nlinarith

/-- Refinement of Lemma 3.1 for sorted means `Monotone μ`: either `μ* = μ_i` for some `i`, or
`μ*` is the intersection of two parabolas with strictly ordered means `μ_i < μ_j`. -/
private theorem optimal_minimizer_vertex_or_strict_intersection {K : ℕ} [NeZero K]
    (P : Fin K → Measure Ω) (hprob : ∀ i, IsProbabilityMeasure (P i))
    {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i))
    (hmono : Monotone (fun i ↦ ∫ ω, X ω ∂(P i))) {μStar : ℝ}
    (hopt : upperVariance (Set.range P) X =
      upperExpectation (Set.range P) (fun ω ↦ (X ω - μStar) ^ 2)) :
    let μ : Fin K → ℝ := fun i ↦ ∫ ω, X ω ∂(P i)
    let κ : Fin K → ℝ := fun i ↦ ∫ ω, X ω ^ 2 ∂(P i)
    (∃ i : Fin K, μStar = μ i) ∨
      (∃ i j : Fin K, i < j ∧ μ i < μ j ∧
        parabolaObj (μ i) (κ i) μStar = parabolaObj (μ j) (κ j) μStar) := by
  intro μ κ
  rcases optimal_minimizer_vertex_or_intersection P hprob hX hopt with hv | ⟨i, j, hij, hinter⟩
  · exact Or.inl hv
  · by_cases hμ_eq : μ i = μ j
    · obtain ⟨i₀, _, hi₀_max⟩ :=
        Finset.exists_max_image Finset.univ
          (fun k ↦ parabolaObj (μ k) (κ k) μStar) Finset.univ_nonempty
      by_cases hex_distinct : ∃ k : Fin K, μ k ≠ μ i₀ ∧
          parabolaObj (μ k) (κ k) μStar = parabolaObj (μ i₀) (κ i₀) μStar
      · obtain ⟨k, hk_ne, hk_eq⟩ := hex_distinct
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · refine Or.inr ⟨k, i₀, ?_, hlt, hk_eq⟩
          by_contra hge
          push Not at hge
          exact not_lt_of_ge (hmono hge) hlt
        · refine Or.inr ⟨i₀, k, ?_, hgt, hk_eq.symm⟩
          by_contra hge
          push Not at hge
          exact not_lt_of_ge (hmono hge) hgt
      · push Not at hex_distinct
        refine Or.inl ⟨i₀, ?_⟩
        by_contra hne_vert
        have hstrict_lt : ∀ k : Fin K, μ k ≠ μ i₀ →
            parabolaObj (μ k) (κ k) μStar < parabolaObj (μ i₀) (κ i₀) μStar := fun k hk ↦
          lt_of_le_of_ne (hi₀_max k (Finset.mem_univ k)) (hex_distinct k hk)
        have hsame_parabola : ∀ k : Fin K, μ k = μ i₀ →
            parabolaObj (μ k) (κ k) μStar = parabolaObj (μ i₀) (κ i₀) μStar →
            ∀ x : ℝ, parabolaObj (μ k) (κ k) x = parabolaObj (μ i₀) (κ i₀) x := by
          intro k hμk hfk x
          have hκk : κ k = κ i₀ := by
            dsimp only [parabolaObj] at hfk
            rw [hμk] at hfk
            linarith
          dsimp only [parabolaObj]
          rw [hμk, hκk]
        have hex_δ : ∀ k : Fin K, ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - μStar| < δ →
            parabolaObj (μ k) (κ k) x ≤ parabolaObj (μ i₀) (κ i₀) x := by
          intro k
          by_cases hμk : μ k = μ i₀
          · by_cases hfk : parabolaObj (μ k) (κ k) μStar = parabolaObj (μ i₀) (κ i₀) μStar
            · exact ⟨1, zero_lt_one, fun x _ ↦ (hsame_parabola k hμk hfk x).le⟩
            · have hlt := lt_of_le_of_ne (hi₀_max k (Finset.mem_univ k)) hfk
              have hcont : Continuous (fun x ↦
                  parabolaObj (μ i₀) (κ i₀) x - parabolaObj (μ k) (κ k) x) :=
                (continuous_parabolaObj _ _).sub (continuous_parabolaObj _ _)
              rw [Metric.continuous_iff] at hcont
              obtain ⟨δ, hδ_pos, hδ⟩ := hcont μStar
                ((parabolaObj (μ i₀) (κ i₀) μStar - parabolaObj (μ k) (κ k) μStar) / 2)
                (by linarith)
              refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
              have hdist := hδ x (by simpa [Real.dist_eq] using hx)
              rw [Real.dist_eq, abs_lt] at hdist
              linarith
          · have hlt := hstrict_lt k hμk
            have hcont : Continuous (fun x ↦
                parabolaObj (μ i₀) (κ i₀) x - parabolaObj (μ k) (κ k) x) :=
              (continuous_parabolaObj _ _).sub (continuous_parabolaObj _ _)
            rw [Metric.continuous_iff] at hcont
            obtain ⟨δ, hδ_pos, hδ⟩ := hcont μStar
              ((parabolaObj (μ i₀) (κ i₀) μStar - parabolaObj (μ k) (κ k) μStar) / 2)
              (by linarith)
            refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
            have hdist := hδ x (by simpa [Real.dist_eq] using hx)
            rw [Real.dist_eq, abs_lt] at hdist
            linarith
        choose δ hδ_pos hδ_le using hex_δ
        let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
        have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hδ_pos k
        have hlocal_eq : ∀ x : ℝ, |x - μStar| < δ₀ →
            upperExpectation (Set.range P) (fun ω ↦ (X ω - x) ^ 2) =
              parabolaObj (μ i₀) (κ i₀) x := by
          intro x hx
          rw [upperExpectation_range_eq_sup'_parabola P hprob hX x]
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le _ _ fun k _ ↦ ?_
            exact hδ_le k x (lt_of_lt_of_le hx (Finset.inf'_le _ (Finset.mem_univ k)))
          · exact Finset.le_sup' (fun k ↦ parabolaObj (μ k) (κ k) x) (Finset.mem_univ i₀)
        have hmin_global := upperExpectation_minimizer_le P hprob hX hopt
        let t : ℝ := min (δ₀ / 2) (|μStar - μ i₀| / 2)
        have ht_pos : 0 < t := lt_min (by linarith)
          (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne_vert)) two_pos)
        have ht_lt_δ₀ : t < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        rcases lt_trichotomy μStar (μ i₀) with hlt_m | heq_m | hgt_m
        · have ht_le : t ≤ (μ i₀ - μStar) / 2 := by
            calc
              t ≤ |μStar - μ i₀| / 2 := min_le_right _ _
              _ = (μ i₀ - μStar) / 2 := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt_m)]
          have hx_dist : |(μStar + t) - μStar| < δ₀ := by
            simpa [abs_of_pos ht_pos] using ht_lt_δ₀
          have h0_dist : |μStar - μStar| < δ₀ := by simpa using hδ₀_pos
          have hle := hmin_global (μStar + t)
          rw [hlocal_eq μStar h0_dist, hlocal_eq (μStar + t) hx_dist] at hle
          dsimp only [parabolaObj] at hle
          nlinarith
        · exact hne_vert heq_m
        · have ht_le : t ≤ (μStar - μ i₀) / 2 := by
            calc
              t ≤ |μStar - μ i₀| / 2 := min_le_right _ _
              _ = (μStar - μ i₀) / 2 := by rw [abs_of_pos (sub_pos.mpr hgt_m)]
          have hx_dist : |(μStar - t) - μStar| < δ₀ := by
            have : (μStar - t) - μStar = -t := by ring
            rw [this, abs_neg, abs_of_pos ht_pos]
            exact ht_lt_δ₀
          have h0_dist : |μStar - μStar| < δ₀ := by simpa using hδ₀_pos
          have hle := hmin_global (μStar - t)
          rw [hlocal_eq μStar h0_dist, hlocal_eq (μStar - t) hx_dist] at hle
          dsimp only [parabolaObj] at hle
          nlinarith
    · rcases lt_or_gt_of_ne hμ_eq with hlt | hgt
      · refine Or.inr ⟨i, j, ?_, hlt, hinter⟩
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (hmono hge) hlt
      · refine Or.inr ⟨j, i, ?_, hgt, hinter.symm⟩
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (hmono hge) hgt

private theorem sup'_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  simp [Fin.univ_succ]

/-- **Lemma 3.2 (Upper Variance under Two Probabilities)** (`variance.tex:289-341`):
for `𝒫 = {P_1, P_2}` with `μ_1 ≤ μ_2`,
`V̄(X) = max {κ_1 - μ_1^2, κ_2 - μ_2^2, h(μ_{12})}`. -/
theorem upperVariance_fin2 (P : Fin 2 → Measure Ω) (hprob : ∀ i, IsProbabilityMeasure (P i))
    {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i))
    (hmono : ∫ ω, X ω ∂(P 0) ≤ ∫ ω, X ω ∂(P 1)) :
    let μ : Fin 2 → ℝ := fun i ↦ ∫ ω, X ω ∂(P i)
    let κ : Fin 2 → ℝ := fun i ↦ ∫ ω, X ω ^ 2 ∂(P i)
    let μ12 : ℝ := pairMidpoint (μ 0) (μ 1) (κ 0) (κ 1)
    upperVariance (Set.range P) X =
      max (max (κ 0 - μ 0 ^ 2) (κ 1 - μ 1 ^ 2)) (parabolaObj (μ 0) (κ 0) μ12) := by
  intro μ κ μ12
  have hPset_ne : (Set.range P).Nonempty := ⟨P 0, 0, rfl⟩
  have hprob_set : ∀ Q ∈ Set.range P, IsProbabilityMeasure Q := by
    rintro _ ⟨i, rfl⟩
    exact hprob i
  have hX_set : HasFiniteUpperSecondMoment (Set.range P) X :=
    (hasFiniteUpperSecondMoment_range_iff P X).mpr hX
  have hmono' : Monotone μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [μ]
  obtain ⟨μStar, ⟨hμStar_mem, hopt⟩, _⟩ :=
    existsUnique_upperVariance_minimizer hPset_ne hprob_set hX_set
  have hupper_formula : ∀ x : ℝ,
      upperExpectation (Set.range P) (fun ω ↦ (X ω - x) ^ 2) =
        max (parabolaObj (μ 0) (κ 0) x) (parabolaObj (μ 1) (κ 1) x) := by
    intro x
    rw [upperExpectation_range_eq_sup'_parabola P hprob hX x]
    exact sup'_fin2 _
  have hmin_global := upperExpectation_minimizer_le P hprob hX hopt
  have hlower_bound :
      max (max (κ 0 - μ 0 ^ 2) (κ 1 - μ 1 ^ 2)) (parabolaObj (μ 0) (κ 0) μ12) ≤
        upperVariance (Set.range P) X := by
    rw [hopt, hupper_formula μStar]
    refine max_le (max_le ?_ ?_) ?_
    · exact (vertex_le_parabolaObj (μ 0) (κ 0) μStar).trans (le_max_left _ _)
    · exact (vertex_le_parabolaObj (μ 1) (κ 1) μStar).trans (le_max_right _ _)
    · by_cases hlt : μ 0 < μ 1
      · have hdiff : 0 < μ 1 - μ 0 := sub_pos.mpr hlt
        let xStar := (κ 1 - κ 0) / (2 * (μ 1 - μ 0))
        have hμ12_eq : μ12 = min (max (μ 0) xStar) (μ 1) := pairMidpoint_of_lt hlt (κ 0) (κ 1)
        by_cases hx_lt : xStar < μ 0
        · have hμ12_0 : μ12 = μ 0 := by
            rw [hμ12_eq, max_eq_left hx_lt.le, min_eq_left hmono]
          rw [hμ12_0, parabolaObj_vertex]
          exact (vertex_le_parabolaObj (μ 0) (κ 0) μStar).trans (le_max_left _ _)
        · push Not at hx_lt
          by_cases hx_gt : μ 1 < xStar
          · have hμ12_1 : μ12 = μ 1 := by
              rw [hμ12_eq, max_eq_right (hmono.trans hx_gt.le), min_eq_right hx_gt.le]
            have hmul : μ 1 * (2 * (μ 1 - μ 0)) < κ 1 - κ 0 :=
              (lt_div_iff₀ (by linarith)).mp hx_gt
            calc
              parabolaObj (μ 0) (κ 0) μ12 = parabolaObj (μ 0) (κ 0) (μ 1) := by rw [hμ12_1]
              _ ≤ κ 1 - μ 1 ^ 2 := by
                  dsimp only [parabolaObj]
                  nlinarith
              _ ≤ parabolaObj (μ 1) (κ 1) μStar := vertex_le_parabolaObj (μ 1) (κ 1) μStar
              _ ≤ max (parabolaObj (μ 0) (κ 0) μStar) (parabolaObj (μ 1) (κ 1) μStar) :=
                  le_max_right _ _
          · push Not at hx_gt
            have hμ12_star : μ12 = xStar := by
              rw [hμ12_eq, max_eq_right hx_lt, min_eq_left hx_gt]
            rw [hμ12_star]
            by_cases hside : μStar ≤ xStar
            · calc
                parabolaObj (μ 0) (κ 0) xStar
                  = parabolaObj (μ 1) (κ 1) xStar :=
                    parabolaObj_eq_at_intersection hlt.ne (κ 0) (κ 1)
                _ ≤ parabolaObj (μ 1) (κ 1) μStar := by
                    dsimp only [parabolaObj]
                    nlinarith [sq_nonneg (xStar - μStar)]
                _ ≤ max (parabolaObj (μ 0) (κ 0) μStar) (parabolaObj (μ 1) (κ 1) μStar) :=
                    le_max_right _ _
            · push Not at hside
              calc
                parabolaObj (μ 0) (κ 0) xStar
                  ≤ parabolaObj (μ 0) (κ 0) μStar := by
                    dsimp only [parabolaObj]
                    nlinarith [sq_nonneg (μStar - xStar)]
                _ ≤ max (parabolaObj (μ 0) (κ 0) μStar) (parabolaObj (μ 1) (κ 1) μStar) :=
                    le_max_left _ _
      · have heq_μ : μ 0 = μ 1 := le_antisymm hmono (le_of_not_gt hlt)
        have hμ12_0 : μ12 = μ 0 := pairMidpoint_of_not_lt hlt (κ 0) (κ 1)
        rw [hμ12_0, parabolaObj_vertex]
        exact (vertex_le_parabolaObj (μ 0) (κ 0) μStar).trans (le_max_left _ _)
  refine le_antisymm ?_ hlower_bound
  rcases optimal_minimizer_vertex_or_strict_intersection P hprob hX hmono' hopt with
    ⟨i₀, hμStar_eq⟩ | ⟨i₀, j₀, hij, hlt_ij, hinter⟩
  · fin_cases i₀
    · have hμStar_0 : μStar = μ 0 := hμStar_eq
      have h1 : parabolaObj (μ 1) (κ 1) (μ 0) ≤
          max (max (κ 0 - μ 0 ^ 2) (κ 1 - μ 1 ^ 2)) (parabolaObj (μ 0) (κ 0) μ12) := by
        by_cases hlt : μ 0 < μ 1
        · have hdiff : 0 < μ 1 - μ 0 := sub_pos.mpr hlt
          let xStar := (κ 1 - κ 0) / (2 * (μ 1 - μ 0))
          have hμ12_eq : μ12 = min (max (μ 0) xStar) (μ 1) := pairMidpoint_of_lt hlt (κ 0) (κ 1)
          by_cases hx_lt : xStar ≤ μ 0
          · have hmul : κ 1 - κ 0 ≤ μ 0 * (2 * (μ 1 - μ 0)) :=
              (div_le_iff₀ (by linarith)).mp hx_lt
            calc
              parabolaObj (μ 1) (κ 1) (μ 0)
                ≤ κ 0 - μ 0 ^ 2 := by
                    dsimp only [parabolaObj]
                    nlinarith
              _ ≤ max (κ 0 - μ 0 ^ 2) (κ 1 - μ 1 ^ 2) := le_max_left _ _
              _ ≤ _ := le_max_left _ _
          · push Not at hx_lt
            have hmin12 := hmin_global μ12
            rw [hupper_formula μStar, hupper_formula μ12, hμStar_0] at hmin12
            have hmax12_le : max (parabolaObj (μ 0) (κ 0) μ12) (parabolaObj (μ 1) (κ 1) μ12) ≤
                max (max (κ 0 - μ 0 ^ 2) (κ 1 - μ 1 ^ 2)) (parabolaObj (μ 0) (κ 0) μ12) := by
              by_cases hx_gt : μ 1 ≤ xStar
              · have hmul1 : μ 1 * (2 * (μ 1 - μ 0)) ≤ κ 1 - κ 0 :=
                  (le_div_iff₀ (by linarith)).mp hx_gt
                have hμ12_1 : μ12 = μ 1 := by
                  rw [hμ12_eq, max_eq_right (hmono.trans hx_gt), min_eq_right hx_gt]
                rw [hμ12_1, parabolaObj_vertex]
                have hf0_le_f1 : parabolaObj (μ 0) (κ 0) (μ 1) ≤ κ 1 - μ 1 ^ 2 := by
                  dsimp only [parabolaObj]
                  ring_nf at hmul1 ⊢
                  have h2 : μ 1 ^ 2 * 2 = 2 * μ 1 ^ 2 := by ring
                  linarith
                rw [max_eq_right hf0_le_f1]
                exact (le_max_right _ _).trans (le_max_left _ _)
              · push Not at hx_gt
                have hμ12_star : μ12 = xStar := by
                  rw [hμ12_eq, max_eq_right hx_lt.le, min_eq_left hx_gt.le]
                have hf1_le_f0 : parabolaObj (μ 1) (κ 1) μ12 ≤ parabolaObj (μ 0) (κ 0) μ12 := by
                  rw [hμ12_star]
                  exact (parabolaObj_eq_at_intersection hlt.ne (κ 0) (κ 1)).symm.le
                rw [max_eq_left hf1_le_f0]
                exact le_max_right _ _
            exact ((le_max_right _ _).trans hmin12).trans hmax12_le
        · have heq_μ : μ 0 = μ 1 := le_antisymm hmono (le_of_not_gt hlt)
          rw [heq_μ, parabolaObj_vertex]
          exact (le_max_right _ _).trans (le_max_left _ _)
      rw [hopt, hupper_formula μStar, hμStar_0, parabolaObj_vertex]
      exact max_le ((le_max_left _ _).trans (le_max_left _ _)) h1
    · have hμStar_1 : μStar = μ 1 := hμStar_eq
      have h0 : parabolaObj (μ 0) (κ 0) (μ 1) ≤
          max (max (κ 0 - μ 0 ^ 2) (κ 1 - μ 1 ^ 2)) (parabolaObj (μ 0) (κ 0) μ12) := by
        by_cases hlt : μ 0 < μ 1
        · have hdiff : 0 < μ 1 - μ 0 := sub_pos.mpr hlt
          let xStar := (κ 1 - κ 0) / (2 * (μ 1 - μ 0))
          have hμ12_eq : μ12 = min (max (μ 0) xStar) (μ 1) := pairMidpoint_of_lt hlt (κ 0) (κ 1)
          by_cases hx_gt : μ 1 ≤ xStar
          · have hμ12_1 : μ12 = μ 1 := by
              rw [hμ12_eq, max_eq_right (hmono.trans hx_gt), min_eq_right hx_gt]
            rw [← hμ12_1]
            exact le_max_right _ _
          · push Not at hx_gt
            have hmul : κ 1 - κ 0 < μ 1 * (2 * (μ 1 - μ 0)) :=
              (div_lt_iff₀ (by linarith)).mp hx_gt
            have hmin12 := hmin_global μ12
            rw [hupper_formula μStar, hupper_formula μ12, hμStar_1] at hmin12
            have hf1_le_f0 : parabolaObj (μ 1) (κ 1) μ12 ≤ parabolaObj (μ 0) (κ 0) μ12 := by
              by_cases hx_lt : xStar ≤ μ 0
              · have hmul0 : κ 1 - κ 0 ≤ μ 0 * (2 * (μ 1 - μ 0)) :=
                  (div_le_iff₀ (by linarith)).mp hx_lt
                have hμ12_0 : μ12 = μ 0 := by
                  rw [hμ12_eq, max_eq_left hx_lt, min_eq_left hmono]
                rw [hμ12_0]
                dsimp only [parabolaObj]
                nlinarith
              · push Not at hx_lt
                have hμ12_star : μ12 = xStar := by
                  rw [hμ12_eq, max_eq_right hx_lt.le, min_eq_left hx_gt.le]
                rw [hμ12_star]
                exact (parabolaObj_eq_at_intersection hlt.ne (κ 0) (κ 1)).symm.le
            have hmax_eq : max (parabolaObj (μ 0) (κ 0) μ12) (parabolaObj (μ 1) (κ 1) μ12) =
                parabolaObj (μ 0) (κ 0) μ12 := max_eq_left hf1_le_f0
            rw [hmax_eq] at hmin12
            exact ((le_max_left _ _).trans hmin12).trans (le_max_right _ _)
        · have heq_μ : μ 0 = μ 1 := le_antisymm hmono (le_of_not_gt hlt)
          rw [← heq_μ, parabolaObj_vertex]
          exact (le_max_left _ _).trans (le_max_left _ _)
      rw [hopt, hupper_formula μStar, hμStar_1, parabolaObj_vertex]
      exact max_le h0 ((le_max_right _ _).trans (le_max_left _ _))
  · fin_cases i₀ <;> fin_cases j₀ <;> try exact absurd hij (by decide)
    have hlt01 : μ 0 < μ 1 := hlt_ij
    have hinter01 : parabolaObj (μ 0) (κ 0) μStar = parabolaObj (μ 1) (κ 1) μStar := hinter
    have hdiff : 0 < μ 1 - μ 0 := sub_pos.mpr hlt01
    have hμStar_val : μStar = (κ 1 - κ 0) / (2 * (μ 1 - μ 0)) := by
      have hinter' := hinter01
      dsimp only [parabolaObj] at hinter'
      have hlin : 2 * (μ 1 - μ 0) * μStar = κ 1 - κ 0 := by linarith
      exact eq_div_of_mul_eq (by linarith) (by linarith)
    have hmem_Icc : μStar ∈ Set.Icc (μ 0) (μ 1) := by
      have hlow_eq : lowerMean (Set.range P) X = μ 0 := by
        rw [lowerMean_def, lowerExpectation_eq_sInf]
        refine le_antisymm ?_ ?_
        · exact csInf_le ((hX_set.bddBelow_integral hprob_set)) ⟨P 0, ⟨0, rfl⟩, rfl⟩
        · refine le_csInf ⟨_, ⟨P 0, ⟨0, rfl⟩, rfl⟩⟩ ?_
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          fin_cases i
          · exact le_rfl
          · exact hmono
      have hup_eq : upperMean (Set.range P) X = μ 1 := by
        rw [upperMean_def, upperExpectation_range_eq_sup']
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun i _ ↦ ?_
          fin_cases i
          · exact hmono
          · exact le_rfl
        · exact Finset.le_sup' (fun i ↦ ∫ ω, X ω ∂(P i)) (Finset.mem_univ 1)
      rw [mem_meanInterval_iff, hlow_eq, hup_eq] at hμStar_mem
      exact hμStar_mem
    have hμ12_eq : μ12 = μStar := by
      change pairMidpoint (μ 0) (μ 1) (κ 0) (κ 1) = μStar
      rw [pairMidpoint_of_lt hlt01, ← hμStar_val, max_eq_right hmem_Icc.1, min_eq_left hmem_Icc.2]
    rw [hopt, hupper_formula μStar, ← hinter01, max_self, ← hμ12_eq]
    exact le_max_right _ _

/-- **Theorem 3.3 (Closed-Form Upper Variance under `K` Probabilities)** (`variance.tex:344-370`):
for `𝒫 = {P_1, ..., P_K}` with `μ_1 ≤ μ_2 ≤ ⋯ ≤ μ_K`,
`V̄(X) = max {max_{1 ≤ i ≤ K} (κ_i - μ_i^2), max_{1 ≤ i < j ≤ K} h_{ij}(μ_{ij})}`. -/
theorem upperVariance_eq_closedForm {K : ℕ} [NeZero K]
    (P : Fin K → Measure Ω) (hprob : ∀ i, IsProbabilityMeasure (P i))
    {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i))
    (hmono : Monotone (fun i ↦ ∫ ω, X ω ∂(P i))) :
    let μ : Fin K → ℝ := fun i ↦ ∫ ω, X ω ∂(P i)
    let κ : Fin K → ℝ := fun i ↦ ∫ ω, X ω ^ 2 ∂(P i)
    upperVariance (Set.range P) X = closedFormUpperVariance μ κ := by
  intro μ κ
  have hPset_ne : (Set.range P).Nonempty := ⟨P 0, 0, rfl⟩
  have hprob_set := isProbabilityMeasure_range P hprob
  have hX_set := (hasFiniteUpperSecondMoment_range_iff P X).mpr hX
  obtain ⟨μStar, ⟨hμStar_mem, hopt⟩, _⟩ :=
    existsUnique_upperVariance_minimizer hPset_ne hprob_set hX_set
  have hupper_formula : ∀ x : ℝ,
      upperExpectation (Set.range P) (fun ω ↦ (X ω - x) ^ 2) =
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ parabolaObj (μ i) (κ i) x) :=
    fun x ↦ upperExpectation_range_eq_sup'_parabola P hprob hX x
  let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin K × Fin K ↦ p.1 < p.2)
  have hpair_le : ∀ p ∈ pairs,
      parabolaObj (μ p.1) (κ p.1) (pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2)) ≤
        upperVariance (Set.range P) X := by
    intro p hp
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    let P2 : Fin 2 → Measure Ω := ![P p.1, P p.2]
    have hprob2 : ∀ i, IsProbabilityMeasure (P2 i) := fun i ↦ by fin_cases i <;> exact hprob _
    have hX2 : ∀ i, MemLp X 2 (P2 i) := fun i ↦ by fin_cases i <;> exact hX _
    have hsub2 := upperVariance_fin2 P2 hprob2 hX2 (hmono hp_lt.le)
    have hP2_sub : Set.range P2 ⊆ Set.range P := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨p.1, rfl⟩
      · exact ⟨p.2, rfl⟩
    have hV2_le : upperVariance (Set.range P2) X ≤ upperVariance (Set.range P) X := by
      rw [upperVariance_eq_sInf_univ (Set.range_nonempty P2)
          (by rintro _ ⟨i, rfl⟩; exact hprob2 i)
          ((hasFiniteUpperSecondMoment_range_iff P2 X).mpr hX2),
        upperVariance_eq_sInf_univ hPset_ne hprob_set hX_set]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨v, rfl⟩
      have hbdd : BddBelow
          (Set.range fun μ ↦ upperExpectation (Set.range P2) fun ω ↦ (X ω - μ) ^ 2) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨u, rfl⟩
        exact upperExpectation_sub_sq_nonneg (Set.range_nonempty P2)
          (by rintro _ ⟨i, rfl⟩; exact hprob2 i)
          ((hasFiniteUpperSecondMoment_range_iff P2 X).mpr hX2) u
      refine (csInf_le hbdd ⟨v, rfl⟩).trans ?_
      refine upperExpectation_le (Set.range_nonempty P2) fun Q hQ ↦ ?_
      exact integral_le_upperExpectation ((hX_set.sub_const hprob_set v).bddAbove_sq) (hP2_sub hQ)
    dsimp only at hsub2
    simp only [P2, Matrix.cons_val_zero, Matrix.cons_val_one] at hsub2
    rw [hsub2] at hV2_le
    exact (le_max_right _ _).trans hV2_le
  have hlower_bound : closedFormUpperVariance μ κ ≤ upperVariance (Set.range P) X := by
    dsimp only [closedFormUpperVariance]
    split_ifs with hp
    · refine max_le ?_ (Finset.sup'_le _ _ hpair_le)
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [hopt, hupper_formula μStar]
      exact (vertex_le_parabolaObj (μ i) (κ i) μStar).trans
        (Finset.le_sup' (fun k ↦ parabolaObj (μ k) (κ k) μStar) (Finset.mem_univ i))
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [hopt, hupper_formula μStar]
      exact (vertex_le_parabolaObj (μ i) (κ i) μStar).trans
        (Finset.le_sup' (fun k ↦ parabolaObj (μ k) (κ k) μStar) (Finset.mem_univ i))
  refine le_antisymm ?_ hlower_bound
  let M := closedFormUpperVariance μ κ
  have hsingle_le : ∀ i : Fin K, κ i - μ i ^ 2 ≤ M := by
    intro i
    have hle := Finset.le_sup' (fun j ↦ κ j - μ j ^ 2) (Finset.mem_univ i)
    dsimp only [M, closedFormUpperVariance]
    split_ifs with hp
    · exact hle.trans (le_max_left _ _)
    · exact hle
  let r : Fin K → ℝ := fun i ↦ Real.sqrt (M - (κ i - μ i ^ 2))
  have hr_sq : ∀ i : Fin K, r i ^ 2 = M - (κ i - μ i ^ 2) := fun i ↦
    Real.sq_sqrt (sub_nonneg.mpr (hsingle_le i))
  have hmem_sublevel : ∀ (i : Fin K) (x : ℝ),
      parabolaObj (μ i) (κ i) x ≤ M ↔ μ i - r i ≤ x ∧ x ≤ μ i + r i := by
    intro i x
    rw [parabolaObj_eq_vertex_add]
    have hsq_iff : (x - μ i) ^ 2 ≤ r i ^ 2 ↔ μ i - r i ≤ x ∧ x ≤ μ i + r i := by
      rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    rw [hr_sq i] at hsq_iff
    constructor
    · intro h; exact hsq_iff.mp (by linarith)
    · intro h; have := hsq_iff.mpr h; linarith
  have hpair_int : ∀ i j : Fin K, μ i - r i ≤ μ j + r j := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hmem : (i, j) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
      have hp : pairs.Nonempty := ⟨(i, j), hmem⟩
      have hmid_le : parabolaObj (μ i) (κ i) (pairMidpoint (μ i) (μ j) (κ i) (κ j)) ≤ M := by
        dsimp only [M, closedFormUpperVariance]
        simp only [pairs, hp, ↓reduceDIte]
        exact (Finset.le_sup' (fun p ↦
          parabolaObj (μ p.1) (κ p.1) (pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2))) hmem).trans
          (le_max_right _ _)
      let P2 : Fin 2 → Measure Ω := ![P i, P j]
      have hprob2 : ∀ a, IsProbabilityMeasure (P2 a) := fun a ↦ by fin_cases a <;> exact hprob _
      have hX2 : ∀ a, MemLp X 2 (P2 a) := fun a ↦ by fin_cases a <;> exact hX _
      have hV2 : upperVariance (Set.range P2) X ≤ M := by
        have hsub2 := upperVariance_fin2 P2 hprob2 hX2 (hmono hij.le)
        dsimp only at hsub2
        simp only [P2, Matrix.cons_val_zero, Matrix.cons_val_one] at hsub2
        rw [hsub2]
        exact max_le (max_le (hsingle_le i) (hsingle_le j)) hmid_le
      obtain ⟨yStar, ⟨_, hyOpt⟩, _⟩ := existsUnique_upperVariance_minimizer
        (Set.range_nonempty P2) (by rintro _ ⟨a, rfl⟩; exact hprob2 a)
        ((hasFiniteUpperSecondMoment_range_iff P2 X).mpr hX2)
      have hy_max : max (parabolaObj (μ i) (κ i) yStar) (parabolaObj (μ j) (κ j) yStar) ≤ M := by
        have huf := upperExpectation_range_eq_sup'_parabola P2 hprob2 hX2 yStar
        rw [sup'_fin2] at huf
        simp only [P2, Matrix.cons_val_zero, Matrix.cons_val_one] at huf
        rw [← huf, ← hyOpt]
        exact hV2
      have hi_mem := (hmem_sublevel i yStar).mp ((le_max_left _ _).trans hy_max)
      have hj_mem := (hmem_sublevel j yStar).mp ((le_max_right _ _).trans hy_max)
      linarith [hi_mem.1, hj_mem.2]
    · linarith [Real.sqrt_nonneg (M - (κ i - μ i ^ 2))]
    · have hmem : (j, i) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hji⟩
      have hp : pairs.Nonempty := ⟨(j, i), hmem⟩
      have hmid_le : parabolaObj (μ j) (κ j) (pairMidpoint (μ j) (μ i) (κ j) (κ i)) ≤ M := by
        dsimp only [M, closedFormUpperVariance]
        simp only [pairs, hp, ↓reduceDIte]
        exact (Finset.le_sup' (fun p ↦
          parabolaObj (μ p.1) (κ p.1) (pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2))) hmem).trans
          (le_max_right _ _)
      let P2 : Fin 2 → Measure Ω := ![P j, P i]
      have hprob2 : ∀ a, IsProbabilityMeasure (P2 a) := fun a ↦ by fin_cases a <;> exact hprob _
      have hX2 : ∀ a, MemLp X 2 (P2 a) := fun a ↦ by fin_cases a <;> exact hX _
      have hV2 : upperVariance (Set.range P2) X ≤ M := by
        have hsub2 := upperVariance_fin2 P2 hprob2 hX2 (hmono hji.le)
        dsimp only at hsub2
        simp only [P2, Matrix.cons_val_zero, Matrix.cons_val_one] at hsub2
        rw [hsub2]
        exact max_le (max_le (hsingle_le j) (hsingle_le i)) hmid_le
      obtain ⟨yStar, ⟨_, hyOpt⟩, _⟩ := existsUnique_upperVariance_minimizer
        (Set.range_nonempty P2) (by rintro _ ⟨a, rfl⟩; exact hprob2 a)
        ((hasFiniteUpperSecondMoment_range_iff P2 X).mpr hX2)
      have hy_max : max (parabolaObj (μ j) (κ j) yStar) (parabolaObj (μ i) (κ i) yStar) ≤ M := by
        have huf := upperExpectation_range_eq_sup'_parabola P2 hprob2 hX2 yStar
        rw [sup'_fin2] at huf
        simp only [P2, Matrix.cons_val_zero, Matrix.cons_val_one] at huf
        rw [← huf, ← hyOpt]
        exact hV2
      have hj_mem := (hmem_sublevel j yStar).mp ((le_max_left _ _).trans hy_max)
      have hi_mem := (hmem_sublevel i yStar).mp ((le_max_right _ _).trans hy_max)
      linarith [hi_mem.1, hj_mem.2]
  let x₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ μ i - r i)
  have hx₀_all : ∀ k : Fin K, parabolaObj (μ k) (κ k) x₀ ≤ M := by
    intro k
    refine (hmem_sublevel k x₀).mpr ⟨?_, ?_⟩
    · exact Finset.le_sup' (fun i ↦ μ i - r i) (Finset.mem_univ k)
    · exact Finset.sup'_le _ _ fun i _ ↦ hpair_int i k
  calc
    upperVariance (Set.range P) X
      ≤ upperExpectation (Set.range P) (fun ω ↦ (X ω - x₀) ^ 2) := by
          rw [upperVariance_eq_sInf_univ hPset_ne hprob_set hX_set]
          refine csInf_le ⟨0, ?_⟩ ⟨x₀, rfl⟩
          rintro _ ⟨v, rfl⟩
          exact upperExpectation_sub_sq_nonneg hPset_ne hprob_set hX_set v
    _ = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ parabolaObj (μ k) (κ k) x₀) :=
          hupper_formula x₀
    _ ≤ M := Finset.sup'_le _ _ fun k _ ↦ hx₀_all k

/-- **Algorithm Correctness (Unsorted Finite Family)** (`variance.tex:380-396`): sorting the
moment pairs by `μ` via `Tuple.sort μ` and applying `closedFormUpperVariance` computes `V̄(X)`
without assuming a priori ordering of `μ_1, ..., μ_K`. -/
theorem upperVariance_eq_sortedClosedForm {K : ℕ} [NeZero K]
    (P : Fin K → Measure Ω) (hprob : ∀ i, IsProbabilityMeasure (P i))
    {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) :
    let μ : Fin K → ℝ := fun i ↦ ∫ ω, X ω ∂(P i)
    let κ : Fin K → ℝ := fun i ↦ ∫ ω, X ω ^ 2 ∂(P i)
    upperVariance (Set.range P) X = sortedClosedFormUpperVariance μ κ := by
  intro μ κ
  let σ : Equiv.Perm (Fin K) := Tuple.sort μ
  have hrange : Set.range (P ∘ σ) = Set.range P := σ.surjective.range_comp P
  rw [← hrange]
  exact upperVariance_eq_closedForm (P ∘ σ) (fun i ↦ hprob (σ i)) (fun i ↦ hX (σ i))
    (Tuple.monotone_sort μ)

/-- **Closed-Form Lower Variance** (`variance.tex:398`):
`V̲(X) = min_{1 ≤ i ≤ K} (κ_i - μ_i^2)`. -/
theorem lowerVariance_eq_closedForm {K : ℕ} [NeZero K]
    (P : Fin K → Measure Ω) (hprob : ∀ i, IsProbabilityMeasure (P i))
    {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) :
    let μ : Fin K → ℝ := fun i ↦ ∫ ω, X ω ∂(P i)
    let κ : Fin K → ℝ := fun i ↦ ∫ ω, X ω ^ 2 ∂(P i)
    lowerVariance (Set.range P) X = closedFormLowerVariance μ κ := by
  intro μ κ
  have hPset_ne : (Set.range P).Nonempty := ⟨P 0, 0, rfl⟩
  have hprob_set := isProbabilityMeasure_range P hprob
  have hX_set := (hasFiniteUpperSecondMoment_range_iff P X).mpr hX
  rw [lowerVariance_eq_sInf hPset_ne hprob_set hX_set]
  have hvar_eq : ∀ i : Fin K, Var[X; P i] = κ i - μ i ^ 2 := by
    intro i
    have := hprob i
    have h0 := integral_sub_sq_eq_variance_add (hX i) 0
    have hq := integral_sub_sq_eq_quadratic (hX i) 0
    simp only [sub_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h0 hq
    dsimp only [μ, κ]
    linarith
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [← hvar_eq i]
    exact csInf_le ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact variance_nonneg X Q⟩ ⟨P i, ⟨i, rfl⟩, rfl⟩
  · refine le_csInf (hPset_ne.image _) ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    beta_reduce
    rw [hvar_eq i]
    exact Finset.inf'_le _ (Finset.mem_univ i)

/-- **Corollary 3.4 (Pairwise Reduction of Upper Variance)** (`variance.tex:372-376`): for
`K ≥ 2` (`1 ≤ i < j ≤ K` nonempty), `V̄(X) = max_{1 ≤ i < j ≤ K} V̄_{ij}(X)` where `V̄_{ij}(X)`
is the upper variance under `{P_i, P_j}`. -/
theorem upperVariance_eq_sup'_pairUpperVariance {K : ℕ} [NeZero K]
    (P : Fin K → Measure Ω) (hprob : ∀ i, IsProbabilityMeasure (P i))
    {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i))
    (hmono : Monotone (fun i ↦ ∫ ω, X ω ∂(P i)))
    (hp : ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin K × Fin K ↦ p.1 < p.2)).Nonempty) :
    upperVariance (Set.range P) X =
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin K × Fin K ↦ p.1 < p.2)).sup' hp
        (fun p ↦ upperVariance (Set.range (![P p.1, P p.2])) X) := by
  let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin K × Fin K ↦ p.1 < p.2)
  let μ : Fin K → ℝ := fun i ↦ ∫ ω, X ω ∂(P i)
  let κ : Fin K → ℝ := fun i ↦ ∫ ω, X ω ^ 2 ∂(P i)
  have hpair_eq : ∀ p ∈ pairs,
      upperVariance (Set.range (![P p.1, P p.2])) X =
        max (max (κ p.1 - μ p.1 ^ 2) (κ p.2 - μ p.2 ^ 2))
          (parabolaObj (μ p.1) (κ p.1) (pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2))) := by
    intro p hp_mem
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp_mem).2
    let P2 : Fin 2 → Measure Ω := ![P p.1, P p.2]
    have hprob2 : ∀ i, IsProbabilityMeasure (P2 i) := fun i ↦ by fin_cases i <;> exact hprob _
    have hX2 : ∀ i, MemLp X 2 (P2 i) := fun i ↦ by fin_cases i <;> exact hX _
    have hsub := upperVariance_fin2 P2 hprob2 hX2 (hmono hp_lt.le)
    dsimp only at hsub
    simp only [P2, Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
    exact hsub
  rw [upperVariance_eq_closedForm P hprob hX hmono]
  dsimp only [closedFormUpperVariance]
  simp only [hp, ↓reduceDIte]
  refine le_antisymm ?_ ?_
  · refine max_le ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      obtain ⟨⟨a, b⟩, hab_mem⟩ := hp
      by_cases hia : i = a
      · subst hia
        have hle := Finset.le_sup'
          (fun p ↦ upperVariance (Set.range (![P p.1, P p.2])) X) hab_mem
        rw [hpair_eq (i, b) hab_mem] at hle
        exact ((le_max_left _ _).trans (le_max_left _ _)).trans hle
      · rcases lt_or_gt_of_ne hia with hilt | higt
        · have hmem : (i, a) ∈ pairs :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hilt⟩
          have hle := Finset.le_sup'
            (fun p ↦ upperVariance (Set.range (![P p.1, P p.2])) X) hmem
          rw [hpair_eq (i, a) hmem] at hle
          exact ((le_max_left _ _).trans (le_max_left _ _)).trans hle
        · have hmem : (a, i) ∈ pairs :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, higt⟩
          have hle := Finset.le_sup'
            (fun p ↦ upperVariance (Set.range (![P p.1, P p.2])) X) hmem
          rw [hpair_eq (a, i) hmem] at hle
          exact ((le_max_right _ _).trans (le_max_left _ _)).trans hle
    · refine Finset.sup'_le _ _ fun p hp_mem ↦ ?_
      have hle := Finset.le_sup'
        (fun q ↦ upperVariance (Set.range (![P q.1, P q.2])) X) hp_mem
      rw [hpair_eq p hp_mem] at hle
      exact (le_max_right _ _).trans hle
  · refine Finset.sup'_le _ _ fun p hp_mem ↦ ?_
    rw [hpair_eq p hp_mem]
    refine max_le (max_le ?_ ?_) ?_
    · exact (Finset.le_sup' (fun i ↦ κ i - μ i ^ 2) (Finset.mem_univ p.1)).trans
        (le_max_left _ _)
    · exact (Finset.le_sup' (fun i ↦ κ i - μ i ^ 2) (Finset.mem_univ p.2)).trans
        (le_max_left _ _)
    · exact (Finset.le_sup' (fun q ↦
        parabolaObj (μ q.1) (κ q.1) (pairMidpoint (μ q.1) (μ q.2) (κ q.1) (κ q.2))) hp_mem).trans
        (le_max_right _ _)

end FiniteFamilyUpperVariance

end Papers.arxiv_2311_12413
