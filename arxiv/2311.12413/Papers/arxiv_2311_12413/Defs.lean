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

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Sublinear Expectations, Convex Hulls of Probabilities, and Upper/Lower Variances

This module formalizes the foundational definitions and properties of upper and lower expectations,
convex hulls of sets of probability measures, mean-uncertainty intervals, and upper and lower
variances from Section 2 of Li, Yu, and Zheng (`arXiv:2311.12413`).

## Main declarations

* `Papers.«arxiv-2311.12413».HasFiniteUpperSecondMoment`: uniform square-integrability
  `𝔼^𝒫[X^2] < ∞` over a family `Pset` of probability measures.
* `Papers.«arxiv-2311.12413».upperExpectation`, `Papers.«arxiv-2311.12413».lowerExpectation`:
  sublinear upper expectation `𝔼^𝒫[X] = sup_{P ∈ 𝒫} E_P[X]` and conjugate lower expectation
  `-𝔼^𝒫[-X]`, with monotonicity, constant preservation, sub-additivity, and positive homogeneity.
* `Papers.«arxiv-2311.12413».measureConvexHull`, `Papers.«arxiv-2311.12413».simplexMixture`:
  finite convex combinations `co(𝒫)` of probability measures and simplex mixtures
  `P_λ = ∑ i, λ_i P_i` for `λ : Convexity.StdSimplex ℝ (Fin K)`.
* `Papers.«arxiv-2311.12413».upperMean`, `Papers.«arxiv-2311.12413».lowerMean`,
  `Papers.«arxiv-2311.12413».meanInterval`: upper mean `μ̄_X`, lower mean `μ̲_X`, and compact
  mean-uncertainty interval `M_X = [μ̲_X, μ̄_X]`.
* `Papers.«arxiv-2311.12413».upperVariance`, `Papers.«arxiv-2311.12413».lowerVariance`: upper
  variance `V̄(X) = min_{μ ∈ M_X} 𝔼^𝒫[(X - μ)^2]` and lower variance
  `V̲(X) = min_{μ ∈ M_X} (-𝔼^𝒫[-(X - μ)^2])`, unconstrained infimum characterizations, and
  existence and uniqueness of the optimal mean parameter `μ* ∈ M_X`.

## Source correspondence

Reference: `variance.tex` (`arXiv:2311.12413`, Section 2).

* Section 2 (`variance.tex:156-168`): `upperExpectation`, `lowerExpectation`,
  `upperExpectation_mono`, `upperExpectation_const`, `upperExpectation_add_le`,
  `upperExpectation_smul_of_nonneg`, `measureConvexHull`, `upperExpectation_measureConvexHull`.
* Section 2 (`variance.tex:169-181`): `upperMean`, `lowerMean`, `meanInterval`,
  `integral_sub_sq_eq_variance_add`, `variance_eq_sInf_integral_sub_sq`.
* Definition (`variance.tex:184-192`), Remark (`variance.tex:193-196`), and display
  (`variance.tex:198`): `upperVariance`, `lowerVariance`, `upperVariance_eq_sInf_univ`,
  `lowerVariance_eq_sInf_univ`, `strictConvexOn_upperExpectation_sub_sq`,
  `existsUnique_upperVariance_minimizer`.
* Section 2 finite family (`variance.tex:243-246`): `simplexMixture`,
  `mem_measureConvexHull_range_iff`, `integral_simplexMixture`, `variance_simplexMixture`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology Pointwise

namespace Papers.arxiv_2311_12413

section MomentAndExpectation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform finite upper second moment `𝔼^𝒫[X^2] < ∞` over a family `Pset` of measures: every
`P ∈ Pset` makes `X` square-integrable (`MemLp X 2 P`) and `{E_P[X^2] | P ∈ Pset}` is bounded
above. -/
@[expose, nolint defsWithUnderscore]
def HasFiniteUpperSecondMoment (Pset : Set (Measure Ω)) (X : Ω → ℝ) : Prop :=
  (∀ P ∈ Pset, MemLp X 2 P) ∧ BddAbove ((fun P ↦ ∫ ω, X ω ^ 2 ∂P) '' Pset)

/-- Definitional unfolding of `HasFiniteUpperSecondMoment`. -/
theorem hasFiniteUpperSecondMoment_def (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    HasFiniteUpperSecondMoment Pset X =
      ((∀ P ∈ Pset, MemLp X 2 P) ∧ BddAbove ((fun P ↦ ∫ ω, X ω ^ 2 ∂P) '' Pset)) := by rfl

/-- Characterization of `HasFiniteUpperSecondMoment`. -/
@[simp] theorem hasFiniteUpperSecondMoment_iff {Pset : Set (Measure Ω)} {X : Ω → ℝ} :
    HasFiniteUpperSecondMoment Pset X ↔
      (∀ P ∈ Pset, MemLp X 2 P) ∧ BddAbove ((fun P ↦ ∫ ω, X ω ^ 2 ∂P) '' Pset) := Iff.rfl

theorem HasFiniteUpperSecondMoment.memLp {Pset : Set (Measure Ω)} {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) {P : Measure Ω} (hP : P ∈ Pset) : MemLp X 2 P :=
  hX.1 P hP

theorem HasFiniteUpperSecondMoment.bddAbove_sq {Pset : Set (Measure Ω)} {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) : BddAbove ((fun P ↦ ∫ ω, X ω ^ 2 ∂P) '' Pset) :=
  hX.2

theorem HasFiniteUpperSecondMoment.integrable_sq {Pset : Set (Measure Ω)} {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) {P : Measure Ω} (hP : P ∈ Pset) :
    Integrable (fun ω ↦ X ω ^ 2) P :=
  (hX.memLp hP).integrable_sq

theorem HasFiniteUpperSecondMoment.integrable {Pset : Set (Measure Ω)} {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) {P : Measure Ω} (hP : P ∈ Pset)
    [IsProbabilityMeasure P] : Integrable X P :=
  (hX.memLp hP).integrable one_le_two

theorem HasFiniteUpperSecondMoment.bddAbove_integral {Pset : Set (Measure Ω)} {X : Ω → ℝ}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) (hX : HasFiniteUpperSecondMoment Pset X) :
    BddAbove ((fun P ↦ ∫ ω, X ω ∂P) '' Pset) := by
  obtain ⟨M, hM⟩ := hX.bddAbove_sq
  refine ⟨(M + 1) / 2, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have := hprob P hP
  have h1 : Integrable X P := hX.integrable hP
  have h2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq hP
  have hpt : ∀ ω, X ω ≤ (X ω ^ 2 + 1) / 2 := fun ω ↦ by nlinarith [sq_nonneg (X ω - 1)]
  have hint : ∫ ω, X ω ∂P ≤ ∫ ω, (X ω ^ 2 + 1) / 2 ∂P :=
    integral_mono h1 ((h2.add (integrable_const 1)).div_const 2) hpt
  have heval : ∫ ω, (X ω ^ 2 + 1) / 2 ∂P = ((∫ ω, X ω ^ 2 ∂P) + 1) / 2 := by
    rw [integral_div, integral_add (f := fun ω ↦ X ω ^ 2) (g := fun _ ↦ (1 : ℝ))
      h2 (integrable_const 1), integral_const]
    simp
  have hle : ∫ ω, X ω ^ 2 ∂P ≤ M := hM ⟨P, hP, rfl⟩
  linarith

theorem HasFiniteUpperSecondMoment.bddBelow_integral {Pset : Set (Measure Ω)} {X : Ω → ℝ}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) (hX : HasFiniteUpperSecondMoment Pset X) :
    BddBelow ((fun P ↦ ∫ ω, X ω ∂P) '' Pset) := by
  obtain ⟨M, hM⟩ := hX.bddAbove_sq
  refine ⟨-((M + 1) / 2), ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have := hprob P hP
  have h1 : Integrable X P := hX.integrable hP
  have h2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq hP
  have hpt : ∀ ω, -((X ω ^ 2 + 1) / 2) ≤ X ω := fun ω ↦ by nlinarith [sq_nonneg (X ω + 1)]
  have hint : ∫ ω, -((X ω ^ 2 + 1) / 2) ∂P ≤ ∫ ω, X ω ∂P :=
    integral_mono ((h2.add (integrable_const 1)).div_const 2).neg h1 hpt
  have heval : ∫ ω, -((X ω ^ 2 + 1) / 2) ∂P = -(((∫ ω, X ω ^ 2 ∂P) + 1) / 2) := by
    rw [integral_neg, integral_div, integral_add (f := fun ω ↦ X ω ^ 2) (g := fun _ ↦ (1 : ℝ))
      h2 (integrable_const 1), integral_const]
    simp
  have hle : ∫ ω, X ω ^ 2 ∂P ≤ M := hM ⟨P, hP, rfl⟩
  linarith

theorem HasFiniteUpperSecondMoment.sub_const {Pset : Set (Measure Ω)} {X : Ω → ℝ}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) (hX : HasFiniteUpperSecondMoment Pset X) (μ : ℝ) :
    HasFiniteUpperSecondMoment Pset (fun ω ↦ X ω - μ) := by
  refine ⟨fun P hP ↦ ?_, ?_⟩
  · have := hprob P hP
    exact (hX.memLp hP).sub (memLp_const μ)
  · obtain ⟨M, hM⟩ := hX.bddAbove_sq
    refine ⟨2 * M + 2 * μ ^ 2, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have := hprob P hP
    have h2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq hP
    have hpt : ∀ ω, (X ω - μ) ^ 2 ≤ 2 * X ω ^ 2 + 2 * μ ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg (X ω + μ)]
    have hint : ∫ ω, (X ω - μ) ^ 2 ∂P ≤ ∫ ω, (2 * X ω ^ 2 + 2 * μ ^ 2) ∂P :=
      integral_mono ((hX.memLp hP).sub (memLp_const μ)).integrable_sq
        ((h2.const_mul 2).add (integrable_const (2 * μ ^ 2))) hpt
    have heval : ∫ ω, (2 * X ω ^ 2 + 2 * μ ^ 2) ∂P = 2 * (∫ ω, X ω ^ 2 ∂P) + 2 * μ ^ 2 := by
      rw [integral_add (f := fun ω ↦ 2 * X ω ^ 2) (g := fun _ ↦ 2 * μ ^ 2)
        (h2.const_mul 2) (integrable_const _), integral_const_mul, integral_const]
      simp
    have hle : ∫ ω, X ω ^ 2 ∂P ≤ M := hM ⟨P, hP, rfl⟩
    linarith

/-- For a finite indexed family `Set.range P` (`P : Fin K → Measure Ω`),
`HasFiniteUpperSecondMoment` reduces to `MemLp X 2 (P i)` for every `i`. -/
theorem hasFiniteUpperSecondMoment_range_iff {K : ℕ} (P : Fin K → Measure Ω) (X : Ω → ℝ) :
    HasFiniteUpperSecondMoment (Set.range P) X ↔ ∀ i : Fin K, MemLp X 2 (P i) := by
  refine ⟨fun h i ↦ h.1 (P i) ⟨i, rfl⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact h i
  · have hfin : ((fun Q ↦ ∫ ω, X ω ^ 2 ∂Q) '' Set.range P).Finite :=
      (Set.finite_range P).image _
    exact hfin.bddAbove

/-- The upper expectation `𝔼^𝒫[X] = sup_{P ∈ 𝒫} E_P[X]` induced by a set `Pset` of probability
measures (`variance.tex:157`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def upperExpectation (Pset : Set (Measure Ω)) (X : Ω → ℝ) : ℝ :=
  sSup ((fun P ↦ ∫ ω, X ω ∂P) '' Pset)

/-- Definitional unfolding of `upperExpectation`. -/
theorem upperExpectation_def (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    upperExpectation Pset X = sSup ((fun P ↦ ∫ ω, X ω ∂P) '' Pset) := by rfl

/-- Evaluation formula for `upperExpectation`. -/
theorem upperExpectation_apply (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    upperExpectation Pset X = sSup ((fun P ↦ ∫ ω, X ω ∂P) '' Pset) := by rfl

/-- The conjugate lower expectation `𝔼̲^𝒫[X] = -𝔼^𝒫[-X]` (`variance.tex:169`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lowerExpectation (Pset : Set (Measure Ω)) (X : Ω → ℝ) : ℝ :=
  -upperExpectation Pset (fun ω ↦ -X ω)

/-- Definitional unfolding of `lowerExpectation`. -/
theorem lowerExpectation_def (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    lowerExpectation Pset X = -upperExpectation Pset (fun ω ↦ -X ω) := by rfl

/-- Evaluation formula for `lowerExpectation`. -/
theorem lowerExpectation_apply (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    lowerExpectation Pset X = -upperExpectation Pset (fun ω ↦ -X ω) := by rfl

theorem integral_le_upperExpectation {Pset : Set (Measure Ω)} {X : Ω → ℝ}
    (hbdd : BddAbove ((fun P ↦ ∫ ω, X ω ∂P) '' Pset)) {P : Measure Ω} (hP : P ∈ Pset) :
    ∫ ω, X ω ∂P ≤ upperExpectation Pset X :=
  le_csSup hbdd ⟨P, hP, rfl⟩

theorem upperExpectation_le {Pset : Set (Measure Ω)} {X : Ω → ℝ} (hPset : Pset.Nonempty) {c : ℝ}
    (hc : ∀ P ∈ Pset, ∫ ω, X ω ∂P ≤ c) : upperExpectation Pset X ≤ c :=
  csSup_le (hPset.image _) (by rintro _ ⟨P, hP, rfl⟩; exact hc P hP)

/-- Lower expectation equals the infimum of expectations `inf_{P ∈ 𝒫} E_P[X]`. -/
theorem lowerExpectation_eq_sInf (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    lowerExpectation Pset X = sInf ((fun P ↦ ∫ ω, X ω ∂P) '' Pset) := by
  rw [lowerExpectation_apply, upperExpectation_apply]
  have himg : ((fun P ↦ ∫ ω, -X ω ∂P) '' Pset) = -((fun P ↦ ∫ ω, X ω ∂P) '' Pset) := by
    ext y
    simp only [Set.mem_image, integral_neg, Set.mem_neg]
    exact ⟨fun ⟨P, hP, hy⟩ ↦ ⟨P, hP, by linarith⟩, fun ⟨P, hP, hy⟩ ↦ ⟨P, hP, by linarith⟩⟩
  rw [himg, Real.sSup_neg, neg_neg]

theorem lowerExpectation_le_integral {Pset : Set (Measure Ω)} {X : Ω → ℝ}
    (hbdd : BddBelow ((fun P ↦ ∫ ω, X ω ∂P) '' Pset)) {P : Measure Ω} (hP : P ∈ Pset) :
    lowerExpectation Pset X ≤ ∫ ω, X ω ∂P := by
  rw [lowerExpectation_eq_sInf]
  exact csInf_le hbdd ⟨P, hP, rfl⟩

/-- Monotonicity of upper expectation (`variance.tex:160`). -/
theorem upperExpectation_mono {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty) {X Y : Ω → ℝ}
    (hX : ∀ P ∈ Pset, Integrable X P) (hY : ∀ P ∈ Pset, Integrable Y P)
    (hbddY : BddAbove ((fun P ↦ ∫ ω, Y ω ∂P) '' Pset)) (hXY : X ≤ Y) :
    upperExpectation Pset X ≤ upperExpectation Pset Y :=
  upperExpectation_le hPset fun P hP ↦
    (integral_mono (hX P hP) (hY P hP) hXY).trans (integral_le_upperExpectation hbddY hP)

/-- Constant preservation of upper expectation (`variance.tex:161`). -/
theorem upperExpectation_const {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) (c : ℝ) :
    upperExpectation Pset (fun _ ↦ c) = c := by
  have himg : ((fun P ↦ ∫ _ : Ω, c ∂P) '' Pset) = {c} := by
    ext y
    simp only [Set.mem_image, integral_const, smul_eq_mul, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨P, hP, rfl⟩
      have := hprob P hP
      simp
    · rintro rfl
      obtain ⟨P, hP⟩ := hPset
      have := hprob P hP
      exact ⟨P, hP, by simp⟩
  rw [upperExpectation_apply, himg, csSup_singleton]

/-- Sub-additivity of upper expectation (`variance.tex:162`). -/
theorem upperExpectation_add_le {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty) {X Y : Ω → ℝ}
    (hX : ∀ P ∈ Pset, Integrable X P) (hY : ∀ P ∈ Pset, Integrable Y P)
    (hbddX : BddAbove ((fun P ↦ ∫ ω, X ω ∂P) '' Pset))
    (hbddY : BddAbove ((fun P ↦ ∫ ω, Y ω ∂P) '' Pset)) :
    upperExpectation Pset (fun ω ↦ X ω + Y ω) ≤ upperExpectation Pset X + upperExpectation Pset Y :=
  upperExpectation_le hPset fun P hP ↦ by
    rw [integral_add (hX P hP) (hY P hP)]
    exact add_le_add (integral_le_upperExpectation hbddX hP) (integral_le_upperExpectation hbddY hP)

/-- Positive homogeneity of upper expectation (`variance.tex:163`). -/
theorem upperExpectation_smul_of_nonneg {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    {X : Ω → ℝ} (hbdd : BddAbove ((fun P ↦ ∫ ω, X ω ∂P) '' Pset)) {c : ℝ} (hc : 0 ≤ c) :
    upperExpectation Pset (fun ω ↦ c * X ω) = c * upperExpectation Pset X := by
  have himg : ((fun P ↦ ∫ ω, c * X ω ∂P) '' Pset) =
      (c * ·) '' ((fun P ↦ ∫ ω, X ω ∂P) '' Pset) := by
    ext y
    simp only [Set.mem_image, integral_const_mul]
    exact ⟨fun ⟨P, hP, hy⟩ ↦ ⟨∫ ω, X ω ∂P, ⟨P, hP, rfl⟩, hy⟩,
      fun ⟨_, ⟨P, hP, rfl⟩, hy⟩ ↦ ⟨P, hP, hy⟩⟩
  rw [upperExpectation_apply, upperExpectation_apply, himg]
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp [hPset.image _]
  · exact ((OrderIso.mulLeft₀ c hpos).map_csSup' (hPset.image _) hbdd).symm

/-- For a nonempty finite family `P : Fin K → Measure Ω`, `upperExpectation (Set.range P) X`
equals the finite supremum `Finset.univ.sup' _ (fun i ↦ ∫ ω, X ω ∂(P i))`. -/
theorem upperExpectation_range_eq_sup' {K : ℕ} [NeZero K] (P : Fin K → Measure Ω) (X : Ω → ℝ) :
    upperExpectation (Set.range P) X =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∫ ω, X ω ∂(P i)) := by
  rw [upperExpectation_apply]
  have himg : ((fun Q ↦ ∫ ω, X ω ∂Q) '' Set.range P) =
      ↑(Finset.univ.image (fun i ↦ ∫ ω, X ω ∂(P i))) := by
    ext y
    simp [eq_comm]
  rw [himg, Finset.sup'_eq_csSup_image]
  simp

end MomentAndExpectation

section ConvexHullAndMeans

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The convex hull `co(𝒫)` of a set `Pset` of measures, consisting of all finite convex
combinations `∑ i : Fin n, w i • P i` with `∑ i, w i = 1` and `P i ∈ Pset` (`variance.tex:167`). -/
@[expose, nolint defsWithUnderscore]
def measureConvexHull (Pset : Set (Measure Ω)) : Set (Measure Ω) :=
  {Q | ∃ (n : ℕ) (w : Fin n → ℝ≥0) (P : Fin n → Measure Ω),
    (∑ i, w i = 1) ∧ (∀ i, P i ∈ Pset) ∧ Q = ∑ i, w i • P i}

/-- Definitional characterization of membership in `measureConvexHull Pset`. -/
theorem mem_measureConvexHull_iff {Pset : Set (Measure Ω)} {Q : Measure Ω} :
    Q ∈ measureConvexHull Pset ↔
      ∃ (n : ℕ) (w : Fin n → ℝ≥0) (P : Fin n → Measure Ω),
        (∑ i, w i = 1) ∧ (∀ i, P i ∈ Pset) ∧ Q = ∑ i, w i • P i := Iff.rfl

theorem subset_measureConvexHull (Pset : Set (Measure Ω)) : Pset ⊆ measureConvexHull Pset := by
  intro P hP
  refine ⟨1, fun _ ↦ 1, fun _ ↦ P, by simp, fun _ ↦ hP, by simp⟩

theorem measureConvexHull_nonempty_iff {Pset : Set (Measure Ω)} :
    (measureConvexHull Pset).Nonempty ↔ Pset.Nonempty := by
  refine ⟨?_, fun h ↦ h.mono (subset_measureConvexHull Pset)⟩
  rintro ⟨Q, n, w, P, hsum, hP, _⟩
  have hn : 0 < n := by
    by_contra h0
    simp only [not_lt, nonpos_iff_eq_zero] at h0
    subst h0
    simp at hsum
  exact ⟨P ⟨0, hn⟩, hP ⟨0, hn⟩⟩

theorem isProbabilityMeasure_of_mem_measureConvexHull {Pset : Set (Measure Ω)}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {Q : Measure Ω} (hQ : Q ∈ measureConvexHull Pset) :
    IsProbabilityMeasure Q := by
  obtain ⟨n, w, P, hsum, hP, rfl⟩ := hQ
  refine ⟨?_⟩
  have hsum_univ : ∀ s : Finset (Fin n),
      (∑ i ∈ s, w i • P i) Set.univ = ∑ i ∈ s, (w i : ℝ≥0∞) * P i Set.univ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp [Finset.sum_insert ha, ih]
  rw [hsum_univ]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), (w i : ℝ≥0∞) * P i Set.univ = (w i : ℝ≥0∞) := by
    intro i _
    have := hprob (P i) (hP i)
    simp
  rw [Finset.sum_congr rfl h1]
  exact_mod_cast hsum

/-- `measureConvexHull Pset` is closed under convex combinations `(1 - t) • Q₁ + t • Q₂` for
`t ∈ [0, 1]`. -/
theorem convexComb_mem_measureConvexHull {Pset : Set (Measure Ω)} {Q₁ Q₂ : Measure Ω}
    (hQ₁ : Q₁ ∈ measureConvexHull Pset) (hQ₂ : Q₂ ∈ measureConvexHull Pset) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    Real.toNNReal (1 - t) • Q₁ + Real.toNNReal t • Q₂ ∈ measureConvexHull Pset := by
  obtain ⟨n₁, w₁, P₁, hw₁, hP₁, rfl⟩ := hQ₁
  obtain ⟨n₂, w₂, P₂, hw₂, hP₂, rfl⟩ := hQ₂
  let a : ℝ≥0 := Real.toNNReal (1 - t)
  let b : ℝ≥0 := Real.toNNReal t
  have hab : a + b = 1 := by
    ext
    simp [a, b, Real.coe_toNNReal _ (sub_nonneg.mpr ht.2), Real.coe_toNNReal _ ht.1]
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let w : Fin (n₁ + n₂) → ℝ≥0 := fun k ↦
    Sum.elim (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j) (e.symm k)
  let P : Fin (n₁ + n₂) → Measure Ω := fun k ↦ Sum.elim P₁ P₂ (e.symm k)
  refine ⟨n₁ + n₂, w, P, ?_, ?_, ?_⟩
  · rw [← Equiv.sum_comp e]
    simp [w, Fintype.sum_sum_type, ← Finset.mul_sum, hw₁, hw₂, hab]
  · intro k
    cases hk : e.symm k with
    | inl i => simp [P, hk, hP₁ i]
    | inr j => simp [P, hk, hP₂ j]
  · rw [← Equiv.sum_comp e]
    simp [w, P, a, b, Fintype.sum_sum_type, Finset.smul_sum, mul_smul]

theorem integral_finset_nnreal_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0)
    (P : ι → Measure Ω) (X : Ω → ℝ) (hX : ∀ i ∈ s, Integrable X (P i)) :
    ∫ ω, X ω ∂(∑ i ∈ s, w i • P i) = ∑ i ∈ s, (w i : ℝ) * ∫ ω, X ω ∂(P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable X (w a • P a) :=
      (hX a (Finset.mem_insert_self a s)).smul_measure (by simp)
    have hs_int : Integrable X (∑ i ∈ s, w i • P i) := by
      have hsub : ∀ i ∈ s, Integrable X (P i) := fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
      clear ha_int ih ha hX
      induction s using Finset.induction_on with
      | empty => exact integrable_zero_measure
      | @insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact ((hsub b (Finset.mem_insert_self b t)).smul_measure (by simp)).add_measure
          (iht fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert ha, integral_add_measure ha_int hs_int,
      integral_smul_nnreal_measure, Finset.sum_insert ha,
      ih (fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)), NNReal.smul_def, smul_eq_mul]

theorem memLp_two_finset_nnreal_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0)
    (P : ι → Measure Ω) (X : Ω → ℝ) (hX : ∀ i ∈ s, MemLp X 2 (P i)) :
    MemLp X 2 (∑ i ∈ s, w i • P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine MemLp.add_measure ?_ (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))
    exact (hX a (Finset.mem_insert_self a s)).smul_measure (by simp)

theorem hasFiniteUpperSecondMoment_measureConvexHull {Pset : Set (Measure Ω)} {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    HasFiniteUpperSecondMoment (measureConvexHull Pset) X := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, w, R, _, hR, rfl⟩
    exact memLp_two_finset_nnreal_smul Finset.univ w R X fun i _ ↦ hX.memLp (hR i)
  · obtain ⟨M, hM⟩ := hX.bddAbove_sq
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨Q, ⟨n, w, R, hsum, hR, rfl⟩, rfl⟩
    dsimp only
    rw [integral_finset_nnreal_smul Finset.univ w R (fun ω ↦ X ω ^ 2)
      (fun i _ ↦ hX.integrable_sq (hR i))]
    calc
      ∑ i : Fin n, (w i : ℝ) * ∫ ω, X ω ^ 2 ∂(R i)
        ≤ ∑ i : Fin n, (w i : ℝ) * max M 0 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            ((hM ⟨R i, hR i, rfl⟩).trans (le_max_left M 0)) (NNReal.coe_nonneg _)
      _ = (∑ i : Fin n, (w i : ℝ)) * max M 0 := by rw [Finset.sum_mul]
      _ = max M 0 := by
          have hw : (∑ i : Fin n, (w i : ℝ)) = 1 := by exact_mod_cast hsum
          rw [hw, one_mul]

/-- The upper expectation over `co(𝒫)` coincides with the upper expectation over `Pset`
(`variance.tex:168`). -/
theorem upperExpectation_measureConvexHull {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    {X : Ω → ℝ} (hint : ∀ P ∈ Pset, Integrable X P)
    (hbdd : BddAbove ((fun P ↦ ∫ ω, X ω ∂P) '' Pset)) :
    upperExpectation (measureConvexHull Pset) X = upperExpectation Pset X := by
  refine le_antisymm ?_ ?_
  · refine upperExpectation_le (measureConvexHull_nonempty_iff.mpr hPset) ?_
    rintro _ ⟨n, w, R, hsum, hR, rfl⟩
    rw [integral_finset_nnreal_smul Finset.univ w R X (fun i _ ↦ hint (R i) (hR i))]
    calc
      ∑ i : Fin n, (w i : ℝ) * ∫ ω, X ω ∂(R i)
        ≤ ∑ i : Fin n, (w i : ℝ) * upperExpectation Pset X := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (integral_le_upperExpectation hbdd (hR i))
            (NNReal.coe_nonneg _)
      _ = (∑ i : Fin n, (w i : ℝ)) * upperExpectation Pset X := by rw [Finset.sum_mul]
      _ = upperExpectation Pset X := by
          have hw : (∑ i : Fin n, (w i : ℝ)) = 1 := by exact_mod_cast hsum
          rw [hw, one_mul]
  · refine upperExpectation_le hPset fun P hP ↦ ?_
    refine le_csSup ?_ ⟨P, subset_measureConvexHull Pset hP, rfl⟩
    refine ⟨upperExpectation Pset X, ?_⟩
    rintro _ ⟨Q, ⟨n, w, R, hsum, hR, rfl⟩, rfl⟩
    dsimp only
    rw [integral_finset_nnreal_smul Finset.univ w R X (fun i _ ↦ hint (R i) (hR i))]
    calc
      ∑ i : Fin n, (w i : ℝ) * ∫ ω, X ω ∂(R i)
        ≤ ∑ i : Fin n, (w i : ℝ) * upperExpectation Pset X := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (integral_le_upperExpectation hbdd (hR i))
            (NNReal.coe_nonneg _)
      _ = (∑ i : Fin n, (w i : ℝ)) * upperExpectation Pset X := by rw [Finset.sum_mul]
      _ = upperExpectation Pset X := by
          have hw : (∑ i : Fin n, (w i : ℝ)) = 1 := by exact_mod_cast hsum
          rw [hw, one_mul]

/-- The finite convex mixture `P_λ = ∑ i : Fin K, λ_i P_i` (`variance.tex:244`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def simplexMixture {K : ℕ} (P : Fin K → Measure Ω)
    (w : Convexity.StdSimplex ℝ (Fin K)) : Measure Ω :=
  ∑ i : Fin K, ENNReal.ofReal (w.weights i) • P i

/-- Definitional unfolding of `simplexMixture`. -/
theorem simplexMixture_def {K : ℕ} (P : Fin K → Measure Ω)
    (w : Convexity.StdSimplex ℝ (Fin K)) :
    simplexMixture P w = ∑ i : Fin K, ENNReal.ofReal (w.weights i) • P i := by rfl

theorem simplexMixture_eq_nnreal_sum {K : ℕ} (P : Fin K → Measure Ω)
    (w : Convexity.StdSimplex ℝ (Fin K)) :
    simplexMixture P w = ∑ i : Fin K, Real.toNNReal (w.weights i) • P i := by
  rw [simplexMixture_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal]
  rfl

theorem stdSimplex_weights_nonneg {K : ℕ} (w : Convexity.StdSimplex ℝ (Fin K)) (i : Fin K) :
    0 ≤ w.weights i :=
  (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp ⟨w, rfl⟩).1 i

theorem stdSimplex_weights_sum_eq_one {K : ℕ} (w : Convexity.StdSimplex ℝ (Fin K)) :
    ∑ i : Fin K, w.weights i = 1 :=
  (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp ⟨w, rfl⟩).2

theorem isProbabilityMeasure_simplexMixture {K : ℕ} {P : Fin K → Measure Ω}
    (hprob : ∀ i, IsProbabilityMeasure (P i)) (w : Convexity.StdSimplex ℝ (Fin K)) :
    IsProbabilityMeasure (simplexMixture P w) := by
  rw [simplexMixture_eq_nnreal_sum]
  refine isProbabilityMeasure_of_mem_measureConvexHull (Pset := Set.range P) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact hprob i
  · refine ⟨K, fun i ↦ Real.toNNReal (w.weights i), P, ?_, fun i ↦ ⟨i, rfl⟩, rfl⟩
    ext
    simp [Real.coe_toNNReal _ (stdSimplex_weights_nonneg w _), stdSimplex_weights_sum_eq_one w]

/-- Characterization of `co({P_1, ..., P_K})` as `{P_λ : λ ∈ Δ^K}` (`variance.tex:244`). -/
theorem mem_measureConvexHull_range_iff {K : ℕ} (P : Fin K → Measure Ω) (Q : Measure Ω) :
    Q ∈ measureConvexHull (Set.range P) ↔
      ∃ w : Convexity.StdSimplex ℝ (Fin K), Q = simplexMixture P w := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨n, u, R, hsum, hR, rfl⟩
    choose idx hidx using hR
    let wfun : Fin K → ℝ := fun i ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), (u j : ℝ)
    have hw_nonneg : ∀ i, 0 ≤ wfun i := fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
    have hw_sum : ∑ i : Fin K, wfun i = 1 := by
      simp only [wfun]
      rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := idx)
        (fun _ _ ↦ Finset.mem_univ _) (f := fun j ↦ (u j : ℝ))]
      exact_mod_cast hsum
    obtain ⟨w, hw⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hw_nonneg, hw_sum⟩
    refine ⟨w, ?_⟩
    rw [simplexMixture_eq_nnreal_sum]
    have hterm : ∀ i : Fin K,
        Real.toNNReal (w.weights i) • P i =
          ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), u j • R j := by
      intro i
      have hw_i : w.weights i = wfun i := congr_fun hw i
      have hnn : Real.toNNReal (w.weights i) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ idx j = i), u j := by
        ext
        rw [hw_i, Real.coe_toNNReal _ (hw_nonneg i)]
        simp [wfun]
      rw [hnn, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : idx j = i := (Finset.mem_filter.mp hj).2
      rw [← hji, hidx j]
    simp_rw [hterm]
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := idx)
      (fun _ _ ↦ Finset.mem_univ _) (f := fun j ↦ u j • R j)).symm
  · rintro ⟨w, rfl⟩
    rw [simplexMixture_eq_nnreal_sum]
    refine ⟨K, fun i ↦ Real.toNNReal (w.weights i), P, ?_, fun i ↦ ⟨i, rfl⟩, rfl⟩
    ext
    simp [Real.coe_toNNReal _ (stdSimplex_weights_nonneg w _), stdSimplex_weights_sum_eq_one w]

/-- Expectation of `X` under `P_λ = ∑ i, λ_i P_i`. -/
theorem integral_simplexMixture {K : ℕ} {P : Fin K → Measure Ω} {X : Ω → ℝ}
    (hint : ∀ i, Integrable X (P i)) (w : Convexity.StdSimplex ℝ (Fin K)) :
    ∫ ω, X ω ∂(simplexMixture P w) = ∑ i : Fin K, w.weights i * ∫ ω, X ω ∂(P i) := by
  rw [simplexMixture_eq_nnreal_sum,
    integral_finset_nnreal_smul Finset.univ (fun i ↦ Real.toNNReal (w.weights i)) P X
      (fun i _ ↦ hint i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.coe_toNNReal _ (stdSimplex_weights_nonneg w i)]

/-- Upper mean `μ̄_X = 𝔼^𝒫[X]` (`variance.tex:169`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def upperMean (Pset : Set (Measure Ω)) (X : Ω → ℝ) : ℝ :=
  upperExpectation Pset X

/-- Lower mean `μ̲_X = -𝔼^𝒫[-X]` (`variance.tex:169`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lowerMean (Pset : Set (Measure Ω)) (X : Ω → ℝ) : ℝ :=
  lowerExpectation Pset X

/-- Mean-uncertainty interval `M_X = [μ̲_X, μ̄_X]` (`variance.tex:170`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def meanInterval (Pset : Set (Measure Ω)) (X : Ω → ℝ) : Set ℝ :=
  Set.Icc (lowerMean Pset X) (upperMean Pset X)

theorem upperMean_def (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    upperMean Pset X = upperExpectation Pset X := by rfl

theorem lowerMean_def (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    lowerMean Pset X = lowerExpectation Pset X := by rfl

theorem meanInterval_def (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    meanInterval Pset X = Set.Icc (lowerMean Pset X) (upperMean Pset X) := by rfl

@[simp] theorem mem_meanInterval_iff {Pset : Set (Measure Ω)} {X : Ω → ℝ} {μ : ℝ} :
    μ ∈ meanInterval Pset X ↔ lowerMean Pset X ≤ μ ∧ μ ≤ upperMean Pset X := Iff.rfl

theorem integral_mem_meanInterval {Pset : Set (Measure Ω)}
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) {P : Measure Ω} (hP : P ∈ Pset) :
    ∫ ω, X ω ∂P ∈ meanInterval Pset X :=
  ⟨lowerExpectation_le_integral (hX.bddBelow_integral hprob) hP,
    integral_le_upperExpectation (hX.bddAbove_integral hprob) hP⟩

theorem integral_mem_meanInterval_of_mem_measureConvexHull {Pset : Set (Measure Ω)}
    (hPset : Pset.Nonempty) (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) {Q : Measure Ω} (hQ : Q ∈ measureConvexHull Pset) :
    ∫ ω, X ω ∂Q ∈ meanInterval Pset X := by
  have hint : ∀ P ∈ Pset, Integrable X P := fun P hP ↦ by
    have := hprob P hP
    exact hX.integrable hP
  have hintNeg : ∀ P ∈ Pset, Integrable (fun ω ↦ -X ω) P := fun P hP ↦ (hint P hP).neg
  have hbddNeg : BddAbove ((fun P ↦ ∫ ω, -X ω ∂P) '' Pset) := by
    obtain ⟨m, hm⟩ := hX.bddBelow_integral hprob
    refine ⟨-m, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    rw [integral_neg]
    exact neg_le_neg (hm ⟨P, hP, rfl⟩)
  have hmem := integral_mem_meanInterval
    (fun R hR ↦ isProbabilityMeasure_of_mem_measureConvexHull hprob hR)
    (hasFiniteUpperSecondMoment_measureConvexHull hX) hQ
  rw [meanInterval_def, lowerMean_def, upperMean_def, lowerExpectation_apply,
    upperExpectation_measureConvexHull hPset hint (hX.bddAbove_integral hprob),
    upperExpectation_measureConvexHull hPset hintNeg hbddNeg] at hmem
  exact hmem

theorem lowerMean_le_upperMean {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    lowerMean Pset X ≤ upperMean Pset X := by
  obtain ⟨P, hP⟩ := hPset
  have hmem := integral_mem_meanInterval hprob hX hP
  exact hmem.1.trans hmem.2

theorem nonempty_meanInterval {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    (meanInterval Pset X).Nonempty :=
  ⟨lowerMean Pset X, left_mem_Icc.mpr (lowerMean_le_upperMean hPset hprob hX)⟩

theorem isCompact_meanInterval (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    IsCompact (meanInterval Pset X) := isCompact_Icc

theorem convex_meanInterval (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    Convex ℝ (meanInterval Pset X) := convex_Icc _ _

end ConvexHullAndMeans

section VarianceAndUpperVariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Classical variance shift identity `E_P[(X - μ)^2] = Var[X; P] + (E_P[X] - μ)^2`
(`variance.tex:178`). -/
theorem integral_sub_sq_eq_variance_add {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (μ : ℝ) :
    ∫ ω, (X ω - μ) ^ 2 ∂P = Var[X; P] + (∫ ω, X ω ∂P - μ) ^ 2 := by
  have hint : Integrable X P := hX.integrable one_le_two
  have hint2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq
  have hvar : Var[X; P] = ∫ ω, (X ω - ∫ x, X x ∂P) ^ 2 ∂P :=
    variance_eq_integral hX.aemeasurable
  have haux (c : ℝ) :
      ∫ ω, (X ω - c) ^ 2 ∂P = (∫ ω, X ω ^ 2 ∂P) - 2 * c * (∫ ω, X ω ∂P) + c ^ 2 := by
    have hexp : (fun ω ↦ (X ω - c) ^ 2) =
        fun ω ↦ (X ω ^ 2 - (2 * c) * X ω) + c ^ 2 := by
      ext ω
      ring
    rw [hexp, integral_add (f := fun ω ↦ X ω ^ 2 - (2 * c) * X ω) (g := fun _ ↦ c ^ 2)
      (hint2.sub (hint.const_mul (2 * c))) (integrable_const (c ^ 2)),
      integral_sub (f := fun ω ↦ X ω ^ 2) (g := fun ω ↦ (2 * c) * X ω)
      hint2 (hint.const_mul (2 * c)), integral_const_mul, integral_const]
    simp
  rw [haux μ, hvar, haux (∫ x, X x ∂P)]
  ring

/-- Quadratic moment expansion `E_P[(X - μ)^2] = μ^2 - 2 E_P[X] μ + E_P[X^2]`
(`variance.tex:263`). -/
theorem integral_sub_sq_eq_quadratic {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (μ : ℝ) :
    ∫ ω, (X ω - μ) ^ 2 ∂P = μ ^ 2 - 2 * (∫ ω, X ω ∂P) * μ + ∫ ω, X ω ^ 2 ∂P := by
  rw [integral_sub_sq_eq_variance_add hX μ]
  have h0 := integral_sub_sq_eq_variance_add hX 0
  simp only [sub_zero] at h0
  linarith

/-- Variance of `X` under a convex mixture `P_λ = ∑ i, λ_i P_i` (`variance.tex:433`). -/
theorem variance_simplexMixture {K : ℕ} {P : Fin K → Measure Ω}
    (hprob : ∀ i, IsProbabilityMeasure (P i)) {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i))
    (w : Convexity.StdSimplex ℝ (Fin K)) :
    Var[X; simplexMixture P w] =
      (∑ i : Fin K, w.weights i * ∫ ω, X ω ^ 2 ∂(P i)) -
        (∑ i : Fin K, w.weights i * ∫ ω, X ω ∂(P i)) ^ 2 := by
  have := isProbabilityMeasure_simplexMixture hprob w
  have hXmix : MemLp X 2 (simplexMixture P w) := by
    rw [simplexMixture_eq_nnreal_sum]
    exact memLp_two_finset_nnreal_smul Finset.univ _ P X fun i _ ↦ hX i
  have h0 := integral_sub_sq_eq_variance_add hXmix (∫ ω, X ω ∂(simplexMixture P w))
  have h1 := integral_sub_sq_eq_quadratic hXmix (∫ ω, X ω ∂(simplexMixture P w))
  have hm1 := integral_simplexMixture (fun i ↦ (hX i).integrable one_le_two) w
  have hm2 := integral_simplexMixture (fun i ↦ (hX i).integrable_sq) w
  rw [hm1] at h0 h1
  rw [hm2] at h1
  rw [h0] at h1
  linarith

theorem variance_le_integral_sub_sq {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (μ : ℝ) :
    Var[X; P] ≤ ∫ ω, (X ω - μ) ^ 2 ∂P := by
  rw [integral_sub_sq_eq_variance_add hX μ]
  linarith [sq_nonneg (∫ ω, X ω ∂P - μ)]

/-- Classical characterization `V_P(X) = min_{μ ∈ ℝ} E_P[(X - μ)^2]` (`variance.tex:181`). -/
theorem variance_eq_sInf_integral_sub_sq {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) :
    Var[X; P] = sInf (Set.range fun μ : ℝ ↦ ∫ ω, (X ω - μ) ^ 2 ∂P) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨μ, rfl⟩
    exact variance_le_integral_sub_sq hX μ
  · refine csInf_le ⟨Var[X; P], ?_⟩ ⟨∫ ω, X ω ∂P, ?_⟩
    · rintro _ ⟨μ, rfl⟩
      exact variance_le_integral_sub_sq hX μ
    · dsimp only
      rw [integral_sub_sq_eq_variance_add hX]
      ring

/-- Upper variance `V̄(X) = min_{μ ∈ M_X} 𝔼^𝒫[(X - μ)^2]` (`variance.tex:187`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def upperVariance (Pset : Set (Measure Ω)) (X : Ω → ℝ) : ℝ :=
  sInf ((fun μ ↦ upperExpectation Pset (fun ω ↦ (X ω - μ) ^ 2)) '' meanInterval Pset X)

/-- Lower variance `V̲(X) = min_{μ ∈ M_X} (-𝔼^𝒫[-(X - μ)^2])` (`variance.tex:190`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lowerVariance (Pset : Set (Measure Ω)) (X : Ω → ℝ) : ℝ :=
  sInf ((fun μ ↦ lowerExpectation Pset (fun ω ↦ (X ω - μ) ^ 2)) '' meanInterval Pset X)

theorem upperVariance_def (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    upperVariance Pset X =
      sInf ((fun μ ↦ upperExpectation Pset (fun ω ↦ (X ω - μ) ^ 2)) '' meanInterval Pset X) := by
  rfl

theorem lowerVariance_def (Pset : Set (Measure Ω)) (X : Ω → ℝ) :
    lowerVariance Pset X =
      sInf ((fun μ ↦ lowerExpectation Pset (fun ω ↦ (X ω - μ) ^ 2)) '' meanInterval Pset X) := by
  rfl

theorem upperExpectation_sub_sq_nonneg {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) (μ : ℝ) :
    0 ≤ upperExpectation Pset (fun ω ↦ (X ω - μ) ^ 2) := by
  obtain ⟨P, hP⟩ := hPset
  have := hprob P hP
  have hsub := hX.sub_const hprob μ
  calc
    (0 : ℝ) ≤ ∫ ω, (X ω - μ) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    _ ≤ upperExpectation Pset (fun ω ↦ (X ω - μ) ^ 2) :=
      integral_le_upperExpectation hsub.bddAbove_sq hP

theorem upperVariance_nonneg {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    0 ≤ upperVariance Pset X := by
  rw [upperVariance_def]
  refine le_csInf ((nonempty_meanInterval hPset hprob hX).image _) ?_
  rintro _ ⟨μ, _, rfl⟩
  exact upperExpectation_sub_sq_nonneg hPset hprob hX μ

/-- Projection of `μ ∈ ℝ` onto `M_X = [μ̲_X, μ̄_X]` strictly decreases or preserves
`E_P[(X - μ)^2]` for every `P ∈ Pset`. -/
private theorem integral_sub_sq_proj_le {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) (μ : ℝ) :
    ∃ μ₀ ∈ meanInterval Pset X, ∀ P ∈ Pset,
      ∫ ω, (X ω - μ₀) ^ 2 ∂P ≤ ∫ ω, (X ω - μ) ^ 2 ∂P := by
  have hlu := lowerMean_le_upperMean hPset hprob hX
  let μ₀ := max (lowerMean Pset X) (min (upperMean Pset X) μ)
  have hμ₀ : μ₀ ∈ meanInterval Pset X := ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩
  refine ⟨μ₀, hμ₀, fun P hP ↦ ?_⟩
  have := hprob P hP
  have hmem := integral_mem_meanInterval hprob hX hP
  rw [integral_sub_sq_eq_variance_add (hX.memLp hP) μ₀,
    integral_sub_sq_eq_variance_add (hX.memLp hP) μ]
  have habs : |∫ ω, X ω ∂P - μ₀| ≤ |∫ ω, X ω ∂P - μ| := by
    have hlow : lowerMean Pset X ≤ ∫ ω, X ω ∂P := hmem.1
    have hup : ∫ ω, X ω ∂P ≤ upperMean Pset X := hmem.2
    by_cases hlt_low : μ < lowerMean Pset X
    · have hmin : min (upperMean Pset X) μ = μ := min_eq_right (hlt_low.le.trans hlu)
      have hmax : μ₀ = lowerMean Pset X := by
        dsimp only [μ₀]
        rw [hmin]
        exact max_eq_left hlt_low.le
      rw [hmax, abs_of_nonneg (sub_nonneg.mpr hlow),
        abs_of_nonneg (sub_nonneg.mpr (hlt_low.le.trans hlow))]
      linarith
    · push Not at hlt_low
      by_cases hgt_up : upperMean Pset X < μ
      · have hmin : min (upperMean Pset X) μ = upperMean Pset X := min_eq_left hgt_up.le
        have hmax : μ₀ = upperMean Pset X := by
          dsimp only [μ₀]
          rw [hmin]
          exact max_eq_right hlu
        rw [hmax, abs_of_nonpos (sub_nonpos.mpr hup),
          abs_of_nonpos (sub_nonpos.mpr (hup.trans hgt_up.le))]
        linarith
      · push Not at hgt_up
        have hmin : min (upperMean Pset X) μ = μ := min_eq_right hgt_up
        have hmax : μ₀ = μ := by
          dsimp only [μ₀]
          rw [hmin]
          exact max_eq_right hlt_low
        rw [hmax]
  have hsq : (∫ ω, X ω ∂P - μ₀) ^ 2 ≤ (∫ ω, X ω ∂P - μ) ^ 2 := by
    nlinarith [abs_nonneg (∫ ω, X ω ∂P - μ₀), abs_nonneg (∫ ω, X ω ∂P - μ),
      sq_abs (∫ ω, X ω ∂P - μ₀), sq_abs (∫ ω, X ω ∂P - μ)]
  linarith

/-- Unconstrained infimum characterization `V̄(X) = inf_{μ ∈ ℝ} 𝔼^𝒫[(X - μ)^2]`
(`variance.tex:198`). -/
theorem upperVariance_eq_sInf_univ {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    upperVariance Pset X =
      sInf (Set.range fun μ : ℝ ↦ upperExpectation Pset (fun ω ↦ (X ω - μ) ^ 2)) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨μ, rfl⟩
    obtain ⟨μ₀, hμ₀, hle⟩ := integral_sub_sq_proj_le hPset hprob hX μ
    have hsub := hX.sub_const hprob μ
    have hup : upperExpectation Pset (fun ω ↦ (X ω - μ₀) ^ 2) ≤
        upperExpectation Pset (fun ω ↦ (X ω - μ) ^ 2) :=
      upperExpectation_le hPset fun P hP ↦
        (hle P hP).trans (integral_le_upperExpectation hsub.bddAbove_sq hP)
    have hlow_bdd : BddBelow ((fun v ↦ upperExpectation Pset (fun ω ↦ (X ω - v) ^ 2)) ''
        meanInterval Pset X) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      exact upperExpectation_sub_sq_nonneg hPset hprob hX v
    exact (csInf_le hlow_bdd ⟨μ₀, hμ₀, rfl⟩).trans hup
  · refine le_csInf ((nonempty_meanInterval hPset hprob hX).image _) ?_
    rintro _ ⟨μ, _, rfl⟩
    have hlow_bdd : BddBelow (Set.range fun v : ℝ ↦
        upperExpectation Pset (fun ω ↦ (X ω - v) ^ 2)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact upperExpectation_sub_sq_nonneg hPset hprob hX v
    exact csInf_le hlow_bdd ⟨μ, rfl⟩

/-- Unconstrained infimum characterization `V̲(X) = inf_{μ ∈ ℝ} (-𝔼^𝒫[-(X - μ)^2])`
(`variance.tex:198`). -/
theorem lowerVariance_eq_sInf_univ {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    lowerVariance Pset X =
      sInf (Set.range fun μ : ℝ ↦ lowerExpectation Pset (fun ω ↦ (X ω - μ) ^ 2)) := by
  have hnonneg : ∀ v : ℝ, 0 ≤ lowerExpectation Pset (fun ω ↦ (X ω - v) ^ 2) := fun v ↦ by
    rw [lowerExpectation_eq_sInf]
    refine le_csInf (hPset.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    exact integral_nonneg fun ω ↦ sq_nonneg _
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨μ, rfl⟩
    obtain ⟨μ₀, hμ₀, hle⟩ := integral_sub_sq_proj_le hPset hprob hX μ
    have hlow : lowerExpectation Pset (fun ω ↦ (X ω - μ₀) ^ 2) ≤
        lowerExpectation Pset (fun ω ↦ (X ω - μ) ^ 2) := by
      rw [lowerExpectation_eq_sInf, lowerExpectation_eq_sInf]
      refine le_csInf (hPset.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      have hb : BddBelow ((fun Q ↦ ∫ ω, (X ω - μ₀) ^ 2 ∂Q) '' Pset) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨Q, _, rfl⟩
        exact integral_nonneg fun _ ↦ sq_nonneg _
      exact (csInf_le hb ⟨P, hP, rfl⟩).trans (hle P hP)
    have hlow_bdd : BddBelow ((fun v ↦ lowerExpectation Pset (fun ω ↦ (X ω - v) ^ 2)) ''
        meanInterval Pset X) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      exact hnonneg v
    exact (csInf_le hlow_bdd ⟨μ₀, hμ₀, rfl⟩).trans hlow
  · refine le_csInf ((nonempty_meanInterval hPset hprob hX).image _) ?_
    rintro _ ⟨μ, _, rfl⟩
    have hlow_bdd : BddBelow (Set.range fun v : ℝ ↦
        lowerExpectation Pset (fun ω ↦ (X ω - v) ^ 2)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact hnonneg v
    exact csInf_le hlow_bdd ⟨μ, rfl⟩

/-- Strict convexity of `μ ↦ 𝔼^𝒫[(X - μ)^2]` (`variance.tex:194`). -/
theorem strictConvexOn_upperExpectation_sub_sq {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    StrictConvexOn ℝ Set.univ (fun μ ↦ upperExpectation Pset (fun ω ↦ (X ω - μ) ^ 2)) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let μ := a * μ₁ + b * μ₂
  have hdiff : a * b * (μ₁ - μ₂) ^ 2 > 0 := by
    have : (μ₁ - μ₂) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    positivity
  have hsub₁ := hX.sub_const hprob μ₁
  have hsub₂ := hX.sub_const hprob μ₂
  refine lt_of_le_of_lt (upperExpectation_le hPset fun P hP ↦ ?_) (sub_lt_self _ hdiff)
  have := hprob P hP
  have hq : ∫ ω, (X ω - μ) ^ 2 ∂P =
      a * (∫ ω, (X ω - μ₁) ^ 2 ∂P) + b * (∫ ω, (X ω - μ₂) ^ 2 ∂P) - a * b * (μ₁ - μ₂) ^ 2 := by
    rw [integral_sub_sq_eq_quadratic (hX.memLp hP) μ,
      integral_sub_sq_eq_quadratic (hX.memLp hP) μ₁,
      integral_sub_sq_eq_quadratic (hX.memLp hP) μ₂]
    dsimp only [μ]
    have h1 : (a * μ₁ + b * μ₂) ^ 2 =
        (a + b) * (a * μ₁ ^ 2 + b * μ₂ ^ 2) - a * b * (μ₁ - μ₂) ^ 2 := by ring
    have h2 : a * μ₁ ^ 2 + b * μ₂ ^ 2 = (a + b) * (a * μ₁ ^ 2 + b * μ₂ ^ 2) := by
      rw [hab, one_mul]
    have h3 : ∫ ω, X ω ^ 2 ∂P = (a + b) * ∫ ω, X ω ^ 2 ∂P := by rw [hab, one_mul]
    linarith
  have hle₁ := integral_le_upperExpectation hsub₁.bddAbove_sq hP
  have hle₂ := integral_le_upperExpectation hsub₂.bddAbove_sq hP
  nlinarith

/-- Continuity of `μ ↦ 𝔼^𝒫[(X - μ)^2]` on `ℝ`. -/
theorem continuous_upperExpectation_sub_sq {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    Continuous (fun μ ↦ upperExpectation Pset (fun ω ↦ (X ω - μ) ^ 2)) := by
  let B : ℝ := max |lowerMean Pset X| |upperMean Pset X|
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
  have hlip : ∀ μ₁ μ₂ : ℝ,
      |upperExpectation Pset (fun ω ↦ (X ω - μ₁) ^ 2) -
          upperExpectation Pset (fun ω ↦ (X ω - μ₂) ^ 2)| ≤
        |μ₁ - μ₂| * (|μ₁| + |μ₂| + 2 * B) := by
    intro μ₁ μ₂
    have hdiff_bound : ∀ a b : ℝ,
        upperExpectation Pset (fun ω ↦ (X ω - a) ^ 2) -
          upperExpectation Pset (fun ω ↦ (X ω - b) ^ 2) ≤
            |a - b| * (|a| + |b| + 2 * B) := by
      intro a b
      have hsub_b := hX.sub_const hprob b
      have hle : upperExpectation Pset (fun ω ↦ (X ω - a) ^ 2) ≤
          upperExpectation Pset (fun ω ↦ (X ω - b) ^ 2) + |a - b| * (|a| + |b| + 2 * B) := by
        refine upperExpectation_le hPset fun P hP ↦ ?_
        have := hprob P hP
        have hmem := integral_mem_meanInterval hprob hX hP
        have hm_abs : |∫ ω, X ω ∂P| ≤ B := by
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · linarith [hmem.1, neg_abs_le (lowerMean Pset X),
              neg_le_neg (le_max_left |lowerMean Pset X| |upperMean Pset X|)]
          · linarith [hmem.2, le_abs_self (upperMean Pset X),
              le_max_right |lowerMean Pset X| |upperMean Pset X|]
        have h3 := integral_le_upperExpectation hsub_b.bddAbove_sq hP
        rw [integral_sub_sq_eq_quadratic (hX.memLp hP) b] at h3
        rw [integral_sub_sq_eq_quadratic (hX.memLp hP) a]
        have h1 : a ^ 2 - b ^ 2 ≤ |a - b| * (|a| + |b|) := by
          have : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
          rw [this]
          calc
            (a - b) * (a + b) ≤ |(a - b) * (a + b)| := le_abs_self _
            _ = |a - b| * |a + b| := abs_mul _ _
            _ ≤ |a - b| * (|a| + |b|) :=
              mul_le_mul_of_nonneg_left (abs_add_le a b) (abs_nonneg _)
        have h2 : 2 * (∫ ω, X ω ∂P) * (b - a) ≤ |a - b| * (2 * B) := by
          calc
            2 * (∫ ω, X ω ∂P) * (b - a) ≤ |2 * (∫ ω, X ω ∂P) * (b - a)| := le_abs_self _
            _ = 2 * |∫ ω, X ω ∂P| * |a - b| := by
              rw [abs_mul, abs_mul, abs_two, abs_sub_comm]
            _ ≤ 2 * B * |a - b| := by
              gcongr
            _ = |a - b| * (2 * B) := by ring
        nlinarith [abs_nonneg (a - b)]
      linarith
    rw [abs_le]
    refine ⟨?_, hdiff_bound μ₁ μ₂⟩
    have hsymm := hdiff_bound μ₂ μ₁
    rw [abs_sub_comm, add_comm |μ₂| |μ₁|] at hsymm
    linarith
  rw [Metric.continuous_iff]
  intro μ₀ ε hε
  let M := |μ₀| + (|μ₀| + 1) + 2 * B + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun μ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h1 : |μ - μ₀| < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have h2 : |μ - μ₀| < ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
  have hμ_le : |μ| ≤ |μ₀| + 1 := by
    have : |μ| - |μ₀| ≤ |μ - μ₀| := abs_sub_abs_le_abs_sub μ μ₀
    linarith
  calc
    |upperExpectation Pset (fun ω ↦ (X ω - μ) ^ 2) -
        upperExpectation Pset (fun ω ↦ (X ω - μ₀) ^ 2)|
      ≤ |μ - μ₀| * (|μ| + |μ₀| + 2 * B) := hlip μ μ₀
    _ ≤ |μ - μ₀| * M := by
        gcongr
        linarith
    _ < (ε / M) * M := mul_lt_mul_of_pos_right h2 hM
    _ = ε := div_mul_cancel₀ ε hM.ne'

/-- Existence and uniqueness of the optimal mean parameter `μ* ∈ M_X` achieving `V̄(X)`
(`variance.tex:194-196`). -/
theorem existsUnique_upperVariance_minimizer {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSecondMoment Pset X) :
    ∃! μStar ∈ meanInterval Pset X,
      upperVariance Pset X = upperExpectation Pset (fun ω ↦ (X ω - μStar) ^ 2) := by
  let g : ℝ → ℝ := fun μ ↦ upperExpectation Pset (fun ω ↦ (X ω - μ) ^ 2)
  have hcont : ContinuousOn g (meanInterval Pset X) :=
    (continuous_upperExpectation_sub_sq hPset hprob hX).continuousOn
  obtain ⟨μStar, hμStar, hmin⟩ :=
    (isCompact_meanInterval Pset X).exists_isMinOn (nonempty_meanInterval hPset hprob hX) hcont
  have heq : upperVariance Pset X = g μStar := by
    refine le_antisymm ?_ ?_
    · have hlow_bdd : BddBelow (g '' meanInterval Pset X) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨v, _, rfl⟩
        exact upperExpectation_sub_sq_nonneg hPset hprob hX v
      exact csInf_le hlow_bdd ⟨μStar, hμStar, rfl⟩
    · refine le_csInf ((nonempty_meanInterval hPset hprob hX).image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hmin hv
  refine ⟨μStar, ⟨hμStar, heq⟩, ?_⟩
  rintro μ' ⟨hμ', heq'⟩
  by_contra hne
  have hstrict := (strictConvexOn_upperExpectation_sub_sq hPset hprob hX).2
    (Set.mem_univ μStar) (Set.mem_univ μ') (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have hmid : (1 / 2 : ℝ) * μStar + (1 / 2 : ℝ) * μ' ∈ meanInterval Pset X :=
    (convex_meanInterval Pset X) hμStar hμ' (by norm_num) (by norm_num) (by norm_num)
  have hle : g μStar ≤ g ((1 / 2 : ℝ) * μStar + (1 / 2 : ℝ) * μ') := hmin hmid
  dsimp only [g] at hle heq heq' hstrict
  linarith

end VarianceAndUpperVariance

end Papers.arxiv_2311_12413
