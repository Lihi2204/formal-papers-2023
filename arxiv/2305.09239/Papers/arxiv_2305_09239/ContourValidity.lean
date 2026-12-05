module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, "Convex Environmental
   Contours for Non-Stationary Processes", arXiv:2305.09239, https://arxiv.org/abs/2305.09239.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2305_09239.ThresholdContours

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Hull Contour Validity, Boundedness of Thresholds, and Contour Existence

Formalization of the convex-hull valid-contour construction (`\label{def:convhB}`,
`\label{prop:validcont}`), threshold upper-boundedness (`\label{lem:Cbounded}`), and existence of
valid quantile and return-period environmental contours from Section 5 of Åsmund Hausken Sande,
*Convex Environmental Contours for Non-Stationary Processes* (`arXiv:2305.09239`), together with
the explicit 1D discrete i.i.d. standard Gaussian counterexample and radial-padding repair for
unpadded `hullContourSet`.

## Source correspondence

Source paper: `main.tex` (`arXiv:2305.09239`).

- Section 1 (`ValidHullContours`): `\label{def:convhB}`, `\label{prop:validcont}`
  (`main.tex:810-832`) — `isValidQuantileContour_hullContourSet_of_forall_sub_ge`,
  `isValidQuantileContour_hullContourSet_of_continuousOn`,
  `isValidQuantileContour_paddedHullContourSet`,
  `isValidReturnPeriodContour_hullContourSet_of_forall_sub_ge`,
  `isValidReturnPeriodContour_hullContourSet_of_continuousOn`,
  `isValidReturnPeriodContour_paddedHullContourSet`, and `iidStdNormal1DProcess` counterexample
  (`not_isValidQuantileContour_hullContourSet_zero_iidStdNormal1DProcess`,
  `isValidQuantileContour_paddedHullContourSet_iidStdNormal1DProcess`).
- Section 2 (`ContourExistenceLemmas`): `\label{lem:Cbounded}` and existence (`main.tex:834-859`)
  — `runningMaxNorm_lt_top_ae`, `bddAbove_quantileThreshold`, `bddAbove_returnPeriodThreshold`,
  `exists_isValidQuantileContour`, `exists_isValidReturnPeriodContour`.

## Formalization notes

- In Eq. (5.7) / Proposition 5.8 (`main.tex:810-832`), `hullContourSet x C` without ensuring
  $C(u) - \langle u, x \rangle > 0$ can collapse to $\{x\}$ with empty interior. For
  `iidStdNormal1DProcess` ($d = 1$, $t_s = 1/2$, $q_s = 1/4$), `quantileThreshold` is negative on
  $S^0$, `hullContourSet 0 C_Q = {0}`, and `IsValidQuantileContour` fails
  (`not_isValidQuantileContour_hullContourSet_zero_iidStdNormal1DProcess`),
  while `paddedHullContourSet x ε C` is valid for every $\varepsilon > 0$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2305_09239

private lemma measure_eq_of_subset_of_sdiff_null {α : Type*} [MeasurableSpace α] (P : Measure α)
    {A B : Set α} (hAB : A ⊆ B) (hdiff : P (B \ A) = 0) : P A = P B :=
  le_antisymm (measure_mono hAB)
    ((measure_mono (show B ⊆ A ∪ (B \ A) from
      fun _ h ↦ (em _).elim Or.inl fun h' ↦ Or.inr ⟨h, h'⟩)).trans
      ((measure_union_le A (B \ A)).trans_eq (by rw [hdiff, add_zero])))

private lemma runningMaxProj_eq_coe {Ω : Type*} {d : ℕ}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)} {t : ℝ≥0} {ω : Ω}
    (htop : runningMaxProj V u t ω ≠ ⊤) :
    ∃ y : ℝ, runningMaxProj V u t ω = (y : EReal) := by
  cases h : runningMaxProj V u t ω using EReal.rec with
  | bot => exact absurd h (runningMaxProj_ne_bot V u t ω)
  | top => exact absurd h htop
  | coe y => exact ⟨y, rfl⟩

/-! ### 1. Proposition `\label{prop:validcont}` and Case-1 counterexample -/

section ValidHullContours

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Validity of `hullContourSet x (quantileThreshold P V t_s q_s)` when
$C_Q(u) - \langle u, x \rangle \ge r > 0$ on $S^{d-1}$ (`\label{prop:validcont}`). -/
theorem isValidQuantileContour_hullContourSet_of_forall_sub_ge [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1)
    (hbdd : BddAbove ((quantileThreshold P V t_s q_s) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hge : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      r ≤ quantileThreshold P V t_s q_s u - ⟪u, x⟫_ℝ) :
    IsValidQuantileContour P V t_s q_s (hullContourSet x (quantileThreshold P V t_s q_s)) :=
  (isValidQuantileContour_iff_quantileThreshold_le P hcontMax ht_s hright hmeas hq
    ⟨x, mem_interior_hullContourSet_of_forall_sub_ge x hr hge⟩).mpr
    ⟨isCompact_hullContourSet x hbdd, convex_hullContourSet x _,
      fun _ hu ↦ le_dirSupport_hullContourSet x hbdd hu⟩

/-- Validity of `hullContourSet x (quantileThreshold P V t_s q_s)` when $C_Q$ is continuous on
$S^{d-1}$ and $C_Q(u) - \langle u, x \rangle > 0$ (`\label{prop:validcont}`). -/
theorem isValidQuantileContour_hullContourSet_of_continuousOn [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1)
    (hbdd : BddAbove ((quantileThreshold P V t_s q_s) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (x : EuclideanSpace ℝ (Fin d))
    (hcont : ContinuousOn (quantileThreshold P V t_s q_s)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hpos : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      0 < quantileThreshold P V t_s q_s u - ⟪u, x⟫_ℝ) :
    IsValidQuantileContour P V t_s q_s (hullContourSet x (quantileThreshold P V t_s q_s)) :=
  (isValidQuantileContour_iff_quantileThreshold_le P hcontMax ht_s hright hmeas hq
    ⟨x, mem_interior_hullContourSet_of_continuousOn x hcont hpos⟩).mpr
    ⟨isCompact_hullContourSet x hbdd, convex_hullContourSet x _,
      fun _ hu ↦ le_dirSupport_hullContourSet x hbdd hu⟩

/-- Unconditional repair of `\label{prop:validcont}` for quantile contours: for every
$\varepsilon > 0$ and center $x \in \mathbb{R}^d$, `paddedHullContourSet x ε C_Q` is a valid
quantile contour. -/
theorem isValidQuantileContour_paddedHullContourSet [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1)
    (hbdd : BddAbove ((quantileThreshold P V t_s q_s) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    IsValidQuantileContour P V t_s q_s
      (paddedHullContourSet x ε (quantileThreshold P V t_s q_s)) :=
  (isValidQuantileContour_iff_quantileThreshold_le P hcontMax ht_s hright hmeas hq
    ⟨x, mem_interior_paddedHullContourSet x hε _⟩).mpr
    ⟨isCompact_paddedHullContourSet x ε hbdd, convex_paddedHullContourSet x ε _,
      fun _ hu ↦ le_dirSupport_paddedHullContourSet x ε hbdd hu⟩

/-- Validity of `hullContourSet x (returnPeriodThreshold P V t_r)` when
$C_T(u) - \langle u, x \rangle \ge r > 0$ on $S^{d-1}$ (`\label{prop:validcont}`). -/
theorem isValidReturnPeriodContour_hullContourSet_of_forall_sub_ge [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    (hstar : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ b_star : EReal, ⊥ < b_star ∧
        (∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤) ∧
        (∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤))
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤)
    (hbdd : BddAbove ((returnPeriodThreshold P V t_r) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hge : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      r ≤ returnPeriodThreshold P V t_r u - ⟪u, x⟫_ℝ) :
    IsValidReturnPeriodContour P V t_r (hullContourSet x (returnPeriodThreshold P V t_r)) :=
  (isValidReturnPeriodContour_iff_returnPeriodThreshold_le P hcontMax hright hmeas hstar
    ht_pos ht_fin ⟨x, mem_interior_hullContourSet_of_forall_sub_ge x hr hge⟩).mpr
    ⟨isCompact_hullContourSet x hbdd, convex_hullContourSet x _,
      fun _ hu ↦ le_dirSupport_hullContourSet x hbdd hu⟩

/-- Validity of `hullContourSet x (returnPeriodThreshold P V t_r)` when $C_T$ is continuous on
$S^{d-1}$ and $C_T(u) - \langle u, x \rangle > 0$ (`\label{prop:validcont}`). -/
theorem isValidReturnPeriodContour_hullContourSet_of_continuousOn [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    (hstar : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ b_star : EReal, ⊥ < b_star ∧
        (∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤) ∧
        (∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤))
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤)
    (hbdd : BddAbove ((returnPeriodThreshold P V t_r) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (x : EuclideanSpace ℝ (Fin d))
    (hcont : ContinuousOn (returnPeriodThreshold P V t_r)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hpos : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      0 < returnPeriodThreshold P V t_r u - ⟪u, x⟫_ℝ) :
    IsValidReturnPeriodContour P V t_r (hullContourSet x (returnPeriodThreshold P V t_r)) :=
  (isValidReturnPeriodContour_iff_returnPeriodThreshold_le P hcontMax hright hmeas hstar
    ht_pos ht_fin ⟨x, mem_interior_hullContourSet_of_continuousOn x hcont hpos⟩).mpr
    ⟨isCompact_hullContourSet x hbdd, convex_hullContourSet x _,
      fun _ hu ↦ le_dirSupport_hullContourSet x hbdd hu⟩

/-- Unconditional repair of `\label{prop:validcont}` for return-period contours: for every
$\varepsilon > 0$ and center $x \in \mathbb{R}^d$, `paddedHullContourSet x ε C_T` is a valid
return-period contour. -/
theorem isValidReturnPeriodContour_paddedHullContourSet [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    (hstar : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ b_star : EReal, ⊥ < b_star ∧
        (∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤) ∧
        (∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤))
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤)
    (hbdd : BddAbove ((returnPeriodThreshold P V t_r) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    IsValidReturnPeriodContour P V t_r
      (paddedHullContourSet x ε (returnPeriodThreshold P V t_r)) :=
  (isValidReturnPeriodContour_iff_returnPeriodThreshold_le P hcontMax hright hmeas hstar
    ht_pos ht_fin ⟨x, mem_interior_paddedHullContourSet x hε _⟩).mpr
    ⟨isCompact_paddedHullContourSet x ε hbdd, convex_paddedHullContourSet x ε _,
      fun _ hu ↦ le_dirSupport_paddedHullContourSet x ε hbdd hu⟩

/-! #### Concrete Case-1 Counterexample to unpadded `hullContourSet` validity (`main.tex:813-832`)
-/

/-- Product probability measure of countably many i.i.d. standard normal random variables on
`ℕ → ℝ`. -/
noncomputable def iidStdNormal1DMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- Definitional unfolding of `iidStdNormal1DMeasure`. -/
theorem iidStdNormal1DMeasure_def :
    iidStdNormal1DMeasure = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := (rfl)

instance instIsProbabilityMeasureIidStdNormal1DMeasure :
    IsProbabilityMeasure iidStdNormal1DMeasure := by
  rw [iidStdNormal1DMeasure_def]; infer_instance

/-- $k$-th one-dimensional standard normal state in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def iidStdNormal1DStep (k : ℕ) (ω : ℕ → ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (ω k)

/-- Definitional unfolding of `iidStdNormal1DStep`. -/
theorem iidStdNormal1DStep_def (k : ℕ) (ω : ℕ → ℝ) :
    iidStdNormal1DStep k ω = EuclideanSpace.single 0 (ω k) := (rfl)

/-- Pointwise evaluation of `iidStdNormal1DStep`. -/
@[simp, grind =]
theorem iidStdNormal1DStep_apply (k : ℕ) (ω : ℕ → ℝ) (i : Fin 1) :
    iidStdNormal1DStep k ω i = ω k := by
  fin_cases i; simp [iidStdNormal1DStep_def]

/-- Piecewise-constant i.i.d. standard Gaussian process in $\mathbb{R}^1$ ($\Delta t = 1$). -/
noncomputable def iidStdNormal1DProcess : ℝ≥0 → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
  piecewiseConstProcess iidStdNormal1DStep 1

/-- Definitional unfolding of `iidStdNormal1DProcess`. -/
theorem iidStdNormal1DProcess_def :
    iidStdNormal1DProcess = piecewiseConstProcess iidStdNormal1DStep 1 := (rfl)

private lemma sphere_fin_one_coord {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : u 0 = 1 ∨ u 0 = -1 := by
  have h := EuclideanSpace.real_norm_sq_eq u
  rw [show ‖u‖ = 1 by simpa [Metric.mem_sphere] using hu, one_pow, Fin.sum_univ_one] at h
  exact sq_eq_one_iff.mp h.symm

private lemma inner_iidStdNormal1DStep (k : ℕ) (ω : ℕ → ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    ⟪iidStdNormal1DStep k ω, u⟫_ℝ = ω k * u 0 := by
  simp [iidStdNormal1DStep_def, EuclideanSpace.inner_single_left]

/-- `iidStdNormal1DProcess` satisfies `HasContinuousRunningMax` (`\label{axiom:contmax}`). -/
theorem hasContinuousRunningMax_iidStdNormal1DProcess :
    HasContinuousRunningMax iidStdNormal1DProcess iidStdNormal1DMeasure := by
  rw [iidStdNormal1DProcess_def]
  refine hasContinuousRunningMax_piecewiseConstProcess iidStdNormal1DMeasure zero_lt_one
    fun u hu k c ↦ ?_
  have hu0_ne : u 0 ≠ 0 := by rcases sphere_fin_one_coord hu with h | h <;> simp [h]
  have hpre : {ω : ℕ → ℝ | ⟪iidStdNormal1DStep k ω, u⟫_ℝ = c} =
      (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' {c / u 0} := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, inner_iidStdNormal1DStep]
    exact ⟨fun h ↦ eq_div_of_mul_eq hu0_ne h, fun h ↦ by rw [h, div_mul_cancel₀ _ hu0_ne]⟩
  rw [hpre, iidStdNormal1DMeasure_def, ← Measure.map_apply (measurable_pi_apply k)
    (measurableSet_singleton _), Measure.infinitePi_map_eval]
  exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)

private lemma halfSpace_hitting_gt_half_iff (u : EuclideanSpace ℝ (Fin 1)) (b : ℝ) (ω : ℕ → ℝ) :
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) <
        firstHittingTime iidStdNormal1DProcess (upperHalfSpace u b) ω ↔
      ⟪iidStdNormal1DStep 0 ω, u⟫_ℝ < b := by
  rw [iidStdNormal1DProcess_def]; refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hle; push Not at hle
    have hmem : piecewiseConstProcess iidStdNormal1DStep 1 0 ω ∈ upperHalfSpace u b := by
      rw [piecewiseConstProcess_apply]
      simp only [NNReal.coe_zero, NNReal.coe_one, zero_div, Nat.floor_zero]
      rw [mem_upperHalfSpace, real_inner_comm]; exact hle
    exact not_lt.mpr bot_le ((le_antisymm (firstHittingTime_le_of_mem hmem) bot_le) ▸ hlt)
  · have hge1 : ((1 : ℝ≥0) : ℝ≥0∞) ≤
        firstHittingTime (piecewiseConstProcess iidStdNormal1DStep 1) (upperHalfSpace u b) ω := by
      rw [← not_lt, firstHittingTime_lt_iff]; rintro ⟨s, hs, hsF⟩
      have hfl : ⌊(s : ℝ) / ((1 : ℝ≥0) : ℝ)⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr (by simpa using NNReal.coe_lt_coe.mpr hs.2)
      rw [piecewiseConstProcess_apply, hfl, mem_upperHalfSpace, real_inner_comm] at hsF; linarith
    exact (ENNReal.coe_lt_coe.mpr (by norm_num : (1 / 2 : ℝ≥0) < 1)).trans_le hge1

private lemma measurableSet_hitting_le_half (u : EuclideanSpace ℝ (Fin 1)) (b : ℝ) :
    MeasurableSet {ω | firstHittingTime iidStdNormal1DProcess (upperHalfSpace u b) ω ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞)} := by
  rw [show {ω | firstHittingTime iidStdNormal1DProcess (upperHalfSpace u b) ω ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞)} = {ω | b ≤ ω 0 * u 0} by
    ext ω; rw [mem_ofPred_eq, ← not_lt, halfSpace_hitting_gt_half_iff, inner_iidStdNormal1DStep,
      not_lt]; rfl]
  exact measurableSet_le measurable_const ((measurable_pi_apply 0).mul_const _)

private lemma survivalProb_halfSpace_zero_half (u : EuclideanSpace ℝ (Fin 1))
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    iidStdNormal1DMeasure.real
        {ω | ((1 / 2 : ℝ≥0) : ℝ≥0∞) <
          firstHittingTime iidStdNormal1DProcess (upperHalfSpace u 0) ω} = 1 / 2 := by
  have heq : {ω | ((1 / 2 : ℝ≥0) : ℝ≥0∞) <
      firstHittingTime iidStdNormal1DProcess (upperHalfSpace u 0) ω} = {ω | ω 0 * u 0 < 0} := by
    ext ω; rw [mem_ofPred_eq, halfSpace_hitting_gt_half_iff, inner_iidStdNormal1DStep]; rfl
  have hsing : (gaussianReal 0 1) {0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)
  have hmap : iidStdNormal1DMeasure.map (fun ω : ℕ → ℝ ↦ ω 0) = gaussianReal 0 1 := by
    rw [iidStdNormal1DMeasure_def, Measure.infinitePi_map_eval]
  rw [heq]; rcases sphere_fin_one_coord hu with hu_pos | hu_neg
  · have hIic : (gaussianReal 0 1).real (Set.Iio 0) = (gaussianReal 0 1).real (Set.Iic 0) := by
      simp only [measureReal_def]
      rw [measure_eq_of_subset_of_sdiff_null _ Iio_subset_Iic_self
        ((by ext x; simp [le_antisymm_iff] : Set.Iic (0 : ℝ) \ Set.Iio 0 = {0}) ▸ hsing)]
    rw [show {ω : ℕ → ℝ | ω 0 * u 0 < 0} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iio 0 by
        ext ω; simp [hu_pos],
      ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Iio, hmap, hIic, ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  · rw [show {ω : ℕ → ℝ | ω 0 * u 0 < 0} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Ioi 0 by
        ext ω; simp [hu_neg],
      ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ioi, hmap,
      show Set.Ioi (0 : ℝ) = (Set.Iic 0)ᶜ from Set.compl_Iic.symm,
      probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    norm_num

/-- In `iidStdNormal1DProcess` at horizon $t_s = 1/2$ and level $q_s = 1/4$, the directional
quantile threshold $C_Q(u)$ is strictly negative in every unit direction $u \in S^0$. -/
theorem quantileThreshold_iidStdNormal1DProcess_neg {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    quantileThreshold iidStdNormal1DMeasure iidStdNormal1DProcess (1 / 2) (1 / 4) u < 0 := by
  by_contra hnonneg; push Not at hnonneg
  have hsurv := quantileThreshold_attained iidStdNormal1DMeasure
    hasContinuousRunningMax_iidStdNormal1DProcess hu (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (fun ω ↦ continuousWithinAt_piecewiseConstProcess_Ici zero_lt_one iidStdNormal1DStep _ ω)
    (measurableSet_hitting_le_half u) (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1)
  have hmono : iidStdNormal1DMeasure.real {ω | ((1 / 2 : ℝ≥0) : ℝ≥0∞) <
      firstHittingTime iidStdNormal1DProcess (upperHalfSpace u 0) ω} ≤
      iidStdNormal1DMeasure.real {ω | ((1 / 2 : ℝ≥0) : ℝ≥0∞) <
        firstHittingTime iidStdNormal1DProcess (upperHalfSpace u
          (quantileThreshold iidStdNormal1DMeasure iidStdNormal1DProcess (1 / 2) (1 / 4) u)) ω} :=
    measureReal_mono (fun ω hω ↦
      hω.trans_le (firstHittingTime_anti (upperHalfSpace_anti u hnonneg) ω)) (measure_ne_top _ _)
  rw [survivalProb_halfSpace_zero_half u hu, hsurv] at hmono; norm_num at hmono

/-- Because $C_Q(u) < 0$ for all $u \in S^0$ in `iidStdNormal1DProcess` at
$(t_s, q_s) = (1/2, 1/4)$, the unpadded hull contour `hullContourSet 0 C_Q` collapses to $\{0\}$.
-/
theorem hullContourSet_zero_quantileThreshold_iidStdNormal1DProcess :
    hullContourSet (0 : EuclideanSpace ℝ (Fin 1))
      (quantileThreshold iidStdNormal1DMeasure iidStdNormal1DProcess (1 / 2) (1 / 4)) = {0} :=
  hullContourSet_eq_singleton_of_forall_le 0 fun u hu ↦ by
    rw [inner_zero_right]; exact (quantileThreshold_iidStdNormal1DProcess_neg hu).le

/-- Case-1 counterexample to `\label{prop:validcont}` (`main.tex:813-832`): on
`iidStdNormal1DProcess` ($t_s = 1/2$, $q_s = 1/4$), `hullContourSet 0 (quantileThreshold ...)`
fails `IsValidQuantileContour` because it collapses to $\{0\}$ with empty interior. -/
theorem not_isValidQuantileContour_hullContourSet_zero_iidStdNormal1DProcess :
    ¬ IsValidQuantileContour iidStdNormal1DMeasure iidStdNormal1DProcess (1 / 2) (1 / 4)
      (hullContourSet (0 : EuclideanSpace ℝ (Fin 1))
        (quantileThreshold iidStdNormal1DMeasure iidStdNormal1DProcess (1 / 2) (1 / 4))) := by
  rw [isValidQuantileContour_def]; rintro ⟨_, _, hQs⟩
  let B := hullContourSet (0 : EuclideanSpace ℝ (Fin 1))
    (quantileThreshold iidStdNormal1DMeasure iidStdNormal1DProcess (1 / 2) (1 / 4))
  have heq : B = {0} := hullContourSet_zero_quantileThreshold_iidStdNormal1DProcess
  have hint : interior ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) = ∅ := by
    rw [← heq]; exact interior_hullContourSet_eq_empty_of_forall_le 0 fun u hu ↦ by
      rw [inner_zero_right]; exact (quantileThreshold_iidStdNormal1DProcess_neg hu).le
  have huniv_mem : Set.univ ∈ failureClass B := by
    rw [heq]; exact univ_mem_failureClass_of_interior_eq_empty isClosed_singleton hint
  have hbdd : BddBelow ((fun F ↦ iidStdNormal1DMeasure.real {ω | ((1 / 2 : ℝ≥0) : ℝ≥0∞) <
      firstHittingTime iidStdNormal1DProcess F ω}) '' failureClass B) :=
    ⟨0, by rintro _ ⟨F, _, rfl⟩; exact measureReal_nonneg⟩
  have hle0 : survivalProb iidStdNormal1DMeasure iidStdNormal1DProcess (1 / 2) B ≤ 0 := by
    rw [survivalProb_def]
    calc sInf _ ≤ iidStdNormal1DMeasure.real {ω | ((1 / 2 : ℝ≥0) : ℝ≥0∞) <
            firstHittingTime iidStdNormal1DProcess Set.univ ω} :=
          csInf_le hbdd ⟨Set.univ, huniv_mem, rfl⟩
      _ = 0 := by rw [firstHittingTime_univ]; simp
  linarith

/-- Positive-padding repair of the Case-1 counterexample: for every $\varepsilon > 0$,
`paddedHullContourSet 0 ε (quantileThreshold ...)` is a valid quantile contour. -/
theorem isValidQuantileContour_paddedHullContourSet_iidStdNormal1DProcess
    {ε : ℝ} (hε : 0 < ε) :
    IsValidQuantileContour iidStdNormal1DMeasure iidStdNormal1DProcess (1 / 2) (1 / 4)
      (paddedHullContourSet (0 : EuclideanSpace ℝ (Fin 1)) ε
        (quantileThreshold iidStdNormal1DMeasure iidStdNormal1DProcess (1 / 2) (1 / 4))) :=
  isValidQuantileContour_paddedHullContourSet iidStdNormal1DMeasure
    hasContinuousRunningMax_iidStdNormal1DProcess (by norm_num)
    (fun ω ↦ continuousWithinAt_piecewiseConstProcess_Ici zero_lt_one iidStdNormal1DStep _ ω)
    (fun u _ b ↦ measurableSet_hitting_le_half u b) ⟨by norm_num, by norm_num⟩
    ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact (quantileThreshold_iidStdNormal1DProcess_neg hu).le⟩ 0 hε

end ValidHullContours

/-! ### 2. Lemma `\label{lem:Cbounded}` and existence of valid environmental contours -/

section ContourExistenceLemmas

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Under `HasContinuousRunningMax V P` (`\label{axiom:contmax}`), the running Euclidean norm
maximum $\phi_t^\infty = \sup_{s \in [0, t]} \|V_s\|$ is finite $P$-almost surely for every
$t > 0$ (`\label{lem:Cbounded}`, `main.tex:843`). -/
theorem runningMaxNorm_lt_top_ae (P : Measure Ω)
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, runningMaxNorm V t ω < ⊤ := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_sphere (i : Fin d) : e i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]
  have hsub : {ω | runningMaxNorm V t ω = ⊤} ⊆
      (⋃ i : Fin d, {ω | runningMaxProj V (e i) t ω = ⊤}) ∪
        (⋃ i : Fin d, {ω | runningMaxProj V (-e i) t ω = ⊤}) := by
    intro ω htop; by_contra hnot
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hnot
    choose Mp hMp using fun i ↦ runningMaxProj_eq_coe (hnot.1 i)
    choose Mn hMn using fun i ↦ runningMaxProj_eq_coe (hnot.2 i)
    let M : ℝ := ∑ i : Fin d, max (Mp i) (Mn i)
    have hnorm_le : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, ‖V s ω‖ ≤ M := fun s hs ↦ by
      have hdecomp : V s ω = ∑ i : Fin d, (V s ω i) • e i := by
        ext j; change (V s ω) j = EuclideanSpace.proj (𝕜 := ℝ) j (∑ i : Fin d, (V s ω i) • e i)
        rw [map_sum]; simp [e]
      calc ‖V s ω‖ = ‖∑ i : Fin d, (V s ω i) • e i‖ := congrArg (‖·‖) hdecomp
        _ ≤ ∑ i : Fin d, ‖(V s ω i) • e i‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, |V s ω i| := Finset.sum_congr rfl fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        _ ≤ ∑ i : Fin d, max (Mp i) (Mn i) := Finset.sum_le_sum fun i _ ↦ abs_le.mpr ⟨by
              have h1 := (coe_le_runningMaxProj_of_mem hs ω).trans (hMn i).le
              simp only [e, inner_neg_right, EuclideanSpace.inner_single_right,
                EReal.coe_le_coe_iff] at h1
              linarith [show -(V s ω i) ≤ Mn i by simpa using h1, le_max_right (Mp i) (Mn i)],
            by have h2 := (coe_le_runningMaxProj_of_mem hs ω).trans (hMp i).le
               simp only [e, EuclideanSpace.inner_single_right, EReal.coe_le_coe_iff] at h2
               exact (by simpa using h2 : V s ω i ≤ Mp i).trans (le_max_left (Mp i) (Mn i))⟩
    have hsup_le : runningMaxNorm V t ω ≤ (M : EReal) := by
      rw [runningMaxNorm_def, sSup_le_iff]
      rintro _ ⟨s, hs, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hnorm_le s hs)
    rw [mem_ofPred_eq] at htop
    exact not_le.mpr (EReal.coe_lt_top M) (htop ▸ hsup_le)
  have hcontMax' := (hasContinuousRunningMax_def V P).mp hcontMax
  have hnull : P {ω | runningMaxNorm V t ω = ⊤} = 0 := measure_mono_null hsub
    (measure_union_null (measure_iUnion_null fun i ↦ hcontMax' (e i) (he_sphere i) t ht ⊤)
      (measure_iUnion_null fun i ↦
        hcontMax' (-e i) (by simpa [Metric.mem_sphere] using he_sphere i) t ht ⊤))
  rw [ae_iff]; convert hnull using 2; ext ω; simp [lt_top_iff_ne_top]

private lemma tendsto_prob_runningMaxNorm_lt_nat (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ P.real {ω | runningMaxNorm V t ω < ((n : ℝ) : EReal)}) atTop (𝓝 1) := by
  have hone : (1 : ℝ) = (P {ω | runningMaxNorm V t ω < ⊤}).toReal := by
    rw [measure_of_measure_compl_eq_zero (ae_iff.mp (runningMaxNorm_lt_top_ae P hcontMax ht)),
      measure_univ, ENNReal.toReal_one]
  simp_rw [measureReal_def]; rw [hone]
  refine (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ?_
  have hunion : (⋃ n : ℕ, {ω | runningMaxNorm V t ω < ((n : ℝ) : EReal)}) =
      {ω | runningMaxNorm V t ω < ⊤} := by
    ext ω; simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ hn.trans (EReal.coe_lt_top _), fun hlt ↦ ?_⟩
    cases hy : runningMaxNorm V t ω using EReal.rec with
    | bot => exact ⟨0, EReal.bot_lt_coe _⟩
    | top => rw [hy] at hlt; exact absurd hlt (lt_irrefl _)
    | coe y => obtain ⟨n, hn⟩ := exists_nat_gt y; exact ⟨n, EReal.coe_lt_coe_iff.mpr hn⟩
  exact hunion ▸ tendsto_measure_iUnion_atTop
    fun _ _ hmn _ hω ↦ hω.trans_le (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr hmn))

omit [MeasurableSpace Ω] in
private lemma runningMaxProj_le_runningMaxNorm
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (t : ℝ≥0) (ω : Ω) :
    runningMaxProj V u t ω ≤ runningMaxNorm V t ω := by
  rw [runningMaxProj_def, runningMaxNorm_def, sSup_le_iff]; rintro _ ⟨s, hs, rfl⟩
  refine le_sSup_of_le ⟨s, hs, rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
  exact (real_inner_le_norm _ _).trans_eq (by
    rw [show ‖u‖ = 1 by simpa [Metric.mem_sphere] using hu, mul_one])

/-- Boundedness of the quantile threshold $C_Q$ on $S^{d-1}$ (`\label{lem:Cbounded}`,
`main.tex:843-845`). -/
theorem bddAbove_quantileThreshold (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1) :
    BddAbove ((quantileThreshold P V t_s q_s) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  obtain ⟨N, hN⟩ :=
    ((tendsto_prob_runningMaxNorm_lt_nat P hcontMax ht_s).eventually (lt_mem_nhds hq.2)).exists
  refine ⟨(N : ℝ), ?_⟩; rintro _ ⟨u, hu, rfl⟩
  refine (quantileThreshold_le_iff P hcontMax hu ht_s hright (hmeas u hu) hq (N : ℝ)).mpr ?_
  refine hN.le.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  by_contra hle; rw [mem_ofPred_eq, not_lt] at hle
  exact not_le.mpr hω ((coe_le_runningMaxProj_of_firstHittingTime_le (hright ω) hle).trans
    (runningMaxProj_le_runningMaxNorm V hu t_s ω))

/-- Boundedness of the return-period threshold $C_T$ on $S^{d-1}$ (`\label{lem:Cbounded}`,
`main.tex:847-855`). -/
theorem bddAbove_returnPeriodThreshold (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    (hstar : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ b_star : EReal, ⊥ < b_star ∧
        (∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤) ∧
        (∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤))
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤) :
    BddAbove ((returnPeriodThreshold P V t_r) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let t₀ : ℝ≥0 := 2 * t_r.toNNReal
  have ht₀_pos : 0 < t₀ := mul_pos two_pos (ENNReal.toNNReal_pos ht_pos.ne' ht_fin.ne)
  have ht₀_eq : (t₀ : ℝ≥0∞) = 2 * t_r := by
    dsimp only [t₀]; rw [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_toNNReal ht_fin.ne]
  obtain ⟨N, hN⟩ := ((tendsto_prob_runningMaxNorm_lt_nat P hcontMax ht₀_pos).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  refine ⟨(N : ℝ), ?_⟩; rintro _ ⟨u, hu, rfl⟩
  obtain ⟨b_star, hb_star, hfin, htop⟩ := hstar u hu
  refine (returnPeriodThreshold_le_iff P hcontMax hu hright (hmeas u hu)
    hb_star hfin htop ht_pos ht_fin (N : ℝ)).mpr ?_
  have hsub : {ω | runningMaxNorm V t₀ ω < ((N : ℝ) : EReal)} ⊆
      {ω | (t₀ : ℝ≥0∞) ≤ firstHittingTime V (upperHalfSpace u (N : ℝ)) ω} := by
    intro ω hω; by_contra hle; rw [mem_ofPred_eq, not_le] at hle
    exact not_le.mpr hω ((coe_le_runningMaxProj_of_firstHittingTime_le
      (hright t₀ ht₀_pos ω) hle.le).trans (runningMaxProj_le_runningMaxNorm V hu t₀ ω))
  have hP_half : (1 / 2 : ℝ≥0∞) <
      P {ω | (t₀ : ℝ≥0∞) ≤ firstHittingTime V (upperHalfSpace u (N : ℝ)) ω} := by
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hN' : (1 / 2 : ℝ≥0∞) < P {ω | runningMaxNorm V t₀ ω < ((N : ℝ) : EReal)} := by
      rw [hhalf, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact (ENNReal.ofReal_lt_ofReal_iff ((by norm_num : (0 : ℝ) < 1 / 2).trans hN)).mpr hN
    exact hN'.trans_le (measure_mono hsub)
  have hlt_tr : t_r < (t₀ : ℝ≥0∞) *
      P {ω | (t₀ : ℝ≥0∞) ≤ firstHittingTime V (upperHalfSpace u (N : ℝ)) ω} := by
    calc t_r = (1 / 2 : ℝ≥0∞) * (t₀ : ℝ≥0∞) := by
          rw [ht₀_eq, ← mul_assoc, one_div,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ < P {ω | (t₀ : ℝ≥0∞) ≤ firstHittingTime V (upperHalfSpace u (N : ℝ)) ω} *
            (t₀ : ℝ≥0∞) :=
          ENNReal.mul_lt_mul_left (ENNReal.coe_ne_zero.mpr ht₀_pos.ne') ENNReal.coe_ne_top hP_half
      _ = _ := mul_comm _ _
  rw [halfSpaceMeanHittingTime_def]
  exact hlt_tr.le.trans (mul_meas_ge_le_lintegral (μ := P) (hmeas u hu (N : ℝ)) (t₀ : ℝ≥0∞))

/-- Existence of a valid quantile contour for any process satisfying `HasContinuousRunningMax`
(`main.tex:834-859`). -/
theorem exists_isValidQuantileContour [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hright : ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t_s) t_s)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, MeasurableSet {ω | firstHittingTime V (upperHalfSpace u b) ω ≤ (t_s : ℝ≥0∞)})
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1) :
    ∃ B : Set (EuclideanSpace ℝ (Fin d)), IsValidQuantileContour P V t_s q_s B :=
  ⟨paddedHullContourSet 0 1 (quantileThreshold P V t_s q_s),
    isValidQuantileContour_paddedHullContourSet P hcontMax ht_s hright hmeas hq
      (bddAbove_quantileThreshold P hcontMax ht_s hright hmeas hq) 0 zero_lt_one⟩

/-- Existence of a valid return-period contour for any process satisfying
`HasContinuousRunningMax` and the threshold-attainment hypotheses (`main.tex:834-859`). -/
theorem exists_isValidReturnPeriodContour [NeZero d]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcontMax : HasContinuousRunningMax V P)
    (hright : ∀ (t : ℝ≥0), 0 < t → ∀ ω, ContinuousWithinAt (fun s : ℝ≥0 ↦ V s ω) (Set.Ici t) t)
    (hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ b : ℝ, Measurable (firstHittingTime V (upperHalfSpace u b)))
    (hstar : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ b_star : EReal, ⊥ < b_star ∧
        (∀ b : ℝ, (b : EReal) < b_star → halfSpaceMeanHittingTime P V u b < ⊤) ∧
        (∀ b : ℝ, b_star ≤ (b : EReal) → halfSpaceMeanHittingTime P V u b = ⊤))
    {t_r : ℝ≥0∞} (ht_pos : 0 < t_r) (ht_fin : t_r < ⊤) :
    ∃ B : Set (EuclideanSpace ℝ (Fin d)), IsValidReturnPeriodContour P V t_r B :=
  ⟨paddedHullContourSet 0 1 (returnPeriodThreshold P V t_r),
    isValidReturnPeriodContour_paddedHullContourSet P hcontMax hright hmeas hstar ht_pos ht_fin
      (bddAbove_returnPeriodThreshold P hcontMax hright hmeas hstar ht_pos ht_fin) 0 zero_lt_one⟩

end ContourExistenceLemmas

end Papers.arxiv_2305_09239
