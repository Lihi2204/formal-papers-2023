module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Györfi, Attila Lovas, Miklós
   Rásonyi, "On the strong stability of ergodic iterations", arXiv:2304.04657,
   https://arxiv.org/abs/2304.04657, DOI: https://doi.org/10.1017/jpr.2024.70. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Papers.arxiv_2304_04657.ContractiveIterations

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Langevin Iteration under Stationary Ergodic Driving

This module formalizes Section 5 (*The Langevin iteration*) of Györfi, Lovas, and Rásonyi,
*On the strong stability of ergodic iterations* (`arXiv:2304.04657`), under standard Lean axioms:

- Discrete-time Langevin step `langevinStep`, joint driving pair `langevinDrive`, and forward
  trajectory `langevinIter` (`\eqref{LLrec}`).
- **Corollary 1** (`langevin_isStronglyStable`, `langevin_isStronglyStable_log_lt_zero`,
  `langevin_isStronglyStable_Ioo`) under stationary ergodic driving $\{(Y_i, N_{i+1})\}$.
- **Remark 6**: parametric strong convexity (`\eqref{eq:sconv}`), segment bounds
  (`langevinSegment`, `norm_langevinSegment_zero_sub_one_le`,
  `coercivity_inner_langevinSegment_zero_sub_one`), contraction estimate `norm_langevinDrift_sub_le`
  with `langevinContractionFactor`, Jensen expectation bound
  `integral_langevinContractionFactor_le_and_lt_one`, and strong stability
  `langevin_isStronglyStable_of_strongConvexity` for
  $0 < \lambda < 2\mathbb{E}[m(Y_0)] / \mathbb{E}[M(Y_0)^2]$.
- **Remark 8** (`\eqref{buxt}`): identification of linear-regression SGD (`\eqref{rec}`) with
  `langevinIter` for `linearRegressionDrift`, strong stability
  `linearRegressionSGD_isStronglyStable`, and a two-dimensional non-vacuity witness
  `exists_langevin_stronglyConvex_witness`.

## Main declarations

- `Papers.arxiv_2304_04657.langevinStep`, `Papers.arxiv_2304_04657.langevinDrive`,
  `Papers.arxiv_2304_04657.langevinIter`.
- `Papers.arxiv_2304_04657.langevin_isStronglyStable`,
  `Papers.arxiv_2304_04657.langevin_isStronglyStable_log_lt_zero`,
  `Papers.arxiv_2304_04657.langevin_isStronglyStable_Ioo`.
- `Papers.arxiv_2304_04657.langevinSegment`,
  `Papers.arxiv_2304_04657.langevinContractionFactor`,
  `Papers.arxiv_2304_04657.norm_langevinSegment_zero_sub_one_le`,
  `Papers.arxiv_2304_04657.coercivity_inner_langevinSegment_zero_sub_one`,
  `Papers.arxiv_2304_04657.norm_langevinDrift_sub_le`,
  `Papers.arxiv_2304_04657.integral_langevinContractionFactor_le_and_lt_one`,
  `Papers.arxiv_2304_04657.langevin_isStronglyStable_of_strongConvexity`.
- `Papers.arxiv_2304_04657.linearRegressionDrift`,
  `Papers.arxiv_2304_04657.linearRegressionSGDStep`,
  `Papers.arxiv_2304_04657.forwardIter_linearRegressionSGD_eq_langevinIter`,
  `Papers.arxiv_2304_04657.linearRegressionSGD_isStronglyStable`,
  `Papers.arxiv_2304_04657.exists_langevin_stronglyConvex_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.04657`), Section 5:
- Lines 759–801 (`\eqref{LLrec}`): `langevinStep`, `langevinDrive`, `langevinIter`.
- Corollary 1 (lines 802–816): `langevin_isStronglyStable`,
  `langevin_isStronglyStable_log_lt_zero`, `langevin_isStronglyStable_Ioo`.
- Remark 6 (`\label{abo}`, `\eqref{eq:sconv}`, lines 819–874): `langevinSegment`,
  `langevinContractionFactor`, `norm_langevinDrift_sub_le`,
  `integral_langevinContractionFactor_le_and_lt_one`,
  `langevin_isStronglyStable_of_strongConvexity`.
- Remark 8 (`\eqref{buxt}`, lines 884–892, connecting to `\eqref{rec}`, lines 664–666):
  `linearRegressionDrift`, `linearRegressionSGDStep`,
  `forwardIter_linearRegressionSGD_eq_langevinIter`, `linearRegressionSGD_isStronglyStable`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_04657

section LangevinRecursion

/-- One-step Langevin map $F(x, (y, u)) = x - \lambda H(x, y) + \sqrt{2\lambda}\,u$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def langevinStep {d : ℕ} {β : Type*}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : β × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - lam • H x z.1 + Real.sqrt (2 * lam) • z.2

/-- Definitional expansion of `langevinStep`. -/
lemma langevinStep_def {d : ℕ} {β : Type*}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    langevinStep H lam = fun x z ↦ x - lam • H x z.1 + Real.sqrt (2 * lam) • z.2 := by rfl

@[simp, grind =] lemma langevinStep_apply {d : ℕ} {β : Type*}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : β × EuclideanSpace ℝ (Fin d)) :
    langevinStep H lam x z = x - lam • H x z.1 + Real.sqrt (2 * lam) • z.2 := by rfl

/-- Evaluation of `langevinStep` at the zero state `x = 0`. -/
lemma langevinStep_zero_left {d : ℕ} {β : Type*}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : β × EuclideanSpace ℝ (Fin d)) :
    langevinStep H lam 0 z = -lam • H 0 z.1 + Real.sqrt (2 * lam) • z.2 := by
  rw [langevinStep_apply, zero_sub, neg_smul]

/-- Cancellation of the additive noise term in state differences of `langevinStep`. -/
lemma langevinStep_sub_langevinStep {d : ℕ} {β : Type*}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (z : β × EuclideanSpace ℝ (Fin d)) :
    langevinStep H lam x z - langevinStep H lam x' z =
      (x - lam • H x z.1) - (x' - lam • H x' z.1) := by
  rw [langevinStep_apply, langevinStep_apply, add_sub_add_right_eq_sub]

/-- Joint driving sequence $Z_i(\omega) = (Y_{i-1}(\omega), N_i(\omega))$, satisfying
$Z_{i+1} = (Y_i, N_{i+1})$. -/
def langevinDrive {Ω β : Type*} {d : ℕ} (Y : ℤ → Ω → β)
    (N : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (i : ℤ) (ω : Ω) : β × EuclideanSpace ℝ (Fin d) :=
  (Y (i - 1) ω, N i ω)

/-- Definitional expansion of `langevinDrive`. -/
lemma langevinDrive_def {Ω β : Type*} {d : ℕ} (Y : ℤ → Ω → β)
    (N : ℤ → Ω → EuclideanSpace ℝ (Fin d)) :
    langevinDrive Y N = fun i ω ↦ (Y (i - 1) ω, N i ω) := by rfl

@[simp, grind =] lemma langevinDrive_apply {Ω β : Type*} {d : ℕ} (Y : ℤ → Ω → β)
    (N : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (i : ℤ) (ω : Ω) :
    langevinDrive Y N i ω = (Y (i - 1) ω, N i ω) := by rfl

/-- Index shift identity $Z_{i+1} = (Y_i, N_{i+1})$ for `langevinDrive`. -/
@[grind =] lemma langevinDrive_add_one {Ω β : Type*} {d : ℕ} (Y : ℤ → Ω → β)
    (N : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (i : ℤ) (ω : Ω) :
    langevinDrive Y N (i + 1) ω = (Y i ω, N (i + 1) ω) := by simp [langevinDrive_apply]

/-- Forward Langevin trajectory $X_n(v)$ initialized at $X_0(v) = v$ and satisfying
$X_{n+1}(v) = X_n(v) - \lambda H(X_n(v), Y_n) + \sqrt{2\lambda}\,N_{n+1}$ (`\eqref{LLrec}`). -/
noncomputable def langevinIter {Ω β : Type*} {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (Y : ℤ → Ω → β) (N : ℤ → Ω → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  forwardIter (langevinStep H lam) (langevinDrive Y N) v n ω

/-- Definitional expansion of `langevinIter`. -/
lemma langevinIter_def {Ω β : Type*} {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (Y : ℤ → Ω → β)
    (N : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    langevinIter H lam Y N v n ω =
      forwardIter (langevinStep H lam) (langevinDrive Y N) v n ω := by rfl

@[simp, grind =] lemma langevinIter_zero {Ω β : Type*} {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (Y : ℤ → Ω → β)
    (N : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    langevinIter H lam Y N v 0 ω = v := by simp [langevinIter_def]

@[simp, grind =] lemma langevinIter_succ {Ω β : Type*} {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (Y : ℤ → Ω → β)
    (N : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    langevinIter H lam Y N v (n + 1) ω =
      langevinIter H lam Y N v n ω - lam • H (langevinIter H lam Y N v n ω) (Y n ω) +
        Real.sqrt (2 * lam) • N ((n : ℤ) + 1) ω := by simp [langevinIter_def]

/-- Joint measurability of `Function.uncurry (langevinStep H lam)` when `H` is measurable. -/
@[fun_prop] theorem measurable_uncurry_langevinStep {d : ℕ} {β : Type*} [MeasurableSpace β]
    {H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)}
    (hH : Measurable (Function.uncurry H)) (lam : ℝ) :
    Measurable (Function.uncurry (langevinStep H lam)) := by
  have h1 : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × (β × EuclideanSpace ℝ (Fin d)) ↦ H p.1 p.2.1) :=
    hH.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × (β × EuclideanSpace ℝ (Fin d)) ↦ p.2.2) :=
    measurable_snd.comp measurable_snd
  exact (measurable_fst.sub (h1.const_smul lam)).add (h2.const_smul (Real.sqrt (2 * lam)))

/-- Equivalence between two-sided strict stationarity of `langevinDrive Y N` and of
`i ↦ (Y i, N (i + 1))`. -/
theorem isTwoSidedStationaryProcess_langevinDrive_iff {Ω β : Type*} {d : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω}
    {Y : ℤ → Ω → β} {N : ℤ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsTwoSidedStationaryProcess (langevinDrive Y N) μ ↔
      IsTwoSidedStationaryProcess (fun i ω ↦ (Y i ω, N (i + 1) ω)) μ := by
  refine ⟨fun h ↦ by simpa only [langevinDrive_add_one] using h.shift_int 1, fun h ↦ ?_⟩
  have heq : langevinDrive Y N = fun i ω ↦ (Y (i + -1) ω, N (i + -1 + 1) ω) :=
    funext fun i ↦ funext fun ω ↦ by simp [langevinDrive_apply, sub_eq_add_neg]
  rw [heq]; exact h.shift_int (-1)

/-- Equivalence between two-sided ergodicity of `langevinDrive Y N` and of
`i ↦ (Y i, N (i + 1))`. -/
theorem isTwoSidedErgodicProcess_langevinDrive_iff {Ω β : Type*} {d : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω}
    {Y : ℤ → Ω → β} {N : ℤ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsTwoSidedErgodicProcess (langevinDrive Y N) μ ↔
      IsTwoSidedErgodicProcess (fun i ω ↦ (Y i ω, N (i + 1) ω)) μ := by
  refine ⟨fun h ↦ by simpa only [langevinDrive_add_one] using h.shift_int 1, fun h ↦ ?_⟩
  have heq : langevinDrive Y N = fun i ω ↦ (Y (i + -1) ω, N (i + -1 + 1) ω) :=
    funext fun i ↦ funext fun ω ↦ by simp [langevinDrive_apply, sub_eq_add_neg]
  rw [heq]; exact h.shift_int (-1)

/-- First-coordinate ergodicity: if `langevinDrive Y N` is ergodic, then `Y` is ergodic. -/
theorem isTwoSidedErgodicProcess_fst_of_langevinDrive {Ω β : Type*} {d : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω}
    {Y : ℤ → Ω → β} {N : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hZN : IsTwoSidedErgodicProcess (langevinDrive Y N) μ) : IsTwoSidedErgodicProcess Y μ := by
  simpa only [langevinDrive_add_one] using (hZN.comp_measurable measurable_fst).shift_int 1

/-- Second-coordinate ergodicity: if `langevinDrive Y N` is ergodic, then `N` is ergodic. -/
theorem isTwoSidedErgodicProcess_snd_of_langevinDrive {Ω β : Type*} {d : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω}
    {Y : ℤ → Ω → β} {N : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hZN : IsTwoSidedErgodicProcess (langevinDrive Y N) μ) : IsTwoSidedErgodicProcess N μ :=
  hZN.comp_measurable measurable_snd

end LangevinRecursion

section Corollary1LangevinStability

variable {d : ℕ} {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℤ → Ω → β} {N : ℤ → Ω → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure μ] in
private lemma integrable_langevinStep_zero_one
    (hZN : IsTwoSidedErgodicProcess (langevinDrive Y N) μ)
    {H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)}
    (hH_meas : Measurable (Function.uncurry H)) {lam : ℝ}
    (hkick : Integrable (fun ω ↦ ‖-lam • H 0 (Y 1 ω) + Real.sqrt (2 * lam) • N 2 ω‖) μ) :
    Integrable (fun ω ↦ ‖langevinStep H lam 0 (langevinDrive Y N 1 ω)‖) μ := by
  have hg_meas : Measurable (fun z : β × EuclideanSpace ℝ (Fin d) ↦ ‖langevinStep H lam 0 z‖) :=
    ((measurable_uncurry_langevinStep hH_meas lam).comp
      (measurable_const.prodMk measurable_id)).norm
  have h21 := hZN.isTwoSidedStationaryProcess.identDistrib_coord 2 1
  have hkick2 : Integrable (fun ω ↦ ‖langevinStep H lam 0 (langevinDrive Y N 2 ω)‖) μ :=
    hkick.congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [langevinStep_zero_left, langevinDrive_apply]; norm_num)
  exact (h21.comp hg_meas).integrable_iff.mp hkick2

/-- **Corollary 1** (`main.tex`, lines 802–816): strong stability of the Langevin iteration when
`langevinDrive Y N` is stationary and ergodic, `‖-lam • H 0 (Y 1 ω) + √(2 lam) • N 2 ω‖` is
integrable, and `x ↦ x - lam • H x y` is `K y`-Lipschitz with negative expected extended logarithm
(`\eqref{con}`). -/
theorem langevin_isStronglyStable (hZN : IsTwoSidedErgodicProcess (langevinDrive Y N) μ)
    {H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)}
    (hH_meas : Measurable (Function.uncurry H)) {lam : ℝ}
    (hkick : Integrable (fun ω ↦ ‖-lam • H 0 (Y 1 ω) + Real.sqrt (2 * lam) • N 2 ω‖) μ)
    {K : β → ℝ} (hK_meas : Measurable K) (hK_nonneg : ∀ y : β, 0 ≤ K y)
    (hH_lip : ∀ (x x' : EuclideanSpace ℝ (Fin d)) (y : β),
      ‖(x - lam • H x y) - (x' - lam • H x' y)‖ ≤ K y * ‖x - x'‖)
    (hcon : (∫⁻ ω, ENNReal.ofReal (max (MeasureTheory.erealLog (K (Y 0 ω))).toReal 0) ∂μ) <
      ∫⁻ ω, (-MeasureTheory.erealLog (K (Y 0 ω))).toENNReal ∂μ) :
    IsStronglyStable (langevinStep H lam) (langevinDrive Y N) μ :=
  isStronglyStable_of_oneStepContraction hZN (measurable_uncurry_langevinStep hH_meas lam)
    (integrable_langevinStep_zero_one hZN hH_meas hkick)
    (K := fun z : β × EuclideanSpace ℝ (Fin d) ↦ K z.1)
    (hK_meas.comp measurable_fst) (fun z ↦ hK_nonneg z.1)
    (fun x x' z ↦ by rw [langevinStep_sub_langevinStep]; exact hH_lip x x' z.1)
    (by simpa only [langevinDrive_apply, sub_self] using hcon)

/-- Integrable real-logarithm specialization of `langevin_isStronglyStable` when `0 < K (Y 0 ω)`
almost surely and `∫ ω, Real.log (K (Y 0 ω)) ∂μ < 0`. -/
theorem langevin_isStronglyStable_log_lt_zero
    (hZN : IsTwoSidedErgodicProcess (langevinDrive Y N) μ)
    {H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)}
    (hH_meas : Measurable (Function.uncurry H)) {lam : ℝ}
    (hkick : Integrable (fun ω ↦ ‖-lam • H 0 (Y 1 ω) + Real.sqrt (2 * lam) • N 2 ω‖) μ)
    {K : β → ℝ} (hK_meas : Measurable K) (hK_nonneg : ∀ y : β, 0 ≤ K y)
    (hH_lip : ∀ (x x' : EuclideanSpace ℝ (Fin d)) (y : β),
      ‖(x - lam • H x y) - (x' - lam • H x' y)‖ ≤ K y * ‖x - x'‖)
    (hK_pos : ∀ᵐ ω ∂μ, 0 < K (Y 0 ω)) (hlog_int : Integrable (fun ω ↦ Real.log (K (Y 0 ω))) μ)
    (hlog_neg : ∫ ω, Real.log (K (Y 0 ω)) ∂μ < 0) :
    IsStronglyStable (langevinStep H lam) (langevinDrive Y N) μ :=
  isStronglyStable_of_oneStepContraction_log_lt_zero hZN
    (measurable_uncurry_langevinStep hH_meas lam)
    (integrable_langevinStep_zero_one hZN hH_meas hkick)
    (K := fun z : β × EuclideanSpace ℝ (Fin d) ↦ K z.1)
    (hK_meas.comp measurable_fst) (fun z ↦ hK_nonneg z.1)
    (fun x x' z ↦ by rw [langevinStep_sub_langevinStep]; exact hH_lip x x' z.1)
    (by simpa only [langevinDrive_apply, sub_self] using hK_pos)
    (by simpa only [langevinDrive_apply, sub_self] using hlog_int)
    (by simpa only [langevinDrive_apply, sub_self] using hlog_neg)

/-- Uniform step-size interval formulation of **Corollary 1** (`main.tex`, lines 802–816) over
`lam ∈ Set.Ioo 0 lam₀` driven by `i ↦ (Y i, N (i + 1))`. -/
theorem langevin_isStronglyStable_Ioo
    (hYN : IsTwoSidedErgodicProcess (fun i ω ↦ (Y i ω, N (i + 1) ω)) μ)
    {H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)}
    (hH_meas : Measurable (Function.uncurry H)) {lam₀ : ℝ} {K : ℝ → β → ℝ}
    (hkick : ∀ lam ∈ Set.Ioo 0 lam₀,
      Integrable (fun ω ↦ ‖-lam • H 0 (Y 1 ω) + Real.sqrt (2 * lam) • N 2 ω‖) μ)
    (hK_meas : ∀ lam ∈ Set.Ioo 0 lam₀, Measurable (K lam))
    (hK_nonneg : ∀ lam ∈ Set.Ioo 0 lam₀, ∀ y : β, 0 ≤ K lam y)
    (hH_lip : ∀ lam ∈ Set.Ioo 0 lam₀, ∀ (x x' : EuclideanSpace ℝ (Fin d)) (y : β),
      ‖(x - lam • H x y) - (x' - lam • H x' y)‖ ≤ K lam y * ‖x - x'‖)
    (hcon : ∀ lam ∈ Set.Ioo 0 lam₀,
      (∫⁻ ω, ENNReal.ofReal (max (MeasureTheory.erealLog (K lam (Y 0 ω))).toReal 0) ∂μ) <
        ∫⁻ ω, (-MeasureTheory.erealLog (K lam (Y 0 ω))).toENNReal ∂μ) :
    ∀ lam ∈ Set.Ioo 0 lam₀, IsStronglyStable (langevinStep H lam) (langevinDrive Y N) μ :=
  fun lam hlam ↦ langevin_isStronglyStable
    (isTwoSidedErgodicProcess_langevinDrive_iff.mpr hYN) hH_meas (hkick lam hlam)
    (hK_meas lam hlam) (hK_nonneg lam hlam) (hH_lip lam hlam) (hcon lam hlam)

end Corollary1LangevinStability

section Remark6StrongConvexity

/-- Line-segment interpolation $g(t) = H(t x' + (1 - t) x, y)$ (`main.tex`, line 840). -/
def langevinSegment {d : ℕ} {β : Type*}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d))
    (x x' : EuclideanSpace ℝ (Fin d)) (y : β) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  H (t • x' + (1 - t) • x) y

/-- Definitional expansion of `langevinSegment`. -/
lemma langevinSegment_def {d : ℕ} {β : Type*}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d))
    (x x' : EuclideanSpace ℝ (Fin d)) (y : β) :
    langevinSegment H x x' y = fun t : ℝ ↦ H (t • x' + (1 - t) • x) y := by rfl

@[simp, grind =] lemma langevinSegment_apply {d : ℕ} {β : Type*}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d))
    (x x' : EuclideanSpace ℝ (Fin d)) (y : β) (t : ℝ) :
    langevinSegment H x x' y t = H (t • x' + (1 - t) • x) y := by rfl

/-- Endpoint difference $g(0) - g(1) = H(x, y) - H(x', y)$ for `langevinSegment`. -/
lemma langevinSegment_zero_sub_one {d : ℕ} {β : Type*}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d))
    (x x' : EuclideanSpace ℝ (Fin d)) (y : β) :
    langevinSegment H x x' y 0 - langevinSegment H x x' y 1 = H x y - H x' y := by
  simp [langevinSegment_apply]

/-- Exact squared-norm expansion from Remark 6 (`main.tex`, lines 842–847). -/
theorem norm_langevinDrift_sub_sq_eq {d : ℕ} {β : Type*}
    (H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (y : β) :
    ‖(x - lam • H x y) - (x' - lam • H x' y)‖ ^ 2 =
      ‖x - x'‖ ^ 2 -
        2 * lam * inner ℝ (x - x') (langevinSegment H x x' y 0 - langevinSegment H x x' y 1) +
        lam ^ 2 * ‖langevinSegment H x x' y 0 - langevinSegment H x x' y 1‖ ^ 2 := by
  have hsub : (x - lam • H x y) - (x' - lam • H x' y) = (x - x') - lam • (H x y - H x' y) := by
    rw [sub_sub_sub_comm, ← smul_sub]
  rw [hsub, langevinSegment_zero_sub_one, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Parametric one-step contraction factor
$K_y(\lambda) = (1 + \lambda^2 M(y)^2 - 2\lambda m(y))^{1/2}$ (`main.tex`, lines 860–863, 869). -/
noncomputable def langevinContractionFactor {β : Type*} (m M : β → ℝ) (lam : ℝ) (y : β) : ℝ :=
  Real.sqrt (1 + lam ^ 2 * M y ^ 2 - 2 * lam * m y)

/-- Definitional expansion of `langevinContractionFactor`. -/
lemma langevinContractionFactor_def {β : Type*} (m M : β → ℝ) (lam : ℝ) :
    langevinContractionFactor m M lam =
      fun y ↦ Real.sqrt (1 + lam ^ 2 * M y ^ 2 - 2 * lam * m y) := by rfl

@[simp, grind =] lemma langevinContractionFactor_apply {β : Type*} (m M : β → ℝ) (lam : ℝ)
    (y : β) : langevinContractionFactor m M lam y =
      Real.sqrt (1 + lam ^ 2 * M y ^ 2 - 2 * lam * m y) := by rfl

/-- Nonnegativity of `langevinContractionFactor`. -/
lemma langevinContractionFactor_nonneg {β : Type*} (m M : β → ℝ) (lam : ℝ) (y : β) :
    0 ≤ langevinContractionFactor m M lam y := Real.sqrt_nonneg _

/-- Measurability of `langevinContractionFactor m M lam` when `m` and `M` are measurable. -/
@[fun_prop] theorem measurable_langevinContractionFactor {β : Type*} [MeasurableSpace β]
    {m M : β → ℝ} (hm : Measurable m) (hM : Measurable M) (lam : ℝ) :
    Measurable (langevinContractionFactor m M lam) :=
  Real.continuous_sqrt.measurable.comp
    (((measurable_const.add ((hM.pow_const 2).const_mul (lam ^ 2)))).sub (hm.const_mul (2 * lam)))

private lemma coercivity_le_opNorm {d : ℕ} [NeZero d]
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {m M : ℝ}
    (hcoerc : ∀ v : EuclideanSpace ℝ (Fin d), m * ‖v‖ ^ 2 ≤ inner ℝ (L v) v)
    (hnorm : ‖L‖ ≤ M) : m ≤ M := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h1 : m ≤ inner ℝ (L e₀) e₀ := by simpa [he₀] using hcoerc e₀
  have h2 : inner ℝ (L e₀) e₀ ≤ ‖L e₀‖ := by simpa [he₀] using real_inner_le_norm (L e₀) e₀
  have h3 : ‖L e₀‖ ≤ M := by
    simpa [he₀] using (L.le_opNorm e₀).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  exact (h1.trans h2).trans h3

private lemma one_add_sq_mul_sq_sub_two_mul_nonneg {m M : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M)
    (lam : ℝ) : 0 ≤ 1 + lam ^ 2 * M ^ 2 - 2 * lam * m := by
  have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hmM 2) (sq_nonneg lam)
  have hid : 1 + lam ^ 2 * m ^ 2 - 2 * lam * m = (1 - lam * m) ^ 2 := by ring
  linarith [sq_nonneg (1 - lam * m)]

/-- Segment Lipschitz bound `‖g 0 - g 1‖ ≤ M y * ‖x - x'‖` (`main.tex`, line 853). -/
theorem norm_langevinSegment_zero_sub_one_le {d : ℕ} {β : Type*}
    {H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)} {M : β → ℝ} {y : β}
    (hdiff : Differentiable ℝ (fun u ↦ H u y))
    (hlip : ∀ u : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fun w ↦ H w y) u‖ ≤ M y)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    ‖langevinSegment H x x' y 0 - langevinSegment H x x' y 1‖ ≤ M y * ‖x - x'‖ := by
  rw [langevinSegment_zero_sub_one]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (fun u _ ↦ hdiff u)
    (fun u _ ↦ hlip u) convex_univ (mem_univ x') (mem_univ x)

/-- Segment coercivity bound `m y * ‖x - x'‖ ^ 2 ≤ ⟪x - x', g 0 - g 1⟫` (`main.tex`, line 855). -/
theorem coercivity_inner_langevinSegment_zero_sub_one {d : ℕ} {β : Type*}
    {H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)} {m : β → ℝ} {y : β}
    (hdiff : Differentiable ℝ (fun u ↦ H u y))
    (hsconv : ∀ u v : EuclideanSpace ℝ (Fin d),
      m y * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (fun w ↦ H w y) u v) v)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    m y * ‖x - x'‖ ^ 2 ≤
      inner ℝ (x - x') (langevinSegment H x x' y 0 - langevinSegment H x x' y 1) := by
  rw [langevinSegment_zero_sub_one]
  let ψ : ℝ → ℝ := fun t ↦
    inner ℝ (x - x') (H (x' + t • (x - x')) y) - t * (m y * ‖x - x'‖ ^ 2)
  let ψ' : ℝ → ℝ := fun t ↦
    inner ℝ (x - x') (fderiv ℝ (fun w ↦ H w y) (x' + t • (x - x')) (x - x')) - m y * ‖x - x'‖ ^ 2
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hseg : HasDerivAt (fun s : ℝ ↦ x' + s • (x - x')) (x - x') t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x - x')).const_add x'
    have hHseg : HasDerivAt (fun s : ℝ ↦ H (x' + s • (x - x')) y)
        (fderiv ℝ (fun w ↦ H w y) (x' + t • (x - x')) (x - x')) t :=
      ((hdiff (x' + t • (x - x'))).hasFDerivAt.comp_hasDerivAt t hseg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hinn : HasDerivAt (fun s : ℝ ↦ inner ℝ (x - x') (H (x' + s • (x - x')) y))
        (inner ℝ (x - x') (fderiv ℝ (fun w ↦ H w y) (x' + t • (x - x')) (x - x'))) t := by
      simpa only [inner_zero_left, add_zero] using (hasDerivAt_const t (x - x')).inner ℝ hHseg
    have hsub := hinn.sub ((hasDerivAt_id' t).mul_const (m y * ‖x - x'‖ ^ 2))
    rw [one_mul] at hsub; exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hmono : Monotone ψ := monotone_of_hasDerivAt_nonneg hψ_deriv fun t ↦ by
    change 0 ≤ ψ' t; dsimp only [ψ']; rw [real_inner_comm]
    linarith [hsconv (x' + t • (x - x')) (x - x')]
  have h01 : ψ 0 ≤ ψ 1 := hmono zero_le_one
  have h0 : ψ 0 = inner ℝ (x - x') (H x' y) := by simp [ψ]
  have h1 : ψ 1 = inner ℝ (x - x') (H x y) - m y * ‖x - x'‖ ^ 2 := by simp [ψ, add_sub_cancel]
  rw [h0, h1] at h01; rw [inner_sub_right]; linarith

/-- Pointwise contraction estimate (`main.tex`, lines 858–863): under `\eqref{eq:sconv}` and
`0 ≤ lam`, `‖(x - lam • H x y) - (x' - lam • H x' y)‖ ≤ K_y(lam) * ‖x - x'‖`. -/
theorem norm_langevinDrift_sub_le {d : ℕ} {β : Type*}
    {H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)} {m M : β → ℝ} {y : β}
    (hm_nonneg : 0 ≤ m y) (hmM : m y ≤ M y) (hdiff : Differentiable ℝ (fun u ↦ H u y))
    (hsconv : ∀ u v : EuclideanSpace ℝ (Fin d),
      m y * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (fun w ↦ H w y) u v) v)
    (hlip : ∀ u : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fun w ↦ H w y) u‖ ≤ M y)
    {lam : ℝ} (hlam : 0 ≤ lam) (x x' : EuclideanSpace ℝ (Fin d)) :
    ‖(x - lam • H x y) - (x' - lam • H x' y)‖ ≤
      langevinContractionFactor m M lam y * ‖x - x'‖ := by
  have hnorm_H := norm_langevinSegment_zero_sub_one_le hdiff hlip x x'
  have hnorm_H_sq := (pow_le_pow_left₀ (norm_nonneg _) hnorm_H 2).trans_eq (mul_pow _ _ 2)
  have hinner_H := coercivity_inner_langevinSegment_zero_sub_one hdiff hsconv x x'
  have hdisc_nonneg := one_add_sq_mul_sq_sub_two_mul_nonneg hm_nonneg hmM lam
  have hsq_le : ‖(x - lam • H x y) - (x' - lam • H x' y)‖ ^ 2 ≤
      (1 + lam ^ 2 * M y ^ 2 - 2 * lam * m y) * ‖x - x'‖ ^ 2 := by
    rw [norm_langevinDrift_sub_sq_eq]
    have h1 := mul_le_mul_of_nonneg_left hnorm_H_sq (sq_nonneg lam)
    have h2 := mul_le_mul_of_nonneg_left hinner_H (by positivity : 0 ≤ 2 * lam)
    linarith
  calc ‖(x - lam • H x y) - (x' - lam • H x' y)‖
      = Real.sqrt (‖(x - lam • H x y) - (x' - lam • H x' y)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 + lam ^ 2 * M y ^ 2 - 2 * lam * m y) * ‖x - x'‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = langevinContractionFactor m M lam y * ‖x - x'‖ := by
        rw [Real.sqrt_mul hdisc_nonneg, Real.sqrt_sq (norm_nonneg _),
          langevinContractionFactor_apply]

private lemma integrable_sqrt_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {U : Ω → ℝ} (hU_nonneg : ∀ ω, 0 ≤ U ω) (hU_int : Integrable U μ) :
    Integrable (fun ω ↦ Real.sqrt (U ω)) μ := by
  have hm := Real.continuous_sqrt.measurable.comp_aemeasurable hU_int.aemeasurable
  have hdom : Integrable (fun ω ↦ U ω + 1) μ := hU_int.add (integrable_const 1)
  refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [sq_nonneg (Real.sqrt (U ω) - 1), Real.sq_sqrt (hU_nonneg ω)]

private lemma integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} (hU_nonneg : ∀ ω, 0 ≤ U ω) (hU_int : Integrable U μ) :
    ∫ ω, Real.sqrt (U ω) ∂μ ≤ Real.sqrt (∫ ω, U ω ∂μ) := by
  have hsqrt_int := integrable_sqrt_of_nonneg hU_nonneg hU_int
  have hint_nonneg : 0 ≤ ∫ ω, U ω ∂μ := integral_nonneg hU_nonneg
  have hbound : ∀ c : ℝ, 0 < c →
      ∫ ω, Real.sqrt (U ω) ∂μ ≤ (∫ ω, U ω ∂μ) / (2 * c) + c / 2 := fun c hc ↦ by
    have hpt : ∀ ω, Real.sqrt (U ω) ≤ U ω / (2 * c) + c / 2 := fun ω ↦ by
      have heq : U ω / (2 * c) + c / 2 = (U ω + c ^ 2) / (2 * c) := by field_simp [hc.ne']
      rw [heq, le_div_iff₀ (by positivity : 0 < 2 * c)]
      nlinarith [sq_nonneg (Real.sqrt (U ω) - c), Real.sq_sqrt (hU_nonneg ω)]
    have hdiv_int : Integrable (fun ω ↦ U ω / (2 * c)) μ := hU_int.div_const (2 * c)
    have hrhs_int : Integrable (fun ω ↦ U ω / (2 * c) + c / 2) μ :=
      hdiv_int.add (integrable_const (c / 2))
    refine (integral_mono hsqrt_int hrhs_int hpt).trans_eq ?_
    rw [integral_add hdiv_int (integrable_const _), integral_div, integral_const, probReal_univ,
      one_smul]
  let S := Real.sqrt (∫ ω, U ω ∂μ)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ ω, U ω ∂μ)) with hS0 | hS_pos
  · have hIU0 : ∫ ω, U ω ∂μ = 0 := (Real.sqrt_eq_zero hint_nonneg).mp hS0.symm
    rw [← hS0]; by_contra hlt; push Not at hlt
    have hle := hbound (∫ ω, Real.sqrt (U ω) ∂μ) hlt
    rw [hIU0, zero_div, zero_add] at hle; linarith
  · have hS2 : ∫ ω, U ω ∂μ = S ^ 2 := (Real.sq_sqrt hint_nonneg).symm
    have hident : (∫ ω, U ω ∂μ) / (2 * S) + S / 2 = S := by
      rw [hS2]; field_simp [hS_pos.ne']; ring
    exact (hbound S hS_pos).trans_eq hident

private lemma erealLog_lintegral_lt_of_integral_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ} (hW_nonneg : ∀ ω, 0 ≤ W ω)
    (hW_int : Integrable W μ) (hW_lt : ∫ ω, W ω ∂μ < 1) :
    (∫⁻ ω, ENNReal.ofReal (max (MeasureTheory.erealLog (W ω)).toReal 0) ∂μ) <
      ∫⁻ ω, (-MeasureTheory.erealLog (W ω)).toENNReal ∂μ := by
  let g : Ω → ℝ := fun ω ↦ W ω - 1
  have hg_int : Integrable g μ := hW_int.sub (integrable_const 1)
  let gPos : Ω → ℝ := fun ω ↦ max (g ω) 0
  let gNeg : Ω → ℝ := fun ω ↦ max (-g ω) 0
  have hgPos_int : Integrable gPos μ := hg_int.pos_part
  have hgNeg_int : Integrable gNeg μ := hg_int.neg.pos_part
  have hg_neg : ∫ ω, g ω ∂μ < 0 := by
    change ∫ ω, (W ω - 1) ∂μ < 0
    rw [integral_sub hW_int (integrable_const 1), integral_const, probReal_univ, one_smul]; linarith
  have hsplit : g = fun ω ↦ gPos ω - gNeg ω :=
    funext fun _ ↦ (max_zero_sub_max_neg_zero_eq_self _).symm
  have hint_lt : ∫ ω, gPos ω ∂μ < ∫ ω, gNeg ω ∂μ := by
    rw [hsplit, integral_sub hgPos_int hgNeg_int] at hg_neg; linarith
  have hgNeg_pos : 0 < ∫ ω, gNeg ω ∂μ :=
    (integral_nonneg fun _ ↦ le_max_right _ _).trans_lt hint_lt
  have hmid : (∫⁻ ω, ENNReal.ofReal (gPos ω) ∂μ) < ∫⁻ ω, ENNReal.ofReal (gNeg ω) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgPos_int
        (Eventually.of_forall fun _ ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hgNeg_int
        (Eventually.of_forall fun _ ↦ le_max_right _ _)]
    exact (ENNReal.ofReal_lt_ofReal_iff hgNeg_pos).mpr hint_lt
  have hlhs : (∫⁻ ω, ENNReal.ofReal (max (MeasureTheory.erealLog (W ω)).toReal 0) ∂μ) ≤
      ∫⁻ ω, ENNReal.ofReal (gPos ω) ∂μ := lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal <| by
    rcases eq_or_lt_of_le (hW_nonneg ω) with h0 | hpos
    · rw [← h0, MeasureTheory.erealLog_zero, EReal.toReal_bot, max_self]
      exact le_max_right (g ω) 0
    · rw [MeasureTheory.erealLog_of_pos hpos, EReal.toReal_coe]
      exact max_le_max_right 0 (Real.log_le_sub_one_of_pos hpos)
  have hrhs : (∫⁻ ω, ENNReal.ofReal (gNeg ω) ∂μ) ≤
      ∫⁻ ω, (-MeasureTheory.erealLog (W ω)).toENNReal ∂μ := lintegral_mono fun ω ↦ by
    rcases eq_or_lt_of_le (hW_nonneg ω) with h0 | hpos
    · rw [← h0, MeasureTheory.erealLog_zero]; exact le_top
    · rw [MeasureTheory.erealLog_of_pos hpos, ← EReal.coe_neg, EReal.real_coe_toENNReal]
      by_cases h1 : 0 ≤ -g ω
      · dsimp only [gNeg]; rw [max_eq_left h1]
        exact ENNReal.ofReal_le_ofReal
          (by dsimp only [g]; linarith [Real.log_le_sub_one_of_pos hpos])
      · dsimp only [gNeg]; rw [max_eq_right (le_of_not_ge h1), ENNReal.ofReal_zero]; positivity
  exact (hlhs.trans_lt hmid).trans_le hrhs

/-- **Jensen expectation bound** (`main.tex`, lines 869–873): when `0 ≤ m y ≤ M y`, `m (Y 0 ·)`
and `M (Y 0 ·) ^ 2` are integrable, and `0 < ∫ m (Y 0 ω) ∂μ`, we have `0 < ∫ M (Y 0 ω) ^ 2 ∂μ` and
`∫ K_lam(Y_0) ∂μ ≤ √(1 + lam^2 E[M(Y_0)^2] - 2 lam E[m(Y_0)]) < 1` for
`0 < lam < (2 * ∫ m (Y 0 ω) ∂μ) / (∫ M (Y 0 ω) ^ 2 ∂μ)`. -/
theorem integral_langevinContractionFactor_le_and_lt_one {Ω β : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y₀ : Ω → β} {m M : β → ℝ} (hm_nonneg : ∀ y : β, 0 ≤ m y) (hmM : ∀ y : β, m y ≤ M y)
    (hm_int : Integrable (fun ω ↦ m (Y₀ ω)) μ) (hM_sq_int : Integrable (fun ω ↦ M (Y₀ ω) ^ 2) μ)
    (hm_pos : 0 < ∫ ω, m (Y₀ ω) ∂μ) :
    0 < ∫ ω, M (Y₀ ω) ^ 2 ∂μ ∧ ∀ {lam : ℝ}, 0 < lam →
      lam < (2 * ∫ ω, m (Y₀ ω) ∂μ) / (∫ ω, M (Y₀ ω) ^ 2 ∂μ) →
      Integrable (fun ω ↦ langevinContractionFactor m M lam (Y₀ ω)) μ ∧
        ∫ ω, langevinContractionFactor m M lam (Y₀ ω) ∂μ ≤
          Real.sqrt (1 + lam ^ 2 * (∫ ω, M (Y₀ ω) ^ 2 ∂μ) - 2 * lam * (∫ ω, m (Y₀ ω) ∂μ)) ∧
        Real.sqrt (1 + lam ^ 2 * (∫ ω, M (Y₀ ω) ^ 2 ∂μ) - 2 * lam * (∫ ω, m (Y₀ ω) ∂μ)) < 1 := by
  have hm_sq_int : Integrable (fun ω ↦ m (Y₀ ω) ^ 2) μ :=
    hM_sq_int.mono' (hm_int.aemeasurable.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hm_nonneg (Y₀ ω)) (hmM (Y₀ ω)) 2)
  let Em := ∫ ω, m (Y₀ ω) ∂μ; let EM2 := ∫ ω, M (Y₀ ω) ^ 2 ∂μ
  have hEm_sq_le_EM2 : Em ^ 2 ≤ EM2 := by
    have h1_int : Integrable (fun ω ↦ m (Y₀ ω) ^ 2 - 2 * Em * m (Y₀ ω)) μ :=
      hm_sq_int.sub (hm_int.const_mul (2 * Em))
    have hvar_nonneg : 0 ≤ ∫ ω, (m (Y₀ ω) - Em) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hvar_eq : ∫ ω, (m (Y₀ ω) - Em) ^ 2 ∂μ = (∫ ω, m (Y₀ ω) ^ 2 ∂μ) - Em ^ 2 := by
      have heq : (fun ω ↦ (m (Y₀ ω) - Em) ^ 2) =
          fun ω ↦ (m (Y₀ ω) ^ 2 - 2 * Em * m (Y₀ ω)) + Em ^ 2 := by ext ω; ring
      rw [heq, integral_add h1_int (integrable_const (Em ^ 2)),
        integral_sub hm_sq_int (hm_int.const_mul (2 * Em)), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      change (∫ ω, m (Y₀ ω) ^ 2 ∂μ) - 2 * Em * Em + Em ^ 2 = _; ring
    have hm2_le_M2 := integral_mono hm_sq_int hM_sq_int fun ω ↦
      pow_le_pow_left₀ (hm_nonneg (Y₀ ω)) (hmM (Y₀ ω)) 2
    linarith
  have hEM2_pos : 0 < EM2 := lt_of_lt_of_le (sq_pos_of_pos hm_pos) hEm_sq_le_EM2
  refine ⟨hEM2_pos, fun {lam} hlam_pos hlam_lt ↦ ?_⟩
  let U : Ω → ℝ := fun ω ↦ (1 + lam ^ 2 * M (Y₀ ω) ^ 2) - 2 * lam * m (Y₀ ω)
  have hU_nonneg : ∀ ω, 0 ≤ U ω := fun ω ↦
    one_add_sq_mul_sq_sub_two_mul_nonneg (hm_nonneg (Y₀ ω)) (hmM (Y₀ ω)) lam
  have hU1_int : Integrable (fun ω ↦ 1 + lam ^ 2 * M (Y₀ ω) ^ 2) μ :=
    (integrable_const (1 : ℝ)).add (hM_sq_int.const_mul (lam ^ 2))
  have hU2_int : Integrable (fun ω ↦ 2 * lam * m (Y₀ ω)) μ := hm_int.const_mul (2 * lam)
  have hU_int : Integrable U μ := hU1_int.sub hU2_int
  have hIU : ∫ ω, U ω ∂μ = 1 + lam ^ 2 * EM2 - 2 * lam * Em := by
    change ∫ ω, ((1 + lam ^ 2 * M (Y₀ ω) ^ 2) - 2 * lam * m (Y₀ ω)) ∂μ = _
    rw [integral_sub hU1_int hU2_int,
      integral_add (integrable_const (1 : ℝ)) (hM_sq_int.const_mul (lam ^ 2)),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  have hlt1 : Real.sqrt (1 + lam ^ 2 * EM2 - 2 * lam * Em) < 1 := by
    have hmul_lt := mul_lt_mul_of_pos_left ((lt_div_iff₀ hEM2_pos).mp hlam_lt) hlam_pos
    exact (Real.sqrt_lt' zero_lt_one).mpr (by norm_num; linarith)
  exact ⟨integrable_sqrt_of_nonneg hU_nonneg hU_int,
    (integral_sqrt_le_sqrt_integral hU_nonneg hU_int).trans_eq (by rw [hIU]), hlt1⟩

/-- **Remark 6** (`\label{abo}`, `main.tex`, lines 819–874): strong stability of the Langevin
iteration under parametric strong convexity `\eqref{eq:sconv}` for all step sizes
`0 < lam < (2 * ∫ ω, m (Y 0 ω) ∂μ) / (∫ ω, M (Y 0 ω) ^ 2 ∂μ)`. -/
theorem langevin_isStronglyStable_of_strongConvexity {d : ℕ} [NeZero d] {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℤ → Ω → β} {N : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hZN : IsTwoSidedErgodicProcess (langevinDrive Y N) μ)
    {H : EuclideanSpace ℝ (Fin d) → β → EuclideanSpace ℝ (Fin d)}
    (hH_meas : Measurable (Function.uncurry H))
    (hH_diff : ∀ y : β, Differentiable ℝ (fun x ↦ H x y))
    {m M : β → ℝ} (hm_meas : Measurable m) (hM_meas : Measurable M) (hm_nonneg : ∀ y : β, 0 ≤ m y)
    (hH_sconv : ∀ (x : EuclideanSpace ℝ (Fin d)) (y : β) (v : EuclideanSpace ℝ (Fin d)),
      m y * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (fun u ↦ H u y) x v) v)
    (hH_lip : ∀ (x : EuclideanSpace ℝ (Fin d)) (y : β), ‖fderiv ℝ (fun u ↦ H u y) x‖ ≤ M y)
    (hH0_int : Integrable (fun ω ↦ ‖H 0 (Y 0 ω)‖) μ) (hN_int : Integrable (N 1) μ)
    (hm_int : Integrable (fun ω ↦ m (Y 0 ω)) μ) (hM_sq_int : Integrable (fun ω ↦ M (Y 0 ω) ^ 2) μ)
    (hm_pos : 0 < ∫ ω, m (Y 0 ω) ∂μ) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_lt : lam < (2 * ∫ ω, m (Y 0 ω) ∂μ) / (∫ ω, M (Y 0 ω) ^ 2 ∂μ)) :
    IsStronglyStable (langevinStep H lam) (langevinDrive Y N) μ := by
  have hmM : ∀ y : β, m y ≤ M y := fun y ↦
    coercivity_le_opNorm (fun v ↦ hH_sconv 0 y v) (hH_lip 0 y)
  have hY_erg := isTwoSidedErgodicProcess_fst_of_langevinDrive hZN
  have hN_erg := isTwoSidedErgodicProcess_snd_of_langevinDrive hZN
  have hH0_meas : Measurable (fun y : β ↦ ‖H 0 y‖) :=
    (hH_meas.comp (measurable_const.prodMk measurable_id)).norm
  have hH0_Y1 : Integrable (fun ω ↦ ‖H 0 (Y 1 ω)‖) μ :=
    ((hY_erg.isTwoSidedStationaryProcess.identDistrib_coord 0 1).comp hH0_meas).integrable_iff.mp
      hH0_int
  have hN2_int : Integrable (N 2) μ :=
    (hN_erg.isTwoSidedStationaryProcess.integrable_iff 1 2).mp hN_int
  have hkick : Integrable (fun ω ↦ ‖-lam • H 0 (Y 1 ω) + Real.sqrt (2 * lam) • N 2 ω‖) μ := by
    have hm1 : AEMeasurable (fun ω ↦ H 0 (Y 1 ω)) μ :=
      (hH_meas.comp (measurable_const.prodMk measurable_id)).comp_aemeasurable
        (hY_erg.aemeasurable 1)
    have hm_sum : AEStronglyMeasurable
        (fun ω ↦ -lam • H 0 (Y 1 ω) + Real.sqrt (2 * lam) • N 2 ω) μ :=
      (hm1.const_smul (-lam)).aestronglyMeasurable.add
        (hN2_int.aestronglyMeasurable.const_smul (Real.sqrt (2 * lam)))
    have hkick_dom : Integrable
        (fun ω ↦ |lam| * ‖H 0 (Y 1 ω)‖ + Real.sqrt (2 * lam) * ‖N 2 ω‖) μ :=
      (hH0_Y1.const_mul |lam|).add (hN2_int.norm.const_mul (Real.sqrt (2 * lam)))
    refine hkick_dom.mono' hm_sum.norm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)])
  obtain ⟨_, hK_props⟩ :=
    integral_langevinContractionFactor_le_and_lt_one hm_nonneg hmM hm_int hM_sq_int hm_pos
  obtain ⟨hK_int, hK_le, hsqrt_lt⟩ := hK_props hlam_pos hlam_lt
  exact langevin_isStronglyStable hZN hH_meas hkick
    (measurable_langevinContractionFactor hm_meas hM_meas lam)
    (langevinContractionFactor_nonneg m M lam)
    (fun x x' y ↦ norm_langevinDrift_sub_le (hm_nonneg y) (hmM y) (hH_diff y)
      (fun u v ↦ hH_sconv u y v) (fun u ↦ hH_lip u y) hlam_pos.le x x')
    (erealLog_lintegral_lt_of_integral_lt_one
      (fun ω ↦ langevinContractionFactor_nonneg m M lam (Y 0 ω)) hK_int (hK_le.trans_lt hsqrt_lt))

end Remark6StrongConvexity

section Remark8LinearRegressionSGD

/-- Linear-regression Langevin drift $H(x, A) = A x$ (`\eqref{buxt}`, `main.tex`, line 887). -/
def linearRegressionDrift {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := A x

/-- Definitional expansion of `linearRegressionDrift`. -/
lemma linearRegressionDrift_def {d : ℕ} : linearRegressionDrift (d := d) = fun x A ↦ A x := by rfl

@[simp, grind =] lemma linearRegressionDrift_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    linearRegressionDrift x A = A x := by rfl

/-- Joint measurability of `Function.uncurry linearRegressionDrift`. -/
@[fun_prop] theorem measurable_uncurry_linearRegressionDrift {d : ℕ} :
    Measurable (Function.uncurry (linearRegressionDrift (d := d))) :=
  ContinuousLinearMap.measurable_apply₂.comp (measurable_snd.prodMk measurable_fst)

/-- Constant-gain stochastic gradient recursion step
$F_{\mathrm{SGD}}(x, (A, v)) = x - \lambda (A x - v)$ (`\eqref{rec}`, `main.tex`, line 665). -/
def linearRegressionSGDStep {d : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (av : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := x - lam • (av.1 x - av.2)

/-- Definitional expansion of `linearRegressionSGDStep`. -/
lemma linearRegressionSGDStep_def {d : ℕ} (lam : ℝ) :
    linearRegressionSGDStep (d := d) lam = fun x av ↦ x - lam • (av.1 x - av.2) := by rfl

@[simp, grind =] lemma linearRegressionSGDStep_apply {d : ℕ} (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (av : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    linearRegressionSGDStep lam x av = x - lam • (av.1 x - av.2) := by rfl

/-- Exact one-step algebraic correspondence (`Remark 8`, `main.tex`, lines 885–888) identifying
`linearRegressionSGDStep lam` with `langevinStep linearRegressionDrift lam` for `0 < lam`. -/
theorem langevinStep_linearRegressionDrift_eq {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    langevinStep linearRegressionDrift lam x (A, (lam / Real.sqrt (2 * lam)) • v) =
      linearRegressionSGDStep lam x (A, v) := by
  have hsqrt_pos : 0 < Real.sqrt (2 * lam) := Real.sqrt_pos.mpr (by positivity)
  rw [langevinStep_apply, linearRegressionDrift_apply, smul_smul,
    mul_div_cancel₀ lam hsqrt_pos.ne', linearRegressionSGDStep_apply, smul_sub,
    sub_sub_eq_add_sub, sub_add_eq_add_sub]

/-- Trajectory-level identification (`\eqref{rec}` vs `\eqref{LLrec}` via `\eqref{buxt}`) for
`0 < lam`, connecting the Section 3 SGD recursion with `langevinIter linearRegressionDrift lam`. -/
theorem forwardIter_linearRegressionSGD_eq_langevinIter {d : ℕ} {Ω : Type*} {lam : ℝ}
    (hlam : 0 < lam)
    (A : ℤ → Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (V : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    forwardIter (linearRegressionSGDStep lam) (fun i ω' ↦ (A i ω', V i ω')) x₀ n ω =
      langevinIter linearRegressionDrift lam (fun i ω' ↦ A (i + 1) ω')
        (fun i ω' ↦ (lam / Real.sqrt (2 * lam)) • V i ω') x₀ n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [forwardIter_succ, ih, ← langevinStep_linearRegressionDrift_eq hlam, langevinIter_succ,
      langevinStep_apply]

/-- Strong stability of the constant-gain linear-regression stochastic gradient recursion
`\eqref{rec}` when `(A_i, V_i)` is stationary and ergodic with positive expected coercivity
`0 < ∫ m (A 0 ω) ∂μ` and finite second operator-norm moment `Integrable (fun ω ↦ ‖A 0 ω‖ ^ 2) μ`. -/
theorem linearRegressionSGD_isStronglyStable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℤ → Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {V : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hAV : IsTwoSidedErgodicProcess (fun i ω ↦ (A i ω, V i ω)) μ)
    {m : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) → ℝ}
    (hm_meas : Measurable m) (hm_nonneg : ∀ L, 0 ≤ m L)
    (hm_coerc : ∀ L (v : EuclideanSpace ℝ (Fin d)), m L * ‖v‖ ^ 2 ≤ inner ℝ (L v) v)
    (hm_int : Integrable (fun ω ↦ m (A 0 ω)) μ)
    (hA_sq_int : Integrable (fun ω ↦ ‖A 0 ω‖ ^ 2) μ) (hV_int : Integrable (V 0) μ)
    (hm_pos : 0 < ∫ ω, m (A 0 ω) ∂μ) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_lt : lam < (2 * ∫ ω, m (A 0 ω) ∂μ) / (∫ ω, ‖A 0 ω‖ ^ 2 ∂μ)) :
    IsStronglyStable (linearRegressionSGDStep lam) (fun i ω ↦ (A i ω, V i ω)) μ := by
  let Y : ℤ → Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun i ω ↦ A (i + 1) ω
  let N : ℤ → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ (lam / Real.sqrt (2 * lam)) • V i ω
  let φ : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (p.1, (lam / Real.sqrt (2 * lam)) • p.2)
  have hφ_meas : Measurable φ :=
    measurable_fst.prodMk (measurable_snd.const_smul (lam / Real.sqrt (2 * lam)))
  have hZN : IsTwoSidedErgodicProcess (langevinDrive Y N) μ := by
    have heq : langevinDrive Y N = fun i ω ↦ φ (A i ω, V i ω) :=
      funext fun i ↦ funext fun ω ↦ by simp [langevinDrive_apply, Y, N, φ]
    rw [heq]; exact hAV.comp_measurable hφ_meas
  have hA01 :=
    (hAV.comp_measurable measurable_fst).isTwoSidedStationaryProcess.identDistrib_coord 0 1
  have hV_stat := (hAV.comp_measurable measurable_snd).isTwoSidedStationaryProcess
  have hnorm_meas :
      Measurable (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ ‖L‖) :=
    measurable_norm
  have hm_Y0_int : Integrable (fun ω ↦ m (Y 0 ω)) μ := (hA01.comp hm_meas).integrable_iff.mp hm_int
  have hA_Y0_sq_int : Integrable (fun ω ↦ ‖Y 0 ω‖ ^ 2) μ :=
    (hA01.comp (hnorm_meas.pow_const 2)).integrable_iff.mp hA_sq_int
  have hm_Y0_eq : ∫ ω, m (Y 0 ω) ∂μ = ∫ ω, m (A 0 ω) ∂μ := (hA01.comp hm_meas).integral_eq.symm
  have hA_Y0_eq : ∫ ω, ‖Y 0 ω‖ ^ 2 ∂μ = ∫ ω, ‖A 0 ω‖ ^ 2 ∂μ :=
    (hA01.comp (hnorm_meas.pow_const 2)).integral_eq.symm
  have hN1_int : Integrable (N 1) μ :=
    ((hV_stat.integrable_iff 0 1).mp hV_int).smul (lam / Real.sqrt (2 * lam))
  have hH0_int : Integrable (fun ω ↦ ‖linearRegressionDrift 0 (Y 0 ω)‖) μ := by
    simp [linearRegressionDrift_apply]
  have hstab_lang := langevin_isStronglyStable_of_strongConvexity hZN
    measurable_uncurry_linearRegressionDrift (fun L ↦ L.differentiable) hm_meas hnorm_meas
    hm_nonneg
    (fun x L v ↦ by rw [linearRegressionDrift_def, L.hasFDerivAt.fderiv]; exact hm_coerc L v)
    (fun x L ↦ by rw [linearRegressionDrift_def, L.hasFDerivAt.fderiv])
    hH0_int hN1_int hm_Y0_int hA_Y0_sq_int (by rwa [hm_Y0_eq]) hlam_pos
    (by rwa [hm_Y0_eq, hA_Y0_eq])
  obtain ⟨VStar, herg, hconv⟩ := isStronglyStable_iff.mp hstab_lang
  have htraj_rand : ∀ W : Ω → EuclideanSpace ℝ (Fin d), ∀ n : ℕ,
      forwardIterRand (linearRegressionSGDStep lam) (fun i ω ↦ (A i ω, V i ω)) W n =
        forwardIterRand (langevinStep linearRegressionDrift lam) (langevinDrive Y N) W n :=
    fun W n ↦ funext fun ω ↦ by
      rw [forwardIterRand_def, forwardIterRand_def,
        forwardIter_linearRegressionSGD_eq_langevinIter hlam_pos A V (W ω) n ω, langevinIter_def]
  refine isStronglyStable_iff.mpr
    ⟨VStar, herg.congr_ae fun n ↦ Eventually.of_forall fun ω ↦
      (congrFun (htraj_rand VStar n) ω).symm, fun W hW ↦ ?_⟩
  simpa only [htraj_rand W, htraj_rand VStar] using hconv W hW

/-- Concrete two-dimensional non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` driven by two-sided
fair coin flips, jointly satisfying all hypotheses of
`langevin_isStronglyStable_of_strongConvexity` with `m(false) = 1`, `m(true) = 3`, `E[m] = 2`,
`E[M^2] = 5`, threshold `2 E[m] / E[M^2] = 4 / 5`, and step size `lam = 1 / 2`. -/
theorem exists_langevin_stronglyConvex_witness :
    ∃ (μ : Measure (ℤ → Bool)) (Y : ℤ → (ℤ → Bool) → Bool)
      (N : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2))
      (m M : Bool → ℝ) (lam : ℝ),
      IsProbabilityMeasure μ ∧ IsTwoSidedErgodicProcess (langevinDrive Y N) μ ∧
      Measurable (Function.uncurry H) ∧ (∀ b : Bool, Differentiable ℝ (fun x ↦ H x b)) ∧
      Measurable m ∧ Measurable M ∧ (∀ b : Bool, 0 ≤ m b) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) (v : EuclideanSpace ℝ (Fin 2)),
        m b * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (fun u ↦ H u b) x v) v) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (b : Bool), ‖fderiv ℝ (fun u ↦ H u b) x‖ ≤ M b) ∧
      Integrable (fun ω ↦ ‖H 0 (Y 0 ω)‖) μ ∧ Integrable (N 1) μ ∧
      Integrable (fun ω ↦ m (Y 0 ω)) μ ∧ Integrable (fun ω ↦ M (Y 0 ω) ^ 2) μ ∧
      0 < ∫ ω, m (Y 0 ω) ∂μ ∧
      0 < lam ∧ lam < (2 * ∫ ω, m (Y 0 ω) ∂μ) / (∫ ω, M (Y 0 ω) ^ 2 ∂μ) ∧
      IsStronglyStable (langevinStep H lam) (langevinDrive Y N) μ := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Y : ℤ → (ℤ → Bool) → Bool := fun i ω ↦ ω i
  let N : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ if ω i then e₀ else -e₁
  let m : Bool → ℝ := fun b ↦ if b then 3 else 1
  let H : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) := fun x b ↦ m b • x + e₀
  let lam : ℝ := 1 / 2
  have hm_meas : Measurable m := measurable_of_countable _
  have hH_meas : Measurable (Function.uncurry H) :=
    ((hm_meas.comp measurable_snd).smul measurable_fst).add measurable_const
  let pairCode : (ℤ → Bool) → Bool × EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ (w (-1), if w 0 then e₀ else -e₁)
  have hpair_meas : Measurable pairCode :=
    (measurable_pi_apply (-1)).prodMk ((measurable_of_countable
      fun b : Bool ↦ if b then e₀ else -e₁).comp (measurable_pi_apply 0))
  have hZN : IsTwoSidedErgodicProcess (langevinDrive Y N) μ := by
    have heq : langevinDrive Y N = twoSidedSlidingFactor pairCode (fun i ω ↦ ω i) :=
      funext fun i ↦ funext fun ω ↦ by
        simp [langevinDrive_apply, twoSidedSlidingFactor, twoSidedProcessShift_def, pairCode, Y, N,
          sub_eq_add_neg, add_comm]
    rw [heq]; exact isTwoSidedErgodicProcess_coinFlip.twoSidedSlidingFactor hpair_meas
  have hfderiv : ∀ (x : EuclideanSpace ℝ (Fin 2)) (b : Bool), HasFDerivAt (fun u ↦ H u b)
      (m b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    fun x b ↦ ((hasFDerivAt_id x).const_smul (m b)).add_const e₀
  have hH_diff : ∀ b : Bool, Differentiable ℝ (fun x ↦ H x b) :=
    fun b x ↦ (hfderiv x b).differentiableAt
  have hm_nonneg : ∀ b : Bool, 0 ≤ m b := fun b ↦ by cases b <;> norm_num [m]
  have hH_sconv : ∀ (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) (v : EuclideanSpace ℝ (Fin 2)),
      m b * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (fun u ↦ H u b) x v) v := fun x b v ↦ by
    rw [(hfderiv x b).fderiv]; simp [real_inner_smul_left]
  have hH_lip : ∀ (x : EuclideanSpace ℝ (Fin 2)) (b : Bool),
      ‖fderiv ℝ (fun u ↦ H u b) x‖ ≤ m b := fun x b ↦ by
    rw [(hfderiv x b).fderiv, norm_smul, Real.norm_of_nonneg (hm_nonneg b)]
    exact mul_le_of_le_one_right (hm_nonneg b) ContinuousLinearMap.norm_id_le
  have hH0_int : Integrable (fun ω ↦ ‖H 0 (Y 0 ω)‖) μ := by
    have heq : (fun ω : ℤ → Bool ↦ ‖H 0 (Y 0 ω)‖) = fun _ ↦ ‖e₀‖ := funext fun _ ↦ by simp [H]
    rw [heq]; exact integrable_const _
  have hN_int : Integrable (N 1) μ := Integrable.of_bound
    (((measurable_of_countable fun b : Bool ↦ if b then e₀ else -e₁).comp
      (measurable_pi_apply 1)).aestronglyMeasurable)
    1 (Eventually.of_forall fun ω ↦ by cases hb : ω 1 <;> simp [N, hb, e₀, e₁, PiLp.norm_single])
  have hmap0 : μ.map (Y 0) = uniformBoolMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℤ ↦ uniformBoolMeasure) 0
  have hm_int : Integrable (fun ω ↦ m (Y 0 ω)) μ :=
    Integrable.of_bound (hm_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable 3
      (Eventually.of_forall fun ω ↦ by cases hb : ω 0 <;> norm_num [m, Y, hb])
  have hM_sq_int : Integrable (fun ω ↦ m (Y 0 ω) ^ 2) μ :=
    Integrable.of_bound ((hm_meas.pow_const 2).comp (measurable_pi_apply 0)).aestronglyMeasurable 9
      (Eventually.of_forall fun ω ↦ by cases hb : ω 0 <;> norm_num [m, Y, hb])
  have hmb : ∀ b : Bool, uniformBoolMeasure.real {b} = (1 / 2 : ℝ) := fun b ↦ by
    rw [MeasureTheory.measureReal_uniformBoolMeasure_singleton b]; norm_num
  have hEm : ∫ ω, m (Y 0 ω) ∂μ = 2 := by
    have heq := (integral_map (μ := μ) (φ := Y 0) (f := m)
      (measurable_pi_apply (0 : ℤ)).aemeasurable hm_meas.aestronglyMeasurable).symm
    rw [heq, hmap0, integral_fintype Integrable.of_finite, Fintype.sum_bool, hmb true, hmb false]
    norm_num [m]
  have hEM2 : ∫ ω, m (Y 0 ω) ^ 2 ∂μ = 5 := by
    have heq := (integral_map (μ := μ) (φ := Y 0) (f := fun b ↦ m b ^ 2)
      (measurable_pi_apply (0 : ℤ)).aemeasurable (hm_meas.pow_const 2).aestronglyMeasurable).symm
    rw [heq, hmap0, integral_fintype Integrable.of_finite, Fintype.sum_bool, hmb true, hmb false]
    norm_num [m]
  have hm_pos : 0 < ∫ ω, m (Y 0 ω) ∂μ := by rw [hEm]; norm_num
  have hlam_pos : 0 < lam := by norm_num [lam]
  have hlam_lt : lam < (2 * ∫ ω, m (Y 0 ω) ∂μ) / (∫ ω, m (Y 0 ω) ^ 2 ∂μ) := by
    rw [hEm, hEM2]; norm_num [lam]
  exact ⟨μ, Y, N, H, m, m, lam, inferInstance, hZN, hH_meas, hH_diff, hm_meas, hm_meas, hm_nonneg,
    hH_sconv, hH_lip, hH0_int, hN_int, hm_int, hM_sq_int, hm_pos, hlam_pos, hlam_lt,
    langevin_isStronglyStable_of_strongConvexity hZN hH_meas hH_diff hm_meas hm_meas hm_nonneg
      hH_sconv hH_lip hH0_int hN_int hm_int hM_sq_int hm_pos hlam_pos hlam_lt⟩

end Remark8LinearRegressionSGD

end Papers.arxiv_2304_04657
