module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janine Matschek, Johanna Bethge, Rolf
   Findeisen, "Safe Machine-Learning-supported Model Predictive Force and Motion Control in
   Robotics", arXiv:2303.04569 (v1), https://arxiv.org/abs/2303.04569. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04569.Defs
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Output Chance-Constrained Model Predictive Force and Motion Control

Probabilistic hybrid Gaussian process approximation error bounds, Pontryagin output constraint
tightening, state-dependent versus worst-case posterior standard-deviation backoffs, and output
chance-constrained receding-horizon recursive feasibility, probabilistic safety, and nominal
path-following error convergence (`arXiv:2303.04569v1`), proved under standard Lean axioms:

1. **Probabilistic hybrid Gaussian process approximation error bounds**:
   `HasGPApproximationErrorBound`, `HasGPApproximationErrorBound.bound_nonneg`,
   `HasGPApproximationErrorBound.lt_measureReal_abs_le`,
   `HasGPApproximationErrorBound.measureReal_abs_le_ge`,
   `exists_gpApproximationErrorBound_of_gaussian`,
   `not_exists_eps_independent_gpErrorBound_of_gaussian`, and
   `not_exists_eps_independent_hasGPApproximationErrorBound`.
2. **Mean path-following error, Pontryagin tightening, and probabilistic safety**:
   `meanPathFollowingError`, `tightenedOutputSet`, `isClosed_tightenedOutputSet`,
   `convex_tightenedOutputSet`, `tightenedOutputSet_subset`, `boxUncertaintySet`,
   `gpStdBackoffSet`, `gpWorstCaseStd`, `gpWorstCaseBackoffSet`,
   `gpStdBackoffSet_subset_gpWorstCaseBackoffSet`,
   `tightenedOutputSet_worstCase_subset_stateDependent`,
   `measureReal_Icc_ge_erf_sqrt_two_of_two_sigma`, and
   `chanceConstraint_of_tightenedOutputSet`.
3. **Tightened output admissibility, chance-constrained MPC, and closed-loop guarantees**:
   `IsAdmissibleTightenedOutputSet`, `IsFeasibleChanceConstrainedOCP`,
   `IsOptimalChanceConstrainedOCP`, `IsChanceConstrainedMPCLoop`,
   `chanceConstrainedMPC_recursiveFeasibility`,
   `chanceConstrainedMPC_optimal_recursiveFeasibility`,
   `chanceConstrainedMPC_safety_and_convergence`, and
   `exists_admissibleTightened_not_initiallyFeasible`.

## Main declarations

- `Papers.arxiv_2303_04569.HasGPApproximationErrorBound`,
  `Papers.arxiv_2303_04569.HasGPApproximationErrorBound.measureReal_abs_le_ge`,
  `Papers.arxiv_2303_04569.exists_gpApproximationErrorBound_of_gaussian`,
  `Papers.arxiv_2303_04569.not_exists_eps_independent_gpErrorBound_of_gaussian`.
- `Papers.arxiv_2303_04569.meanPathFollowingError`,
  `Papers.arxiv_2303_04569.tightenedOutputSet`,
  `Papers.arxiv_2303_04569.boxUncertaintySet`,
  `Papers.arxiv_2303_04569.gpStdBackoffSet`,
  `Papers.arxiv_2303_04569.gpWorstCaseStd`,
  `Papers.arxiv_2303_04569.gpWorstCaseBackoffSet`,
  `Papers.arxiv_2303_04569.gpStdBackoffSet_subset_gpWorstCaseBackoffSet`,
  `Papers.arxiv_2303_04569.tightenedOutputSet_worstCase_subset_stateDependent`,
  `Papers.arxiv_2303_04569.measureReal_Icc_ge_erf_sqrt_two_of_two_sigma`,
  `Papers.arxiv_2303_04569.chanceConstraint_of_tightenedOutputSet`.
- `Papers.arxiv_2303_04569.IsAdmissibleTightenedOutputSet`,
  `Papers.arxiv_2303_04569.IsFeasibleChanceConstrainedOCP`,
  `Papers.arxiv_2303_04569.IsOptimalChanceConstrainedOCP`,
  `Papers.arxiv_2303_04569.IsChanceConstrainedMPCLoop`,
  `Papers.arxiv_2303_04569.chanceConstrainedMPC_recursiveFeasibility`,
  `Papers.arxiv_2303_04569.chanceConstrainedMPC_safety_and_convergence`,
  `Papers.arxiv_2303_04569.exists_admissibleTightened_not_initiallyFeasible`.

## Source correspondence

Compiled source in `arXiv:2303.04569v1`:
- `Section_GPMPC.tex:44-51` (`\label{ass:true_approximationvar}`, Assumption 6):
  `HasGPApproximationErrorBound`, `HasGPApproximationErrorBound.measureReal_abs_le_ge`,
  `exists_gpApproximationErrorBound_of_gaussian`.
- `Section_GPMPC.tex:58-63`: `meanPathFollowingError`.
- `Section_GPMPC.tex:64-86,105-113` (`\label{fig:constraint_tigthening}`,
  `tight_con_statedependent.tex`, `tight_con_worstcase.tex`): `tightenedOutputSet`,
  `boxUncertaintySet`, `gpStdBackoffSet`, `gpWorstCaseStd`, `gpWorstCaseBackoffSet`,
  `gpStdBackoffSet_subset_gpWorstCaseBackoffSet`,
  `tightenedOutputSet_worstCase_subset_stateDependent`,
  `measureReal_Icc_ge_erf_sqrt_two_of_two_sigma`, `chanceConstraint_of_tightenedOutputSet`.
- `Section_GPMPC.tex:87-96` (`\label{ass:shrink_Y}`, Assumption 7):
  `IsAdmissibleTightenedOutputSet`, `IsAdmissibleTightenedOutputSet.referencePathSet_subset`,
  `IsAdmissibleTightenedOutputSet.nonempty_tightenedOutputSet`.
- `Section_GPMPC.tex:116-135` (Output Chance Constrained MPC and Observation 1):
  `IsFeasibleChanceConstrainedOCP`, `IsOptimalChanceConstrainedOCP`,
  `IsChanceConstrainedMPCLoop`, `chanceConstrainedMPC_recursiveFeasibility`,
  `chanceConstrainedMPC_optimal_recursiveFeasibility`,
  `chanceConstrainedMPC_safety_and_convergence`.

## Formalization Notes

1. `Section_GPMPC.tex:44-51` (`\label{ass:true_approximationvar}`, Assumption 6) places the
   existential bound $b_j : \tilde{\mathcal{X}} \to \mathbb{R}$ before $\epsilon \in (0, 1)$,
   whereas `Section_GPMPC.tex:80` constructs the backoff from the error bound belonging to a
   fixed reliability level. `not_exists_eps_independent_gpErrorBound_of_gaussian` and
   `not_exists_eps_independent_hasGPApproximationErrorBound` prove that no $\epsilon$-independent
   finite bound exists for any nondegenerate Gaussian posterior ($\sigma > 0$), while
   `exists_gpApproximationErrorBound_of_gaussian` proves the sharp fixed-$\epsilon$ statement.
2. `Section_GPMPC.tex:123-127` (Observation 1) omits the explicit hypothesis that the tightened
   optimal control problem is initially feasible at $(x_0, z_0)$ (discussed informally in
   `Section_GPMPC.tex:86,121` and assumed explicitly in `Section_MPC_Force.tex:71-74`, Theorem 1).
   `exists_admissibleTightened_not_initiallyFeasible` constructs a genuine controllable scalar
   plant and hybrid Gaussian process model satisfying Assumptions 1–7 where $(x_0, z_0)$ obeys the
   untightened state and output constraints yet admits no feasible tightened trajectory.
-/

public section

namespace Papers.arxiv_2303_04569

open Filter MeasureTheory Metric PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped NNReal

/-! ### 1. Probabilistic hybrid Gaussian process approximation error bounds -/

section ApproximationErrorBound

variable {Ω : Type*} [MeasurableSpace Ω] {nx ny : ℕ}

/-- Componentwise probabilistic approximation error bound on a compact state region `X_tilde` at
reliability parameter `ε`: `X_tilde` is compact and at every `x ∈ X_tilde` and output coordinate
`j : Fin ny`, the tail event `b j x < |h_true x ω j - h_mean x j|` has probability strictly less
than `1 - ε`. -/
def HasGPApproximationErrorBound (P : Measure Ω)
    (h_true : EuclideanSpace ℝ (Fin nx) → Ω → EuclideanSpace ℝ (Fin ny))
    (h_mean : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (X_tilde : Set (EuclideanSpace ℝ (Fin nx))) (ε : ℝ)
    (b : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ) : Prop :=
  IsCompact X_tilde ∧
    ∀ x ∈ X_tilde, ∀ j : Fin ny,
      P.real {ω | b j x < |h_true x ω j - h_mean x j|} < 1 - ε

theorem hasGPApproximationErrorBound_def (P : Measure Ω)
    (h_true : EuclideanSpace ℝ (Fin nx) → Ω → EuclideanSpace ℝ (Fin ny))
    (h_mean : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (X_tilde : Set (EuclideanSpace ℝ (Fin nx))) (ε : ℝ)
    (b : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ) :
    HasGPApproximationErrorBound P h_true h_mean X_tilde ε b =
      (IsCompact X_tilde ∧
        ∀ x ∈ X_tilde, ∀ j : Fin ny,
          P.real {ω | b j x < |h_true x ω j - h_mean x j|} < 1 - ε) := by rfl

section ErrorBoundProps

variable {P : Measure Ω}
  {h_true : EuclideanSpace ℝ (Fin nx) → Ω → EuclideanSpace ℝ (Fin ny)}
  {h_mean : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
  {X_tilde : Set (EuclideanSpace ℝ (Fin nx))} {ε : ℝ}
  {b : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ}

@[simp, grind =]
theorem hasGPApproximationErrorBound_iff :
    HasGPApproximationErrorBound P h_true h_mean X_tilde ε b ↔
      IsCompact X_tilde ∧
        ∀ x ∈ X_tilde, ∀ j : Fin ny,
          P.real {ω | b j x < |h_true x ω j - h_mean x j|} < 1 - ε := by rfl

/-- Compactness projection from `HasGPApproximationErrorBound`. -/
theorem HasGPApproximationErrorBound.isCompact
    (herr : HasGPApproximationErrorBound P h_true h_mean X_tilde ε b) :
    IsCompact X_tilde :=
  herr.1

/-- On a probability space with `0 ≤ ε`, every error bound `b j x` satisfying
`HasGPApproximationErrorBound` is nonnegative on `X_tilde`. -/
theorem HasGPApproximationErrorBound.bound_nonneg [IsProbabilityMeasure P]
    (herr : HasGPApproximationErrorBound P h_true h_mean X_tilde ε b) (hε : 0 ≤ ε)
    {x : EuclideanSpace ℝ (Fin nx)} (hx : x ∈ X_tilde) (j : Fin ny) :
    0 ≤ b j x := by
  by_contra hneg
  have huniv : {ω | b j x < |h_true x ω j - h_mean x j|} = univ :=
    eq_univ_of_forall fun ω ↦ (lt_of_not_ge hneg).trans_le (abs_nonneg _)
  have hlt := herr.2 x hx j
  rw [huniv, probReal_univ] at hlt
  linarith

/-- Strict lower bound `ε < P.real {ω | |h_true x ω j - h_mean x j| ≤ b j x}` from
`HasGPApproximationErrorBound` on a probability space when the bounded-error event is
null-measurable. -/
theorem HasGPApproximationErrorBound.lt_measureReal_abs_le [IsProbabilityMeasure P]
    (herr : HasGPApproximationErrorBound P h_true h_mean X_tilde ε b)
    {x : EuclideanSpace ℝ (Fin nx)} (hx : x ∈ X_tilde) (j : Fin ny)
    (hmeas : NullMeasurableSet {ω | |h_true x ω j - h_mean x j| ≤ b j x} P) :
    ε < P.real {ω | |h_true x ω j - h_mean x j| ≤ b j x} := by
  have hlt := herr.2 x hx j
  have hcompl : {ω | b j x < |h_true x ω j - h_mean x j|} =
      {ω | |h_true x ω j - h_mean x j| ≤ b j x}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub₀ hmeas] at hlt
  linarith

/-- Non-strict confidence lower bound `ε ≤ P.real {ω | |h_true x ω j - h_mean x j| ≤ b j x}` (and
strict inequality `ε < ...`) under `AEMeasurable (fun ω ↦ h_true x ω j) P`. -/
theorem HasGPApproximationErrorBound.measureReal_abs_le_ge [IsProbabilityMeasure P]
    (herr : HasGPApproximationErrorBound P h_true h_mean X_tilde ε b)
    {x : EuclideanSpace ℝ (Fin nx)} (hx : x ∈ X_tilde) (j : Fin ny)
    (hm : AEMeasurable (fun ω ↦ h_true x ω j) P) :
    ε < P.real {ω | |h_true x ω j - h_mean x j| ≤ b j x} ∧
      ε ≤ P.real {ω | |h_true x ω j - h_mean x j| ≤ b j x} := by
  have hnm : NullMeasurableSet {ω | |h_true x ω j - h_mean x j| ≤ b j x} P :=
    (continuous_abs.measurable.comp_aemeasurable' (hm.sub_const (h_mean x j))).nullMeasurable
      measurableSet_Iic
  have hlt := herr.lt_measureReal_abs_le hx j hnm
  exact ⟨hlt, hlt.le⟩

end ErrorBoundProps

/-- For any compact `X_tilde`, reliability `ε ∈ Ioo 0 1`, and componentwise Gaussian posterior law
around `h_mean` with standard deviation scale `σ_post`, there exists an explicit finite quantile
error bound `b` satisfying `HasGPApproximationErrorBound P h_true h_mean X_tilde ε b`. -/
theorem exists_gpApproximationErrorBound_of_gaussian {P : Measure Ω}
    {h_true : EuclideanSpace ℝ (Fin nx) → Ω → EuclideanSpace ℝ (Fin ny)}
    {h_mean : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {X_tilde : Set (EuclideanSpace ℝ (Fin nx))} (hX_comp : IsCompact X_tilde)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) (σ_post : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ)
    (hlaw : ∀ x ∈ X_tilde, ∀ j : Fin ny,
      HasLaw (fun ω ↦ h_true x ω j)
        (gaussianReal (h_mean x j) ⟨σ_post j x ^ 2, sq_nonneg _⟩) P) :
    ∃ b : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ,
      HasGPApproximationErrorBound P h_true h_mean X_tilde ε b := by
  let q : ℝ := (1 + ε) / 2
  have hq_mem : q ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by dsimp [q]; linarith [hε.1], by dsimp [q]; linarith [hε.2]⟩
  have hq_pos : 0 < Real.erfInv q :=
    Real.erfInv_pos_iff.mpr ⟨by dsimp [q]; linarith [hε.1], by dsimp [q]; linarith [hε.2]⟩
  let k : ℝ := Real.sqrt 2 * Real.erfInv q
  have hk_nonneg : 0 ≤ k := mul_nonneg (Real.sqrt_nonneg 2) hq_pos.le
  refine ⟨fun j x ↦ k * |σ_post j x|, hX_comp, fun x hx j ↦ ?_⟩
  let μ := h_mean x j
  let s := |σ_post j x|
  have hs_sq : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) = ⟨σ_post j x ^ 2, sq_nonneg _⟩ := by
    ext; exact sq_abs (σ_post j x)
  have hY : HasLaw (fun ω ↦ h_true x ω j) (gaussianReal μ ⟨s ^ 2, sq_nonneg s⟩) P := by
    rw [hs_sq]; exact hlaw x hx j
  let S : Set ℝ := {y : ℝ | k * s < |y - μ|}
  have hS_eq : S = (Icc (μ - k * s) (μ + k * s))ᶜ := by
    ext y
    simp only [S, mem_ofPred_eq, mem_compl_iff, mem_Icc]
    constructor
    · intro h ⟨h1, h2⟩
      exact h.not_ge (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    · intro h
      by_contra hle
      push Not at hle
      have habs := abs_sub_le_iff.mp hle
      exact h ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hS_meas : MeasurableSet S := by rw [hS_eq]; exact measurableSet_Icc.compl
  have hmap : P.real {ω | k * s < |h_true x ω j - μ|} =
      (gaussianReal μ ⟨s ^ 2, sq_nonneg s⟩).real S := by
    rw [Measure.real,
      show {ω | k * s < |h_true x ω j - μ|} = (fun ω ↦ h_true x ω j) ⁻¹' S from rfl,
      ← Measure.map_apply_of_aemeasurable hY.aemeasurable hS_meas, hY.map_eq, ← Measure.real]
  rw [hmap]
  by_cases hs0 : s = 0
  · have hv0 : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) = (0 : ℝ≥0) := by ext; simp [hs0]
    have hnotin : μ ∉ S := by simp [S, hs0]
    rw [hv0, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' μ hS_meas,
      Set.indicator_of_notMem hnotin, ENNReal.toReal_zero]
    linarith [hε.2]
  · have hs_pos : 0 < s := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hs0)
    have _ : IsProbabilityMeasure (gaussianReal μ ⟨s ^ 2, sq_nonneg s⟩) :=
      instIsProbabilityMeasureGaussianReal μ _
    rw [hS_eq, probReal_compl_eq_one_sub measurableSet_Icc,
      gaussianReal_real_Icc_centered_eq_erf μ hs_pos hk_nonneg]
    have hk_div : k / Real.sqrt 2 = Real.erfInv q := by
      dsimp [k]
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [hk_div, Real.erf_erfInv hq_mem]
    dsimp [q]
    linarith [hε.2]

/-- No single real bound `b` independent of `ε ∈ Ioo 0 1` can satisfy
`P.real {ω | b < |Y ω - μ|} < 1 - ε` simultaneously for all `ε ∈ (0, 1)` when `Y` has a
nondegenerate Gaussian law (`0 < σ`). -/
theorem not_exists_eps_independent_gpErrorBound_of_gaussian {P : Measure Ω}
    {Y : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hY : HasLaw Y (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ¬ ∃ b : ℝ, ∀ ε ∈ Ioo (0 : ℝ) 1, P.real {ω | b < |Y ω - μ|} < 1 - ε := by
  rintro ⟨b, hb⟩
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσ).ne' (congr_arg Subtype.val h0)
  let r : ℝ := max b 0
  let S : Set ℝ := {y : ℝ | b < |y - μ|}
  have hS_open : IsOpen S := isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
  have hmap : P.real {ω | b < |Y ω - μ|} = (gaussianReal μ v).real S := by
    rw [Measure.real, show {ω | b < |Y ω - μ|} = Y ⁻¹' S from rfl,
      ← Measure.map_apply_of_aemeasurable hY.aemeasurable hS_open.measurableSet, hY.map_eq,
      ← Measure.real]
  have hsub : Ioi (μ + r) ⊆ S := fun y hy ↦ by
    simp only [mem_Ioi] at hy
    simp only [S, mem_ofPred_eq]
    have hr0 : 0 ≤ r := le_max_right b 0
    have hbr : b ≤ r := le_max_left b 0
    have hpos : 0 < y - μ := by linarith
    rw [abs_of_pos hpos]
    linarith
  have hp_pos : 0 < P.real {ω | b < |Y ω - μ|} := by
    rw [hmap]
    refine lt_of_lt_of_le ?_ (measureReal_mono hsub)
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal μ hv (μ + r)]
    exact half_pos (TauCeti.Real.erfc_pos _)
  let p := P.real {ω | b < |Y ω - μ|}
  let ε := max (1 - p / 2) (1 / 2)
  have hε : ε ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt ?_ (by norm_num)⟩
    linarith
  have hlt := hb ε hε
  have hle : 1 - ε ≤ p / 2 := by
    have hm : 1 - p / 2 ≤ ε := le_max_left _ _
    linarith
  linarith

/-- Vector-output corollary of `not_exists_eps_independent_gpErrorBound_of_gaussian`: at any state
`x ∈ X_tilde` and coordinate `j : Fin ny` where the posterior variance is strictly positive, no
`ε`-independent function `b` can satisfy `HasGPApproximationErrorBound` for all `ε ∈ (0, 1)`. -/
theorem not_exists_eps_independent_hasGPApproximationErrorBound {P : Measure Ω}
    {h_true : EuclideanSpace ℝ (Fin nx) → Ω → EuclideanSpace ℝ (Fin ny)}
    {h_mean : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {X_tilde : Set (EuclideanSpace ℝ (Fin nx))} {x : EuclideanSpace ℝ (Fin nx)}
    (hx : x ∈ X_tilde) (j : Fin ny) {σ_y : ℝ} (hσ : 0 < σ_y)
    (hlaw : HasLaw (fun ω ↦ h_true x ω j) (gaussianReal (h_mean x j) ⟨σ_y ^ 2, sq_nonneg _⟩) P) :
    ¬ ∃ b : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ,
      ∀ ε ∈ Ioo (0 : ℝ) 1, HasGPApproximationErrorBound P h_true h_mean X_tilde ε b := by
  rintro ⟨b, hb⟩
  exact not_exists_eps_independent_gpErrorBound_of_gaussian hσ hlaw
    ⟨b j x, fun ε hε ↦ (hb ε hε).2 x hx j⟩

end ApproximationErrorBound

/-! ### 2. Mean path-following error, Pontryagin tightening, and probabilistic safety -/

section TighteningAndSafety

variable {Ω : Type*} [MeasurableSpace Ω] {nx ny nz nD : ℕ}

section MeanError

variable (r_pf : ℝ → EuclideanSpace ℝ (Fin ny)) (l : EuclideanSpace ℝ (Fin nz) → ℝ)
  (h_fp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
  (m : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ)
  (κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ)
  (xs : Fin nD → EuclideanSpace ℝ (Fin nx)) (σ : Fin ny → ℝ) (F_hat : Fin ny → Fin nD → ℝ)

/-- Deterministic nominal path-following control error `r_pf (l z) - hybridGPMean ... x` evaluated
against the hybrid Gaussian process posterior mean output. -/
noncomputable def meanPathFollowingError (x : EuclideanSpace ℝ (Fin nx))
    (z : EuclideanSpace ℝ (Fin nz)) : EuclideanSpace ℝ (Fin ny) :=
  pathFollowingError r_pf l (hybridGPMean h_fp m κ xs σ F_hat) x z

theorem meanPathFollowingError_def :
    meanPathFollowingError r_pf l h_fp m κ xs σ F_hat =
      pathFollowingError r_pf l (hybridGPMean h_fp m κ xs σ F_hat) := by rfl

@[simp, grind =]
theorem meanPathFollowingError_apply (x : EuclideanSpace ℝ (Fin nx))
    (z : EuclideanSpace ℝ (Fin nz)) :
    meanPathFollowingError r_pf l h_fp m κ xs σ F_hat x z =
      r_pf (l z) - hybridGPMean h_fp m κ xs σ F_hat x := by
  rw [meanPathFollowingError_def, pathFollowingError_apply]

end MeanError

/-- Tightened output constraint set `Y_set ⊖ R_set` defined via Pontryagin set difference. -/
def tightenedOutputSet (Y_set R_set : Set (EuclideanSpace ℝ (Fin ny))) :
    Set (EuclideanSpace ℝ (Fin ny)) :=
  Y_set.pontryaginDiff R_set

theorem tightenedOutputSet_def (Y_set R_set : Set (EuclideanSpace ℝ (Fin ny))) :
    tightenedOutputSet Y_set R_set = Y_set.pontryaginDiff R_set := by rfl

@[simp, grind =]
theorem mem_tightenedOutputSet_iff {Y_set R_set : Set (EuclideanSpace ℝ (Fin ny))}
    {y : EuclideanSpace ℝ (Fin ny)} :
    y ∈ tightenedOutputSet Y_set R_set ↔ ∀ r ∈ R_set, y + r ∈ Y_set := by
  rw [tightenedOutputSet_def, Set.mem_pontryaginDiff_iff]

/-- Closedness of `tightenedOutputSet Y_set R_set` whenever `Y_set` is closed. -/
theorem isClosed_tightenedOutputSet {Y_set : Set (EuclideanSpace ℝ (Fin ny))}
    (R_set : Set (EuclideanSpace ℝ (Fin ny))) (hY : IsClosed Y_set) :
    IsClosed (tightenedOutputSet Y_set R_set) := by
  rw [tightenedOutputSet_def]; exact Set.isClosed_pontryaginDiff R_set hY

/-- Convexity of `tightenedOutputSet Y_set R_set` whenever `Y_set` is convex. -/
theorem convex_tightenedOutputSet {Y_set : Set (EuclideanSpace ℝ (Fin ny))}
    (R_set : Set (EuclideanSpace ℝ (Fin ny))) (hY : Convex ℝ Y_set) :
    Convex ℝ (tightenedOutputSet Y_set R_set) := by
  rw [tightenedOutputSet_def]; exact Set.convex_pontryaginDiff R_set hY

/-- Inclusion `tightenedOutputSet Y_set R_set ⊆ Y_set` whenever `0 ∈ R_set`. -/
theorem tightenedOutputSet_subset {Y_set R_set : Set (EuclideanSpace ℝ (Fin ny))}
    (h0 : (0 : EuclideanSpace ℝ (Fin ny)) ∈ R_set) :
    tightenedOutputSet Y_set R_set ⊆ Y_set := by
  rw [tightenedOutputSet_def]; exact Set.pontryaginDiff_subset_self_of_zero_mem h0

/-- Antitonicity of `tightenedOutputSet` with respect to the uncertainty backoff set. -/
theorem tightenedOutputSet_anti_right (Y_set : Set (EuclideanSpace ℝ (Fin ny)))
    {R₁ R₂ : Set (EuclideanSpace ℝ (Fin ny))} (hR : R₁ ⊆ R₂) :
    tightenedOutputSet Y_set R₂ ⊆ tightenedOutputSet Y_set R₁ := by
  rw [tightenedOutputSet_def, tightenedOutputSet_def]; exact Set.pontryaginDiff_anti_right hR

/-- Symmetric coordinatewise hyperrectangle uncertainty set `{r | ∀ j, |r j| ≤ b j}`. -/
def boxUncertaintySet (b : Fin ny → ℝ) : Set (EuclideanSpace ℝ (Fin ny)) :=
  {r | ∀ j : Fin ny, |r j| ≤ b j}

theorem boxUncertaintySet_def (b : Fin ny → ℝ) :
    boxUncertaintySet b = {r | ∀ j : Fin ny, |r j| ≤ b j} := by rfl

@[simp, grind =]
theorem mem_boxUncertaintySet_iff {b : Fin ny → ℝ} {r : EuclideanSpace ℝ (Fin ny)} :
    r ∈ boxUncertaintySet b ↔ ∀ j : Fin ny, |r j| ≤ b j := by rfl

/-- The origin belongs to `boxUncertaintySet b` whenever all coordinate half-widths are
nonnegative. -/
theorem zero_mem_boxUncertaintySet {b : Fin ny → ℝ} (hb : ∀ j : Fin ny, 0 ≤ b j) :
    (0 : EuclideanSpace ℝ (Fin ny)) ∈ boxUncertaintySet b := by
  rw [mem_boxUncertaintySet_iff]; intro j; simp [hb j]

/-- Monotonicity of `boxUncertaintySet` with respect to coordinatewise bounds. -/
theorem boxUncertaintySet_mono {b₁ b₂ : Fin ny → ℝ} (hb : ∀ j : Fin ny, b₁ j ≤ b₂ j) :
    boxUncertaintySet b₁ ⊆ boxUncertaintySet b₂ := fun _ hr j ↦
  (mem_boxUncertaintySet_iff.mp hr j).trans (hb j)

section GPBackoffDefs

variable (κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ)
  (xs : Fin nD → EuclideanSpace ℝ (Fin nx)) (σ : Fin ny → ℝ)

/-- State-dependent Gaussian process posterior standard-deviation backoff box at state `x` with
confidence multiplier `k_conf`. -/
noncomputable def gpStdBackoffSet (k_conf : ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    Set (EuclideanSpace ℝ (Fin ny)) :=
  boxUncertaintySet (fun j ↦ k_conf * gpPosteriorStd (κ j) xs (σ j) x)

theorem gpStdBackoffSet_def (k_conf : ℝ) :
    gpStdBackoffSet κ xs σ k_conf =
      fun x ↦ boxUncertaintySet (fun j ↦ k_conf * gpPosteriorStd (κ j) xs (σ j) x) := by rfl

variable {κ xs σ} in
@[simp, grind =]
theorem mem_gpStdBackoffSet_iff {k_conf : ℝ} {x : EuclideanSpace ℝ (Fin nx)}
    {r : EuclideanSpace ℝ (Fin ny)} :
    r ∈ gpStdBackoffSet κ xs σ k_conf x ↔
      ∀ j : Fin ny, |r j| ≤
        k_conf * Real.sqrt (κ j x x -
          gpCrossCov (κ j) xs x ⬝ᵥ
            (nuggetMatrix (gpGramMatrix (κ j) xs) (σ j ^ 2))⁻¹.mulVec
              (gpCrossCov (κ j) xs x)) := by
  simp [gpStdBackoffSet_def]

variable {κ xs σ} in
/-- Characterization of `gpStdBackoffSet` directly in terms of `gpPosteriorStd`. -/
theorem mem_gpStdBackoffSet_iff_std {k_conf : ℝ} {x : EuclideanSpace ℝ (Fin nx)}
    {r : EuclideanSpace ℝ (Fin ny)} :
    r ∈ gpStdBackoffSet κ xs σ k_conf x ↔
      ∀ j : Fin ny, |r j| ≤ k_conf * gpPosteriorStd (κ j) xs (σ j) x := by rfl

/-- Worst-case posterior standard deviation `sup_{x ∈ X_tilde} σ_{y, j}(x)` of output coordinate
`j` over a state set `X_tilde`. -/
noncomputable def gpWorstCaseStd (X_tilde : Set (EuclideanSpace ℝ (Fin nx))) (j : Fin ny) : ℝ :=
  sSup (gpPosteriorStd (κ j) xs (σ j) '' X_tilde)

theorem gpWorstCaseStd_def (X_tilde : Set (EuclideanSpace ℝ (Fin nx))) :
    gpWorstCaseStd κ xs σ X_tilde = fun j ↦ sSup (gpPosteriorStd (κ j) xs (σ j) '' X_tilde) := by
  rfl

@[simp, grind =]
theorem gpWorstCaseStd_apply (X_tilde : Set (EuclideanSpace ℝ (Fin nx))) (j : Fin ny) :
    gpWorstCaseStd κ xs σ X_tilde j = sSup (gpPosteriorStd (κ j) xs (σ j) '' X_tilde) := by rfl

/-- State-independent worst-case Gaussian process backoff box constructed from `gpWorstCaseStd`
over `X_tilde`. -/
noncomputable def gpWorstCaseBackoffSet (X_tilde : Set (EuclideanSpace ℝ (Fin nx))) (k_conf : ℝ) :
    Set (EuclideanSpace ℝ (Fin ny)) :=
  boxUncertaintySet (fun j ↦ k_conf * gpWorstCaseStd κ xs σ X_tilde j)

theorem gpWorstCaseBackoffSet_def (X_tilde : Set (EuclideanSpace ℝ (Fin nx))) (k_conf : ℝ) :
    gpWorstCaseBackoffSet κ xs σ X_tilde k_conf =
      boxUncertaintySet (fun j ↦ k_conf * gpWorstCaseStd κ xs σ X_tilde j) := by rfl

end GPBackoffDefs

section GPBackoffProps

variable {κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ}
  {xs : Fin nD → EuclideanSpace ℝ (Fin nx)} {σ : Fin ny → ℝ}
  {X_tilde : Set (EuclideanSpace ℝ (Fin nx))}

@[simp, grind =]
theorem mem_gpWorstCaseBackoffSet_iff {k_conf : ℝ} {r : EuclideanSpace ℝ (Fin ny)} :
    r ∈ gpWorstCaseBackoffSet κ xs σ X_tilde k_conf ↔
      ∀ j : Fin ny, |r j| ≤ k_conf * sSup (gpPosteriorStd (κ j) xs (σ j) '' X_tilde) := by rfl

/-- Pointwise dominance `gpPosteriorStd (κ j) xs (σ j) x ≤ gpWorstCaseStd κ xs σ X_tilde j` on a
compact set `X_tilde` when `κ j` has continuous diagonal and training cross-covariances on
`X_tilde`. -/
theorem gpPosteriorStd_le_gpWorstCaseStd (hX_comp : IsCompact X_tilde) (j : Fin ny)
    (hdiag : ContinuousOn (fun x ↦ κ j x x) X_tilde)
    (hcross : ∀ i : Fin nD, ContinuousOn (fun x ↦ κ j (xs i) x) X_tilde)
    {x : EuclideanSpace ℝ (Fin nx)} (hx : x ∈ X_tilde) :
    gpPosteriorStd (κ j) xs (σ j) x ≤ gpWorstCaseStd κ xs σ X_tilde j := by
  have hcont := continuousOn_gpPosteriorStd (σ j) hdiag hcross
  rw [gpWorstCaseStd_apply]
  exact le_csSup (hX_comp.image_of_continuousOn hcont).bddAbove ⟨x, hx, rfl⟩

/-- Attainment of the worst-case posterior standard deviation `gpWorstCaseStd` on any nonempty
compact state region `X_tilde`. -/
theorem exists_mem_eq_gpWorstCaseStd (hX_comp : IsCompact X_tilde) (hX_ne : X_tilde.Nonempty)
    (j : Fin ny) (hdiag : ContinuousOn (fun x ↦ κ j x x) X_tilde)
    (hcross : ∀ i : Fin nD, ContinuousOn (fun x ↦ κ j (xs i) x) X_tilde) :
    ∃ x_max ∈ X_tilde, gpPosteriorStd (κ j) xs (σ j) x_max = gpWorstCaseStd κ xs σ X_tilde j := by
  have hcont := continuousOn_gpPosteriorStd (σ j) hdiag hcross
  obtain ⟨x_max, hx_max, hmax⟩ := hX_comp.exists_isMaxOn hX_ne hcont
  refine ⟨x_max, hx_max,
    le_antisymm (gpPosteriorStd_le_gpWorstCaseStd hX_comp j hdiag hcross hx_max) ?_⟩
  rw [gpWorstCaseStd_apply]
  exact csSup_le (hX_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx)

/-- At every `x ∈ X_tilde` with `0 ≤ k_conf`, the state-dependent backoff box `gpStdBackoffSet`
is contained in the uniform worst-case backoff box `gpWorstCaseBackoffSet`. -/
theorem gpStdBackoffSet_subset_gpWorstCaseBackoffSet (hX_comp : IsCompact X_tilde)
    {k_conf : ℝ} (hk : 0 ≤ k_conf)
    (hdiag : ∀ j : Fin ny, ContinuousOn (fun x ↦ κ j x x) X_tilde)
    (hcross : ∀ (j : Fin ny) (i : Fin nD), ContinuousOn (fun x ↦ κ j (xs i) x) X_tilde)
    {x : EuclideanSpace ℝ (Fin nx)} (hx : x ∈ X_tilde) :
    gpStdBackoffSet κ xs σ k_conf x ⊆ gpWorstCaseBackoffSet κ xs σ X_tilde k_conf := by
  rw [gpStdBackoffSet_def, gpWorstCaseBackoffSet_def]
  exact boxUncertaintySet_mono fun j ↦
    mul_le_mul_of_nonneg_left
      (gpPosteriorStd_le_gpWorstCaseStd hX_comp j (hdiag j) (hcross j) hx) hk

end GPBackoffProps

/-- Tightening `Y_set` by the uniform worst-case standard-deviation backoff yields a subset of the
state-dependent tightened output set at every state `x ∈ X_tilde`. -/
theorem tightenedOutputSet_worstCase_subset_stateDependent
    (Y_set : Set (EuclideanSpace ℝ (Fin ny)))
    {κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ}
    {xs : Fin nD → EuclideanSpace ℝ (Fin nx)} {σ : Fin ny → ℝ}
    {X_tilde : Set (EuclideanSpace ℝ (Fin nx))} (hX_comp : IsCompact X_tilde)
    {k_conf : ℝ} (hk : 0 ≤ k_conf)
    (hdiag : ∀ j : Fin ny, ContinuousOn (fun x ↦ κ j x x) X_tilde)
    (hcross : ∀ (j : Fin ny) (i : Fin nD), ContinuousOn (fun x ↦ κ j (xs i) x) X_tilde)
    {x : EuclideanSpace ℝ (Fin nx)} (hx : x ∈ X_tilde) :
    tightenedOutputSet Y_set (gpWorstCaseBackoffSet κ xs σ X_tilde k_conf) ⊆
      tightenedOutputSet Y_set (gpStdBackoffSet κ xs σ k_conf x) :=
  tightenedOutputSet_anti_right Y_set
    (gpStdBackoffSet_subset_gpWorstCaseBackoffSet hX_comp hk hdiag hcross hx)

/-- Scalar two-sigma Pontryagin interval tightening guarantee: if `h_tilde x` has law
`gaussianReal (h_mean x) ⟨σ_y ^ 2, sq_nonneg σ_y⟩` (`0 < σ_y`) and `h_mean x` lies in
`(Icc y_min y_max).pontryaginDiff (Icc (-2 * σ_y) (2 * σ_y))`, then the output constraint
`h_tilde x ω ∈ Icc y_min y_max` holds with probability at least `TauCeti.Real.erf (Real.sqrt 2)`.
-/
theorem measureReal_Icc_ge_erf_sqrt_two_of_two_sigma {P : Measure Ω}
    {h_tilde : EuclideanSpace ℝ (Fin nx) → Ω → ℝ} {h_mean : EuclideanSpace ℝ (Fin nx) → ℝ}
    {x : EuclideanSpace ℝ (Fin nx)} {σ_y y_min y_max : ℝ} (hσ : 0 < σ_y)
    (hlaw : HasLaw (h_tilde x) (gaussianReal (h_mean x) ⟨σ_y ^ 2, sq_nonneg σ_y⟩) P)
    (hμ : h_mean x ∈ (Icc y_min y_max).pontryaginDiff (Icc (-2 * σ_y) (2 * σ_y))) :
    y_min ≤ h_mean x - 2 * σ_y ∧ h_mean x + 2 * σ_y ≤ y_max ∧
      TauCeti.Real.erf (Real.sqrt 2) ≤ P.real {ω | h_tilde x ω ∈ Icc y_min y_max} := by
  have h2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff (Real.sqrt_pos.mpr zero_lt_two).ne', Real.mul_self_sqrt zero_le_two]
  have hbound := hlaw.measureReal_Icc_ge_erf_of_mem_pontryaginDiff hσ zero_le_two
    (by simpa [neg_mul] using hμ)
  rwa [h2] at hbound

section MultiOutputChance

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {h_true : EuclideanSpace ℝ (Fin nx) → Ω → EuclideanSpace ℝ (Fin ny)}
  {h_mean : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
  {X_tilde : Set (EuclideanSpace ℝ (Fin nx))} {Y_set : Set (EuclideanSpace ℝ (Fin ny))}

/-- Multi-output Pontryagin chance-constraint satisfaction: if `HasGPApproximationErrorBound`
holds on `X_tilde` with coordinatewise error bounds `b j x ≤ B j` at `x ∈ X_tilde` and
`h_mean x ∈ tightenedOutputSet Y_set (boxUncertaintySet B)`, then
`1 - (ny : ℝ) * (1 - ε) ≤ P.real {ω | h_true x ω ∈ Y_set}`. -/
theorem chanceConstraint_of_tightenedOutputSet {ε : ℝ}
    {b : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ} {B : Fin ny → ℝ}
    (herr : HasGPApproximationErrorBound P h_true h_mean X_tilde ε b)
    {x : EuclideanSpace ℝ (Fin nx)} (hx : x ∈ X_tilde)
    (hmeas : ∀ j : Fin ny, Measurable (fun ω ↦ h_true x ω j))
    (hbB : ∀ j : Fin ny, b j x ≤ B j)
    (hmean : h_mean x ∈ tightenedOutputSet Y_set (boxUncertaintySet B)) :
    1 - (ny : ℝ) * (1 - ε) ≤ P.real {ω | h_true x ω ∈ Y_set} := by
  have hmean_b : h_mean x ∈ Y_set.pontryaginDiff
      {v : EuclideanSpace ℝ (Fin ny) | ∀ j : Fin ny, |v j| ≤ b j x} := by
    have hsub := tightenedOutputSet_anti_right Y_set (boxUncertaintySet_mono hbB) hmean
    rwa [tightenedOutputSet_def, boxUncertaintySet_def] at hsub
  have hmeas_j : ∀ j : Fin ny, MeasurableSet
      {ω | (h_true x ω - h_mean x) ∈ {v : EuclideanSpace ℝ (Fin ny) | |v j| ≤ b j x}} :=
    fun j ↦ measurableSet_le
      (continuous_abs.measurable.comp ((hmeas j).sub measurable_const)) measurable_const
  have hprob_j : ∀ j : Fin ny, 1 - (1 - ε) ≤
      P.real {ω | (h_true x ω - h_mean x) ∈ {v : EuclideanSpace ℝ (Fin ny) | |v j| ≤ b j x}} := by
    intro j
    simpa only [sub_sub_cancel, mem_ofPred_eq, PiLp.sub_apply] using
      (herr.measureReal_abs_le_ge hx j (hmeas j).aemeasurable).2
  have hunion := measureReal_mem_ge_one_sub_sum_of_mem_pontryaginDiff
    (R := fun j : Fin ny ↦ {v : EuclideanSpace ℝ (Fin ny) | |v j| ≤ b j x})
    (ε := fun _ : Fin ny ↦ 1 - ε) hmean_b hmeas_j hprob_j
  simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hunion

/-- Target reliability specialization of `chanceConstraint_of_tightenedOutputSet`: for `0 < ny`
and coordinatewise reliability `1 - (1 - p_Y) / ny`, tightened mean membership implies
`p_Y ≤ P.real {ω | h_true x ω ∈ Y_set}`. -/
theorem chanceConstraint_of_reliability_level (hny : 0 < ny) {p_Y : ℝ}
    {b : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ} {B : Fin ny → ℝ}
    (herr : HasGPApproximationErrorBound P h_true h_mean X_tilde (1 - (1 - p_Y) / (ny : ℝ)) b)
    {x : EuclideanSpace ℝ (Fin nx)} (hx : x ∈ X_tilde)
    (hmeas : ∀ j : Fin ny, Measurable (fun ω ↦ h_true x ω j))
    (hbB : ∀ j : Fin ny, b j x ≤ B j)
    (hmean : h_mean x ∈ tightenedOutputSet Y_set (boxUncertaintySet B)) :
    p_Y ≤ P.real {ω | h_true x ω ∈ Y_set} := by
  have hbound := chanceConstraint_of_tightenedOutputSet herr hx hmeas hbB hmean
  have hny0 : (ny : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hny.ne'
  have heq : 1 - (ny : ℝ) * (1 - (1 - (1 - p_Y) / (ny : ℝ))) = p_Y := by
    rw [sub_sub_cancel, mul_div_cancel₀ _ hny0, sub_sub_cancel]
  rwa [heq] at hbound

end MultiOutputChance

end TighteningAndSafety

/-! ### 3. Tightened output admissibility, chance-constrained MPC, and closed-loop guarantees -/

section ChanceConstrainedMPC

variable {Ω : Type*} [MeasurableSpace Ω] {nx nu ny nz nD : ℕ}

/-- Admissibility of a tightened output constraint set `Y_tilde` for path following: `Y_tilde` is
closed, `X_set ∩ h_mean ⁻¹' Y_tilde` is nonempty, and every point along `referencePathSet r_pf`
is realized as `h_mean x` for some admissible state `x ∈ X_set ∩ h_mean ⁻¹' Y_tilde`. -/
def IsAdmissibleTightenedOutputSet (X_set : Set (EuclideanSpace ℝ (Fin nx)))
    (Y_tilde : Set (EuclideanSpace ℝ (Fin ny)))
    (h_mean : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (r_pf : ℝ → EuclideanSpace ℝ (Fin ny)) : Prop :=
  IsClosed Y_tilde ∧ (X_set ∩ h_mean ⁻¹' Y_tilde).Nonempty ∧
    referencePathSet r_pf ⊆ h_mean '' (X_set ∩ h_mean ⁻¹' Y_tilde)

theorem isAdmissibleTightenedOutputSet_def (X_set : Set (EuclideanSpace ℝ (Fin nx)))
    (Y_tilde : Set (EuclideanSpace ℝ (Fin ny)))
    (h_mean : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (r_pf : ℝ → EuclideanSpace ℝ (Fin ny)) :
    IsAdmissibleTightenedOutputSet X_set Y_tilde h_mean r_pf =
      (IsClosed Y_tilde ∧ (X_set ∩ h_mean ⁻¹' Y_tilde).Nonempty ∧
        referencePathSet r_pf ⊆ h_mean '' (X_set ∩ h_mean ⁻¹' Y_tilde)) := by rfl

@[simp, grind =]
theorem isAdmissibleTightenedOutputSet_iff {X_set : Set (EuclideanSpace ℝ (Fin nx))}
    {Y_tilde : Set (EuclideanSpace ℝ (Fin ny))}
    {h_mean : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)} :
    IsAdmissibleTightenedOutputSet X_set Y_tilde h_mean r_pf ↔
      IsClosed Y_tilde ∧ (X_set ∩ h_mean ⁻¹' Y_tilde).Nonempty ∧
        referencePathSet r_pf ⊆ h_mean '' (X_set ∩ h_mean ⁻¹' Y_tilde) := by rfl

/-- Under `IsAdmissibleTightenedOutputSet`, the geometric reference path `referencePathSet r_pf`
is contained in `Y_tilde`. -/
theorem IsAdmissibleTightenedOutputSet.referencePathSet_subset
    {X_set : Set (EuclideanSpace ℝ (Fin nx))} {Y_tilde : Set (EuclideanSpace ℝ (Fin ny))}
    {h_mean : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)}
    (hadm : IsAdmissibleTightenedOutputSet X_set Y_tilde h_mean r_pf) :
    referencePathSet r_pf ⊆ Y_tilde := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hadm.2.2 hy
  exact hx.2

/-- Under `IsAdmissibleTightenedOutputSet`, the tightened output set `Y_tilde` is nonempty. -/
theorem IsAdmissibleTightenedOutputSet.nonempty_tightenedOutputSet
    {X_set : Set (EuclideanSpace ℝ (Fin nx))} {Y_tilde : Set (EuclideanSpace ℝ (Fin ny))}
    {h_mean : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)}
    (hadm : IsAdmissibleTightenedOutputSet X_set Y_tilde h_mean r_pf) :
    Y_tilde.Nonempty := by
  obtain ⟨x, hx⟩ := hadm.2.1
  exact ⟨h_mean x, hx.2⟩

/-- Smoothness of `hybridGPMean` on `X_set` from `C¹` regularity of the first-principles output
`h_fp`, prior means `m j`, and training cross-covariances `x ↦ κ j (xs i) x`. -/
theorem contDiffOn_hybridGPMean_of_crossCov
    {h_fp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {m : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ}
    {κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ}
    {xs : Fin nD → EuclideanSpace ℝ (Fin nx)} (σ : Fin ny → ℝ)
    (F_hat : Fin ny → Fin nD → ℝ) {X_set : Set (EuclideanSpace ℝ (Fin nx))}
    (hh_fp : ContDiffOn ℝ 1 h_fp X_set)
    (hm : ∀ j : Fin ny, ContDiffOn ℝ 1 (m j) X_set)
    (hκ : ∀ (j : Fin ny) (i : Fin nD), ContDiffOn ℝ 1 (fun x ↦ κ j (xs i) x) X_set) :
    ContDiffOn ℝ 1 (hybridGPMean h_fp m κ xs σ F_hat) X_set := by
  have hgp_vec : ContDiffOn ℝ 1 (gpMeanVec h_fp m κ xs σ F_hat) X_set := by
    rw [gpMeanVec_def]
    have hcoord : ContDiffOn ℝ 1
        (fun x (j : Fin ny) ↦ gpPosteriorMean (m j) (κ j) xs (σ j)
          (gpResidualTargets (fun x' ↦ h_fp x' j) xs (F_hat j)) x) X_set :=
      contDiffOn_pi.mpr fun j ↦
        contDiffOn_gpPosteriorMean (σ j) _ (hm j) (hκ j)
    exact (EuclideanSpace.equiv (Fin ny) ℝ).symm.contDiff.comp_contDiffOn hcoord
  have heq : hybridGPMean h_fp m κ xs σ F_hat =
      Papers.arxiv_2303_04569.hybridOutput h_fp (gpMeanVec h_fp m κ xs σ F_hat) := by
    funext x; exact hybridGPMean_eq_hybridOutput h_fp m κ xs σ F_hat x
  rw [heq, hybridOutput_def]
  exact hh_fp.add hgp_vec

section OCPDefs

variable (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
  (g : EuclideanSpace ℝ (Fin nz) → ℝ → EuclideanSpace ℝ (Fin nz))
  (r_pf : ℝ → EuclideanSpace ℝ (Fin ny)) (l : EuclideanSpace ℝ (Fin nz) → ℝ)
  (h_fp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
  (m : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ)
  (κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ)
  (xs : Fin nD → EuclideanSpace ℝ (Fin nx)) (σ : Fin ny → ℝ) (F_hat : Fin ny → Fin nD → ℝ)
  (L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
  (E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ)
  (X_set : Set (EuclideanSpace ℝ (Fin nx))) (U_set : Set (EuclideanSpace ℝ (Fin nu)))
  (Y_tilde : Set (EuclideanSpace ℝ (Fin ny))) (Z_set : Set (EuclideanSpace ℝ (Fin nz)))
  (V_set Θ_set : Set ℝ)
  (F_pf : Set (WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz))))

/-- Open-loop admissibility for the output chance-constrained path-following optimal control
problem on `[0, T]` from `(x₀, z₀)`, enforcing `hybridGPMean ... (x τ) ∈ Y_tilde` and terminal
constraint membership in `F_pf`. -/
def IsFeasibleChanceConstrainedOCP (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (z₀ : EuclideanSpace ℝ (Fin nz)) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (z : ℝ → EuclideanSpace ℝ (Fin nz)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) : Prop :=
  IsFeasiblePathFollowingOCP f g (hybridGPMean h_fp m κ xs σ F_hat) l
    X_set U_set Y_tilde Z_set V_set Θ_set F_pf T x₀ z₀ x z u v

theorem isFeasibleChanceConstrainedOCP_def (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (z₀ : EuclideanSpace ℝ (Fin nz)) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (z : ℝ → EuclideanSpace ℝ (Fin nz)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) :
    IsFeasibleChanceConstrainedOCP f g l h_fp m κ xs σ F_hat
      X_set U_set Y_tilde Z_set V_set Θ_set F_pf T x₀ z₀ x z u v =
      IsFeasiblePathFollowingOCP f g (hybridGPMean h_fp m κ xs σ F_hat) l
        X_set U_set Y_tilde Z_set V_set Θ_set F_pf T x₀ z₀ x z u v := by rfl

variable {f g l h_fp m κ xs σ F_hat X_set U_set Y_tilde Z_set V_set Θ_set F_pf} in
@[simp, grind =]
theorem isFeasibleChanceConstrainedOCP_iff {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin nx)}
    {z₀ : EuclideanSpace ℝ (Fin nz)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    {z : ℝ → EuclideanSpace ℝ (Fin nz)} {u : ℝ → EuclideanSpace ℝ (Fin nu)} {v : ℝ → ℝ} :
    IsFeasibleChanceConstrainedOCP f g l h_fp m κ xs σ F_hat
      X_set U_set Y_tilde Z_set V_set Θ_set F_pf T x₀ z₀ x z u v ↔
      Dynamics.IsACTrajectoryOn f 0 T x₀ x u ∧ Dynamics.IsACTrajectoryOn g 0 T z₀ z v ∧
        (∀ τ ∈ Icc 0 T,
          x τ ∈ X_set ∧ u τ ∈ U_set ∧ hybridGPMean h_fp m κ xs σ F_hat (x τ) ∈ Y_tilde) ∧
        (∀ τ ∈ Icc 0 T, z τ ∈ Z_set ∧ v τ ∈ V_set ∧ l (z τ) ∈ Θ_set) ∧
        WithLp.toLp 2 (x T, z T) ∈ F_pf := by
  rw [isFeasibleChanceConstrainedOCP_def, isFeasiblePathFollowingOCP_iff]

/-- Open-loop optimality for the output chance-constrained path-following optimal control problem
minimizing `pathFollowingCost` with `hybridGPMean` and tightened output set `Y_tilde`. -/
def IsOptimalChanceConstrainedOCP (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (z₀ : EuclideanSpace ℝ (Fin nz)) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (z : ℝ → EuclideanSpace ℝ (Fin nz)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) : Prop :=
  IsOptimalPathFollowingOCP f g r_pf l (hybridGPMean h_fp m κ xs σ F_hat) L_pf E_pf
    X_set U_set Y_tilde Z_set V_set Θ_set F_pf T x₀ z₀ x z u v

theorem isOptimalChanceConstrainedOCP_def (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (z₀ : EuclideanSpace ℝ (Fin nz)) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (z : ℝ → EuclideanSpace ℝ (Fin nz)) (u : ℝ → EuclideanSpace ℝ (Fin nu)) (v : ℝ → ℝ) :
    IsOptimalChanceConstrainedOCP f g r_pf l h_fp m κ xs σ F_hat L_pf E_pf
      X_set U_set Y_tilde Z_set V_set Θ_set F_pf T x₀ z₀ x z u v =
      IsOptimalPathFollowingOCP f g r_pf l (hybridGPMean h_fp m κ xs σ F_hat) L_pf E_pf
        X_set U_set Y_tilde Z_set V_set Θ_set F_pf T x₀ z₀ x z u v := by rfl

variable {f g r_pf l h_fp m κ xs σ F_hat L_pf E_pf X_set U_set Y_tilde Z_set V_set Θ_set F_pf} in
@[simp, grind =]
theorem isOptimalChanceConstrainedOCP_iff {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin nx)}
    {z₀ : EuclideanSpace ℝ (Fin nz)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    {z : ℝ → EuclideanSpace ℝ (Fin nz)} {u : ℝ → EuclideanSpace ℝ (Fin nu)} {v : ℝ → ℝ} :
    IsOptimalChanceConstrainedOCP f g r_pf l h_fp m κ xs σ F_hat L_pf E_pf
      X_set U_set Y_tilde Z_set V_set Θ_set F_pf T x₀ z₀ x z u v ↔
      (Dynamics.IsACTrajectoryOn f 0 T x₀ x u ∧ Dynamics.IsACTrajectoryOn g 0 T z₀ z v ∧
        (∀ τ ∈ Icc 0 T,
          x τ ∈ X_set ∧ u τ ∈ U_set ∧ hybridGPMean h_fp m κ xs σ F_hat (x τ) ∈ Y_tilde) ∧
        (∀ τ ∈ Icc 0 T, z τ ∈ Z_set ∧ v τ ∈ V_set ∧ l (z τ) ∈ Θ_set) ∧
        WithLp.toLp 2 (x T, z T) ∈ F_pf) ∧
        IntervalIntegrable
          (fun τ ↦ L_pf (r_pf (l (z τ)) - hybridGPMean h_fp m κ xs σ F_hat (x τ))
            (l (z τ)) (u τ) (v τ)) volume 0 T ∧
        ∀ x' z' u' v',
          (Dynamics.IsACTrajectoryOn f 0 T x₀ x' u' ∧ Dynamics.IsACTrajectoryOn g 0 T z₀ z' v' ∧
            (∀ τ ∈ Icc 0 T,
              x' τ ∈ X_set ∧ u' τ ∈ U_set ∧ hybridGPMean h_fp m κ xs σ F_hat (x' τ) ∈ Y_tilde) ∧
            (∀ τ ∈ Icc 0 T, z' τ ∈ Z_set ∧ v' τ ∈ V_set ∧ l (z' τ) ∈ Θ_set) ∧
            WithLp.toLp 2 (x' T, z' T) ∈ F_pf) →
          IntervalIntegrable
            (fun τ ↦ L_pf (r_pf (l (z' τ)) - hybridGPMean h_fp m κ xs σ F_hat (x' τ))
              (l (z' τ)) (u' τ) (v' τ)) volume 0 T →
          (∫ τ in (0 : ℝ)..T,
              L_pf (r_pf (l (z τ)) - hybridGPMean h_fp m κ xs σ F_hat (x τ))
                (l (z τ)) (u τ) (v τ)) + E_pf (x T) (z T) ≤
            (∫ τ in (0 : ℝ)..T,
              L_pf (r_pf (l (z' τ)) - hybridGPMean h_fp m κ xs σ F_hat (x' τ))
                (l (z' τ)) (u' τ) (v' τ)) + E_pf (x' T) (z' T) := by
  simp [isOptimalChanceConstrainedOCP_def]

/-- Sampled-data receding-horizon sequence of open-loop trajectories for the output
chance-constrained path-following optimal control problem with `hybridGPMean` and tightened output
constraint set `Y_tilde`. -/
def IsChanceConstrainedMPCLoop (Ts T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (z₀ : EuclideanSpace ℝ (Fin nz)) (x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx))
    (z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)) (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu))
    (v_seq : ℕ → ℝ → ℝ) : Prop :=
  IsPathFollowingMPCLoop f g r_pf l (hybridGPMean h_fp m κ xs σ F_hat) L_pf E_pf
    X_set U_set Y_tilde Z_set V_set Θ_set F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq

theorem isChanceConstrainedMPCLoop_def (Ts T : ℝ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (z₀ : EuclideanSpace ℝ (Fin nz)) (x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx))
    (z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)) (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu))
    (v_seq : ℕ → ℝ → ℝ) :
    IsChanceConstrainedMPCLoop f g r_pf l h_fp m κ xs σ F_hat L_pf E_pf
      X_set U_set Y_tilde Z_set V_set Θ_set F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq =
      IsPathFollowingMPCLoop f g r_pf l (hybridGPMean h_fp m κ xs σ F_hat) L_pf E_pf
        X_set U_set Y_tilde Z_set V_set Θ_set F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq := by rfl

variable {f g r_pf l h_fp m κ xs σ F_hat L_pf E_pf X_set U_set Y_tilde Z_set V_set Θ_set F_pf} in
@[simp, grind =]
theorem isChanceConstrainedMPCLoop_iff {Ts T : ℝ} {x₀ : EuclideanSpace ℝ (Fin nx)}
    {z₀ : EuclideanSpace ℝ (Fin nz)} {x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx)}
    {z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)} {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)}
    {v_seq : ℕ → ℝ → ℝ} :
    IsChanceConstrainedMPCLoop f g r_pf l h_fp m κ xs σ F_hat L_pf E_pf
      X_set U_set Y_tilde Z_set V_set Θ_set F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq ↔
      x_seq 0 0 = x₀ ∧ z_seq 0 0 = z₀ ∧ ∀ k : ℕ,
        (Dynamics.IsACTrajectoryOn f 0 T (x_seq k 0) (x_seq k) (u_seq k) ∧
          Dynamics.IsACTrajectoryOn g 0 T (z_seq k 0) (z_seq k) (v_seq k) ∧
          (∀ τ ∈ Icc 0 T, x_seq k τ ∈ X_set ∧ u_seq k τ ∈ U_set ∧
            hybridGPMean h_fp m κ xs σ F_hat (x_seq k τ) ∈ Y_tilde) ∧
          (∀ τ ∈ Icc 0 T, z_seq k τ ∈ Z_set ∧ v_seq k τ ∈ V_set ∧ l (z_seq k τ) ∈ Θ_set) ∧
          WithLp.toLp 2 (x_seq k T, z_seq k T) ∈ F_pf) ∧
          IntervalIntegrable
            (fun τ ↦ L_pf
              (r_pf (l (z_seq k τ)) - hybridGPMean h_fp m κ xs σ F_hat (x_seq k τ))
              (l (z_seq k τ)) (u_seq k τ) (v_seq k τ)) volume 0 T ∧
          x_seq (k + 1) 0 = x_seq k Ts ∧ z_seq (k + 1) 0 = z_seq k Ts ∧
          (∫ τ in (0 : ℝ)..T,
              L_pf (r_pf (l (z_seq (k + 1) τ)) -
                hybridGPMean h_fp m κ xs σ F_hat (x_seq (k + 1) τ))
                (l (z_seq (k + 1) τ)) (u_seq (k + 1) τ) (v_seq (k + 1) τ)) +
              E_pf (x_seq (k + 1) T) (z_seq (k + 1) T) ≤
            (∫ τ in (0 : ℝ)..T,
                L_pf (r_pf (l (z_seq k τ)) - hybridGPMean h_fp m κ xs σ F_hat (x_seq k τ))
                  (l (z_seq k τ)) (u_seq k τ) (v_seq k τ)) +
              E_pf (x_seq k T) (z_seq k T) -
              ∫ τ in (0 : ℝ)..Ts,
                L_pf (r_pf (l (z_seq k τ)) - hybridGPMean h_fp m κ xs σ F_hat (x_seq k τ))
                  (l (z_seq k τ)) (u_seq k τ) (v_seq k τ) := by
  simp [isChanceConstrainedMPCLoop_def]

end OCPDefs

section ClosedLoopGuarantees

variable {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
  {g : EuclideanSpace ℝ (Fin nz) → ℝ → EuclideanSpace ℝ (Fin nz)}
  {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)} {l : EuclideanSpace ℝ (Fin nz) → ℝ}
  {h_fp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
  {m : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ}
  {κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ}
  {xs : Fin nD → EuclideanSpace ℝ (Fin nx)} {σ : Fin ny → ℝ} {F_hat : Fin ny → Fin nD → ℝ}
  {L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ}
  {E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ}
  {X_set : Set (EuclideanSpace ℝ (Fin nx))} {U_set : Set (EuclideanSpace ℝ (Fin nu))}
  {Y_tilde : Set (EuclideanSpace ℝ (Fin ny))} {Z_set : Set (EuclideanSpace ℝ (Fin nz))}
  {V_set Θ_set : Set ℝ}
  {F_pf : Set (WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)))}

/-- Recursive feasibility of the output chance-constrained receding-horizon controller via
shifted-tail terminal continuation from any initially feasible, stage-integrable open-loop
solution at `(x₀, z₀)`. -/
theorem chanceConstrainedMPC_recursiveFeasibility {Ts T : ℝ} (hTs : 0 ≤ Ts) (hTsT : Ts ≤ T)
    (hterm : Dynamics.IsTerminalCLFPair (augmentedDynamics f g)
      (augmentedStageCost r_pf l (hybridGPMean h_fp m κ xs σ F_hat) L_pf)
      (augmentedTerminalCost E_pf)
      (augmentedConstraintSet X_set Y_tilde Z_set Θ_set (hybridGPMean h_fp m κ xs σ F_hat) l)
      (U_set ×ˢ V_set) F_pf Ts)
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    {x_init : ℝ → EuclideanSpace ℝ (Fin nx)} {z_init : ℝ → EuclideanSpace ℝ (Fin nz)}
    {u_init : ℝ → EuclideanSpace ℝ (Fin nu)} {v_init : ℝ → ℝ}
    (hfeas₀ : IsFeasibleChanceConstrainedOCP f g l h_fp m κ xs σ F_hat
      X_set U_set Y_tilde Z_set V_set Θ_set F_pf T x₀ z₀ x_init z_init u_init v_init)
    (hL₀ : IntervalIntegrable
      (fun τ ↦ L_pf (meanPathFollowingError r_pf l h_fp m κ xs σ F_hat (x_init τ) (z_init τ))
        (l (z_init τ)) (u_init τ) (v_init τ)) volume 0 T) :
    ∃ (x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx)) (z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz))
      (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)) (v_seq : ℕ → ℝ → ℝ),
      x_seq 0 = x_init ∧ z_seq 0 = z_init ∧ u_seq 0 = u_init ∧ v_seq 0 = v_init ∧
        IsChanceConstrainedMPCLoop f g r_pf l h_fp m κ xs σ F_hat L_pf E_pf
          X_set U_set Y_tilde Z_set V_set Θ_set F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq ∧
        ∀ k : ℕ, IsFeasibleChanceConstrainedOCP f g l h_fp m κ xs σ F_hat
          X_set U_set Y_tilde Z_set V_set Θ_set F_pf T
          (x_seq k 0) (z_seq k 0) (x_seq k) (z_seq k) (u_seq k) (v_seq k) := by
  rw [isFeasibleChanceConstrainedOCP_def, isFeasiblePathFollowingOCP_iff_augmented] at hfeas₀
  have hL₀_aug : IntervalIntegrable
      (fun τ ↦ augmentedStageCost r_pf l (hybridGPMean h_fp m κ xs σ F_hat) L_pf
        (augmentedTraj x_init z_init τ) (augmentedInput u_init v_init τ)) volume 0 T := by
    simpa [augmentedStageCost_apply, meanPathFollowingError_apply] using hL₀
  obtain ⟨xz_seq, uv_seq, hxz0, huv0, hseq⟩ :=
    Dynamics.exists_isSampledDataMPCSequence_of_feasible hTs hTsT hterm hfeas₀ hL₀_aug
  let x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx) := fun k τ ↦ (xz_seq k τ).ofLp.1
  let z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz) := fun k τ ↦ (xz_seq k τ).ofLp.2
  let u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu) := fun k τ ↦ (uv_seq k τ).1
  let v_seq : ℕ → ℝ → ℝ := fun k τ ↦ (uv_seq k τ).2
  have hxz_eq : (fun k ↦ augmentedTraj (x_seq k) (z_seq k)) = xz_seq := by
    funext k τ; rw [augmentedTraj_apply]
  have huv_eq : (fun k ↦ augmentedInput (u_seq k) (v_seq k)) = uv_seq := by
    funext k τ; rw [augmentedInput_apply]
  have hloop : IsChanceConstrainedMPCLoop f g r_pf l h_fp m κ xs σ F_hat L_pf E_pf
      X_set U_set Y_tilde Z_set V_set Θ_set F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq := by
    rw [isChanceConstrainedMPCLoop_def, isPathFollowingMPCLoop_iff_augmented, hxz_eq, huv_eq]
    exact hseq
  refine ⟨x_seq, z_seq, u_seq, v_seq, ?_, ?_, ?_, ?_, hloop, fun k ↦ ?_⟩
  · funext τ
    simpa [x_seq, augmentedTraj_apply] using congr_arg (fun w ↦ w.ofLp.1) (congr_fun hxz0 τ)
  · funext τ
    simpa [z_seq, augmentedTraj_apply] using congr_arg (fun w ↦ w.ofLp.2) (congr_fun hxz0 τ)
  · funext τ
    simpa [u_seq, augmentedInput_apply] using congr_arg Prod.fst (congr_fun huv0 τ)
  · funext τ
    simpa [v_seq, augmentedInput_apply] using congr_arg Prod.snd (congr_fun huv0 τ)
  · rw [isFeasibleChanceConstrainedOCP_def]
    rw [isChanceConstrainedMPCLoop_def, isPathFollowingMPCLoop_iff] at hloop
    exact (hloop.2.2 k).1

/-- Optimal recursive feasibility of output chance-constrained MPC: if the tightened optimal
control problem is initially feasible at `(x₀, z₀)` and attains an optimal solution whenever
feasible, repeated receding-horizon optimization produces a globally optimal closed-loop MPC
sequence. -/
theorem chanceConstrainedMPC_optimal_recursiveFeasibility {Ts T : ℝ} (hTs : 0 ≤ Ts) (hTsT : Ts ≤ T)
    (hterm : Dynamics.IsTerminalCLFPair (augmentedDynamics f g)
      (augmentedStageCost r_pf l (hybridGPMean h_fp m κ xs σ F_hat) L_pf)
      (augmentedTerminalCost E_pf)
      (augmentedConstraintSet X_set Y_tilde Z_set Θ_set (hybridGPMean h_fp m κ xs σ F_hat) l)
      (U_set ×ˢ V_set) F_pf Ts)
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    (hfeas₀ : ∃ x z u v,
      IsFeasibleChanceConstrainedOCP f g l h_fp m κ xs σ F_hat
        X_set U_set Y_tilde Z_set V_set Θ_set F_pf T x₀ z₀ x z u v ∧
      IntervalIntegrable
        (fun τ ↦ L_pf (meanPathFollowingError r_pf l h_fp m κ xs σ F_hat (x τ) (z τ))
          (l (z τ)) (u τ) (v τ)) volume 0 T)
    (h_att : ∀ x_s z_s,
      (∃ x z u v,
        IsFeasibleChanceConstrainedOCP f g l h_fp m κ xs σ F_hat
          X_set U_set Y_tilde Z_set V_set Θ_set F_pf T x_s z_s x z u v ∧
        IntervalIntegrable
          (fun τ ↦ L_pf (meanPathFollowingError r_pf l h_fp m κ xs σ F_hat (x τ) (z τ))
            (l (z τ)) (u τ) (v τ)) volume 0 T) →
      ∃ x_opt z_opt u_opt v_opt,
        IsOptimalChanceConstrainedOCP f g r_pf l h_fp m κ xs σ F_hat L_pf E_pf
          X_set U_set Y_tilde Z_set V_set Θ_set F_pf T x_s z_s x_opt z_opt u_opt v_opt) :
    ∃ (x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx)) (z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz))
      (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)) (v_seq : ℕ → ℝ → ℝ),
      IsChanceConstrainedMPCLoop f g r_pf l h_fp m κ xs σ F_hat L_pf E_pf
        X_set U_set Y_tilde Z_set V_set Θ_set F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq ∧
      ∀ k : ℕ, IsOptimalChanceConstrainedOCP f g r_pf l h_fp m κ xs σ F_hat L_pf E_pf
        X_set U_set Y_tilde Z_set V_set Θ_set F_pf T
        (x_seq k 0) (z_seq k 0) (x_seq k) (z_seq k) (u_seq k) (v_seq k) := by
  obtain ⟨xi, zi, ui, vi, hfi, hLi⟩ := hfeas₀
  rw [isFeasibleChanceConstrainedOCP_def, isFeasiblePathFollowingOCP_iff_augmented] at hfi
  have hfeas₀_aug : ∃ xz uv, Dynamics.IsFeasibleOCP (augmentedDynamics f g)
      (augmentedConstraintSet X_set Y_tilde Z_set Θ_set (hybridGPMean h_fp m κ xs σ F_hat) l)
      (U_set ×ˢ V_set) F_pf T (WithLp.toLp 2 (x₀, z₀)) xz uv ∧
      IntervalIntegrable
        (fun τ ↦ augmentedStageCost r_pf l (hybridGPMean h_fp m κ xs σ F_hat) L_pf
          (xz τ) (uv τ)) volume 0 T :=
    ⟨augmentedTraj xi zi, augmentedInput ui vi, hfi, by
      simpa [augmentedStageCost_apply, meanPathFollowingError_apply] using hLi⟩
  have h_att_aug : ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)),
      (∃ xz uv, Dynamics.IsFeasibleOCP (augmentedDynamics f g)
        (augmentedConstraintSet X_set Y_tilde Z_set Θ_set (hybridGPMean h_fp m κ xs σ F_hat) l)
        (U_set ×ˢ V_set) F_pf T w xz uv ∧
        IntervalIntegrable
          (fun τ ↦ augmentedStageCost r_pf l (hybridGPMean h_fp m κ xs σ F_hat) L_pf
            (xz τ) (uv τ)) volume 0 T) →
      ∃ xz_opt uv_opt, Dynamics.IsOptimalOCP (augmentedDynamics f g)
        (augmentedStageCost r_pf l (hybridGPMean h_fp m κ xs σ F_hat) L_pf)
        (augmentedTerminalCost E_pf)
        (augmentedConstraintSet X_set Y_tilde Z_set Θ_set (hybridGPMean h_fp m κ xs σ F_hat) l)
        (U_set ×ˢ V_set) F_pf T w xz_opt uv_opt := fun w ⟨xz, uv, hf_w, hL_w⟩ ↦ by
    let xw := fun τ ↦ (xz τ).ofLp.1
    let zw := fun τ ↦ (xz τ).ofLp.2
    let uw := fun τ ↦ (uv τ).1
    let vw := fun τ ↦ (uv τ).2
    have hxz_w : augmentedTraj xw zw = xz := by funext τ; rw [augmentedTraj_apply]
    have huv_w : augmentedInput uw vw = uv := by funext τ; rw [augmentedInput_apply]
    have hfw' : IsFeasibleChanceConstrainedOCP f g l h_fp m κ xs σ F_hat
        X_set U_set Y_tilde Z_set V_set Θ_set F_pf T w.ofLp.1 w.ofLp.2 xw zw uw vw := by
      rw [isFeasibleChanceConstrainedOCP_def, isFeasiblePathFollowingOCP_iff_augmented,
        hxz_w, huv_w]
      exact hf_w
    have hLw' : IntervalIntegrable
        (fun τ ↦ L_pf (meanPathFollowingError r_pf l h_fp m κ xs σ F_hat (xw τ) (zw τ))
          (l (zw τ)) (uw τ) (vw τ)) volume 0 T := by
      simpa [augmentedStageCost_apply, meanPathFollowingError_apply, ← hxz_w, ← huv_w] using hL_w
    obtain ⟨xo, zo, uo, vo, hopt⟩ := h_att w.ofLp.1 w.ofLp.2 ⟨xw, zw, uw, vw, hfw', hLw'⟩
    rw [isOptimalChanceConstrainedOCP_def, isOptimalPathFollowingOCP_iff_augmented] at hopt
    exact ⟨augmentedTraj xo zo, augmentedInput uo vo, hopt⟩
  obtain ⟨xz_seq, uv_seq, hseq, hopt_seq⟩ :=
    Dynamics.sampledDataMPC_recursiveFeasibility hTs hTsT hterm hfeas₀_aug h_att_aug
  let x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx) := fun k τ ↦ (xz_seq k τ).ofLp.1
  let z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz) := fun k τ ↦ (xz_seq k τ).ofLp.2
  let u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu) := fun k τ ↦ (uv_seq k τ).1
  let v_seq : ℕ → ℝ → ℝ := fun k τ ↦ (uv_seq k τ).2
  have hxz_eq : ∀ k, augmentedTraj (x_seq k) (z_seq k) = xz_seq k := fun k ↦ by
    funext τ; rw [augmentedTraj_apply]
  have huv_eq : ∀ k, augmentedInput (u_seq k) (v_seq k) = uv_seq k := fun k ↦ by
    funext τ; rw [augmentedInput_apply]
  refine ⟨x_seq, z_seq, u_seq, v_seq, ?_, fun k ↦ ?_⟩
  · rw [isChanceConstrainedMPCLoop_def, isPathFollowingMPCLoop_iff_augmented]
    simpa only [funext hxz_eq, funext huv_eq] using hseq
  · rw [isOptimalChanceConstrainedOCP_def, isOptimalPathFollowingOCP_iff_augmented,
      hxz_eq k, huv_eq k]
    exact hopt_seq k

/-- Closed-loop safety and convergence guarantee for output chance-constrained receding-horizon
control: along any `IsChanceConstrainedMPCLoop` rollout under standing plant/GP regularity,
class-`𝒦_∞` stage-cost coercivity, Pontryagin box tightening `Y_tilde`, and
`HasGPApproximationErrorBound`, the spliced closed-loop trajectory satisfies hard state/input and
tightened-mean constraints, probabilistic true-output safety `1 - ny * (1 - ε)` at all `t ≥ 0`,
and asymptotic convergence of `meanPathFollowingError` to `0` and `l (z_cl t)` to `pathEndParam`.
-/
theorem chanceConstrainedMPC_safety_and_convergence {P : Measure Ω} [IsProbabilityMeasure P]
    {h_true : EuclideanSpace ℝ (Fin nx) → Ω → EuclideanSpace ℝ (Fin ny)}
    {Y_set : Set (EuclideanSpace ℝ (Fin ny))}
    {Ts T ε : ℝ} {b : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ} {B : Fin ny → ℝ} {α₁ : ℝ → ℝ}
    (hTs : 0 < Ts) (hTsT : Ts ≤ T)
    (hsets : IsClosedOutputCompactInput X_set Y_set U_set)
    (hZ_comp : IsCompact Z_set) (hV_comp : IsCompact V_set)
    (hf_reg : IsRegularStateDynamics f X_set U_set)
    (hg_cont : ContinuousOn (Function.uncurry g) (Z_set ×ˢ V_set))
    (hr_cont : ContinuousOn r_pf pathParamInterval)
    (hl_cont : ContinuousOn l Z_set)
    (hh_fp : ContDiffOn ℝ 1 h_fp X_set)
    (hm_diff : ∀ j : Fin ny, ContDiffOn ℝ 1 (m j) X_set)
    (hκ_diff : ∀ (j : Fin ny) (i : Fin nD), ContDiffOn ℝ 1 (fun x ↦ κ j (xs i) x) X_set)
    (hα₁ : ODE.IsClassKInf α₁)
    (hcoerc : ∀ e θ u v,
      α₁ ‖WithLp.toLp 2 (e, θ - pathEndParam)‖ ≤ L_pf e θ u v)
    (hE_nonneg : ∀ xz ∈ F_pf, 0 ≤ E_pf xz.ofLp.1 xz.ofLp.2)
    (hadm : IsAdmissibleTightenedOutputSet X_set Y_tilde
      (hybridGPMean h_fp m κ xs σ F_hat) r_pf)
    (hY_tilde : Y_tilde = tightenedOutputSet Y_set (boxUncertaintySet B))
    (herr : HasGPApproximationErrorBound P h_true (hybridGPMean h_fp m κ xs σ F_hat) X_set ε b)
    (hbB : ∀ x ∈ X_set, ∀ j : Fin ny, b j x ≤ B j)
    (hmeas : ∀ x ∈ X_set, ∀ j : Fin ny, Measurable (fun ω ↦ h_true x ω j))
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    {x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx)} {z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)}
    {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)} {v_seq : ℕ → ℝ → ℝ}
    (hloop : IsChanceConstrainedMPCLoop f g r_pf l h_fp m κ xs σ F_hat L_pf E_pf
      X_set U_set Y_tilde Z_set V_set pathParamInterval F_pf
      Ts T x₀ z₀ x_seq z_seq u_seq v_seq) :
    let x_cl := Dynamics.sampledDataState Ts x_seq
    let z_cl := Dynamics.sampledDataState Ts z_seq
    let u_cl := Dynamics.sampledDataControl Ts u_seq
    let v_cl := Dynamics.sampledDataControl Ts v_seq
    IsGlobalSystemTrajectory f x₀ x_cl u_cl ∧
      (∀ b_t ≥ (0 : ℝ), Dynamics.IsACTrajectoryOn g 0 b_t z₀ z_cl v_cl) ∧
      (∀ t ≥ 0, x_cl t ∈ X_set ∧ u_cl t ∈ U_set ∧
        hybridGPMean h_fp m κ xs σ F_hat (x_cl t) ∈ Y_tilde ∧
        z_cl t ∈ Z_set ∧ v_cl t ∈ V_set ∧ l (z_cl t) ∈ pathParamInterval) ∧
      (∀ t ≥ 0, 1 - (ny : ℝ) * (1 - ε) ≤ P.real {ω | h_true (x_cl t) ω ∈ Y_set}) ∧
      Tendsto (fun t ↦ meanPathFollowingError r_pf l h_fp m κ xs σ F_hat (x_cl t) (z_cl t))
        atTop (𝓝 0) ∧
      Tendsto (fun t ↦ l (z_cl t)) atTop (𝓝 pathEndParam) ∧
      Tendsto
        (fun t ↦ Metric.infDist (hybridGPMean h_fp m κ xs σ F_hat (x_cl t))
          (referencePathSet r_pf))
        atTop (𝓝 0) := by
  dsimp only
  let h_mean := hybridGPMean h_fp m κ xs σ F_hat
  let X_aug := augmentedConstraintSet X_set Y_tilde Z_set pathParamInterval h_mean l
  have hseq : Dynamics.IsSampledDataMPCSequence (augmentedDynamics f g)
      (augmentedStageCost r_pf l h_mean L_pf) (augmentedTerminalCost E_pf)
      X_aug (U_set ×ˢ V_set) F_pf Ts T (WithLp.toLp 2 (x₀, z₀))
      (fun k ↦ augmentedTraj (x_seq k) (z_seq k))
      (fun k ↦ augmentedInput (u_seq k) (v_seq k)) := by
    rw [← isPathFollowingMPCLoop_iff_augmented, ← isChanceConstrainedMPCLoop_def]
    exact hloop
  have hAC_aug : ∀ b_t ≥ (0 : ℝ),
      Dynamics.IsACTrajectoryOn (augmentedDynamics f g) 0 b_t (WithLp.toLp 2 (x₀, z₀))
        (augmentedTraj (Dynamics.sampledDataState Ts x_seq)
          (Dynamics.sampledDataState Ts z_seq))
        (augmentedInput (Dynamics.sampledDataControl Ts u_seq)
          (Dynamics.sampledDataControl Ts v_seq)) := fun b_t hb ↦ by
    rw [← sampledDataState_augmentedTraj, ← sampledDataControl_augmentedInput]
    exact Dynamics.sampledDataMPC_isACTrajectoryOn hTs hTsT hseq hb
  have htraj_x : IsGlobalSystemTrajectory f x₀
      (Dynamics.sampledDataState Ts x_seq) (Dynamics.sampledDataControl Ts u_seq) :=
    isGlobalSystemTrajectory_iff.mpr fun b_t hb ↦
      ((isACTrajectoryOn_augmentedDynamics_iff f g 0 b_t x₀ z₀ _ _ _ _).mp (hAC_aug b_t hb)).1
  have htraj_z : ∀ b_t ≥ (0 : ℝ), Dynamics.IsACTrajectoryOn g 0 b_t z₀
      (Dynamics.sampledDataState Ts z_seq) (Dynamics.sampledDataControl Ts v_seq) := fun b_t hb ↦
    ((isACTrajectoryOn_augmentedDynamics_iff f g 0 b_t x₀ z₀ _ _ _ _).mp (hAC_aug b_t hb)).2
  have hmem_all : ∀ t ≥ 0,
      Dynamics.sampledDataState Ts x_seq t ∈ X_set ∧
      Dynamics.sampledDataControl Ts u_seq t ∈ U_set ∧
      h_mean (Dynamics.sampledDataState Ts x_seq t) ∈ Y_tilde ∧
      Dynamics.sampledDataState Ts z_seq t ∈ Z_set ∧
      Dynamics.sampledDataControl Ts v_seq t ∈ V_set ∧
      l (Dynamics.sampledDataState Ts z_seq t) ∈ pathParamInterval := fun t ht ↦ by
    have hm := Dynamics.sampledDataMPC_mem_constraints hTs hTsT hseq ht
    simp only [X_aug, sampledDataState_augmentedTraj, sampledDataControl_augmentedInput,
      mem_augmentedConstraintSet_iff, mem_prod, augmentedTraj_apply, augmentedInput_apply] at hm
    exact ⟨hm.1.1, hm.2.1, hm.1.2.1, hm.1.2.2.1, hm.2.2, hm.1.2.2.2⟩
  have hprob : ∀ t ≥ 0,
      1 - (ny : ℝ) * (1 - ε) ≤
        P.real {ω | h_true (Dynamics.sampledDataState Ts x_seq t) ω ∈ Y_set} := fun t ht ↦ by
    have hm := hmem_all t ht
    have hYt : h_mean (Dynamics.sampledDataState Ts x_seq t) ∈
        tightenedOutputSet Y_set (boxUncertaintySet B) := by
      rw [← hY_tilde]; exact hm.2.2.1
    exact chanceConstraint_of_tightenedOutputSet herr hm.1 (hmeas _ hm.1) (hbB _ hm.1) hYt
  have hh_mean_cont : ContinuousOn h_mean X_set :=
    (contDiffOn_hybridGPMean_of_crossCov σ F_hat hh_fp hm_diff hκ_diff).continuousOn
  have hsets_iff := isClosedOutputCompactInput_iff.mp hsets
  have hadm_iff := isAdmissibleTightenedOutputSet_iff.mp hadm
  have hX_aug_closed : IsClosed X_aug :=
    isClosed_augmentedConstraintSet hsets_iff.1 hadm_iff.1 hZ_comp.isClosed
      isClosed_pathParamInterval hh_mean_cont hl_cont
  have hX_aug_comp : IsCompact X_aug := by
    let equiv := WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))
    refine IsCompact.of_isClosed_subset
      ((herr.isCompact.prod hZ_comp).image equiv.symm.continuous) hX_aug_closed fun xz hxz ↦ ?_
    rw [mem_augmentedConstraintSet_iff] at hxz
    exact ⟨(xz.ofLp.1, xz.ofLp.2), ⟨hxz.1, hxz.2.2.1⟩, rfl⟩
  have hf_cont : ContinuousOn (Function.uncurry f) (X_set ×ˢ U_set) :=
    (isRegularStateDynamics_iff.mp hf_reg).1.continuousOn
  have hf_aug_cont : ContinuousOn (Function.uncurry (augmentedDynamics f g))
      (X_aug ×ˢ (U_set ×ˢ V_set)) := by
    let equiv := WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))
    have hc1 : ContinuousOn
        (fun p : WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) ×
          (EuclideanSpace ℝ (Fin nu) × ℝ) ↦ Function.uncurry f (p.1.ofLp.1, p.2.1))
        (X_aug ×ˢ (U_set ×ˢ V_set)) :=
      hf_cont.comp (((continuous_fst.comp (equiv.continuous.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_snd)).continuousOn)
        fun p hp ↦ ⟨(mem_augmentedConstraintSet_iff.mp hp.1).1, hp.2.1⟩
    have hc2 : ContinuousOn
        (fun p : WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) ×
          (EuclideanSpace ℝ (Fin nu) × ℝ) ↦ Function.uncurry g (p.1.ofLp.2, p.2.2))
        (X_aug ×ˢ (U_set ×ˢ V_set)) :=
      hg_cont.comp (((continuous_snd.comp (equiv.continuous.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd)).continuousOn)
        fun p hp ↦ ⟨(mem_augmentedConstraintSet_iff.mp hp.1).2.2.1, hp.2.2⟩
    have hfg_eq : Function.uncurry (augmentedDynamics f g) =
        fun p ↦ equiv.symm (Function.uncurry f (p.1.ofLp.1, p.2.1),
          Function.uncurry g (p.1.ofLp.2, p.2.2)) := by
      funext ⟨xz, uv⟩; simp [equiv]
    rw [hfg_eq]
    exact equiv.symm.continuous.comp_continuousOn (hc1.prodMk hc2)
  let φ : WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) →
      WithLp 2 (EuclideanSpace ℝ (Fin ny) × ℝ) :=
    fun xz ↦ WithLp.toLp 2
      (meanPathFollowingError r_pf l h_fp m κ xs σ F_hat xz.ofLp.1 xz.ofLp.2,
        l xz.ofLp.2 - pathEndParam)
  have hφ_cont : ContinuousOn φ X_aug := by
    let equiv_xz := WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))
    let equiv_out := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin ny)) ℝ
    have hl_on : ContinuousOn (fun xz : WithLp 2
        (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) ↦ l xz.ofLp.2) X_aug :=
      hl_cont.comp (continuous_snd.comp equiv_xz.continuous).continuousOn
        fun xz hxz ↦ (mem_augmentedConstraintSet_iff.mp hxz).2.2.1
    have hr_on : ContinuousOn (fun xz : WithLp 2
        (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) ↦ r_pf (l xz.ofLp.2)) X_aug :=
      hr_cont.comp hl_on fun xz hxz ↦ (mem_augmentedConstraintSet_iff.mp hxz).2.2.2
    have hh_on : ContinuousOn (fun xz : WithLp 2
        (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) ↦ h_mean xz.ofLp.1) X_aug :=
      hh_mean_cont.comp (continuous_fst.comp equiv_xz.continuous).continuousOn
        fun xz hxz ↦ (mem_augmentedConstraintSet_iff.mp hxz).1
    have hφ_eq : φ = fun xz ↦ equiv_out.symm
        (r_pf (l xz.ofLp.2) - h_mean xz.ofLp.1, l xz.ofLp.2 - pathEndParam) := by
      funext xz; simp [φ, equiv_out, h_mean]
    rw [hφ_eq]
    exact equiv_out.symm.continuous.comp_continuousOn
      ((hr_on.sub hh_on).prodMk (hl_on.sub continuousOn_const))
  have hφ_lim : Tendsto
      (fun t ↦ φ (Dynamics.sampledDataState Ts
        (fun k ↦ augmentedTraj (x_seq k) (z_seq k)) t)) atTop (𝓝 0) :=
    Dynamics.sampledDataMPC_tendsto_output_zero_of_isCompact hTs hTsT hseq
      (fun xz hxz ↦ by simpa only [augmentedTerminalCost_apply] using hE_nonneg xz hxz)
      hX_aug_comp (hsets_iff.2.2.prod hV_comp) hf_aug_cont hφ_cont hα₁ (fun xz _ uv _ ↦ by
        simpa [φ, augmentedStageCost_apply, meanPathFollowingError_apply] using
          hcoerc (r_pf (l xz.ofLp.2) - h_mean xz.ofLp.1) (l xz.ofLp.2) uv.1 uv.2)
  rw [sampledDataState_augmentedTraj] at hφ_lim
  let equiv_out := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin ny)) ℝ
  have herr_lim : Tendsto
      (fun t ↦ meanPathFollowingError r_pf l h_fp m κ xs σ F_hat
        (Dynamics.sampledDataState Ts x_seq t) (Dynamics.sampledDataState Ts z_seq t))
      atTop (𝓝 0) := by
    have h1 := ((continuous_fst.comp equiv_out.continuous).tendsto 0).comp hφ_lim
    simpa only [Function.comp_def, equiv_out, WithLp.prodContinuousLinearEquiv_apply, φ,
      augmentedTraj_apply, WithLp.ofLp_zero, Prod.fst_zero] using h1
  have hθ_sub_lim : Tendsto
      (fun t ↦ l (Dynamics.sampledDataState Ts z_seq t) - pathEndParam) atTop (𝓝 0) := by
    have h2 := ((continuous_snd.comp equiv_out.continuous).tendsto 0).comp hφ_lim
    simpa only [Function.comp_def, equiv_out, WithLp.prodContinuousLinearEquiv_apply, φ,
      augmentedTraj_apply, WithLp.ofLp_zero, Prod.snd_zero] using h2
  have hθ_lim : Tendsto
      (fun t ↦ l (Dynamics.sampledDataState Ts z_seq t)) atTop (𝓝 pathEndParam) := by
    simpa only [sub_add_cancel, zero_add] using
      hθ_sub_lim.add (tendsto_const_nhds (x := pathEndParam))
  have hdist_lim : Tendsto
      (fun t ↦ Metric.infDist (h_mean (Dynamics.sampledDataState Ts x_seq t))
        (referencePathSet r_pf)) atTop (𝓝 0) := by
    refine tendsto_infDist_referencePathSet_zero
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hmem_all t ht).2.2.2.2.2) ?_
    rw [← tendsto_pathFollowingError_zero_iff]
    simpa only [meanPathFollowingError_def] using herr_lim
  exact ⟨htraj_x, htraj_z, hmem_all, hprob, herr_lim, hθ_lim, hdist_lim⟩

end ClosedLoopGuarantees

/-! ### 4. Concrete initial-infeasibility counterexample under standing assumptions -/

private lemma isRegularStateDynamics_integrator (n : ℕ)
    (X_set U_set : Set (EuclideanSpace ℝ (Fin n))) :
    IsRegularStateDynamics (fun _ u ↦ u) X_set U_set := by
  rw [isRegularStateDynamics_iff]
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have hsnd_eq : Function.uncurry (fun (_ : EuclideanSpace ℝ (Fin n)) u ↦ u) = sndL := rfl
  have hlip : LocallyLipschitzOn (X_set ×ˢ U_set) sndL :=
    (sndL.contDiff.contDiffOn.locallyLipschitzOn convex_univ).mono (subset_univ _)
  refine ⟨by rw [hsnd_eq]; exact sndL.contDiff.contDiffOn,
    by rwa [hsnd_eq], fun b hb x₀ _ u hu _ ↦ ⟨?_, ?_⟩⟩
  · let u_ext : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ u (max 0 (min τ b))
    have hu_ext : Continuous u_ext :=
      hu.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
        fun τ ↦ ⟨le_max_left _ _, max_le hb (min_le_right _ _)⟩
    let x : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ x₀ + ∫ s in (0 : ℝ)..τ, u_ext s
    have hderiv_all : ∀ τ : ℝ, HasDerivAt x (u_ext τ) τ := fun τ ↦
      (intervalIntegral.integral_hasDerivAt_right (hu_ext.intervalIntegrable 0 τ)
        (hu_ext.stronglyMeasurableAtFilter volume (𝓝 τ)) hu_ext.continuousAt).const_add x₀
    have hcont : Continuous x :=
      continuous_iff_continuousAt.mpr fun τ ↦ (hderiv_all τ).continuousAt
    refine ⟨x, Dynamics.IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅)
      (by simp [x]) hcont.continuousOn countable_empty (fun τ hτ ↦ ?_)
      (hu.intervalIntegrable_of_Icc hb)⟩
    rw [min_eq_left hb, max_eq_right hb, sdiff_empty] at hτ
    have hclamp : max 0 (min τ b) = τ := by
      rw [min_eq_left hτ.2.le, max_eq_right hτ.1.le]
    simpa only [u_ext, hclamp] using hderiv_all τ
  · intro x₁ x₂ hx₁ hx₂ c hc
    have hx₁c := hx₁.mono_Icc le_rfl hc.1 hc.2
    have hx₂c := hx₂.mono_Icc le_rfl hc.1 hc.2
    have hac_diff : AbsolutelyContinuousOnInterval (x₁ - x₂) 0 c := by
      have hac1 := hx₁c.absolutelyContinuousOnInterval
      have hac2 := hx₂c.absolutelyContinuousOnInterval
      rw [absolutelyContinuousOnInterval_iff] at hac1 hac2 ⊢
      intro ε hε
      obtain ⟨δ₁, hδ₁, hE₁⟩ := hac1 (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, hE₂⟩ := hac2 (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hEd hsum ↦ ?_⟩
      have hle : ∑ i ∈ Finset.range E.1,
          dist (x₁ (E.2 i).1 - x₂ (E.2 i).1) (x₁ (E.2 i).2 - x₂ (E.2 i).2) ≤
          (∑ i ∈ Finset.range E.1, dist (x₁ (E.2 i).1) (x₁ (E.2 i).2)) +
            ∑ i ∈ Finset.range E.1, dist (x₂ (E.2 i).1) (x₂ (E.2 i).2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ dist_sub_sub_le _ _ _ _
      simp only [Pi.sub_apply]
      linarith [hE₁ E hEd (hsum.trans_le (min_le_left _ _)),
        hE₂ E hEd (hsum.trans_le (min_le_right _ _))]
    have hzero : Dynamics.IsACTrajectoryOn (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin n)))
        0 c 0 (x₁ - x₂) u := by
      rw [Dynamics.isACTrajectoryOn_iff]
      refine ⟨by simp [hx₁.init, hx₂.init], hac_diff, intervalIntegrable_const, ?_⟩
      filter_upwards [hx₁c.ae_hasDerivAt, hx₂c.ae_hasDerivAt] with τ hd₁ hd₂ hmem
      simpa only [sub_self] using (hd₁ hmem).sub (hd₂ hmem)
    have hnorm := hzero.norm_sub_le_integral_norm hc.1
    simp only [Pi.sub_apply, sub_zero, norm_zero, intervalIntegral.integral_zero] at hnorm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- Genuine scalar controllable-plant and hybrid Gaussian process counterexample showing that
tightened output admissibility (`IsAdmissibleTightenedOutputSet`), terminal control-Lyapunov
invariance, class-`𝒦_∞` stage-cost coercivity, and `HasGPApproximationErrorBound` do not suffice
for initial feasibility of `IsFeasibleChanceConstrainedOCP` at an untightened-admissible initial
state `x₀ ∈ X_set` with `h_mean x₀ ∈ Y_set \ Y_tilde`. -/
theorem exists_admissibleTightened_not_initiallyFeasible :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ u ↦ u
    let g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ v ↦ v • e₀
    let r_pf : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let l : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z 0
    let h_fp : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let m : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let κ : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ ↦ squaredExpKernel 1 1
    let xs : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let F_hat : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let h_mean := hybridGPMean h_fp m κ xs σ F_hat
    let X_set : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall e₀ 1
    let U_set : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
    let Y_set : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let B : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let Y_tilde : Set (EuclideanSpace ℝ (Fin 1)) := tightenedOutputSet Y_set (boxUncertaintySet B)
    let Z_set : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let V_set : Set ℝ := Icc 0 1
    let F_pf : Set (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
      {WithLp.toLp 2 (0, 0)}
    let L_pf : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun e θ u v ↦ ‖e‖ ^ 2 + (θ - pathEndParam) ^ 2 + ‖u‖ ^ 2 + v ^ 2
    let E_pf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let P : Measure ℝ := gaussianReal 0 ⟨(1 / 8 : ℝ) ^ 2, sq_nonneg _⟩
    let h_true : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x ω ↦ x + ω • e₀
    let ε : ℝ := TauCeti.Real.erf (Real.sqrt 2)
    IsClosedOutputCompactInput X_set Y_set U_set ∧
      IsRegularStateDynamics f X_set U_set ∧
      IsRegularOutputMap h_mean X_set ∧
      ODE.IsClassKInf (fun r : ℝ ↦ r ^ 2) ∧
      (∀ e θ u v, ‖WithLp.toLp 2 (e, θ - pathEndParam)‖ ^ 2 ≤ L_pf e θ u v) ∧
      Dynamics.IsTerminalCLFPair (augmentedDynamics f g)
        (augmentedStageCost r_pf l h_mean L_pf) (augmentedTerminalCost E_pf)
        (augmentedConstraintSet X_set Y_tilde Z_set pathParamInterval h_mean l)
        (U_set ×ˢ V_set) F_pf (1 / 2) ∧
      ContDiff ℝ 1 h_fp ∧ (∀ j, ContDiff ℝ 1 (m j)) ∧
      (∀ j, ContDiff ℝ 1 (Function.uncurry (κ j))) ∧
      ε ∈ Ioo 0 1 ∧
      HasGPApproximationErrorBound P h_true h_mean X_set ε (fun _ _ ↦ 1 / 2) ∧
      IsAdmissibleTightenedOutputSet X_set Y_tilde h_mean r_pf ∧
      (∃ x z u v, IsFeasibleChanceConstrainedOCP f g l h_fp m κ xs σ F_hat
        X_set U_set Y_tilde Z_set V_set pathParamInterval F_pf 1 0 0 x z u v) ∧
      e₀ ∈ X_set ∧ h_mean e₀ ∈ Y_set ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ Z_set ∧
      ¬ ∃ x z u v, IsFeasibleChanceConstrainedOCP f g l h_fp m κ xs σ F_hat
        X_set U_set Y_tilde Z_set V_set pathParamInterval F_pf 1 e₀ 0 x z u v := by
  intro e₀ f g r_pf l h_fp m κ xs σ F_hat h_mean X_set U_set Y_set B Y_tilde Z_set V_set F_pf
    L_pf E_pf P h_true ε
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hh_mean_eq : h_mean = id := by
    funext x; ext j
    fin_cases j
    simp [h_mean, h_fp, m, xs, F_hat, gpPosteriorMean_apply, gpResidualTargets_def]
  have h0_mem_X : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X_set := by
    simp [X_set, dist_zero_left, he₀_norm]
  have hnorm_fin1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    rw [PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  have h0_mem_Ytilde : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Y_tilde := by
    rw [mem_tightenedOutputSet_iff]
    intro r hr
    rw [mem_boxUncertaintySet_iff] at hr
    simp only [Y_set, zero_add, Metric.mem_closedBall, dist_zero_right, hnorm_fin1]
    exact (hr 0).trans (by norm_num [B])
  have hAC_f0 : ∀ T_h : ℝ, Dynamics.IsACTrajectoryOn f 0 T_h 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
    fun T_h ↦ Dynamics.IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅) rfl
      continuousOn_const countable_empty
      (fun _ _ ↦ by simpa [f] using hasDerivAt_const _ (0 : EuclideanSpace ℝ (Fin 1)))
      intervalIntegrable_const
  have hAC_g0 : ∀ T_h : ℝ, Dynamics.IsACTrajectoryOn g 0 T_h 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
    fun T_h ↦ Dynamics.IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅) rfl
      continuousOn_const countable_empty
      (fun _ _ ↦ by simpa [g] using hasDerivAt_const _ (0 : EuclideanSpace ℝ (Fin 1)))
      intervalIntegrable_const
  refine ⟨isClosedOutputCompactInput_iff.mpr
      ⟨Metric.isClosed_closedBall, Metric.isClosed_closedBall, isCompact_closedBall 0 2⟩,
    isRegularStateDynamics_integrator 1 X_set U_set,
    by rw [hh_mean_eq]; exact isRegularOutputMap_of_contDiff X_set contDiff_id,
    ODE.isClassKInf_pow (by decide), ?_, ?_, contDiff_id, fun _ ↦ contDiff_const,
    fun _ ↦ contDiff_squaredExpKernel 1 1 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e θ u v
    have hsq : ‖WithLp.toLp 2 (e, θ - pathEndParam)‖ ^ 2 = ‖e‖ ^ 2 + (θ - pathEndParam) ^ 2 := by
      rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]
    dsimp [L_pf]
    nlinarith [sq_nonneg ‖u‖, sq_nonneg v]
  · rw [Dynamics.isTerminalCLFPair_iff]
    have hE_zero : augmentedTerminalCost E_pf = fun _ ↦ (0 : ℝ) := by
      funext xz; simp [augmentedTerminalCost_apply, E_pf]
    refine ⟨by rw [hE_zero]; exact contDiff_const, fun xz _ ↦ by simp [E_pf], ?_, ?_⟩
    · rintro _ ⟨rfl⟩
      rw [mem_augmentedConstraintSet_iff]
      refine ⟨h0_mem_X, by simpa [hh_mean_eq] using h0_mem_Ytilde, by simp [Z_set], ?_⟩
      simp [l, mem_pathParamInterval_iff]
    · rintro _ ⟨rfl⟩
      refine ⟨augmentedTraj (fun _ ↦ 0) (fun _ ↦ 0), augmentedInput (fun _ ↦ 0) (fun _ ↦ 0),
        (isACTrajectoryOn_augmentedDynamics_iff f g 0 (1 / 2) 0 0 _ _ _ _).mpr
          ⟨hAC_f0 (1 / 2), hAC_g0 (1 / 2)⟩,
        fun _ _ ↦ ⟨by simp [F_pf, augmentedTraj_apply],
          by simp [U_set, augmentedInput_apply], by simp [V_set, augmentedInput_apply]⟩,
        by simp only [augmentedStageCost_apply, augmentedTraj_apply, augmentedInput_apply,
             hh_mean_eq, r_pf, l, L_pf]
           exact intervalIntegrable_const, ?_⟩
      filter_upwards with τ _
      rw [hE_zero]
      simp [augmentedStageCost_apply, hh_mean_eq, r_pf, l, L_pf]
  · exact ⟨TauCeti.Real.erf_pos (Real.sqrt_pos.mpr zero_lt_two), TauCeti.Real.erf_lt_one _⟩
  · rw [hasGPApproximationErrorBound_iff]
    refine ⟨isCompact_closedBall e₀ 1, fun x _ j ↦ ?_⟩
    have hj0 : j = 0 := Subsingleton.elim j 0
    rw [hj0]
    have hev : {ω : ℝ | (1 / 2 : ℝ) < |h_true x ω 0 - h_mean x 0|} = (Icc (-1 / 2) (1 / 2))ᶜ := by
      ext ω
      have hdiff : h_true x ω 0 - h_mean x 0 = ω := by
        simp [h_true, hh_mean_eq, e₀]
      rw [mem_ofPred_eq, hdiff, mem_compl_iff, mem_Icc]
      constructor
      · intro h ⟨h1, h2⟩
        exact h.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)
      · intro h
        by_contra hle
        push Not at hle
        have habs := abs_le.mp hle
        exact h ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have _ : IsProbabilityMeasure P := instIsProbabilityMeasureGaussianReal 0 _
    rw [hev, probReal_compl_eq_one_sub measurableSet_Icc]
    have h4 : (-1 / 2 : ℝ) = 0 - 4 * (1 / 8) := by norm_num
    have h4' : (1 / 2 : ℝ) = 0 + 4 * (1 / 8) := by norm_num
    rw [h4, h4', gaussianReal_real_Icc_centered_eq_erf 0 (by norm_num) (by norm_num)]
    have hlt_arg : Real.sqrt 2 < 4 / Real.sqrt 2 := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two), Real.mul_self_sqrt zero_le_two]
      norm_num
    have herf_lt := TauCeti.Real.strictMono_erf hlt_arg
    dsimp [ε]
    linarith
  · rw [isAdmissibleTightenedOutputSet_iff]
    refine ⟨isClosed_tightenedOutputSet _ Metric.isClosed_closedBall,
      ⟨0, h0_mem_X, by simpa [hh_mean_eq] using h0_mem_Ytilde⟩, ?_⟩
    intro y hy
    rw [mem_referencePathSet_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact ⟨0, ⟨h0_mem_X, by simpa [hh_mean_eq] using h0_mem_Ytilde⟩, by simp [hh_mean_eq, r_pf]⟩
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, ?_⟩
    rw [isFeasibleChanceConstrainedOCP_iff,
      show hybridGPMean h_fp m κ xs σ F_hat = h_mean from rfl, hh_mean_eq]
    exact ⟨hAC_f0 1, hAC_g0 1,
      fun _ _ ↦ ⟨h0_mem_X, by simp [U_set], h0_mem_Ytilde⟩,
      fun _ _ ↦ ⟨by simp [Z_set], by simp [V_set], by simp [l, mem_pathParamInterval_iff]⟩, rfl⟩
  · simp [X_set]
  · simp [hh_mean_eq, Y_set, he₀_norm]
  · simp [Z_set]
  · rintro ⟨x, z, u, v, hfeas⟩
    rw [isFeasibleChanceConstrainedOCP_iff] at hfeas
    have hx0 : x 0 = e₀ := hfeas.1.init
    have hmem0 := (hfeas.2.2.1 0 ⟨le_rfl, zero_le_one⟩).2.2
    rw [hx0, show hybridGPMean h_fp m κ xs σ F_hat = h_mean from rfl, hh_mean_eq, id_eq,
      mem_tightenedOutputSet_iff] at hmem0
    have hr_mem : (1 / 2 : ℝ) • e₀ ∈ boxUncertaintySet B := by
      rw [mem_boxUncertaintySet_iff]
      intro j
      rw [Subsingleton.elim j 0]
      simp [e₀, B]
    have hsum := hmem0 ((1 / 2 : ℝ) • e₀) hr_mem
    have h32 : e₀ + (1 / 2 : ℝ) • e₀ = (3 / 2 : ℝ) • e₀ := by
      ext j; rw [Subsingleton.elim j 0]; simp [e₀]; norm_num
    rw [Metric.mem_closedBall, dist_zero_right, h32,
      norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hsum
    linarith

end ChanceConstrainedMPC

end Papers.arxiv_2303_04569
