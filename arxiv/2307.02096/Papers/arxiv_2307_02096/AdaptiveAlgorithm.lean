module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Nagar, Mario Fernández-Pendás,
   Jesús María Sanz-Serna, Elena Akhmatskaya, "Adaptive multi-stage integration schemes for
   Hamiltonian Monte Carlo", arXiv:2307.02096 (v1), https://arxiv.org/abs/2307.02096v1, DOI:
   https://doi.org/10.1016/j.jcp.2024.112800. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_02096/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2307_02096.GaussianAcceptance
public import Papers.arxiv_2307_02096.PalindromicHMC

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Adaptive Integration Approach for Statistics (s-AIA)

Formalization of Sections 4.1–4.2, Table 2, Figure 4 (`fig:saia`), Section 5.3, and Appendix B
(`alg:TUNE`) of Nagar, Fernández-Pendás, Sanz-Serna, and Akhmatskaya (*Adaptive multi-stage
integration schemes for Hamiltonian Monte Carlo*, `arXiv:2307.02096v1`):

1. **Resonance Safety Factors** (Table 2, Section 4.1): `resonanceSafetyFactor`, equivalence with
   $2 / (2 \sin(\pi / m))$, exact closed forms for $m = 2, 3, 4, 5, 6$, and strict ordering.
2. **Hessian Angular Frequencies & Popoviciu Bound** (Section 4.1): `angularFrequencies`,
   `highestFrequency`, `freqMean`, `freqStdDev`, and $\sigma < \tilde{\omega}$.
3. **Multivariate Gaussian Energy Error & Fitting Factors** (Section 4.1):
   `multivariateGaussianEnergyError`, exact algebraic inversion for $S_f$, isotropic reduction
   $S \tilde{\omega}$, paper and CLT-corrected fitting factors ($S_\omega, S$), piecewise
   nondimensionalizations, and small-$\sigma$ ratio convergence to $1$.
4. **Stability Intervals, s-AIA Workflow, Step-Size Tuning & Trajectory Length** (Section 4.1–4.2,
   Figure 4, Section 5.3, Appendix B): `stabilityLimitStd`, `stabilityLimitStdev`, `SAIABranch`,
   `selectSAIABranch`, `selectSAIAStabilityLimit`, `selectSAIANondimStep`, `tuneStepSizeUpdate`,
   and `meanTrajectorySteps` ($\bar{L} h = \tau D$).

## Axioms

Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

open Filter Finset Real
open scoped Topology

namespace Papers.arxiv_2307_02096

/-! ### Section 1: Resonance Safety Factors (Table 2, Section 4.1) -/

/-- Resonance safety factor $\mathrm{SF}(m) = 1 / \sin(\pi / m)$ (`Manuscript.tex:426-445`). -/
noncomputable def resonanceSafetyFactor (m : ℕ) : ℝ := 1 / Real.sin (Real.pi / m)
/-- Definitional unfolding of `resonanceSafetyFactor`. -/
theorem resonanceSafetyFactor_def (m : ℕ) :
    resonanceSafetyFactor m = 1 / Real.sin (Real.pi / m) := by rfl
/-- Pointwise evaluation of `resonanceSafetyFactor`. -/
@[simp, grind =] theorem resonanceSafetyFactor_apply (m : ℕ) :
    resonanceSafetyFactor m = 1 / Real.sin (Real.pi / m) := by rfl

/-- Equivalence $\mathrm{SF}(m) = 2 / (\omega \Delta t)$ at $\omega \Delta t = 2 \sin(\pi / m)$. -/
theorem resonanceSafetyFactor_eq_two_div (m : ℕ) :
    resonanceSafetyFactor m = 2 / (2 * Real.sin (Real.pi / m)) := by
  rw [resonanceSafetyFactor_def]; ring

/-- Order-$2$ resonance safety factor $\mathrm{SF}(2) = 1$ (Table 2). -/
theorem resonanceSafetyFactor_two : resonanceSafetyFactor 2 = 1 := by
  rw [resonanceSafetyFactor_def]; norm_num [Real.sin_pi_div_two]

/-- Order-$3$ resonance safety factor $\mathrm{SF}(3) = \frac{2}{3}\sqrt{3}$ (Table 2). -/
theorem resonanceSafetyFactor_three : resonanceSafetyFactor 3 = 2 * Real.sqrt 3 / 3 := by
  rw [resonanceSafetyFactor_def, show Real.pi / (3 : ℕ) = Real.pi / 3 by norm_num,
    Real.sin_pi_div_three]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]; linarith

/-- Order-$4$ resonance safety factor $\mathrm{SF}(4) = \sqrt{2}$ in AIA (Algorithm 1, Table 2). -/
theorem resonanceSafetyFactor_four : resonanceSafetyFactor 4 = Real.sqrt 2 := by
  rw [resonanceSafetyFactor_def, show Real.pi / (4 : ℕ) = Real.pi / 4 by norm_num,
    Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]; linarith

private lemma sin_pi_div_five_pos : 0 < Real.sin (Real.pi / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma sq_sin_pi_div_five :
    Real.sin (Real.pi / 5) ^ 2 = (10 - 2 * Real.sqrt 5) / 16 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Real.sin_sq, Real.cos_pi_div_five]; ring_nf; linarith

/-- Order-$5$ resonance safety factor $\mathrm{SF}(5) = \frac{\sqrt{5}\sqrt{10 + 2\sqrt{5}}}{5}$
used in MAIA (Table 2). -/
theorem resonanceSafetyFactor_five :
    resonanceSafetyFactor 5 = Real.sqrt 5 * Real.sqrt (10 + 2 * Real.sqrt 5) / 5 := by
  rw [resonanceSafetyFactor_def, show Real.pi / (5 : ℕ) = Real.pi / 5 by norm_num]
  set s := Real.sin (Real.pi / 5)
  set r := Real.sqrt 5 * Real.sqrt (10 + 2 * Real.sqrt 5) / 5
  have hs_pos : 0 < s := sin_pi_div_five_pos
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq10 : Real.sqrt (10 + 2 * Real.sqrt 5) ^ 2 = 10 + 2 * Real.sqrt 5 :=
    Real.sq_sqrt (by positivity)
  have hr_sq : r ^ 2 = (10 + 2 * Real.sqrt 5) / 5 := by
    dsimp [r]; rw [div_pow, mul_pow, hsq5, hsq10]; ring
  have hprod_sq : (s * r) ^ 2 = 1 ^ 2 := by
    rw [mul_pow, sq_sin_pi_div_five, hr_sq]
    have h1 : ((10 - 2 * Real.sqrt 5) / 16) * ((10 + 2 * Real.sqrt 5) / 5) =
        (100 - 4 * Real.sqrt 5 ^ 2) / 80 := by ring
    rw [h1, hsq5]; norm_num
  have hsr : s * r = 1 :=
    (sq_eq_sq₀ (mul_pos hs_pos hr_pos).le zero_le_one).mp hprod_sq
  exact (div_eq_iff hs_pos.ne').mpr (by linarith [mul_comm s r])

/-- Order-$6$ resonance safety factor $\mathrm{SF}(6) = 2$ (Table 2). -/
theorem resonanceSafetyFactor_six : resonanceSafetyFactor 6 = 2 := by
  rw [resonanceSafetyFactor_def, show Real.pi / (6 : ℕ) = Real.pi / 6 by norm_num,
    Real.sin_pi_div_six]; norm_num

/-- Strict ordering $1 = \mathrm{SF}(2) < \mathrm{SF}(3) < \mathrm{SF}(4) < \mathrm{SF}(5) <
\mathrm{SF}(6) = 2$ across Table 2. -/
theorem resonanceSafetyFactor_table_chain :
    resonanceSafetyFactor 2 < resonanceSafetyFactor 3 ∧
      resonanceSafetyFactor 3 < resonanceSafetyFactor 4 ∧
      resonanceSafetyFactor 4 < resonanceSafetyFactor 5 ∧
      resonanceSafetyFactor 5 < resonanceSafetyFactor 6 := by
  rw [resonanceSafetyFactor_two, resonanceSafetyFactor_three, resonanceSafetyFactor_four,
    resonanceSafetyFactor_five, resonanceSafetyFactor_six]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq10 : Real.sqrt (10 + 2 * Real.sqrt 5) ^ 2 = 10 + 2 * Real.sqrt 5 :=
    Real.sq_sqrt (by positivity)
  have h5_gt_2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_lt_3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos5 : 0 < Real.sqrt 5 * Real.sqrt (10 + 2 * Real.sqrt 5) / 5 := by positivity
  have hr5_sq : (Real.sqrt 5 * Real.sqrt (10 + 2 * Real.sqrt 5) / 5) ^ 2 =
      (10 + 2 * Real.sqrt 5) / 5 := by rw [div_pow, mul_pow, hsq5, hsq10]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlt : (1 : ℝ) ^ 2 < (2 * Real.sqrt 3 / 3) ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg 3]
  · have hlt : (2 * Real.sqrt 3 / 3) ^ 2 < Real.sqrt 2 ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  · have hlt : Real.sqrt 2 ^ 2 <
        (Real.sqrt 5 * Real.sqrt (10 + 2 * Real.sqrt 5) / 5) ^ 2 := by
      rw [hsq2, hr5_sq]; linarith
    nlinarith [Real.sqrt_nonneg 2]
  · have hlt : (Real.sqrt 5 * Real.sqrt (10 + 2 * Real.sqrt 5) / 5) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [hr5_sq]; linarith
    nlinarith

/-! ### Section 2: Angular Frequencies and Popoviciu Positivity Bound (Section 4.1) -/

/-- System angular frequencies $\omega_j = \sqrt{\lambda_j}$ (`Manuscript.tex:414-416`). -/
noncomputable def angularFrequencies {D : ℕ} (lam : Fin D → ℝ) : Fin D → ℝ :=
  fun j ↦ Real.sqrt (lam j)
/-- Definitional unfolding of `angularFrequencies`. -/
theorem angularFrequencies_def {D : ℕ} (lam : Fin D → ℝ) :
    angularFrequencies lam = fun j ↦ Real.sqrt (lam j) := by rfl
/-- Componentwise evaluation of `angularFrequencies`. -/
@[simp, grind =] theorem angularFrequencies_apply {D : ℕ} (lam : Fin D → ℝ) (j : Fin D) :
    angularFrequencies lam j = Real.sqrt (lam j) := by rfl

/-- Every angular frequency $\omega_j = \sqrt{\lambda_j}$ is nonnegative. -/
theorem angularFrequencies_nonneg {D : ℕ} (lam : Fin D → ℝ) (j : Fin D) :
    0 ≤ angularFrequencies lam j := Real.sqrt_nonneg _

/-- Highest angular frequency $\tilde{\omega} = \max_{1 \le j \le D} \omega_j$. -/
noncomputable def highestFrequency {D : ℕ} [NeZero D] (lam : Fin D → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (angularFrequencies lam)
/-- Definitional unfolding of `highestFrequency`. -/
theorem highestFrequency_def {D : ℕ} [NeZero D] (lam : Fin D → ℝ) :
    highestFrequency lam =
      Finset.univ.sup' Finset.univ_nonempty (angularFrequencies lam) := by rfl
/-- Pointwise evaluation of `highestFrequency`. -/
@[simp, grind =] theorem highestFrequency_apply {D : ℕ} [NeZero D] (lam : Fin D → ℝ) :
    highestFrequency lam =
      Finset.univ.sup' Finset.univ_nonempty (angularFrequencies lam) := by rfl

/-- Every angular frequency $\omega_j$ is bounded above by `highestFrequency lam`. -/
theorem angularFrequency_le_highestFrequency {D : ℕ} [NeZero D] (lam : Fin D → ℝ) (j : Fin D) :
    angularFrequencies lam j ≤ highestFrequency lam :=
  Finset.le_sup' (angularFrequencies lam) (Finset.mem_univ j)

/-- `highestFrequency lam` is nonnegative. -/
theorem highestFrequency_nonneg {D : ℕ} [NeZero D] (lam : Fin D → ℝ) :
    0 ≤ highestFrequency lam :=
  le_trans (angularFrequencies_nonneg lam ⟨0, Nat.pos_of_ne_zero (NeZero.ne D)⟩)
    (angularFrequency_le_highestFrequency lam _)

/-- `highestFrequency lam` is strictly positive whenever at least one eigenvalue is positive. -/
theorem highestFrequency_pos_of_exists_pos {D : ℕ} [NeZero D] (lam : Fin D → ℝ)
    (hpos : ∃ j : Fin D, 0 < lam j) : 0 < highestFrequency lam := by
  obtain ⟨j, hj⟩ := hpos
  exact lt_of_lt_of_le (Real.sqrt_pos.mpr hj) (angularFrequency_le_highestFrequency lam j)

/-- Empirical mean $\bar{\omega} = \frac{1}{D}\sum_{j=1}^D \omega_j$. -/
noncomputable def freqMean {D : ℕ} (ω : Fin D → ℝ) : ℝ := (∑ j : Fin D, ω j) / D
/-- Definitional unfolding of `freqMean`. -/
theorem freqMean_def {D : ℕ} (ω : Fin D → ℝ) : freqMean ω = (∑ j : Fin D, ω j) / D := by rfl
/-- Pointwise evaluation of `freqMean`. -/
@[simp, grind =] theorem freqMean_apply {D : ℕ} (ω : Fin D → ℝ) :
    freqMean ω = (∑ j : Fin D, ω j) / D := by rfl

/-- Empirical standard deviation
$\sigma = \sqrt{\frac{1}{D}\sum_{j=1}^D (\omega_j - \bar{\omega})^2}$ (`Manuscript.tex:530`). -/
noncomputable def freqStdDev {D : ℕ} (ω : Fin D → ℝ) : ℝ :=
  Real.sqrt ((∑ j : Fin D, (ω j - freqMean ω) ^ 2) / D)
/-- Definitional unfolding of `freqStdDev`. -/
theorem freqStdDev_def {D : ℕ} (ω : Fin D → ℝ) :
    freqStdDev ω = Real.sqrt ((∑ j : Fin D, (ω j - freqMean ω) ^ 2) / D) := by rfl
/-- Pointwise evaluation of `freqStdDev`. -/
@[simp, grind =] theorem freqStdDev_apply {D : ℕ} (ω : Fin D → ℝ) :
    freqStdDev ω = Real.sqrt ((∑ j : Fin D, (ω j - freqMean ω) ^ 2) / D) := by rfl

/-- `freqStdDev ω` is always nonnegative. -/
theorem freqStdDev_nonneg {D : ℕ} (ω : Fin D → ℝ) : 0 ≤ freqStdDev ω := Real.sqrt_nonneg _

/-- **Popoviciu strict positivity bound (`Manuscript.tex:533-552`)**: for any nonnegative
frequency vector $\omega \in \mathbb{R}_{\ge 0}^D$ ($D \ge 1$) with $\tilde{\omega} > 0$,
$\sigma < \tilde{\omega}$, guaranteeing $\tilde{\omega} - \sigma > 0$. -/
theorem freqStdDev_lt_sup_of_nonneg {D : ℕ} [NeZero D] (ω : Fin D → ℝ)
    (hnonneg : ∀ j : Fin D, 0 ≤ ω j)
    (hpos : 0 < Finset.univ.sup' Finset.univ_nonempty ω) :
    freqStdDev ω < Finset.univ.sup' Finset.univ_nonempty ω := by
  set M := Finset.univ.sup' Finset.univ_nonempty ω
  set μ := freqMean ω
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hle_M : ∀ j : Fin D, ω j ≤ M := fun j ↦ Finset.le_sup' ω (Finset.mem_univ j)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ω
  have hsum_pos : 0 < ∑ j : Fin D, ω j :=
    lt_of_lt_of_le (hj₀ ▸ hpos)
      (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ j₀))
  have hμ_pos : 0 < μ := div_pos hsum_pos hD_pos
  have hμ_le : μ ≤ M := by
    dsimp [μ]; rw [freqMean_def, div_le_iff₀ hD_pos]
    simpa [mul_comm] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hle_M j
  have hterm_le : ∀ j ∈ (Finset.univ : Finset (Fin D)), (ω j - μ) ^ 2 ≤ M ^ 2 := fun j _ ↦
    sq_le_sq' (by linarith [hnonneg j, hμ_le]) (by linarith [hle_M j, hμ_pos])
  have hterm_lt : (ω j₀ - μ) ^ 2 < M ^ 2 := by
    rw [← hj₀]
    have h1 : 0 ≤ M - μ := sub_nonneg.mpr hμ_le
    have h2 : M - μ < M := sub_lt_self M hμ_pos
    nlinarith
  have hsum_lt : ∑ j : Fin D, (ω j - μ) ^ 2 < ∑ _j : Fin D, M ^ 2 :=
    Finset.sum_lt_sum hterm_le ⟨j₀, Finset.mem_univ j₀, hterm_lt⟩
  have hvar_lt : (∑ j : Fin D, (ω j - μ) ^ 2) / D < M ^ 2 := by
    rw [div_lt_iff₀ hD_pos]; simpa [mul_comm] using hsum_lt
  rw [freqStdDev_def, ← Real.sqrt_sq hpos.le]
  exact Real.sqrt_lt_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hD_pos.le) hvar_lt

/-- When $\max_j \omega_j = 0$ and $\omega_j \ge 0$, every frequency vanishes and $\sigma = 0$. -/
theorem freqStdDev_eq_zero_of_sup_eq_zero {D : ℕ} [NeZero D] (ω : Fin D → ℝ)
    (hnonneg : ∀ j : Fin D, 0 ≤ ω j)
    (hzero : Finset.univ.sup' Finset.univ_nonempty ω = 0) : freqStdDev ω = 0 := by
  have hall : ∀ j : Fin D, ω j = 0 := fun j ↦
    le_antisymm (hzero ▸ Finset.le_sup' ω (Finset.mem_univ j)) (hnonneg j)
  simp [hall]

/-- Strict inequality $\sigma < \tilde{\omega}$ for Hessian angular frequencies whenever at
least one Hessian eigenvalue is positive. -/
theorem freqStdDev_lt_highestFrequency {D : ℕ} [NeZero D] (lam : Fin D → ℝ)
    (hpos : ∃ j : Fin D, 0 < lam j) :
    freqStdDev (angularFrequencies lam) < highestFrequency lam :=
  freqStdDev_lt_sup_of_nonneg (angularFrequencies lam) (angularFrequencies_nonneg lam)
    (highestFrequency_pos_of_exists_pos lam hpos)

/-- Positivity $\tilde{\omega} - \sigma > 0$ of the disperse-frequency scale factor. -/
theorem highestFrequency_sub_freqStdDev_pos {D : ℕ} [NeZero D] (lam : Fin D → ℝ)
    (hpos : ∃ j : Fin D, 0 < lam j) :
    0 < highestFrequency lam - freqStdDev (angularFrequencies lam) :=
  sub_pos.mpr (freqStdDev_lt_highestFrequency lam hpos)

/-! ### Section 3: Multivariate Gaussian Energy Error & Fitting Factors (Section 4.1) -/

/-- Multivariate Gaussian expected energy error
$\mathbb{E}^D_{\mathrm{VV}}[\Delta H] = \sum_{j=1}^D (S_f \omega_j \Delta t_{\mathrm{VV}})^6 / 32$
(`eq:MultivariateEnergyErrorExpectation`). -/
noncomputable def multivariateGaussianEnergyError (D : ℕ) (Sf dtVV : ℝ) (ω : Fin D → ℝ) : ℝ :=
  ∑ j : Fin D, (Sf * ω j * dtVV) ^ 6 / 32
/-- Definitional unfolding of `multivariateGaussianEnergyError`. -/
theorem multivariateGaussianEnergyError_def (D : ℕ) (Sf dtVV : ℝ) (ω : Fin D → ℝ) :
    multivariateGaussianEnergyError D Sf dtVV ω =
      ∑ j : Fin D, (Sf * ω j * dtVV) ^ 6 / 32 := by rfl
/-- Pointwise evaluation of `multivariateGaussianEnergyError`. -/
@[simp, grind =] theorem multivariateGaussianEnergyError_apply (D : ℕ) (Sf dtVV : ℝ)
    (ω : Fin D → ℝ) : multivariateGaussianEnergyError D Sf dtVV ω =
      ∑ j : Fin D, (Sf * ω j * dtVV) ^ 6 / 32 := by rfl

/-- `multivariateGaussianEnergyError` is nonnegative. -/
theorem multivariateGaussianEnergyError_nonneg (D : ℕ) (Sf dtVV : ℝ) (ω : Fin D → ℝ) :
    0 ≤ multivariateGaussianEnergyError D Sf dtVV ω := by
  rw [multivariateGaussianEnergyError_def]
  exact Finset.sum_nonneg fun j _ ↦
    div_nonneg (Even.pow_nonneg (by decide : Even 6) _) (by norm_num)

/-- Factorization $\mathbb{E}^D_{\mathrm{VV}}[\Delta H] =
\frac{(S_f \Delta t_{\mathrm{VV}})^6}{32} \sum_{j=1}^D \omega_j^6$. -/
theorem multivariateGaussianEnergyError_eq_mul_sum (D : ℕ) (Sf dtVV : ℝ) (ω : Fin D → ℝ) :
    multivariateGaussianEnergyError D Sf dtVV ω =
      (Sf * dtVV) ^ 6 * (∑ j : Fin D, ω j ^ 6) / 32 := by
  rw [multivariateGaussianEnergyError_def, ← Finset.sum_div, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma sixth_pow_eq_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 6 = y ↔ x = y ^ ((1 : ℝ) / 6) := by
  constructor
  · intro h; subst h
    have h6 : (6 : ℝ) = (6 : ℕ) := by norm_num
    rw [← Real.rpow_natCast x 6, ← Real.rpow_mul hx, h6]; norm_num
  · intro h
    rw [h, show (1 : ℝ) / 6 = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hy (by norm_num)

/-- **Exact algebraic inversion (`eq:FittingFactorFrequencies`, `Manuscript.tex:468`)**:
solving $\mathbb{E}^D_{\mathrm{VV}}[\Delta H] = E_{\Delta H}$ yields $S_f$. -/
theorem multivariateGaussianEnergyError_eq_iff {D : ℕ} {Sf dtVV E_dH : ℝ} {ω : Fin D → ℝ}
    (hSf : 0 ≤ Sf) (hdt : 0 < dtVV) (hω : 0 < ∑ j : Fin D, ω j ^ 6) (hE : 0 ≤ E_dH) :
    multivariateGaussianEnergyError D Sf dtVV ω = E_dH ↔
      Sf = (1 / dtVV) * (32 * E_dH / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6) := by
  rw [multivariateGaussianEnergyError_eq_mul_sum, div_eq_iff (by norm_num : (32 : ℝ) ≠ 0),
    (eq_div_iff hω.ne').symm, mul_comm E_dH 32,
    sixth_pow_eq_iff (mul_nonneg hSf hdt.le) (div_nonneg (by positivity) hω.le),
    (eq_div_iff hdt.ne').symm, one_div_mul_eq_div]

/-- Isotropic specialization of `multivariateGaussianEnergyError` when
$\omega_j = \tilde{\omega}$. -/
theorem multivariateGaussianEnergyError_const (D : ℕ) (Sf omegaTilde dtVV : ℝ) :
    multivariateGaussianEnergyError D Sf dtVV (fun _ ↦ omegaTilde) =
      (D : ℝ) * (Sf * omegaTilde * dtVV) ^ 6 / 32 := by
  rw [multivariateGaussianEnergyError_def]
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-- **Isotropic algebraic inversion (`eq:FittingFactor`–`eq:Somegatilde`,
`Manuscript.tex:474-478`)**: solving $\mathbb{E}^D_{\mathrm{VV}}[\Delta H] = E_{\Delta H}$
yields $S_f \tilde{\omega}$. -/
theorem multivariateGaussianEnergyError_const_eq_iff {D : ℕ} {Sf omegaTilde dtVV E_dH : ℝ}
    (hSf : 0 ≤ Sf) (hω : 0 < omegaTilde) (hdt : 0 < dtVV) (hD : 0 < D) (hE : 0 ≤ E_dH) :
    multivariateGaussianEnergyError D Sf dtVV (fun _ ↦ omegaTilde) = E_dH ↔
      Sf * omegaTilde = (1 / dtVV) * (32 * E_dH / D) ^ ((1 : ℝ) / 6) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [multivariateGaussianEnergyError_const, div_eq_iff (by norm_num : (32 : ℝ) ≠ 0),
    mul_comm (D : ℝ), (eq_div_iff hD_pos.ne').symm, mul_comm E_dH 32,
    sixth_pow_eq_iff (mul_nonneg (mul_nonneg hSf hω.le) hdt.le)
      (div_nonneg (by positivity) hD_pos.le),
    (eq_div_iff hdt.ne').symm, one_div_mul_eq_div]

/-- Frequency-aware fitting factor $S_\omega$ (`eq:FittingFactorsExplicit`). -/
noncomputable def fittingFactorOmega (D : ℕ) (dtVV ar : ℝ) (ω : Fin D → ℝ) : ℝ :=
  max 1 ((2 / dtVV) * (2 * Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6))
/-- Definitional unfolding of `fittingFactorOmega`. -/
theorem fittingFactorOmega_def (D : ℕ) (dtVV ar : ℝ) (ω : Fin D → ℝ) :
    fittingFactorOmega D dtVV ar ω = max 1 ((2 / dtVV) *
      (2 * Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6)) := by rfl
/-- Pointwise evaluation of `fittingFactorOmega`. -/
@[simp, grind =] theorem fittingFactorOmega_apply (D : ℕ) (dtVV ar : ℝ) (ω : Fin D → ℝ) :
    fittingFactorOmega D dtVV ar ω = max 1 ((2 / dtVV) *
      (2 * Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6)) := by rfl

/-- Frequency-free fitting factor $S$ (`eq:FittingFactorsExplicit`). -/
noncomputable def fittingFactorScalar (D : ℕ) (omegaTilde dtVV ar : ℝ) : ℝ :=
  max 1 ((2 / (omegaTilde * dtVV)) * (2 * Real.pi * (1 - ar) ^ 2 / D) ^ ((1 : ℝ) / 6))
/-- Definitional unfolding of `fittingFactorScalar`. -/
theorem fittingFactorScalar_def (D : ℕ) (omegaTilde dtVV ar : ℝ) :
    fittingFactorScalar D omegaTilde dtVV ar =
      max 1 ((2 / (omegaTilde * dtVV)) * (2 * Real.pi * (1 - ar) ^ 2 / D) ^ ((1 : ℝ) / 6)) := by
  rfl
/-- Pointwise evaluation of `fittingFactorScalar`. -/
@[simp, grind =] theorem fittingFactorScalar_apply (D : ℕ) (omegaTilde dtVV ar : ℝ) :
    fittingFactorScalar D omegaTilde dtVV ar =
      max 1 ((2 / (omegaTilde * dtVV)) * (2 * Real.pi * (1 - ar) ^ 2 / D) ^ ((1 : ℝ) / 6)) := by
  rfl

/-- CLT-corrected frequency-aware fitting factor $S_\omega^{\mathrm{corr}}$ using
$\mathbb{E}^D_{\mathrm{VV}}[\Delta H] \approx \pi (1 - \mathrm{AR})^2$. -/
noncomputable def fittingFactorOmegaCorrected (D : ℕ) (dtVV ar : ℝ) (ω : Fin D → ℝ) : ℝ :=
  max 1 ((2 / dtVV) * ((Real.pi / 2) * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6))
/-- Definitional unfolding of `fittingFactorOmegaCorrected`. -/
theorem fittingFactorOmegaCorrected_def (D : ℕ) (dtVV ar : ℝ) (ω : Fin D → ℝ) :
    fittingFactorOmegaCorrected D dtVV ar ω = max 1 ((2 / dtVV) *
      ((Real.pi / 2) * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6)) := by rfl
/-- Pointwise evaluation of `fittingFactorOmegaCorrected`. -/
@[simp, grind =] theorem fittingFactorOmegaCorrected_apply (D : ℕ) (dtVV ar : ℝ) (ω : Fin D → ℝ) :
    fittingFactorOmegaCorrected D dtVV ar ω = max 1 ((2 / dtVV) *
      ((Real.pi / 2) * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6)) := by rfl

/-- CLT-corrected frequency-free fitting factor $S^{\mathrm{corr}}$ using
$\mathbb{E}^D_{\mathrm{VV}}[\Delta H] \approx \pi (1 - \mathrm{AR})^2$. -/
noncomputable def fittingFactorScalarCorrected (D : ℕ) (omegaTilde dtVV ar : ℝ) : ℝ :=
  max 1 ((2 / (omegaTilde * dtVV)) * ((Real.pi / 2) * (1 - ar) ^ 2 / D) ^ ((1 : ℝ) / 6))
/-- Definitional unfolding of `fittingFactorScalarCorrected`. -/
theorem fittingFactorScalarCorrected_def (D : ℕ) (omegaTilde dtVV ar : ℝ) :
    fittingFactorScalarCorrected D omegaTilde dtVV ar =
      max 1 ((2 / (omegaTilde * dtVV)) * ((Real.pi / 2) * (1 - ar) ^ 2 / D) ^ ((1 : ℝ) / 6)) := by
  rfl
/-- Pointwise evaluation of `fittingFactorScalarCorrected`. -/
@[simp, grind =] theorem fittingFactorScalarCorrected_apply (D : ℕ) (omegaTilde dtVV ar : ℝ) :
    fittingFactorScalarCorrected D omegaTilde dtVV ar =
      max 1 ((2 / (omegaTilde * dtVV)) * ((Real.pi / 2) * (1 - ar) ^ 2 / D) ^ ((1 : ℝ) / 6)) := by
  rfl

/-- Every fitting factor is clamped below by $1$ (`Manuscript.tex:487-489`). -/
theorem one_le_fittingFactorOmega (D : ℕ) (dtVV ar : ℝ) (ω : Fin D → ℝ) :
    1 ≤ fittingFactorOmega D dtVV ar ω := le_max_left 1 _
/-- Every scalar fitting factor is clamped below by $1$. -/
theorem one_le_fittingFactorScalar (D : ℕ) (omegaTilde dtVV ar : ℝ) :
    1 ≤ fittingFactorScalar D omegaTilde dtVV ar := le_max_left 1 _
/-- Every CLT-corrected frequency-aware fitting factor is clamped below by $1$. -/
theorem one_le_fittingFactorOmegaCorrected (D : ℕ) (dtVV ar : ℝ) (ω : Fin D → ℝ) :
    1 ≤ fittingFactorOmegaCorrected D dtVV ar ω := le_max_left 1 _
/-- Every CLT-corrected scalar fitting factor is clamped below by $1$. -/
theorem one_le_fittingFactorScalarCorrected (D : ℕ) (omegaTilde dtVV ar : ℝ) :
    1 ≤ fittingFactorScalarCorrected D omegaTilde dtVV ar := le_max_left 1 _

private lemma sixth_root_scale_32 (dtVV c A : ℝ) (hc : 0 ≤ c) (hA : 0 ≤ A) :
    (1 / dtVV) * (32 * (c * A)) ^ ((1 : ℝ) / 6) =
      (2 / dtVV) * ((c / 2) * A) ^ ((1 : ℝ) / 6) := by
  have hbase : 0 ≤ (c / 2) * A := mul_nonneg (div_nonneg hc (by norm_num)) hA
  rw [show 32 * (c * A) = (2 : ℝ) ^ 6 * ((c / 2) * A) by ring,
    Real.mul_rpow (by positivity) hbase, ← Real.rpow_natCast (2 : ℝ) 6,
    ← Real.rpow_mul (by norm_num)]
  norm_num; ring

/-- Algebraic substitution $E_{\Delta H} = 4\pi (1 - \mathrm{AR})^2$ in
`eq:FittingFactorFrequencies` yielding the unclamped formula in `eq:FittingFactorsExplicit`. -/
theorem fittingFactorOmega_raw_eq_inv {D : ℕ} (dtVV ar : ℝ) (ω : Fin D → ℝ) :
    (1 / dtVV) * (32 * (4 * Real.pi * (1 - ar) ^ 2) / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6) =
      (2 / dtVV) * (2 * Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6) := by
  have hA : 0 ≤ Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6 := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hsq : 0 ≤ (1 - ar) ^ 2 := sq_nonneg _
    have hsum : 0 ≤ ∑ j : Fin D, ω j ^ 6 :=
      Finset.sum_nonneg fun j _ ↦ Even.pow_nonneg (by decide : Even 6) _
    positivity
  convert sixth_root_scale_32 dtVV 4 (Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6)
    (by norm_num) hA using 3 <;> ring

/-- Algebraic substitution $E_{\Delta H} = \pi (1 - \mathrm{AR})^2$ yielding the CLT-corrected
fitting factor formula. -/
theorem fittingFactorOmegaCorrected_raw_eq_inv {D : ℕ} (dtVV ar : ℝ) (ω : Fin D → ℝ) :
    (1 / dtVV) * (32 * (Real.pi * (1 - ar) ^ 2) / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6) =
      (2 / dtVV) * ((Real.pi / 2) * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6) := by
  have hA : 0 ≤ Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6 := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hsq : 0 ≤ (1 - ar) ^ 2 := sq_nonneg _
    have hsum : 0 ≤ ∑ j : Fin D, ω j ^ 6 :=
      Finset.sum_nonneg fun j _ ↦ Even.pow_nonneg (by decide : Even 6) _
    positivity
  convert sixth_root_scale_32 dtVV 1 (Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6)
    (by norm_num) hA using 3 <;> ring

/-- Piecewise nondimensionalized step size $\overline{h}_\omega$ using $S_\omega$
(`eq:NondimensionalizationSfreqs`, `Manuscript.tex:516-520`). -/
noncomputable def nondimStepOmega (D : ℕ) (omegaTilde dtVV ar dt : ℝ) (ω : Fin D → ℝ) : ℝ :=
  if 1 < fittingFactorOmega D dtVV ar ω then
    (2 * omegaTilde * dt / dtVV) *
      (2 * Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6)
  else omegaTilde * dt
/-- Definitional unfolding of `nondimStepOmega`. -/
theorem nondimStepOmega_def (D : ℕ) (omegaTilde dtVV ar dt : ℝ) (ω : Fin D → ℝ) :
    nondimStepOmega D omegaTilde dtVV ar dt ω =
      if 1 < fittingFactorOmega D dtVV ar ω then
        (2 * omegaTilde * dt / dtVV) *
          (2 * Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6)
      else omegaTilde * dt := by rfl

/-- Piecewise nondimensionalized step size $\overline{h}$ using $S$
(`eq:NondimensionalizationSnofreqs`, `Manuscript.tex:524-528`). -/
noncomputable def nondimStepScalar (D : ℕ) (omegaTilde dtVV ar dt : ℝ) : ℝ :=
  if 1 < fittingFactorScalar D omegaTilde dtVV ar then
    (2 * dt / dtVV) * (2 * Real.pi * (1 - ar) ^ 2 / D) ^ ((1 : ℝ) / 6)
  else omegaTilde * dt
/-- Definitional unfolding of `nondimStepScalar`. -/
theorem nondimStepScalar_def (D : ℕ) (omegaTilde dtVV ar dt : ℝ) :
    nondimStepScalar D omegaTilde dtVV ar dt =
      if 1 < fittingFactorScalar D omegaTilde dtVV ar then
        (2 * dt / dtVV) * (2 * Real.pi * (1 - ar) ^ 2 / D) ^ ((1 : ℝ) / 6)
      else omegaTilde * dt := by rfl

/-- Disperse-frequency piecewise nondimensionalized step size using
$S_\omega (\tilde{\omega} - \sigma)$ (`eq:NondimensionalizationSfreqsStdev`). -/
noncomputable def nondimStepOmegaStdev (D : ℕ) (omegaTilde sigma dtVV ar dt : ℝ)
    (ω : Fin D → ℝ) : ℝ :=
  if 1 < fittingFactorOmega D dtVV ar ω then
    (2 * (omegaTilde - sigma) * dt / dtVV) *
      (2 * Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6)
  else (omegaTilde - sigma) * dt
/-- Definitional unfolding of `nondimStepOmegaStdev`. -/
theorem nondimStepOmegaStdev_def (D : ℕ) (omegaTilde sigma dtVV ar dt : ℝ) (ω : Fin D → ℝ) :
    nondimStepOmegaStdev D omegaTilde sigma dtVV ar dt ω =
      if 1 < fittingFactorOmega D dtVV ar ω then
        (2 * (omegaTilde - sigma) * dt / dtVV) *
          (2 * Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6)
      else (omegaTilde - sigma) * dt := by rfl

/-- Equivalence of `nondimStepOmega` with $S_\omega \tilde{\omega} \overline{\Delta t}$
(`eq:Nondimensionalization`, `eq:NondimensionalizationSfreqs`). -/
@[simp, grind =] theorem nondimStepOmega_eq_mul (D : ℕ) (omegaTilde dtVV ar dt : ℝ)
    (ω : Fin D → ℝ) :
    nondimStepOmega D omegaTilde dtVV ar dt ω =
      fittingFactorOmega D dtVV ar ω * omegaTilde * dt := by
  rw [nondimStepOmega_def, fittingFactorOmega_def]
  set r := (2 / dtVV) * (2 * Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6)
  split_ifs with h
  · have hr : 1 < r := (lt_max_iff.mp h).resolve_left (lt_irrefl 1)
    rw [max_eq_right hr.le]; dsimp [r]; ring
  · rw [le_antisymm (not_lt.mp h) (le_max_left 1 r)]; ring

/-- Equivalence of `nondimStepScalar` with $S \tilde{\omega} \overline{\Delta t}$
(`eq:Nondimensionalization`, `eq:NondimensionalizationSnofreqs`). -/
theorem nondimStepScalar_eq_mul {D : ℕ} {omegaTilde : ℝ} (hω : omegaTilde ≠ 0)
    (dtVV ar dt : ℝ) :
    nondimStepScalar D omegaTilde dtVV ar dt =
      fittingFactorScalar D omegaTilde dtVV ar * omegaTilde * dt := by
  rw [nondimStepScalar_def, fittingFactorScalar_def]
  set r := (2 / (omegaTilde * dtVV)) * (2 * Real.pi * (1 - ar) ^ 2 / D) ^ ((1 : ℝ) / 6)
  split_ifs with h
  · have hr : 1 < r := (lt_max_iff.mp h).resolve_left (lt_irrefl 1)
    rw [max_eq_right hr.le]; dsimp [r]; field_simp [hω]
  · rw [le_antisymm (not_lt.mp h) (le_max_left 1 r)]; ring

/-- Equivalence of `nondimStepOmegaStdev` with
$S_\omega (\tilde{\omega} - \sigma) \overline{\Delta t}$
(`eq:NondimensionalizationSfreqsStdev`). -/
@[simp, grind =] theorem nondimStepOmegaStdev_eq_mul (D : ℕ) (omegaTilde sigma dtVV ar dt : ℝ)
    (ω : Fin D → ℝ) :
    nondimStepOmegaStdev D omegaTilde sigma dtVV ar dt ω =
      fittingFactorOmega D dtVV ar ω * (omegaTilde - sigma) * dt := by
  rw [nondimStepOmegaStdev_def, fittingFactorOmega_def]
  set r := (2 / dtVV) * (2 * Real.pi * (1 - ar) ^ 2 / ∑ j : Fin D, ω j ^ 6) ^ ((1 : ℝ) / 6)
  split_ifs with h
  · have hr : 1 < r := (lt_max_iff.mp h).resolve_left (lt_irrefl 1)
    rw [max_eq_right hr.le]; dsimp [r]; ring
  · rw [le_antisymm (not_lt.mp h) (le_max_left 1 r)]; ring

/-- Exact ratio $\overline{h}_{\omega,\sigma} / \overline{h}_\omega =
(\tilde{\omega} - \sigma) / \tilde{\omega}$ (`Manuscript.tex:543-544`). -/
theorem nondimStepOmegaStdev_div_nondimStepOmega {D : ℕ} {omegaTilde dt : ℝ}
    (hω : omegaTilde ≠ 0) (hdt : dt ≠ 0) (sigma dtVV ar : ℝ) (ω : Fin D → ℝ) :
    nondimStepOmegaStdev D omegaTilde sigma dtVV ar dt ω /
        nondimStepOmega D omegaTilde dtVV ar dt ω =
      (omegaTilde - sigma) / omegaTilde := by
  have hS : fittingFactorOmega D dtVV ar ω ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_fittingFactorOmega D dtVV ar ω)).ne'
  rw [nondimStepOmegaStdev_eq_mul, nondimStepOmega_eq_mul]
  field_simp [hS, hω, hdt]

/-- Small-$\sigma$ convergence $\overline{h}_{\omega,\sigma} / \overline{h}_\omega \to 1$ as
$\sigma \to 0$ (`Manuscript.tex:543-544`). -/
theorem tendsto_nondimStepOmegaStdev_div_nondimStepOmega {D : ℕ} {omegaTilde dt : ℝ}
    (hω : omegaTilde ≠ 0) (hdt : dt ≠ 0) (dtVV ar : ℝ) (ω : Fin D → ℝ) :
    Tendsto (fun sigma ↦ nondimStepOmegaStdev D omegaTilde sigma dtVV ar dt ω /
        nondimStepOmega D omegaTilde dtVV ar dt ω)
      (nhds 0) (nhds 1) := by
  simp_rw [nondimStepOmegaStdev_div_nondimStepOmega hω hdt]
  have hlim : Tendsto (fun sigma : ℝ ↦ (omegaTilde - sigma) / omegaTilde)
      (nhds 0) (nhds ((omegaTilde - 0) / omegaTilde)) :=
    (tendsto_const_nhds.sub tendsto_id).div_const omegaTilde
  simpa [div_self hω] using hlim

/-! ### Section 4: Stability Limits, s-AIA Decision Tree, Tuning, and Trajectory Length -/

/-- Dimensional stability limit $\mathrm{SL} = \frac{2k}{S_f \tilde{\omega}}$
(`ineq:StabilityLimitCalculation`, `Manuscript.tex:547`). -/
noncomputable def stabilityLimitStd (k : ℕ) (Sf omegaTilde : ℝ) : ℝ := 2 * k / (Sf * omegaTilde)
/-- Definitional unfolding of `stabilityLimitStd`. -/
theorem stabilityLimitStd_def (k : ℕ) (Sf omegaTilde : ℝ) :
    stabilityLimitStd k Sf omegaTilde = 2 * k / (Sf * omegaTilde) := by rfl
/-- Pointwise evaluation of `stabilityLimitStd`. -/
@[simp, grind =] theorem stabilityLimitStd_apply (k : ℕ) (Sf omegaTilde : ℝ) :
    stabilityLimitStd k Sf omegaTilde = 2 * k / (Sf * omegaTilde) := by rfl

/-- Disperse-frequency stability limit $\mathrm{SL} = \frac{2k}{S_\omega(\tilde{\omega}-\sigma)}$
(`ineq:StabilityLimitCalculationStdev`, `Manuscript.tex:551`). -/
noncomputable def stabilityLimitStdev (k : ℕ) (Sw omegaTilde sigma : ℝ) : ℝ :=
  2 * k / (Sw * (omegaTilde - sigma))
/-- Definitional unfolding of `stabilityLimitStdev`. -/
theorem stabilityLimitStdev_def (k : ℕ) (Sw omegaTilde sigma : ℝ) :
    stabilityLimitStdev k Sw omegaTilde sigma = 2 * k / (Sw * (omegaTilde - sigma)) := by rfl
/-- Pointwise evaluation of `stabilityLimitStdev`. -/
@[simp, grind =] theorem stabilityLimitStdev_apply (k : ℕ) (Sw omegaTilde sigma : ℝ) :
    stabilityLimitStdev k Sw omegaTilde sigma = 2 * k / (Sw * (omegaTilde - sigma)) := by rfl

private lemma mem_Ioo_two_mul_div_iff {a B dt : ℝ} (ha : 0 < a) :
    (0 < dt ∧ dt < B / a) ↔ (0 < a * dt ∧ a * dt < B) := by
  rw [lt_div_iff₀ ha]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨mul_pos ha h1, by linarith [mul_comm dt a]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨pos_of_mul_pos_right h1 ha.le, by linarith [mul_comm dt a]⟩⟩

/-- Equivalence between dimensional stability $0 < \Delta t < \mathrm{SL}$ and dimensionless
stability $0 < S_f \tilde{\omega} \Delta t < 2k$ (`ineq:StabilityLimitCalculation`). -/
theorem mem_Ioo_stabilityLimitStd_iff {k : ℕ} {Sf omegaTilde dt : ℝ}
    (hSf : 0 < Sf) (hω : 0 < omegaTilde) :
    (0 < dt ∧ dt < stabilityLimitStd k Sf omegaTilde) ↔
      (0 < Sf * omegaTilde * dt ∧ Sf * omegaTilde * dt < 2 * k) :=
  mem_Ioo_two_mul_div_iff (mul_pos hSf hω)

/-- Equivalence between disperse-frequency stability $0 < \Delta t < \mathrm{SL}$ and
dimensionless stability $0 < S_\omega (\tilde{\omega} - \sigma) \Delta t < 2k$
(`ineq:StabilityLimitCalculationStdev`). -/
theorem mem_Ioo_stabilityLimitStdev_iff {k : ℕ} {Sw omegaTilde sigma dt : ℝ}
    (hSw : 0 < Sw) (hdiff : sigma < omegaTilde) :
    (0 < dt ∧ dt < stabilityLimitStdev k Sw omegaTilde sigma) ↔
      (0 < Sw * (omegaTilde - sigma) * dt ∧ Sw * (omegaTilde - sigma) * dt < 2 * k) :=
  mem_Ioo_two_mul_div_iff (mul_pos hSw (sub_pos.mpr hdiff))

/-- Three scaling/nondimensionalization branches of the s-AIA workflow (Figure 4, `fig:saia`). -/
inductive SAIABranch : Type | scalarNoFreq | omegaStandard | omegaStdev deriving DecidableEq, Repr

/-- Decision rule selecting the s-AIA scaling branch from $I_\omega \in \{0, 1\}$, scalar fitting
factor $S$, and frequency standard deviation $\sigma$ (`Manuscript.tex:558-631`, Figure 4). -/
noncomputable def selectSAIABranch (I_omega : Bool) (S sigma : ℝ) : SAIABranch :=
  if !I_omega && S ≤ 2 then .scalarNoFreq else if sigma ≤ 1 then .omegaStandard else .omegaStdev
/-- Definitional unfolding of `selectSAIABranch`. -/
theorem selectSAIABranch_def (I_omega : Bool) (S sigma : ℝ) :
    selectSAIABranch I_omega S sigma = if !I_omega && S ≤ 2 then .scalarNoFreq
      else if sigma ≤ 1 then .omegaStandard else .omegaStdev := by rfl

/-- When $I_\omega = \mathrm{false}$ and $S \le 2$, s-AIA selects the frequency-free branch. -/
theorem selectSAIABranch_of_false_le_two {S : ℝ} (hS : S ≤ 2) (sigma : ℝ) :
    selectSAIABranch false S sigma = .scalarNoFreq := by simp [selectSAIABranch_def, hS]
/-- When $I_\omega = \mathrm{false}$, $2 < S$, and $\sigma \le 1$, s-AIA escalates to $S_\omega$
with standard nondimensionalization. -/
theorem selectSAIABranch_of_false_gt_two_le_one {S sigma : ℝ} (hS : 2 < S) (hσ : sigma ≤ 1) :
    selectSAIABranch false S sigma = .omegaStandard := by
  simp [selectSAIABranch_def, not_le.mpr hS, hσ]
/-- When $I_\omega = \mathrm{false}$, $2 < S$, and $1 < \sigma$, s-AIA escalates to $S_\omega$
with $\sigma$-corrected nondimensionalization. -/
theorem selectSAIABranch_of_false_gt_two_gt_one {S sigma : ℝ} (hS : 2 < S) (hσ : 1 < sigma) :
    selectSAIABranch false S sigma = .omegaStdev := by
  simp [selectSAIABranch_def, not_le.mpr hS, not_le.mpr hσ]
/-- When $I_\omega = \mathrm{true}$ and $\sigma \le 1$, s-AIA selects $S_\omega$ with standard
nondimensionalization. -/
theorem selectSAIABranch_of_true_le_one (S : ℝ) {sigma : ℝ} (hσ : sigma ≤ 1) :
    selectSAIABranch true S sigma = .omegaStandard := by simp [selectSAIABranch_def, hσ]
/-- When $I_\omega = \mathrm{true}$ and $1 < \sigma$, s-AIA selects $S_\omega$ with
$\sigma$-corrected nondimensionalization. -/
theorem selectSAIABranch_of_true_gt_one (S : ℝ) {sigma : ℝ} (hσ : 1 < sigma) :
    selectSAIABranch true S sigma = .omegaStdev := by
  simp [selectSAIABranch_def, not_le.mpr hσ]

/-- Dimensional stability limit $\mathrm{SL}$ selected by the s-AIA workflow (`fig:saia`). -/
noncomputable def selectSAIAStabilityLimit (k D : ℕ) (I_omega : Bool)
    (omegaTilde sigma dtVV ar : ℝ) (ω : Fin D → ℝ) : ℝ :=
  match selectSAIABranch I_omega (fittingFactorScalar D omegaTilde dtVV ar) sigma with
  | .scalarNoFreq =>
      stabilityLimitStd k (fittingFactorScalar D omegaTilde dtVV ar) omegaTilde
  | .omegaStandard => stabilityLimitStd k (fittingFactorOmega D dtVV ar ω) omegaTilde
  | .omegaStdev => stabilityLimitStdev k (fittingFactorOmega D dtVV ar ω) omegaTilde sigma
/-- Definitional unfolding of `selectSAIAStabilityLimit`. -/
theorem selectSAIAStabilityLimit_def (k D : ℕ) (I_omega : Bool)
    (omegaTilde sigma dtVV ar : ℝ) (ω : Fin D → ℝ) :
    selectSAIAStabilityLimit k D I_omega omegaTilde sigma dtVV ar ω =
      match selectSAIABranch I_omega (fittingFactorScalar D omegaTilde dtVV ar) sigma with
      | .scalarNoFreq =>
          stabilityLimitStd k (fittingFactorScalar D omegaTilde dtVV ar) omegaTilde
      | .omegaStandard => stabilityLimitStd k (fittingFactorOmega D dtVV ar ω) omegaTilde
      | .omegaStdev => stabilityLimitStdev k (fittingFactorOmega D dtVV ar ω) omegaTilde sigma := by
  rfl

/-- Dimensionless step size $h_{\mathrm{pr}}$ selected by the s-AIA workflow (`fig:saia`). -/
noncomputable def selectSAIANondimStep (D : ℕ) (I_omega : Bool)
    (omegaTilde sigma dtVV ar dt : ℝ) (ω : Fin D → ℝ) : ℝ :=
  match selectSAIABranch I_omega (fittingFactorScalar D omegaTilde dtVV ar) sigma with
  | .scalarNoFreq => nondimStepScalar D omegaTilde dtVV ar dt
  | .omegaStandard => nondimStepOmega D omegaTilde dtVV ar dt ω
  | .omegaStdev => nondimStepOmegaStdev D omegaTilde sigma dtVV ar dt ω
/-- Definitional unfolding of `selectSAIANondimStep`. -/
theorem selectSAIANondimStep_def (D : ℕ) (I_omega : Bool)
    (omegaTilde sigma dtVV ar dt : ℝ) (ω : Fin D → ℝ) :
    selectSAIANondimStep D I_omega omegaTilde sigma dtVV ar dt ω =
      match selectSAIABranch I_omega (fittingFactorScalar D omegaTilde dtVV ar) sigma with
      | .scalarNoFreq => nondimStepScalar D omegaTilde dtVV ar dt
      | .omegaStandard => nondimStepOmega D omegaTilde dtVV ar dt ω
      | .omegaStdev => nondimStepOmegaStdev D omegaTilde sigma dtVV ar dt ω := by rfl

/-- **Global stability-interval preservation across all three s-AIA branches (`fig:saia`)**:
choosing $\Delta t \in (0, \mathrm{SL})$ maps $h_{\mathrm{pr}}$ into $(0, 2k)$. -/
theorem selectSAIANondimStep_mem_Ioo {k D : ℕ} {I_omega : Bool}
    {omegaTilde sigma dtVV ar dt : ℝ} {ω : Fin D → ℝ}
    (hω : 0 < omegaTilde) (hdiff : sigma < omegaTilde) :
    (0 < dt ∧ dt < selectSAIAStabilityLimit k D I_omega omegaTilde sigma dtVV ar ω) ↔
      (0 < selectSAIANondimStep D I_omega omegaTilde sigma dtVV ar dt ω ∧
        selectSAIANondimStep D I_omega omegaTilde sigma dtVV ar dt ω < 2 * k) := by
  have hS_pos : 0 < fittingFactorScalar D omegaTilde dtVV ar :=
    lt_of_lt_of_le zero_lt_one (one_le_fittingFactorScalar D omegaTilde dtVV ar)
  have hSw_pos : 0 < fittingFactorOmega D dtVV ar ω :=
    lt_of_lt_of_le zero_lt_one (one_le_fittingFactorOmega D dtVV ar ω)
  rw [selectSAIAStabilityLimit_def, selectSAIANondimStep_def]
  cases selectSAIABranch I_omega (fittingFactorScalar D omegaTilde dtVV ar) sigma
  · rw [nondimStepScalar_eq_mul hω.ne', mem_Ioo_stabilityLimitStd_iff hS_pos hω]
  · rw [nondimStepOmega_eq_mul, mem_Ioo_stabilityLimitStd_iff hSw_pos hω]
  · rw [nondimStepOmegaStdev_eq_mul, mem_Ioo_stabilityLimitStdev_iff hSw_pos hdiff]

/-- Single-check step-size update in Algorithm 2 (`alg:TUNE`, `Manuscript.tex:907-913`):
decrements $\Delta t_{\mathrm{VV}}$ by $\delta t$ when
$\mathrm{AR} < \alpha_{\mathrm{target}} - \epsilon$, increments by $\delta t$ when
$\mathrm{AR} > \alpha_{\mathrm{target}} + \epsilon$, and keeps $\Delta t_{\mathrm{VV}}$ fixed
when $|\mathrm{AR} - \alpha_{\mathrm{target}}| \le \epsilon$. -/
noncomputable def tuneStepSizeUpdate (dtVV ar alphaTarget eps deltaT : ℝ) : ℝ :=
  if ar < alphaTarget - eps then dtVV - deltaT
  else if alphaTarget + eps < ar then dtVV + deltaT else dtVV
/-- Definitional unfolding of `tuneStepSizeUpdate`. -/
theorem tuneStepSizeUpdate_def (dtVV ar alphaTarget eps deltaT : ℝ) :
    tuneStepSizeUpdate dtVV ar alphaTarget eps deltaT = if ar < alphaTarget - eps then
      dtVV - deltaT else if alphaTarget + eps < ar then dtVV + deltaT else dtVV := by rfl

/-- Inside the deadband $|\mathrm{AR} - \alpha_{\mathrm{target}}| \le \epsilon$,
`tuneStepSizeUpdate` leaves $\Delta t_{\mathrm{VV}}$ fixed (`alg:TUNE`). -/
theorem tuneStepSizeUpdate_eq_self_of_abs_sub_le {dtVV ar alphaTarget eps deltaT : ℝ}
    (hband : |ar - alphaTarget| ≤ eps) :
    tuneStepSizeUpdate dtVV ar alphaTarget eps deltaT = dtVV := by
  rw [abs_sub_le_iff] at hband
  rw [tuneStepSizeUpdate_def]; split_ifs <;> linarith

/-- When $\mathrm{AR} < \alpha_{\mathrm{target}} - \epsilon$ and $\delta t > 0$,
`tuneStepSizeUpdate` strictly decreases $\Delta t_{\mathrm{VV}}$ (`alg:TUNE`, line 8). -/
theorem tuneStepSizeUpdate_lt_of_lt {dtVV ar alphaTarget eps deltaT : ℝ}
    (hlow : ar < alphaTarget - eps) (hδ : 0 < deltaT) :
    tuneStepSizeUpdate dtVV ar alphaTarget eps deltaT < dtVV := by
  rw [tuneStepSizeUpdate_def]; split_ifs; linarith

/-- When $\mathrm{AR} > \alpha_{\mathrm{target}} + \epsilon$ ($\epsilon \ge 0$) and $\delta t > 0$,
`tuneStepSizeUpdate` strictly increases $\Delta t_{\mathrm{VV}}$ (`alg:TUNE`, line 11). -/
theorem lt_tuneStepSizeUpdate_of_gt {dtVV ar alphaTarget eps deltaT : ℝ}
    (heps : 0 ≤ eps) (hhigh : alphaTarget + eps < ar) (hδ : 0 < deltaT) :
    dtVV < tuneStepSizeUpdate dtVV ar alphaTarget eps deltaT := by
  rw [tuneStepSizeUpdate_def]; split_ifs <;> linarith

/-- At the theoretical target $\alpha_{\mathrm{target}} = 1 - \frac{2}{\pi}\arctan(1/8) \in
(0.920, 0.921)$ (`GaussianAcceptance.alphaTargetExact_mem_Ioo`), an empirical acceptance rate
$\mathrm{AR} = 0.92$ lies within any tolerance $\epsilon \ge 0.005$ and leaves
$\Delta t_{\mathrm{VV}}$ stationary (`Manuscript.tex:893`). -/
theorem tuneStepSizeUpdate_alphaTargetExact_eq_self (dtVV deltaT : ℝ) {eps : ℝ}
    (heps : 5 / 1000 ≤ eps) :
    tuneStepSizeUpdate dtVV (92 / 100) alphaTargetExact eps deltaT = dtVV := by
  obtain ⟨hlo, hhi⟩ := alphaTargetExact_mem_Ioo
  refine tuneStepSizeUpdate_eq_self_of_abs_sub_le ?_
  rw [abs_sub_le_iff]; constructor <;> linarith

/-- Mean number of integration steps $\bar{L} = \tau D / h$ per HMC iteration
(`eq:TrajectoryLengthScheme`, `Manuscript.tex:694-696`). -/
noncomputable def meanTrajectorySteps (tau : ℝ) (D : ℕ) (h : ℝ) : ℝ := tau * D / h
/-- Definitional unfolding of `meanTrajectorySteps`. -/
theorem meanTrajectorySteps_def (tau : ℝ) (D : ℕ) (h : ℝ) :
    meanTrajectorySteps tau D h = tau * D / h := by rfl
/-- Pointwise evaluation of `meanTrajectorySteps`. -/
@[simp, grind =] theorem meanTrajectorySteps_apply (tau : ℝ) (D : ℕ) (h : ℝ) :
    meanTrajectorySteps tau D h = tau * D / h := by rfl

/-- Exact trajectory length conservation $\bar{L} h = \tau D$ for $h \ne 0$
(`eq:TrajectoryLengthScheme`). -/
theorem meanTrajectorySteps_mul_step (tau : ℝ) (D : ℕ) {h : ℝ} (hh : h ≠ 0) :
    meanTrajectorySteps tau D h * h = tau * D := by
  rw [meanTrajectorySteps_def]; exact div_mul_cancel₀ _ hh

/-- Cost-fair gradient evaluation invariance (`Manuscript.tex:226-227, 686, 695`):
for a $k$-stage integrator operated at macro step size $k h$, $(k \bar{L}) h = \tau D$ is
independent of $k \ge 1$. -/
theorem stage_mul_meanTrajectorySteps_mul_step {k : ℕ} (hk : k ≠ 0) (tau : ℝ) (D : ℕ)
    {h : ℝ} (hh : h ≠ 0) :
    (k : ℝ) * meanTrajectorySteps tau D (k * h) * h = tau * D := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hkh : (k : ℝ) * h ≠ 0 := mul_ne_zero hk' hh
  calc
    (k : ℝ) * meanTrajectorySteps tau D (k * h) * h
        = meanTrajectorySteps tau D (k * h) * (k * h) := by ring
    _ = tau * D := meanTrajectorySteps_mul_step tau D hkh

end Papers.arxiv_2307_02096
