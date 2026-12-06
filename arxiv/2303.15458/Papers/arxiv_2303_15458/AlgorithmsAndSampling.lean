module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas L. Guidotti, Juan A. Acebrón, José
   Monteiro, "A Stochastic Method for Solving Time-Fractional Differential Equations",
   arXiv:2303.15458v6, https://arxiv.org/abs/2303.15458, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MittagLeffler
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2303_15458.Defs
public import Papers.arxiv_2303_15458.RenewalTheorem

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

/-!
# Monte Carlo Algorithms, Full-Vector Transpose Method, and Kozubowski Sampling

Formalizes Sections 3.2, 3.3, and 3.4 of Guidotti, Acebrón, and Monteiro, *A Stochastic Method
for Solving Time-Fractional Differential Equations* (`arXiv:2303.15458v6`):

1. **Section 3.2 — Algorithm 1 and Monte Carlo sample-mean error analysis**
   (`sections/method.tex:135-178`): defines the finite-sample
   arithmetic mean `mcMean`, proves unbiasedness (`integral_mcMean`), exact variance decay
   $\mathrm{Var}(\bar{\omega}_{N_p}) = \sigma^2 / N_p$ (`variance_mcMean`), standard deviation
   $\sigma N_p^{-1/2}$ (`sqrt_variance_mcMean`), Chebyshev concentration
   (`meas_ge_abs_mcMean_sub_mean_le`), and documents the Algorithm 1 rate-index discrepancy
   (`sections/method.tex:151`) via `mittagLefflerMeasure_ne_of_ne_rate`.
2. **Section 3.3 — Algorithm 2 and full-vector transpose representation**
   (`sections/method.tex:180-224`): defines the $\ell^1$-norm `vecL1Norm`, importance-sampling
   initial distribution `initialStateProb`, and initial weight `initialStateWeight`, proves the
   exact transpose representation for arbitrary positive-support initial laws
   (`fractionalRateSolution_eq_sum_transpose_of_pos`) and for importance sampling
   (`fractionalRateSolution_eq_sum_transpose`, `repairedProbRep_eq_sum_transpose`), analyzes the
   transpose generator decomposition, and witnesses non-stochasticity of $\mat{Q}^\intercal$
   (`sections/method.tex:199`) as well as why accumulation must target $y_{X_k}$
   (`sections/method.tex:206`) rather than $y_{X_0}$.
3. **Section 3.4 — Kozubowski's Mittag-Leffler random variate formula**
   (`sections/method.tex:226-235`): defines `kozubowskiFactor` and
   `kozubowskiSample`, proves the exponential reduction at $\alpha = 1$ (`kozubowskiSample_one`),
   strict positivity (`kozubowskiSample_pos`), the Stieltjes integral identity via contour
   integration (`stieltjes_integral_mittagLeffler`), the exact Laplace transform on the unit
   square (`integral_exp_neg_mul_kozubowskiSample`), exact pushforward law identity
   `map_kozubowskiSample_eq_mittagLefflerMeasure`, and the non-monotonicity remark at
   $\alpha = 2 > 1$ (`mittagLefflerOne_two_neg_pi_sq`,
   `not_antitoneOn_mittagLefflerOne_two_neg`).

## Main declarations

- `Papers.arxiv_2303_15458.mcMean`, `Papers.arxiv_2303_15458.integral_mcMean`,
  `Papers.arxiv_2303_15458.variance_mcMean`, `Papers.arxiv_2303_15458.sqrt_variance_mcMean`,
  `Papers.arxiv_2303_15458.meas_ge_abs_mcMean_sub_mean_le`,
  `Papers.arxiv_2303_15458.mittagLefflerMeasure_ne_of_ne_rate`: Monte Carlo estimator analysis
  and Algorithm 1 waiting-time rate witness.
- `Papers.arxiv_2303_15458.vecL1Norm`, `Papers.arxiv_2303_15458.initialStateProb`,
  `Papers.arxiv_2303_15458.initialStateWeight`,
  `Papers.arxiv_2303_15458.fractionalRateSolution_eq_sum_transpose`,
  `Papers.arxiv_2303_15458.fractionalRateSolution_eq_sum_transpose_of_pos`,
  `Papers.arxiv_2303_15458.repairedProbRep_eq_sum_transpose`,
  `Papers.arxiv_2303_15458.exists_transpose_transitionMatrix_not_row_stochastic`,
  `Papers.arxiv_2303_15458.algorithm2_initial_state_accumulation_witness`: full-vector
  transpose method and Algorithm 2 witnesses.
- `Papers.arxiv_2303_15458.kozubowskiFactor`, `Papers.arxiv_2303_15458.kozubowskiSample`,
  `Papers.arxiv_2303_15458.unifSquare`, `Papers.arxiv_2303_15458.kozubowskiSample_one`,
  `Papers.arxiv_2303_15458.kozubowskiBracket_eq_sin_div_sin`,
  `Papers.arxiv_2303_15458.kozubowskiSample_pos`,
  `Papers.arxiv_2303_15458.stieltjes_integral_mittagLeffler`,
  `Papers.arxiv_2303_15458.integral_exp_neg_mul_kozubowskiSample`,
  `Papers.arxiv_2303_15458.map_kozubowskiSample_eq_mittagLefflerMeasure`,
  `Papers.arxiv_2303_15458.mittagLefflerOne_two_neg_pi_sq`,
  `Papers.arxiv_2303_15458.not_antitoneOn_mittagLefflerOne_two_neg`: Kozubowski sampling
  theory and non-monotonicity for $\alpha > 1$.

## Source correspondence

- `sections/method.tex:135-178`:
  `mcMean`, `integral_mcMean`, `variance_mcMean`, `sqrt_variance_mcMean`,
  `meas_ge_abs_mcMean_sub_mean_le`, `mittagLefflerMeasure_ne_of_ne_rate`.
- `sections/method.tex:180-224`: `vecL1Norm`, `initialStateProb`,
  `initialStateWeight`, `initialStateWeight_eq_div_abs`,
  `initialStateProb_mul_initialStateWeight`, `fractionalRateSolution_eq_sum_transpose`,
  `fractionalRateSolution_eq_sum_transpose_of_pos`, `repairedProbRep_eq_sum_transpose`,
  `diagPart_transpose`, `offDiagPart_transpose`, `hasNegDiag_transpose_iff`,
  `transitionMatrix_transpose_eq_self_of_isSymm`,
  `transitionMatrix_transpose_eq_transpose_of_const_offDiagRowSum`,
  `exists_transpose_transitionMatrix_not_row_stochastic`,
  `algorithm2_initial_state_accumulation_witness`.
- `sections/method.tex:226-235`: `kozubowskiFactor`, `kozubowskiSample`,
  `unifSquare`, `kozubowskiSample_one`, `kozubowskiBracket_eq_sin_div_sin`,
  `kozubowskiSample_pos`, `stieltjes_integral_mittagLeffler`,
  `integral_exp_neg_mul_kozubowskiSample`, `map_kozubowskiSample_eq_mittagLefflerMeasure`,
  `mittagLefflerOne_two_neg_pi_sq`, `not_antitoneOn_mittagLefflerOne_two_neg`.

## Formalization Notes

- Algorithm 1 (`sections/method.tex:151`) and Algorithm 2 (`sections/method.tex:201`) draw the
  sojourn time from $ML_\alpha(d_{X_k})$ before incrementing $k := k + 1$, using the previous
  state's rate instead of $d_{X_{k+1}}$ (`mittagLefflerMeasure_ne_of_ne_rate`).
- Algorithm 2 (`sections/method.tex:199`) passes $\mat{Q}^\intercal$ as a Markov transition
  matrix, which need not be row-stochastic (`exists_transpose_transitionMatrix_not_row_stochastic`);
  one must use `transitionMatrix Aᵀ` (`repairedProbRep_eq_sum_transpose`).
- Algorithm 2 (`sections/method.tex:206`) must accumulate into the terminal state $y_{X_k}$ rather
  than the initial state $y_{X_0}$, which would force zero estimates on entries where $u_i = 0$
  even when the exact solution is positive (`algorithm2_initial_state_accumulation_witness`).
-/

public section

namespace Papers.arxiv_2303_15458

open Complex Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix Real Topology

/-! ### Section 3.2: Algorithm 1 and Monte Carlo Sample-Mean Error Analysis -/

section MonteCarlo

variable {Ω : Type*}

/-- Finite-sample Monte Carlo arithmetic mean $\frac{1}{N_p} \sum_{j=1}^{N_p} X_j(\omega)$
(`sections/method.tex:173`). -/
noncomputable def mcMean (Np : ℕ) (X : Fin Np → Ω → ℝ) (ω : Ω) : ℝ :=
  (Np : ℝ)⁻¹ * ∑ j : Fin Np, X j ω

lemma mcMean_def (Np : ℕ) (X : Fin Np → Ω → ℝ) (ω : Ω) :
    mcMean Np X ω = (Np : ℝ)⁻¹ * ∑ j : Fin Np, X j ω := by
  rfl

@[simp]
lemma mcMean_apply (Np : ℕ) (X : Fin Np → Ω → ℝ) (ω : Ω) :
    mcMean Np X ω = (Np : ℝ)⁻¹ * ∑ j : Fin Np, X j ω := by
  rfl

private lemma integrable_finset_sum_real [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_real [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Unbiasedness of the finite-sample Monte Carlo estimator: for $N_p > 0$ and identically
distributed integrable samples $X_j$, $\mathbb{E}[\bar{X}_{N_p}] = \mathbb{E}[X_0]$
(`sections/method.tex:173-176`). -/
theorem integral_mcMean [MeasurableSpace Ω] {μ : Measure Ω}
    {Np : ℕ} (hNp : 0 < Np) {X : Fin Np → Ω → ℝ}
    (hint : ∀ j, Integrable (X j) μ)
    (hident : ∀ j, IdentDistrib (X j) (X ⟨0, hNp⟩) μ μ) :
    ∫ ω, mcMean Np X ω ∂μ = ∫ ω, X ⟨0, hNp⟩ ω ∂μ := by
  have hNp_ne : (Np : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne'
  simp_rw [mcMean_apply]
  rw [integral_const_mul, integral_finset_sum_real Finset.univ fun j _ ↦ hint j]
  simp_rw [fun j ↦ (hident j).integral_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hNp_ne, one_mul]

/-- Square-integrability of the Monte Carlo sample mean `mcMean Np X` when each sample is in $L^2$
(`sections/method.tex:173-176`). -/
theorem memLp_mcMean [MeasurableSpace Ω] {μ : Measure Ω} {Np : ℕ} {X : Fin Np → Ω → ℝ}
    (hX : ∀ j, MemLp (X j) 2 μ) : MemLp (mcMean Np X) 2 μ := by
  have hsum : MemLp (fun ω ↦ ∑ j : Fin Np, X j ω) 2 μ :=
    memLp_finset_sum_real Finset.univ fun j _ ↦ hX j
  have hfun : mcMean Np X = fun ω ↦ (Np : ℝ)⁻¹ * ∑ j : Fin Np, X j ω := funext (mcMean_apply Np X)
  rw [hfun]
  exact hsum.const_mul (Np : ℝ)⁻¹

/-- Exact variance decay $\mathrm{Var}(\bar{X}_{N_p}) = \mathrm{Var}(X_0) / N_p$ for $N_p$ i.i.d.
square-integrable random paths (`sections/method.tex:176`). -/
theorem variance_mcMean [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Np : ℕ} (hNp : 0 < Np) {X : Fin Np → Ω → ℝ}
    (hX : ∀ j, MemLp (X j) 2 μ) (hindep : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X ⟨0, hNp⟩) μ μ) :
    variance (mcMean Np X) μ = variance (X ⟨0, hNp⟩) μ / (Np : ℝ) := by
  have hNp_ne : (Np : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne'
  have hfun : mcMean Np X = fun ω ↦ (Np : ℝ)⁻¹ * (∑ j : Fin Np, X j) ω := by
    ext ω; simp [mcMean_apply]
  rw [hfun, variance_const_mul, variance_sum hX]
  have hdiag : ∀ i : Fin Np, ∑ j : Fin Np, cov[X i, X j; μ] = variance (X ⟨0, hNp⟩) μ := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · rw [covariance_self (hX i).aemeasurable, (hident i).variance_eq]
    · exact fun j _ hji ↦ (hindep.indepFun hji.symm).covariance_eq_zero (hX i) (hX j)
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNp_ne]

/-- Standard deviation scaling $\sqrt{\mathrm{Var}(\bar{X}_{N_p})} = \sigma N_p^{-1/2}$
(`sections/method.tex:176`). -/
theorem sqrt_variance_mcMean [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Np : ℕ} (hNp : 0 < Np) {X : Fin Np → Ω → ℝ}
    (hX : ∀ j, MemLp (X j) 2 μ) (hindep : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X ⟨0, hNp⟩) μ μ) :
    Real.sqrt (variance (mcMean Np X) μ) =
      Real.sqrt (variance (X ⟨0, hNp⟩) μ) * (Np : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [variance_mcMean hNp hX hindep hident, Real.sqrt_div (variance_nonneg _ _), div_eq_mul_inv,
    Real.sqrt_eq_rpow (Np : ℝ), ← Real.rpow_neg (Nat.cast_nonneg Np)]

/-- Chebyshev concentration bound for the finite-sample Monte Carlo estimator: for any
$\varepsilon > 0$, $\mathbb{P}(|\bar{X}_{N_p} - \mathbb{E}[X_0]| \ge \varepsilon) \le
\mathrm{Var}(X_0) / (N_p \varepsilon^2)$ (`sections/method.tex:173-176`). -/
theorem meas_ge_abs_mcMean_sub_mean_le [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Np : ℕ} (hNp : 0 < Np) {X : Fin Np → Ω → ℝ}
    (hX : ∀ j, MemLp (X j) 2 μ) (hindep : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X ⟨0, hNp⟩) μ μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε ≤ |mcMean Np X ω - ∫ ω', X ⟨0, hNp⟩ ω' ∂μ|} ≤
      ENNReal.ofReal (variance (X ⟨0, hNp⟩) μ / ((Np : ℝ) * ε ^ 2)) := by
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (memLp_mcMean hX) hε
  rw [integral_mcMean hNp (fun j ↦ (hX j).integrable one_le_two) hident,
    variance_mcMean hNp hX hindep hident, div_div] at hcheb
  exact hcheb

/-- Discrepancy witness for Algorithm 1 and Algorithm 2 (`sections/method.tex:151, 201`):
distinct negative diagonal rates $d_0 \ne d_1$ induce distinct Mittag-Leffler waiting-time laws
$ML_\alpha(-d_0) \ne ML_\alpha(-d_1)$. -/
theorem mittagLefflerMeasure_ne_of_ne_rate {α d₀ d₁ : ℝ} (hα : α ∈ Ioc 0 1)
    (hd₀ : d₀ < 0) (hd₁ : d₁ < 0) (hne : d₀ ≠ d₁) :
    mittagLefflerMeasure α (-d₀) ≠ mittagLefflerMeasure α (-d₁) := by
  intro heq
  have hlap := congrArg (fun ν : Measure ℝ ↦ ∫ t, Real.exp (-(1 : ℝ) * t) ∂ν) heq
  rw [integral_exp_neg_mul_mittagLefflerMeasure hα (neg_pos.mpr hd₀) zero_le_one,
    integral_exp_neg_mul_mittagLefflerMeasure hα (neg_pos.mpr hd₁) zero_le_one,
    Real.one_rpow] at hlap
  have hcross := (div_eq_div_iff (by linarith : -d₀ + 1 ≠ 0) (by linarith : -d₁ + 1 ≠ 0)).mp hlap
  exact hne (by linarith)

end MonteCarlo

/-! ### Section 3.3: Algorithm 2 and Full-Vector Transpose Representation -/

section FullVectorTranspose

variable {n : Type*}

/-- Vector $\ell^1$-norm $\|\vec{u}\|_1 = \sum_{j=1}^n |u_j|$ (`sections/method.tex:189, 194`). -/
def vecL1Norm [Fintype n] (u : n → ℝ) : ℝ := ∑ j : n, |u j|

lemma vecL1Norm_def [Fintype n] (u : n → ℝ) : vecL1Norm u = ∑ j : n, |u j| := by
  rfl

theorem vecL1Norm_nonneg [Fintype n] (u : n → ℝ) : 0 ≤ vecL1Norm u :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem vecL1Norm_pos_of_ne_zero [Fintype n] {u : n → ℝ} (hu : u ≠ 0) : 0 < vecL1Norm u := by
  obtain ⟨j, hj⟩ : ∃ j : n, u j ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  exact lt_of_lt_of_le (abs_pos.mpr hj)
    (Finset.single_le_sum (f := fun k ↦ |u k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))

/-- Importance-sampling initial state distribution $p_j^{(0)} = |u_j| / \|\vec{u}\|_1$
(`sections/method.tex:189`). -/
noncomputable def initialStateProb [Fintype n] (u : n → ℝ) (j : n) : ℝ := |u j| / vecL1Norm u

lemma initialStateProb_def [Fintype n] (u : n → ℝ) (j : n) :
    initialStateProb u j = |u j| / vecL1Norm u := by
  rfl

@[simp]
lemma initialStateProb_apply [Fintype n] (u : n → ℝ) (j : n) :
    initialStateProb u j = |u j| / vecL1Norm u := by
  rfl

/-- Initial signed weight $\omega_0(j) = \mathrm{sgn}(u_j) \|\vec{u}\|_1$ in Algorithm 2
(`sections/method.tex:194`). -/
noncomputable def initialStateWeight [Fintype n] (u : n → ℝ) (j : n) : ℝ :=
  (if 0 ≤ u j then (1 : ℝ) else -1) * vecL1Norm u

lemma initialStateWeight_def [Fintype n] (u : n → ℝ) (j : n) :
    initialStateWeight u j = (if 0 ≤ u j then (1 : ℝ) else -1) * vecL1Norm u := by
  rfl

@[simp]
lemma initialStateWeight_apply [Fintype n] (u : n → ℝ) (j : n) :
    initialStateWeight u j = (if 0 ≤ u j then (1 : ℝ) else -1) * vecL1Norm u := by
  rfl

/-- For every non-zero entry $u_j \ne 0$, `initialStateWeight u j` coincides with
$(u_j / |u_j|) \|\vec{u}\|_1$ (`sections/method.tex:194`). -/
theorem initialStateWeight_eq_div_abs [Fintype n] (u : n → ℝ) {j : n} (hj : u j ≠ 0) :
    initialStateWeight u j = (u j / |u j|) * vecL1Norm u := by
  rw [initialStateWeight_apply]; congr 1
  split_ifs with h
  · rw [abs_of_nonneg h, div_self hj]
  · push Not at h; rw [abs_of_neg h, div_neg, div_self hj]

theorem initialStateProb_nonneg [Fintype n] (u : n → ℝ) (j : n) : 0 ≤ initialStateProb u j :=
  div_nonneg (abs_nonneg _) (vecL1Norm_nonneg u)

/-- For $\vec{u} \ne 0$, the importance-sampling probabilities sum to $1$
(`sections/method.tex:189`). -/
theorem sum_initialStateProb_eq_one [Fintype n] {u : n → ℝ} (hu : u ≠ 0) :
    ∑ j : n, initialStateProb u j = 1 := by
  simp_rw [initialStateProb_apply, ← Finset.sum_div]
  exact div_self (vecL1Norm_pos_of_ne_zero hu).ne'

/-- Pointwise importance-sampling cancellation $p_j^{(0)} \omega_0(j) = u_j$ for all $\vec{u}$
and $j$ (`sections/method.tex:189-194`). -/
theorem initialStateProb_mul_initialStateWeight [Fintype n] (u : n → ℝ) (j : n) :
    initialStateProb u j * initialStateWeight u j = u j := by
  by_cases hu : u = 0
  · subst hu; simp [vecL1Norm]
  · have hnorm : vecL1Norm u ≠ 0 := (vecL1Norm_pos_of_ne_zero hu).ne'
    have hsgn : |u j| * (if 0 ≤ u j then (1 : ℝ) else -1) = u j := by
      split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · push Not at h; rw [abs_of_neg h]; ring
    rw [initialStateProb_apply, initialStateWeight_apply]
    calc |u j| / vecL1Norm u * ((if 0 ≤ u j then (1 : ℝ) else -1) * vecL1Norm u)
        = (|u j| * (if 0 ≤ u j then (1 : ℝ) else -1)) * (vecL1Norm u / vecL1Norm u) := by ring
      _ = u j := by rw [hsgn, div_self hnorm, mul_one]

/-- Duality between entries of $E_\alpha(\mat{A} t^\alpha)$ and the transpose action on a standard
basis vector $\vec{e}_i$ (`sections/method.tex:215-222`). -/
theorem fractionalRateSolution_transpose_single [Fintype n] [DecidableEq n]
    (α : ℝ) (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    fractionalRateSolution α Aᵀ (Pi.single i 1) t j =
      NormedSpace.mittagLefflerOne α (t ^ α • A) i j := by
  rw [fractionalRateSolution_apply, ← Matrix.transpose_smul, Matrix.mittagLefflerOne_transpose,
    Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.transpose_apply]

/-- Full-vector transpose representation for an arbitrary initial distribution $p_j^{(0)}$
supporting $\vec{u}$ (`sections/method.tex:215-224`). -/
theorem fractionalRateSolution_eq_sum_transpose_of_pos [Fintype n] [DecidableEq n]
    (α : ℝ) (A : Matrix n n ℝ) (u p₀ : n → ℝ) (hp₀ : ∀ j, u j ≠ 0 → p₀ j ≠ 0) (t : ℝ) (i : n) :
    fractionalRateSolution α A u t i =
      ∑ j : n, p₀ j * ((u j / p₀ j) * fractionalRateSolution α Aᵀ (Pi.single i 1) t j) := by
  rw [fractionalRateSolution_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fractionalRateSolution_transpose_single]
  by_cases huj : u j = 0
  · simp [huj]
  · rw [← mul_assoc, mul_div_cancel₀ _ (hp₀ j huj), mul_comm]

/-- Full-vector importance-sampling transpose representation (`sections/method.tex:189-224`):
$(E_\alpha(\mat{A} t^\alpha) \vec{u})_i = \sum_j p_j^{(0)} \omega_0(j)
(E_\alpha(\mat{A}^\intercal t^\alpha) \vec{e}_i)_j$. -/
theorem fractionalRateSolution_eq_sum_transpose [Fintype n] [DecidableEq n]
    (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (t : ℝ) (i : n) :
    fractionalRateSolution α A u t i =
      ∑ j : n, initialStateProb u j *
        (initialStateWeight u j * fractionalRateSolution α Aᵀ (Pi.single i 1) t j) := by
  rw [fractionalRateSolution_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, initialStateProb_mul_initialStateWeight,
    fractionalRateSolution_transpose_single, mul_comm]

/-- Full-vector importance-sampling probabilistic representation (`sections/method.tex:189-224`):
for $0 < \alpha \le 1$, $t \ge 0$, and `HasNegDiag A`, the $i$-th entry of
$E_\alpha(\mat{A} t^\alpha)\vec{u}$ equals the importance-sampled expectation over initial states
$j$ of the repaired path-space representation `repairedProbRep` driven by $\mat{A}^\intercal$ with
terminal indicator $\vec{e}_i$. -/
theorem repairedProbRep_eq_sum_transpose [Fintype n] [DecidableEq n]
    {α t : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ} (hA : HasNegDiag A)
    (u : n → ℝ) (ht : 0 ≤ t) (i : n) :
    fractionalRateSolution α A u t i =
      ∑ j : n, initialStateProb u j *
        (initialStateWeight u j * repairedProbRep α Aᵀ (Pi.single i 1) t j) := by
  rw [fractionalRateSolution_eq_sum_transpose]
  have hAt : HasNegDiag Aᵀ := (hasNegDiag_iff Aᵀ).mpr fun k ↦ (hasNegDiag_iff A).mp hA k
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [repairedProbRep_eq_fractionalRateSolution hα hAt (Pi.single i 1) ht]

/-- The diagonal part of $\mat{A}^\intercal$ equals the diagonal part of $\mat{A}$. -/
@[simp]
theorem diagPart_transpose [DecidableEq n] (A : Matrix n n ℝ) : diagPart Aᵀ = diagPart A := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- The off-diagonal part of $\mat{A}^\intercal$ equals $(\mathrm{offDiagPart}\ \mat{A})^\intercal$.
-/
@[simp]
theorem offDiagPart_transpose [DecidableEq n] (A : Matrix n n ℝ) :
    offDiagPart Aᵀ = (offDiagPart A)ᵀ := by
  ext i j; by_cases h : i = j <;> simp [h, Ne.symm]

/-- Transposing $\mat{A}$ preserves the negative-diagonal condition `HasNegDiag`. -/
theorem hasNegDiag_transpose_iff (A : Matrix n n ℝ) : HasNegDiag Aᵀ ↔ HasNegDiag A := by
  simp only [hasNegDiag_iff, Matrix.transpose_apply]

/-- If $\mat{A}$ is symmetric, then `transitionMatrix Aᵀ = transitionMatrix A`. -/
theorem transitionMatrix_transpose_eq_self_of_isSymm [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) : transitionMatrix Aᵀ = transitionMatrix A := by
  rw [hA.eq]

/-- When $\mat{A}$ and $\mat{A}^\intercal$ share a common constant absolute off-diagonal row sum
$c$, the transpose generator's transition matrix coincides with $\mat{Q}^\intercal$
(`sections/method.tex:199, 215-222`). -/
theorem transitionMatrix_transpose_eq_transpose_of_const_offDiagRowSum [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {c : ℝ}
    (hrow : ∀ i, offDiagRowSum A i = c) (hcol : ∀ i, offDiagRowSum Aᵀ i = c) :
    transitionMatrix Aᵀ = (transitionMatrix A)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, transitionMatrix_eq_abs_offDiagPart_div,
    transitionMatrix_eq_abs_offDiagPart_div, offDiagPart_transpose, Matrix.transpose_apply,
    hcol i, hrow j]

/-- Discrepancy witness for Algorithm 2 (`sections/method.tex:199`): there exists a
$3 \times 3$ matrix $\mat{A}$ satisfying `HasNegDiag A`, `HasNonzeroOffDiag A`, and
`HasNonzeroOffDiag Aᵀ` for which $\mat{Q}^\intercal$ is not row-stochastic (row 0 sums to
$2/3 \ne 1$). -/
theorem exists_transpose_transitionMatrix_not_row_stochastic :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      HasNegDiag A ∧ HasNonzeroOffDiag A ∧ HasNonzeroOffDiag Aᵀ ∧
        ∑ j : Fin 3, (transitionMatrix A)ᵀ 0 j ≠ 1 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 1, 0], ![2, -1, 1], ![0, 1, -1]]
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · rw [hasNegDiag_iff]; intro i; fin_cases i <;> simp [A]
  · rw [hasNonzeroOffDiag_iff]; intro i
    fin_cases i <;> simp [A, offDiagRowSum_def, Fin.sum_univ_three, offDiagPart_def]; norm_num
  · rw [hasNonzeroOffDiag_iff]; intro i
    fin_cases i <;> simp [A, offDiagRowSum_def, Fin.sum_univ_three, offDiagPart_def]
  · have hrow1 : offDiagRowSum A 1 = 3 := by
      simp [A, offDiagRowSum_def, Fin.sum_univ_three, offDiagPart_def]; norm_num
    have hsum : ∑ j : Fin 3, (transitionMatrix A)ᵀ 0 j = 2 / 3 := by
      rw [Fin.sum_univ_three]; simp [A, Matrix.transpose_apply, transitionMatrix_apply, hrow1]
    rw [hsum]; norm_num

/-- Witness showing why Algorithm 2 must accumulate into the terminal state $y_{X_k}$
(`sections/method.tex:206`) rather than $y_{X_0}$: for $\mat{A} =
\begin{pmatrix} -1 & 1 \\ 1 & -1 \end{pmatrix}$ and $\vec{u} = (1, 0)^\intercal$,
`initialStateProb u 1 = 0`, so accumulating into $y_{X_0}$ always yields $0$ at coordinate $1$,
whereas the exact solution at $\alpha = 1, t = 1$ equals $(1 - e^{-2}) / 2 > 0$. -/
theorem algorithm2_initial_state_accumulation_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 1], ![1, -1]]
    let u : Fin 2 → ℝ := ![1, 0]
    HasNegDiag A ∧ HasNonzeroOffDiag A ∧ initialStateProb u 1 = 0 ∧
      fractionalRateSolution 1 A u 1 1 = (1 - Real.exp (-2)) / 2 ∧
      0 < fractionalRateSolution 1 A u 1 1 := by
  intro A u
  have hneg : HasNegDiag A := by rw [hasNegDiag_iff]; intro i; fin_cases i <;> simp [A]
  have hnz : HasNonzeroOffDiag A := by
    rw [hasNonzeroOffDiag_iff]; intro i
    fin_cases i <;> simp [A, offDiagRowSum_def, Fin.sum_univ_two, offDiagPart_def]
  have hp1 : initialStateProb u 1 = 0 := by simp [u, initialStateProb_apply]
  let Pmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, -1]]
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, -1 / 2]]
  have hPPinv : Pmat * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pmat, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hPinvP : Pinv * Pmat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pmat, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨Pmat, Pinv, hPPinv, hPinvP⟩
  let d : Fin 2 → ℝ := ![0, -2]
  have hconj : (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * A * (P : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal d := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pmat, Pinv, A, d, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hml := Matrix.mittagLefflerOne_smul_eq_conj_diagonal hconj zero_lt_one (1 : ℝ)
  have hval : fractionalRateSolution 1 A u 1 1 = (1 - Real.exp (-2)) / 2 := by
    rw [fractionalRateSolution_apply, Real.rpow_one, hml]
    simp [P, Pmat, Pinv, u, d, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_two, Real.mittagLefflerOne_one]
    ring
  have hpos : 0 < (1 - Real.exp (-2)) / 2 := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  exact ⟨hneg, hnz, hp1, hval, hval ▸ hpos⟩

end FullVectorTranspose

/-! ### Section 3.4: Kozubowski's Mittag-Leffler Random Variate Formula -/

section KozubowskiSampling

/-- Angular factor $[\sin(\alpha \pi) \cot(\alpha \pi v) - \cos(\alpha \pi)]^{1 / \alpha}$ in
Kozubowski's Mittag-Leffler random variate formula (Eq. (33),
`sections/method.tex:233`). -/
noncomputable def kozubowskiFactor (α v : ℝ) : ℝ :=
  (Real.sin (α * Real.pi) * (Real.cos (α * Real.pi * v) / Real.sin (α * Real.pi * v)) -
    Real.cos (α * Real.pi)) ^ (1 / α)

lemma kozubowskiFactor_def (α v : ℝ) :
    kozubowskiFactor α v =
      (Real.sin (α * Real.pi) * (Real.cos (α * Real.pi * v) / Real.sin (α * Real.pi * v)) -
        Real.cos (α * Real.pi)) ^ (1 / α) := by
  rfl

/-- Kozubowski's Mittag-Leffler random variate generator
$Z_\alpha = -|\gamma|^{-1/\alpha} \ln(u) [\sin(\alpha \pi)\cot(\alpha \pi v) -
\cos(\alpha \pi)]^{1/\alpha}$ (Eq. (33), `sections/method.tex:233`). -/
noncomputable def kozubowskiSample (α γ u v : ℝ) : ℝ :=
  -(|γ| ^ (-(1 / α))) * Real.log u * kozubowskiFactor α v

lemma kozubowskiSample_def (α γ u v : ℝ) :
    kozubowskiSample α γ u v = -(|γ| ^ (-(1 / α))) * Real.log u * kozubowskiFactor α v := by
  rfl

/-- Uniform probability measure on $(0, 1) \times (0, 1)$ supporting independent uniform variates
$(U, V)$ (`sections/method.tex:233-235`). -/
noncomputable def unifSquare : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))

lemma unifSquare_def :
    unifSquare = (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rfl

private theorem isProbabilityMeasure_volume_Ioo :
    IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- `unifSquare` is a probability measure on $\mathbb{R} \times \mathbb{R}$. -/
theorem isProbabilityMeasure_unifSquare : IsProbabilityMeasure unifSquare := by
  have _ := isProbabilityMeasure_volume_Ioo; rw [unifSquare_def]; infer_instance

/-- At $\alpha = 1$, Kozubowski's formula reduces to the exponential inversion formula
$Z_1 = -|\gamma|^{-1} \ln(u)$ (`sections/method.tex:235`). -/
theorem kozubowskiSample_one (γ u v : ℝ) :
    kozubowskiSample 1 γ u v = -|γ|⁻¹ * Real.log u := by
  rw [kozubowskiSample_def, kozubowskiFactor_def]
  simp [Real.sin_pi, Real.cos_pi, Real.rpow_neg_one]

private lemma sin_alpha_pi_mul_pos {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (α * Real.pi * t) := by
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos hα0 Real.pi_pos) ht.1) ?_
  have h1 : α * Real.pi * t < α * Real.pi * 1 :=
    mul_lt_mul_of_pos_left ht.2 (mul_pos hα0 Real.pi_pos)
  have h2 : α * Real.pi < 1 * Real.pi := mul_lt_mul_of_pos_right hα1 Real.pi_pos
  linarith

/-- Trigonometric simplification of the bracket in Kozubowski's formula:
$\sin(\alpha \pi)\cot(\alpha \pi v) - \cos(\alpha \pi) =
\sin(\alpha \pi (1 - v)) / \sin(\alpha \pi v)$ for $\alpha \in (0, 1)$ and $v \in (0, 1)$
(`sections/method.tex:233`). -/
theorem kozubowskiBracket_eq_sin_div_sin {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    Real.sin (α * Real.pi) * (Real.cos (α * Real.pi * v) / Real.sin (α * Real.pi * v)) -
        Real.cos (α * Real.pi) =
      Real.sin (α * Real.pi * (1 - v)) / Real.sin (α * Real.pi * v) := by
  have hsinv := sin_alpha_pi_mul_pos hα0 hα1 hv
  rw [show α * Real.pi * (1 - v) = α * Real.pi - α * Real.pi * v by ring, Real.sin_sub]
  field_simp [hsinv.ne']

/-- Strict positivity of the trigonometric bracket in Kozubowski's formula for $\alpha \in (0, 1)$
and $v \in (0, 1)$. -/
theorem kozubowskiBracket_pos {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin (α * Real.pi) * (Real.cos (α * Real.pi * v) / Real.sin (α * Real.pi * v)) -
      Real.cos (α * Real.pi) := by
  rw [kozubowskiBracket_eq_sin_div_sin hα0 hα1 hv]
  exact div_pos (sin_alpha_pi_mul_pos hα0 hα1 ⟨sub_pos.mpr hv.2, by linarith [hv.1]⟩)
    (sin_alpha_pi_mul_pos hα0 hα1 hv)

/-- Strict positivity of `kozubowskiFactor α v` for $\alpha \in (0, 1]$ and $v \in (0, 1)$. -/
theorem kozubowskiFactor_pos {α v : ℝ} (hα : α ∈ Ioc 0 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    0 < kozubowskiFactor α v := by
  rcases hα.2.eq_or_lt with rfl | hα1
  · rw [kozubowskiFactor_def]; simp [Real.sin_pi, Real.cos_pi]
  · exact Real.rpow_pos_of_pos (kozubowskiBracket_pos hα.1 hα1 hv) _

/-- Strict positivity of `kozubowskiSample α γ u v` for $\alpha \in (0, 1]$, $\gamma \ne 0$, and
$u, v \in (0, 1)$ (`sections/method.tex:233-235`). -/
theorem kozubowskiSample_pos {α γ u v : ℝ} (hα : α ∈ Ioc 0 1) (hγ : γ ≠ 0)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    0 < kozubowskiSample α γ u v := by
  rw [kozubowskiSample_def, show -(|γ| ^ (-(1 / α))) * Real.log u * kozubowskiFactor α v =
      (|γ| ^ (-(1 / α)) * (-Real.log u)) * kozubowskiFactor α v by ring]
  have h1 : 0 < |γ| ^ (-(1 / α)) := Real.rpow_pos_of_pos (abs_pos.mpr hγ) _
  have h2 : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  have h3 : 0 < kozubowskiFactor α v := kozubowskiFactor_pos hα hv
  positivity

/-! #### Contour-Integral Proof of the Stieltjes Identity for Mittag-Leffler Sampling -/

private lemma exp_alpha_mul_add_one_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {w : ℂ} (him : |w.im| ≤ Real.pi) :
    Complex.exp ((α : ℂ) * w) + 1 ≠ 0 := by
  intro h
  have hexp : Complex.exp ((α : ℂ) * w) = -1 := eq_neg_of_add_eq_zero_left h
  have hsin : Real.sin (α * w.im) = 0 := by
    have h1 := congrArg Complex.im hexp
    rw [Complex.exp_im, show ((α : ℂ) * w).im = α * w.im by simp] at h1
    simp only [Complex.neg_im, Complex.one_im, neg_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
  have habs : |α * w.im| < Real.pi := by
    rw [abs_mul, abs_of_pos hα0]
    nlinarith [mul_le_mul_of_nonneg_left him hα0.le, Real.pi_pos]
  have hzero : α * w.im = 0 := by
    rcases lt_trichotomy (α * w.im) 0 with hlt | heq | hgt
    · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [(abs_lt.mp habs).1])
      rw [Real.sin_neg, hsin, neg_zero] at hpos; exact absurd hpos (lt_irrefl _)
    · exact heq
    · linarith [Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp habs).2]
  have hre := congrArg Complex.re hexp
  rw [Complex.exp_re, show ((α : ℂ) * w).im = α * w.im by simp, hzero, Real.cos_zero,
    mul_one] at hre
  simp only [Complex.neg_re, Complex.one_re] at hre
  linarith [Real.exp_pos ((α : ℂ) * w).re]

private lemma exp_eq_ofReal_iff_eq_log {s : ℝ} (hs : 0 < s) {w : ℂ} (him : |w.im| ≤ Real.pi) :
    Complex.exp w = (s : ℂ) ↔ w = ((Real.log s : ℝ) : ℂ) := by
  constructor
  · intro h
    have h0 : Complex.exp ((Real.log s : ℝ) : ℂ) = (s : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hs]
    rw [← h0, Complex.exp_eq_exp_iff_exists_int] at h
    rcases h with ⟨k, hk⟩
    have himk : w.im = k * (2 * Real.pi) := by
      have h1 := congrArg Complex.im hk; simp at h1; linarith
    have hk0 : k = 0 := by
      rw [himk, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at him
      have hkz : |k| < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : |(k : ℝ)| < 1)
      exact Int.abs_lt_one_iff.mp hkz
    subst hk0; simpa using hk
  · intro h; rw [h, ← Complex.ofReal_exp, Real.exp_log hs]

private lemma one_sub_abs_cos_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < 1 - |Real.cos (α * Real.pi)| := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  have hsq : |Real.cos (α * Real.pi)| ^ 2 < 1 := by
    rw [sq_abs]; nlinarith [Real.sin_sq_add_cos_sq (α * Real.pi), sq_pos_of_pos hsin]
  nlinarith [abs_nonneg (Real.cos (α * Real.pi))]

private lemma quad_cos_ge (α t : ℝ) (ht : 0 ≤ t) :
    (1 - |Real.cos (α * Real.pi)|) * (t ^ 2 + 1) ≤
      t ^ 2 + 2 * t * Real.cos (α * Real.pi) + 1 := by
  have h1 : 2 * t * (-|Real.cos (α * Real.pi)|) ≤ 2 * t * Real.cos (α * Real.pi) :=
    mul_le_mul_of_nonneg_left (neg_abs_le _) (by linarith)
  nlinarith [sq_nonneg (t - 1), abs_nonneg (Real.cos (α * Real.pi))]

private lemma quad_cos_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) (ht : 0 ≤ t) :
    0 < t ^ 2 + 2 * t * Real.cos (α * Real.pi) + 1 := by
  have hc := one_sub_abs_cos_pos hα0 hα1
  have hpos : 0 < (1 - |Real.cos (α * Real.pi)|) * (t ^ 2 + 1) := by positivity
  linarith [quad_cos_ge α t ht]

private lemma stieltjes_horiz_sub {α s x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    let K : ℂ → ℂ := fun w ↦
      Complex.exp ((α : ℂ) * w) / ((Complex.exp w - (s : ℂ)) * (Complex.exp ((α : ℂ) * w) + 1))
    K ((x : ℂ) + ((-(Real.pi) : ℝ) : ℂ) * I) - K ((x : ℂ) + ((Real.pi : ℝ) : ℂ) * I) =
      (2 * Complex.I * (Real.sin (α * Real.pi) : ℂ)) *
        ((Real.exp (α * x) /
          ((Real.exp x + s) *
            (Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (α * Real.pi) + 1)) : ℝ) :
          ℂ) := by
  intro K
  set A : ℂ := ((Real.exp (α * x) : ℝ) : ℂ)
  set ζ : ℂ := Complex.exp (((α * Real.pi : ℝ) : ℂ) * I)
  set ζinv : ℂ := Complex.exp (-(((α * Real.pi : ℝ) : ℂ) * I))
  have hζmul : ζ * ζinv = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hζ1 := Complex.exp_mul_I ((α * Real.pi : ℝ) : ℂ)
  have hζ2 := Complex.exp_mul_I (-((α * Real.pi : ℝ) : ℂ))
  simp only [neg_mul, Complex.cos_neg, Complex.sin_neg] at hζ2
  have hζadd : ζ + ζinv = (2 * Real.cos (α * Real.pi) : ℂ) := by
    rw [show ζ = Complex.exp (((α * Real.pi : ℝ) : ℂ) * I) from rfl,
      show ζinv = Complex.exp (-(((α * Real.pi : ℝ) : ℂ) * I)) from rfl, hζ1, hζ2]
    push_cast; ring
  have hζsub : ζ - ζinv = 2 * Complex.I * (Real.sin (α * Real.pi) : ℂ) := by
    rw [show ζ = Complex.exp (((α * Real.pi : ℝ) : ℂ) * I) from rfl,
      show ζinv = Complex.exp (-(((α * Real.pi : ℝ) : ℂ) * I)) from rfl, hζ1, hζ2]
    push_cast; ring
  have hexp_bot : Complex.exp ((x : ℂ) + ((-(Real.pi) : ℝ) : ℂ) * I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
      inv_neg, inv_one, ← Complex.ofReal_exp]; ring
  have hexp_top : Complex.exp ((x : ℂ) + ((Real.pi : ℝ) : ℂ) * I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]; ring
  have hα_bot : Complex.exp ((α : ℂ) * ((x : ℂ) + ((-(Real.pi) : ℝ) : ℂ) * I)) = A * ζinv := by
    rw [mul_add, Complex.exp_add]; congr 1
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
    · simp only [ζinv, Complex.ofReal_neg, Complex.ofReal_mul]; congr 1; ring
  have hα_top : Complex.exp ((α : ℂ) * ((x : ℂ) + ((Real.pi : ℝ) : ℂ) * I)) = A * ζ := by
    rw [mul_add, Complex.exp_add]; congr 1
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
    · simp only [ζ, Complex.ofReal_mul]; congr 1; ring
  have hden1 : A * ζinv + 1 ≠ 0 := hα_bot ▸
    exp_alpha_mul_add_one_ne_zero hα0 hα1 (by simp [abs_of_pos Real.pi_pos])
  have hden2 : A * ζ + 1 ≠ 0 := hα_top ▸
    exp_alpha_mul_add_one_ne_zero hα0 hα1 (by simp [abs_of_pos Real.pi_pos])
  have hxs : (Real.exp x : ℂ) + (s : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos (Real.exp_pos x) hs).ne'
  have hprod_den : (A * ζ + 1) * (A * ζinv + 1) =
      ((Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (α * Real.pi) + 1 : ℝ) : ℂ) := by
    have hAsq : A * A = (Real.exp (2 * α * x) : ℂ) := by
      simp only [A, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    calc (A * ζ + 1) * (A * ζinv + 1)
        = (A * A) * (ζ * ζinv) + A * (ζ + ζinv) + 1 := by ring
      _ = (Real.exp (2 * α * x) : ℂ) * 1 + A * (2 * Real.cos (α * Real.pi) : ℂ) + 1 := by
        rw [hAsq, hζmul, hζadd]
      _ = _ := by simp only [A]; push_cast; ring
  simp only [K, hexp_bot, hexp_top, hα_bot, hα_top]
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, ← hprod_den,
    show -(Real.exp x : ℂ) - (s : ℂ) = -((Real.exp x : ℂ) + (s : ℂ)) by ring]
  field_simp [hxs, hden1, hden2]
  linear_combination A * hζsub

private lemma integrable_stieltjes_exp {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ Real.exp (α * x) /
      ((Real.exp x + s) *
        (Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (α * Real.pi) + 1))) volume := by
  set c : ℝ := 1 - |Real.cos (α * Real.pi)|
  have hc : 0 < c := one_sub_abs_cos_pos hα0 hα1
  have hq_ge : ∀ x : ℝ, c * (Real.exp (α * x) ^ 2 + 1) ≤
      Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (α * Real.pi) + 1 := fun x ↦ by
    rw [show Real.exp (2 * α * x) = Real.exp (α * x) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring]
    exact quad_cos_ge α _ (Real.exp_pos _).le
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (α * x) /
      ((Real.exp x + s) *
        (Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (α * Real.pi) + 1))) := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div ?_ fun x ↦ ?_
    · fun_prop
    · have hq : 0 < Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (α * Real.pi) + 1 := by
        linarith [hq_ge x, mul_pos hc (by positivity : 0 < Real.exp (α * x) ^ 2 + 1)]
      exact (mul_pos (add_pos (Real.exp_pos x) hs) hq).ne'
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(α * x))) (Ioi 0) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine (((integrable_indicator_iff measurableSet_Ioi).mpr
        (integrableOn_exp_neg_Ioi 0)).comp_mul_left' hα0.ne').congr (ae_of_all _ fun x ↦ ?_)
      by_cases hx : 0 < x
      · simp [hx, mul_pos hα0 hx]
      · simp [hx, show ¬ 0 < α * x from fun h ↦ hx ((mul_pos_iff_of_pos_left hα0).mp h)]
    have hdom : IntegrableOn (fun x : ℝ ↦ (c * s)⁻¹ * Real.exp (α * x)) (Iic 0) volume := by
      have h3 : IntegrableOn (fun x : ℝ ↦ Real.exp (α * x)) (Iio 0) volume := by
        simpa only [neg_Ioi, neg_zero, mul_neg, neg_neg] using h2.comp_neg
      exact (h3.congr_set_ae Iio_ae_eq_Iic.symm).const_mul (c * s)⁻¹
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    have hden_ge : c * s ≤ (Real.exp x + s) *
        (Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (α * Real.pi) + 1) := by
      have hq' : c ≤ Real.exp (2 * α * x) +
          2 * Real.exp (α * x) * Real.cos (α * Real.pi) + 1 := by
        nlinarith [hq_ge x, sq_nonneg (Real.exp (α * x))]
      nlinarith [mul_le_mul (by linarith [Real.exp_pos x] : s ≤ Real.exp x + s)
        hq' hc.le (add_pos (Real.exp_pos x) hs).le]
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (le_trans (mul_pos hc hs).le hden_ge)),
      mul_comm (c * s)⁻¹, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hc hs) hden_ge
  · refine ((integrableOn_exp_neg_Ioi 0).const_mul c⁻¹).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have hq' : c * Real.exp (α * x) ≤
        Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (α * Real.pi) + 1 := by
      nlinarith [hq_ge x, sq_nonneg (Real.exp (α * x) - 1)]
    have hden_ge : Real.exp x * (c * Real.exp (α * x)) ≤ (Real.exp x + s) *
        (Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (α * Real.pi) + 1) :=
      mul_le_mul (by linarith) hq' (by positivity) (add_pos (Real.exp_pos x) hs).le
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (le_trans (by positivity) hden_ge))]
    calc Real.exp (α * x) / ((Real.exp x + s) *
            (Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (α * Real.pi) + 1))
        ≤ Real.exp (α * x) / (Real.exp x * (c * Real.exp (α * x))) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_ge
      _ = c⁻¹ * Real.exp (-x) := by
          rw [Real.exp_neg]
          field_simp [hc.ne', (Real.exp_pos (α * x)).ne', (Real.exp_pos x).ne']

/-- Key Stieltjes integral identity underlying Kozubowski's Mittag-Leffler representation: for
$\alpha \in (0, 1)$ and $s > 0$,
$$\frac{\sin(\alpha \pi)}{\pi} \int_0^\infty
  \frac{u^{\alpha - 1}}{(u + s)(u^{2\alpha} + 2 u^\alpha \cos(\alpha \pi) + 1)}\,du
  = \frac{s^{\alpha - 1}}{s^\alpha + 1}$$
(`sections/method.tex:230-235`). -/
theorem stieltjes_integral_mittagLeffler {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    (Real.sin (α * Real.pi) / Real.pi) *
        ∫ u in Ioi (0 : ℝ),
          u ^ (α - 1) / ((u + s) * (u ^ (2 * α) + 2 * u ^ α * Real.cos (α * Real.pi) + 1)) =
      s ^ (α - 1) / (s ^ α + 1) := by
  let w₀ : ℂ := ((Real.log s : ℝ) : ℂ)
  let K : ℂ → ℂ := fun w ↦
    Complex.exp ((α : ℂ) * w) / ((Complex.exp w - (s : ℂ)) * (Complex.exp ((α : ℂ) * w) + 1))
  let F : ℂ → ℂ := fun w ↦
    (dslope Complex.exp w₀ w)⁻¹ * (Complex.exp ((α : ℂ) * w) / (Complex.exp ((α : ℂ) * w) + 1))
  have hexpw₀ : Complex.exp w₀ = (s : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hs]
  have hFw₀ : F w₀ = ((s ^ (α - 1) / (s ^ α + 1) : ℝ) : ℂ) := by
    have hαw₀ : Complex.exp ((α : ℂ) * w₀) = ((s ^ α : ℝ) : ℂ) := by
      rw [show (α : ℂ) * w₀ = ((α * Real.log s : ℝ) : ℂ) by simp [w₀],
        ← Complex.ofReal_exp, mul_comm α (Real.log s), ← Real.rpow_def_of_pos hs]
    simp only [F, dslope_same, Complex.deriv_exp, hexpw₀, hαw₀]
    rw [Real.rpow_sub hs, Real.rpow_one]; push_cast
    field_simp [hs.ne', (add_pos (Real.rpow_pos_of_pos hs α) zero_lt_one).ne']
  have hFK : ∀ w : ℂ, w ≠ w₀ → (w - w₀)⁻¹ • F w = K w := fun w hw ↦ by
    simp only [F, K, smul_eq_mul, dslope_of_ne _ hw, slope_def_field, hexpw₀, inv_div]
    field_simp [sub_ne_zero.mpr hw]
  have hF_diff : ∀ w : ℂ, |w.im| ≤ Real.pi → DifferentiableAt ℂ F w := fun w hw ↦ by
    have hd_diff : DifferentiableAt ℂ (dslope Complex.exp w₀) w :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_exp.differentiableOn).differentiableAt Filter.univ_mem
    have hd_ne : dslope Complex.exp w₀ w ≠ 0 := by
      by_cases hww₀ : w = w₀
      · subst hww₀; rw [dslope_same, Complex.deriv_exp, hexpw₀]; exact_mod_cast hs.ne'
      · rw [dslope_of_ne _ hww₀, slope_def_field, hexpw₀]
        exact div_ne_zero (sub_ne_zero.mpr fun h ↦ hww₀ ((exp_eq_ofReal_iff_eq_log hs hw).mp h))
          (sub_ne_zero.mpr hww₀)
    have hα_diff : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp ((α : ℂ) * z)) w :=
      (Complex.differentiable_exp.comp
        ((differentiable_const _).mul differentiable_id)).differentiableAt
    exact (hd_diff.inv hd_ne).mul
      (hα_diff.div (hα_diff.add (differentiableAt_const 1))
        (exp_alpha_mul_add_one_ne_zero hα0 hα1 hw))
  let fℝ : ℝ → ℝ := fun x ↦
    Real.exp (α * x) / ((Real.exp x + s) *
      (Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (α * Real.pi) + 1))
  have hrect : ∀ R : ℝ, |Real.log s| < R →
      (2 * Complex.I * (Real.sin (α * Real.pi) : ℂ)) * ((∫ x in (-R)..R, fℝ x : ℝ) : ℂ) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, K ((R : ℂ) + (y : ℂ) * I)) -
        Complex.I * (∫ y in (-Real.pi)..Real.pi, K (((-R : ℝ) : ℂ) + (y : ℂ) * I)) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((s ^ (α - 1) / (s ^ α + 1) : ℝ) : ℂ) := by
    intro R hR
    have hcauchy := Complex.integral_boundary_rect_sub_inv_smul
      (by simp [w₀]; linarith [(abs_lt.mp hR).1] : -R < w₀.re)
      (by simp [w₀]; linarith [(abs_lt.mp hR).2] : w₀.re < R)
      (by simp [w₀, Real.pi_pos] : -Real.pi < w₀.im)
      (by simp [w₀, Real.pi_pos] : w₀.im < Real.pi)
      fun z hz ↦ hF_diff z (abs_le.mpr hz.2)
    have hne_im : ∀ (y₀ : ℝ), y₀ ≠ 0 → ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * I ≠ w₀ := fun y₀ hy x h ↦
      hy (by simpa [w₀] using congrArg Complex.im h)
    have hne_re : ∀ (x₀ : ℝ), x₀ ≠ Real.log s → ∀ y : ℝ, (x₀ : ℂ) + (y : ℂ) * I ≠ w₀ :=
      fun x₀ hx y h ↦ hx (by simpa [w₀] using congrArg Complex.re h)
    have hint_h : ∀ (y₀ : ℝ), |y₀| ≤ Real.pi → y₀ ≠ 0 →
        IntervalIntegrable (fun x : ℝ ↦ K ((x : ℂ) + (y₀ : ℂ) * I)) volume (-R) R :=
      fun y₀ hy₀ hne0 ↦ ContinuousOn.intervalIntegrable fun x _ ↦ by
        have hne := hne_im y₀ hne0 x
        have him : |((x : ℂ) + (y₀ : ℂ) * I).im| ≤ Real.pi := by simpa using hy₀
        have hd1 : Complex.exp ((x : ℂ) + (y₀ : ℂ) * I) - (s : ℂ) ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hne ((exp_eq_ofReal_iff_eq_log hs him).mp h)
        have hd2 : Complex.exp ((α : ℂ) * ((x : ℂ) + (y₀ : ℂ) * I)) + 1 ≠ 0 :=
          exp_alpha_mul_add_one_ne_zero hα0 hα1 him
        have hnum : ContinuousAt
            (fun t : ℝ ↦ Complex.exp ((α : ℂ) * ((t : ℂ) + (y₀ : ℂ) * I))) x := by fun_prop
        have hden : ContinuousAt (fun t : ℝ ↦
            (Complex.exp ((t : ℂ) + (y₀ : ℂ) * I) - (s : ℂ)) *
              (Complex.exp ((α : ℂ) * ((t : ℂ) + (y₀ : ℂ) * I)) + 1)) x := by fun_prop
        exact (hnum.div hden (mul_ne_zero hd1 hd2)).continuousWithinAt
    rw [intervalIntegral.integral_congr fun x _ ↦
        hFK _ (hne_im (-Real.pi) (by linarith [Real.pi_pos]) x),
      intervalIntegral.integral_congr fun x _ ↦ hFK _ (hne_im Real.pi Real.pi_pos.ne' x),
      intervalIntegral.integral_congr fun y _ ↦ hFK _ (hne_re R (by linarith [(abs_lt.mp hR).2]) y),
      intervalIntegral.integral_congr fun y _ ↦
        hFK _ (hne_re (-R) (by linarith [(abs_lt.mp hR).1]) y),
      hFw₀] at hcauchy
    have hhoriz : (∫ x in (-R)..R, K ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I)) -
        (∫ x in (-R)..R, K ((x : ℂ) + ((Real.pi : ℝ) : ℂ) * I)) =
        (2 * Complex.I * (Real.sin (α * Real.pi) : ℂ)) * ((∫ x in (-R)..R, fℝ x : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_sub
        (hint_h (-Real.pi) (by simp [abs_of_pos Real.pi_pos]) (by linarith [Real.pi_pos]))
        (hint_h Real.pi (by simp [abs_of_pos Real.pi_pos]) Real.pi_pos.ne')]
      rw [intervalIntegral.integral_congr fun x _ ↦ stieltjes_horiz_sub (x := x) hα0 hα1 hs,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [hhoriz] at hcauchy
    simp only [smul_eq_mul] at hcauchy
    exact hcauchy
  have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  have hright_lim : Tendsto
      (fun R : ℝ ↦ ∫ y in (-Real.pi)..Real.pi, K ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ 4 * Real.exp (-R) * (2 * Real.pi)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (max (Real.log (2 * s)) (Real.log 2 / α))] with R hR
      have hRs : 2 * s < Real.exp R := by
        rw [← Real.exp_log (by linarith : 0 < 2 * s)]
        exact Real.exp_lt_exp.mpr (lt_of_le_of_lt (le_max_left _ _) hR)
      have hRα : 2 < Real.exp (α * R) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_lt_exp.mpr
          (by have := lt_of_le_of_lt (le_max_right _ _) hR; rwa [div_lt_iff₀ hα0, mul_comm] at this)
      have hbound : ∀ y ∈ uIoc (-Real.pi) Real.pi,
          ‖K ((R : ℂ) + (y : ℂ) * I)‖ ≤ 4 * Real.exp (-R) := fun y _ ↦ by
        have hn1 : ‖Complex.exp ((α : ℂ) * ((R : ℂ) + (y : ℂ) * I))‖ = Real.exp (α * R) := by
          rw [Complex.norm_exp]; simp
        have hn2 : ‖Complex.exp ((R : ℂ) + (y : ℂ) * I)‖ = Real.exp R := by
          rw [Complex.norm_exp]; simp
        have hd1 : Real.exp R / 2 ≤ ‖Complex.exp ((R : ℂ) + (y : ℂ) * I) - (s : ℂ)‖ := by
          have htri := norm_sub_norm_le (Complex.exp ((R : ℂ) + (y : ℂ) * I)) (s : ℂ)
          rw [hn2, Complex.norm_real, Real.norm_of_nonneg hs.le] at htri; linarith
        have hd2 : Real.exp (α * R) / 2 ≤
            ‖Complex.exp ((α : ℂ) * ((R : ℂ) + (y : ℂ) * I)) + 1‖ := by
          have htri := norm_sub_norm_le (Complex.exp ((α : ℂ) * ((R : ℂ) + (y : ℂ) * I))) (-1 : ℂ)
          rw [sub_neg_eq_add, hn1, norm_neg, norm_one] at htri; linarith
        simp only [K, norm_div, norm_mul, hn1]
        calc Real.exp (α * R) / (‖Complex.exp ((R : ℂ) + (y : ℂ) * I) - (s : ℂ)‖ *
              ‖Complex.exp ((α : ℂ) * ((R : ℂ) + (y : ℂ) * I)) + 1‖)
            ≤ Real.exp (α * R) / ((Real.exp R / 2) * (Real.exp (α * R) / 2)) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
                (mul_le_mul hd1 hd2 (by positivity) (le_trans (by positivity) hd1))
          _ = 4 * Real.exp (-R) := by
              rw [Real.exp_neg]; field_simp [(Real.exp_pos R).ne', (Real.exp_pos (α * R)).ne']
              norm_num
      simpa only [hlen] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
    · simpa using (((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 4).mul_const
        (2 * Real.pi))
  have hleft_lim : Tendsto
      (fun R : ℝ ↦ ∫ y in (-Real.pi)..Real.pi, K (((-R : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ (4 / s) * Real.exp (-α * R) * (2 * Real.pi)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (max (-Real.log (s / 2)) (Real.log 2 / α))] with R hR
      have hRs : Real.exp (-R) < s / 2 := by
        rw [← Real.exp_log (by linarith : 0 < s / 2)]
        exact Real.exp_lt_exp.mpr (by linarith [lt_of_le_of_lt (le_max_left _ _) hR])
      have hRα : Real.exp (-α * R) < 1 / 2 := by
        have h1 : Real.log 2 < α * R := by
          have := lt_of_le_of_lt (le_max_right _ _) hR; rwa [div_lt_iff₀ hα0, mul_comm] at this
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
        exact Real.exp_lt_exp.mpr (by rw [one_div, Real.log_inv]; linarith)
      have hbound : ∀ y ∈ uIoc (-Real.pi) Real.pi,
          ‖K (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 4 / s * Real.exp (-α * R) := fun y _ ↦ by
        have hn1 : ‖Complex.exp ((α : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ =
            Real.exp (-α * R) := by rw [Complex.norm_exp]; simp [mul_neg, neg_mul]
        have hn2 : ‖Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ = Real.exp (-R) := by
          rw [Complex.norm_exp]; simp
        have hd1 : s / 2 ≤ ‖Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I) - (s : ℂ)‖ := by
          have htri := norm_sub_norm_le (s : ℂ) (Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I))
          rw [norm_sub_rev, hn2, Complex.norm_real, Real.norm_of_nonneg hs.le] at htri; linarith
        have hd2 : (1 / 2 : ℝ) ≤
            ‖Complex.exp ((α : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * I)) + 1‖ := by
          have htri := norm_sub_norm_le (1 : ℂ)
            (-Complex.exp ((α : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * I)))
          rw [sub_neg_eq_add, norm_neg, hn1, norm_one,
            add_comm (1 : ℂ) (Complex.exp _)] at htri
          linarith
        simp only [K, norm_div, norm_mul, hn1]
        calc Real.exp (-α * R) / (‖Complex.exp (((-R : ℝ) : ℂ) + (y : ℂ) * I) - (s : ℂ)‖ *
              ‖Complex.exp ((α : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * I)) + 1‖)
            ≤ Real.exp (-α * R) / ((s / 2) * (1 / 2)) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
                (mul_le_mul hd1 hd2 (by norm_num) (le_trans (by positivity) hd1))
          _ = 4 / s * Real.exp (-α * R) := by field_simp [hs.ne']; ring
      simpa only [hlen] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
    · have hneg : Tendsto (fun R : ℝ ↦ -α * R) atTop atBot := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα0)
      simpa using (((Real.tendsto_exp_atBot.comp hneg).const_mul (4 / s)).mul_const (2 * Real.pi))
  have hhoriz_lim := intervalIntegral_tendsto_integral (integrable_stieltjes_exp hα0 hα1 hs)
    tendsto_neg_atTop_atBot tendsto_id
  have hlhs_lim : Tendsto (fun R : ℝ ↦
      (2 * Complex.I * (Real.sin (α * Real.pi) : ℂ)) * ((∫ x in (-R)..R, fℝ x : ℝ) : ℂ) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, K ((R : ℂ) + (y : ℂ) * I)) -
        Complex.I * (∫ y in (-Real.pi)..Real.pi, K (((-R : ℝ) : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 ((2 * Complex.I * (Real.sin (α * Real.pi) : ℂ)) * ((∫ x : ℝ, fℝ x : ℝ) : ℂ))) := by
    simpa using ((((Complex.continuous_ofReal.tendsto _).comp hhoriz_lim).const_mul
      (2 * Complex.I * (Real.sin (α * Real.pi) : ℂ))).add (hright_lim.const_mul Complex.I)).sub
      (hleft_lim.const_mul Complex.I)
  have hconst_lim : Tendsto (fun R : ℝ ↦
      (2 * Complex.I * (Real.sin (α * Real.pi) : ℂ)) * ((∫ x in (-R)..R, fℝ x : ℝ) : ℂ) +
        Complex.I * (∫ y in (-Real.pi)..Real.pi, K ((R : ℂ) + (y : ℂ) * I)) -
        Complex.I * (∫ y in (-Real.pi)..Real.pi, K (((-R : ℝ) : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 ((2 * (Real.pi : ℂ) * Complex.I) * ((s ^ (α - 1) / (s ^ α + 1) : ℝ) : ℂ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop |Real.log s|] with R hR
    exact (hrect R hR).symm
  have heqR : (Real.sin (α * Real.pi) / Real.pi) * (∫ x : ℝ, fℝ x) = s ^ (α - 1) / (s ^ α + 1) := by
    have him := congrArg Complex.im (tendsto_nhds_unique hlhs_lim hconst_lim)
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one] at him
    have h2 : Real.sin (α * Real.pi) * (∫ x : ℝ, fℝ x) = Real.pi * (s ^ (α - 1) / (s ^ α + 1)) := by
      linarith
    rw [div_mul_eq_mul_div, h2, mul_div_cancel_left₀ _ Real.pi_pos.ne']
  have hcomp : ∫ x : ℝ, fℝ x =
      ∫ u in Ioi (0 : ℝ),
        u ^ (α - 1) / ((u + s) * (u ^ (2 * α) + 2 * u ^ α * Real.cos (α * Real.pi) + 1)) := by
    rw [← MeasureTheory.integral_comp_exp]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [fℝ, smul_eq_mul, ← Real.exp_mul]
    rw [show x * (2 * α) = 2 * α * x by ring, show x * α = α * x by ring, mul_div_assoc',
      ← Real.exp_add, show x + x * (α - 1) = α * x by ring]
  rwa [hcomp] at heqR

/-! #### Exact Laplace Transform and Law of Kozubowski's Generator -/

private lemma integral_rpow_Ioo_zero_one {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ a = (a + 1)⁻¹ := by
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a)), Real.one_rpow,
    Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero, one_div]

private lemma hasDerivAt_kozubowskiFactor {α v : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (kozubowskiFactor α)
      (-(Real.pi / Real.sin (α * Real.pi)) * (kozubowskiFactor α v) ^ (1 - α) *
        ((kozubowskiFactor α v) ^ (2 * α) +
          2 * (kozubowskiFactor α v) ^ α * Real.cos (α * Real.pi) + 1)) v := by
  set w : ℝ → ℝ := fun x ↦
    Real.sin (α * Real.pi) * (Real.cos (α * Real.pi * x) / Real.sin (α * Real.pi * x)) -
      Real.cos (α * Real.pi)
  have hsinv := sin_alpha_pi_mul_pos hα0 hα1 hv
  have hsinα := Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  have hwpos : 0 < w v := kozubowskiBracket_pos hα0 hα1 hv
  have hlin : HasDerivAt (fun x : ℝ ↦ α * Real.pi * x) (α * Real.pi) v := by
    simpa using (hasDerivAt_id v).const_mul (α * Real.pi)
  have hcot : HasDerivAt (fun x : ℝ ↦ Real.cos (α * Real.pi * x) / Real.sin (α * Real.pi * x))
      (-(α * Real.pi) / Real.sin (α * Real.pi * v) ^ 2) v := by
    refine (((Real.hasDerivAt_cos _).comp v hlin).div ((Real.hasDerivAt_sin _).comp v hlin)
      hsinv.ne').congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq (α * Real.pi * v)
    simp only [Function.comp_apply]
    field_simp [hsinv.ne']; nlinarith
  have hw' : HasDerivAt w
      (-(α * Real.pi * Real.sin (α * Real.pi) / Real.sin (α * Real.pi * v) ^ 2)) v := by
    refine ((hcot.const_mul (Real.sin (α * Real.pi))).sub_const
      (Real.cos (α * Real.pi))).congr_deriv (by ring)
  have htrig : Real.sin (α * Real.pi) ^ 2 / Real.sin (α * Real.pi * v) ^ 2 =
      w v ^ 2 + 2 * w v * Real.cos (α * Real.pi) + 1 := by
    have hsc1 := Real.sin_sq_add_cos_sq (α * Real.pi)
    have hsc2 := Real.sin_sq_add_cos_sq (α * Real.pi * v)
    have h1 : w v + Real.cos (α * Real.pi) =
        Real.sin (α * Real.pi) * (Real.cos (α * Real.pi * v) / Real.sin (α * Real.pi * v)) := by
      simp [w]
    have h2 : (w v + Real.cos (α * Real.pi)) ^ 2 + Real.sin (α * Real.pi) ^ 2 =
        w v ^ 2 + 2 * w v * Real.cos (α * Real.pi) + 1 := by nlinarith
    rw [← h2, h1]; field_simp [hsinv.ne']; nlinarith
  have hpow := hw'.rpow_const (p := 1 / α) (Or.inl hwpos.ne')
  refine hpow.congr_deriv ?_
  have hfv : kozubowskiFactor α v = (w v) ^ (1 / α) := rfl
  have h1 : (kozubowskiFactor α v) ^ (1 - α) = (w v) ^ (1 / α - 1) := by
    rw [hfv, ← Real.rpow_mul hwpos.le]; congr 1; field_simp [hα0.ne']
  have h2 : (kozubowskiFactor α v) ^ α = w v := by
    rw [hfv, ← Real.rpow_mul hwpos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have h3 : (kozubowskiFactor α v) ^ (2 * α) = w v ^ 2 := by
    rw [hfv, ← Real.rpow_mul hwpos.le, show 1 / α * (2 * α) = 2 by field_simp [hα0.ne'],
      Real.rpow_two]
  rw [h1, h2, h3, ← htrig]
  field_simp [hα0.ne', hsinα.ne', hsinv.ne']

private lemma kozubowskiFactor_image_Ioo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    kozubowskiFactor α '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩; exact kozubowskiFactor_pos ⟨hα0, hα1.le⟩ hv
  · intro hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hsinα := Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos)
      (by nlinarith [Real.pi_pos])
    have hc1 : Continuous (fun v : ℝ ↦ Real.sin (α * Real.pi * (1 - v))) := by fun_prop
    have hc2 : Continuous (fun v : ℝ ↦ Real.sin (α * Real.pi * v)) := by fun_prop
    have hlim0 : Tendsto (kozubowskiFactor α) (𝓝[>] 0) atTop := by
      have hnum : Tendsto (fun v : ℝ ↦ Real.sin (α * Real.pi * (1 - v))) (𝓝[>] 0)
          (𝓝 (Real.sin (α * Real.pi))) := by
        simpa using (hc1.tendsto 0).mono_left nhdsWithin_le_nhds
      have hden0 : Tendsto (fun v : ℝ ↦ Real.sin (α * Real.pi * v)) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hc2.tendsto 0).mono_left nhdsWithin_le_nhds,
          by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
             exact sin_alpha_pi_mul_pos hα0 hα1 hv⟩
      have hdiv : Tendsto (fun v : ℝ ↦
          Real.sin (α * Real.pi * (1 - v)) / Real.sin (α * Real.pi * v)) (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv, Function.comp_apply] using
          hnum.pos_mul_atTop hsinα (tendsto_inv_nhdsGT_zero.comp hden0)
      refine ((tendsto_rpow_atTop (one_div_pos.mpr hα0)).comp hdiv).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
      rw [Function.comp_apply, kozubowskiFactor_def, kozubowskiBracket_eq_sin_div_sin hα0 hα1 hv]
    have hlim1 : Tendsto (kozubowskiFactor α) (𝓝[<] 1) (𝓝 0) := by
      have hnum : Tendsto (fun v : ℝ ↦ Real.sin (α * Real.pi * (1 - v))) (𝓝[<] 1) (𝓝 0) := by
        simpa using (hc1.tendsto 1).mono_left nhdsWithin_le_nhds
      have hden : Tendsto (fun v : ℝ ↦ Real.sin (α * Real.pi * v)) (𝓝[<] 1)
          (𝓝 (Real.sin (α * Real.pi))) := by
        simpa using (hc2.tendsto 1).mono_left nhdsWithin_le_nhds
      have hdiv : Tendsto (fun v : ℝ ↦
          Real.sin (α * Real.pi * (1 - v)) / Real.sin (α * Real.pi * v)) (𝓝[<] 1) (𝓝 0) := by
        have h := hnum.div hden hsinα.ne'
        rw [zero_div] at h
        exact h
      have hrc : ContinuousAt (fun x : ℝ ↦ x ^ (1 / α)) 0 :=
        ContinuousAt.rpow_const continuousAt_id (Or.inr (one_div_pos.mpr hα0).le)
      have hrpow : Tendsto (fun v : ℝ ↦
          (Real.sin (α * Real.pi * (1 - v)) / Real.sin (α * Real.pi * v)) ^ (1 / α))
          (𝓝[<] 1) (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hα0).ne'] using
          hrc.tendsto.comp hdiv
      refine hrpow.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
      rw [kozubowskiFactor_def, kozubowskiBracket_eq_sin_div_sin hα0 hα1 hv]
    rcases ((hlim0.eventually (eventually_gt_atTop y)).and (Ioo_mem_nhdsGT zero_lt_one)).exists with
      ⟨v₁, hy₁, hv₁⟩
    rcases ((hlim1.eventually (Iio_mem_nhds hy0)).and (Ioo_mem_nhdsLT zero_lt_one)).exists with
      ⟨v₂, hy₂, hv₂⟩
    have hcont : ContinuousOn (kozubowskiFactor α) (Ioo 0 1) := fun v hv ↦
      (hasDerivAt_kozubowskiFactor hα0 hα1 hv).continuousAt.continuousWithinAt
    by_cases hle : v₁ ≤ v₂
    · have hsub : Icc v₁ v₂ ⊆ Ioo 0 1 := fun x hx ↦
        ⟨lt_of_lt_of_le hv₁.1 hx.1, lt_of_le_of_lt hx.2 hv₂.2⟩
      rcases intermediate_value_Icc' hle (hcont.mono hsub) ⟨hy₂.le, hy₁.le⟩ with ⟨v, hv, hvy⟩
      exact ⟨v, hsub hv, hvy⟩
    · push Not at hle
      have hsub : Icc v₂ v₁ ⊆ Ioo 0 1 := fun x hx ↦
        ⟨lt_of_lt_of_le hv₂.1 hx.1, lt_of_le_of_lt hx.2 hv₁.2⟩
      rcases intermediate_value_Icc hle.le (hcont.mono hsub) ⟨hy₂.le, hy₁.le⟩ with ⟨v, hv, hvy⟩
      exact ⟨v, hsub hv, hvy⟩

private lemma ae_mem_unifSquare :
    ∀ᵐ p : ℝ × ℝ ∂unifSquare, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  have _ := isProbabilityMeasure_volume_Ioo
  have h1 : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), u ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  rw [unifSquare_def]
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
    (h1.mono fun _ hu ↦ h1.mono fun _ hv ↦ ⟨hu, hv⟩)

private lemma measurable_kozubowskiSample (α γ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ kozubowskiSample α γ p.1 p.2) := by
  unfold kozubowskiSample kozubowskiFactor
  fun_prop

/-- Exact Laplace transform of Kozubowski's random variate on the unit square: for all
$\alpha \in (0, 1]$, $\gamma \ne 0$, and $s \ge 0$,
$$\mathbb{E}_{(U, V) \sim \mathrm{Unif}((0,1)^2)}\big[e^{-s Z_\alpha(U, V)}\big]
  = \frac{|\gamma|}{|\gamma| + s^\alpha}$$
(`sections/method.tex:230-235`). -/
theorem integral_exp_neg_mul_kozubowskiSample {α γ s : ℝ} (hα : α ∈ Ioc 0 1) (hγ : γ ≠ 0)
    (hs : 0 ≤ s) :
    ∫ p, Real.exp (-s * kozubowskiSample α γ p.1 p.2) ∂unifSquare =
      |γ| / (|γ| + s ^ α) := by
  have _ := isProbabilityMeasure_volume_Ioo
  have _ := isProbabilityMeasure_unifSquare
  have hγpos : 0 < |γ| := abs_pos.mpr hγ
  rcases hs.eq_or_lt with rfl | hspos
  · simp [Real.zero_rpow hα.1.ne', div_self hγpos.ne']
  have hint : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-s * kozubowskiSample α γ p.1 p.2))
      unifSquare := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-s * kozubowskiSample α γ p.1 p.2)) :=
      Real.measurable_exp.comp (measurable_const.mul (measurable_kozubowskiSample α γ))
    refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable ?_
    filter_upwards [ae_mem_unifSquare] with p hp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [kozubowskiSample_pos hα hγ hp.1 hp.2])
  rcases hα.2.eq_or_lt with rfl | hα1
  · rw [unifSquare_def, integral_prod _ hint]
    have hinner : ∀ u ∈ Ioo (0 : ℝ) 1,
        ∫ v in Ioo (0 : ℝ) 1, Real.exp (-s * kozubowskiSample 1 γ u v) = u ^ (s / |γ|) := by
      intro u hu
      have hconst : ∀ v : ℝ, Real.exp (-s * kozubowskiSample 1 γ u v) = u ^ (s / |γ|) := fun v ↦ by
        rw [kozubowskiSample_one, Real.rpow_def_of_pos hu.1]
        congr 1; field_simp [hγpos.ne']
      simp_rw [hconst]; simp
    rw [setIntegral_congr_fun measurableSet_Ioo hinner,
      integral_rpow_Ioo_zero_one (div_nonneg hspos.le hγpos.le), Real.rpow_one]
    field_simp [hγpos.ne', (add_pos hγpos hspos).ne']; ring
  · set c : ℝ := s / |γ| ^ (1 / α)
    have hc : 0 < c := div_pos hspos (Real.rpow_pos_of_pos hγpos _)
    rw [unifSquare_def, integral_prod_symm _ hint]
    have hinner : ∀ v ∈ Ioo (0 : ℝ) 1,
        ∫ u in Ioo (0 : ℝ) 1, Real.exp (-s * kozubowskiSample α γ u v) =
          (1 + c * kozubowskiFactor α v)⁻¹ := fun v hv ↦ by
      have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1,
          Real.exp (-s * kozubowskiSample α γ u v) = u ^ (c * kozubowskiFactor α v) :=
        fun u hu ↦ by
          rw [kozubowskiSample_def, Real.rpow_def_of_pos hu.1, Real.rpow_neg hγpos.le]
          congr 1; simp only [c]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        integral_rpow_Ioo_zero_one
          (mul_nonneg hc.le (kozubowskiFactor_pos ⟨hα.1, hα1.le⟩ hv).le), add_comm]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner]
    let h' : ℝ → ℝ := fun v ↦
      -(Real.pi / Real.sin (α * Real.pi)) * (kozubowskiFactor α v) ^ (1 - α) *
        ((kozubowskiFactor α v) ^ (2 * α) +
          2 * (kozubowskiFactor α v) ^ α * Real.cos (α * Real.pi) + 1)
    have hsinα := Real.sin_pos_of_pos_of_lt_pi (mul_pos hα.1 Real.pi_pos)
      (by nlinarith [Real.pi_pos])
    have hh'_neg : ∀ v ∈ Ioo (0 : ℝ) 1, h' v < 0 := fun v hv ↦ by
      set y := kozubowskiFactor α v
      have hy : 0 < y := kozubowskiFactor_pos ⟨hα.1, hα1.le⟩ hv
      have hq : 0 < y ^ (2 * α) + 2 * y ^ α * Real.cos (α * Real.pi) + 1 := by
        rw [show y ^ (2 * α) = (y ^ α) ^ 2 by rw [← Real.rpow_two, ← Real.rpow_mul hy.le]; ring_nf]
        exact quad_cos_pos hα.1 hα1 _ (Real.rpow_pos_of_pos hy α).le
      have hpos : 0 < (Real.pi / Real.sin (α * Real.pi)) * y ^ (1 - α) *
          (y ^ (2 * α) + 2 * y ^ α * Real.cos (α * Real.pi) + 1) := by positivity
      simp only [h']; linarith
    have hinj : InjOn (kozubowskiFactor α) (Ioo 0 1) :=
      (strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
        (fun v hv ↦ (hasDerivAt_kozubowskiFactor hα.1 hα1 hv).continuousAt.continuousWithinAt)
        (fun v hv ↦ by
          rw [interior_Ioo] at hv
          rw [(hasDerivAt_kozubowskiFactor hα.1 hα1 hv).deriv]
          exact hh'_neg v hv)).injOn
    let g : ℝ → ℝ := fun y ↦
      (1 + c * y)⁻¹ * ((Real.sin (α * Real.pi) / Real.pi) *
        (y ^ (α - 1) / (y ^ (2 * α) + 2 * y ^ α * Real.cos (α * Real.pi) + 1)))
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := kozubowskiFactor α) (f' := h') measurableSet_Ioo
      (fun v hv ↦ (hasDerivAt_kozubowskiFactor hα.1 hα1 hv).hasDerivWithinAt) hinj g
    rw [kozubowskiFactor_image_Ioo hα.1 hα1] at hchg
    have hcancel : ∫ v in Ioo (0 : ℝ) 1, |h' v| • g (kozubowskiFactor α v) =
        ∫ v in Ioo (0 : ℝ) 1, (1 + c * kozubowskiFactor α v)⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      set y := kozubowskiFactor α v
      have hy : 0 < y := kozubowskiFactor_pos ⟨hα.1, hα1.le⟩ hv
      have hq : 0 < y ^ (2 * α) + 2 * y ^ α * Real.cos (α * Real.pi) + 1 := by
        rw [show y ^ (2 * α) = (y ^ α) ^ 2 by rw [← Real.rpow_two, ← Real.rpow_mul hy.le]; ring_nf]
        exact quad_cos_pos hα.1 hα1 _ (Real.rpow_pos_of_pos hy α).le
      have hpow_mul : y ^ (1 - α) * y ^ (α - 1) = 1 := by
        rw [← Real.rpow_add hy, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
      rw [smul_eq_mul, abs_of_neg (hh'_neg v hv)]
      simp only [h', g, y, neg_mul, neg_neg]
      have hcore : (Real.pi / Real.sin (α * Real.pi)) * y ^ (1 - α) *
          (y ^ (2 * α) + 2 * y ^ α * Real.cos (α * Real.pi) + 1) *
          ((Real.sin (α * Real.pi) / Real.pi) *
            (y ^ (α - 1) / (y ^ (2 * α) + 2 * y ^ α * Real.cos (α * Real.pi) + 1))) = 1 := by
        calc _ = ((Real.pi / Real.sin (α * Real.pi)) * (Real.sin (α * Real.pi) / Real.pi)) *
                (y ^ (1 - α) * y ^ (α - 1)) *
                ((y ^ (2 * α) + 2 * y ^ α * Real.cos (α * Real.pi) + 1) /
                 (y ^ (2 * α) + 2 * y ^ α * Real.cos (α * Real.pi) + 1)) := by ring
          _ = 1 := by
              rw [hpow_mul, div_self hq.ne', mul_one, mul_one, div_mul_div_comm,
                mul_comm Real.pi (Real.sin (α * Real.pi)),
                div_self (mul_ne_zero hsinα.ne' Real.pi_pos.ne')]
      linear_combination (1 + c * y)⁻¹ * hcore
    rw [← hcancel, ← hchg]
    have hpull : ∫ y in Ioi (0 : ℝ), g y =
        c⁻¹ * ((Real.sin (α * Real.pi) / Real.pi) *
          ∫ y in Ioi (0 : ℝ),
            y ^ (α - 1) /
              ((y + c⁻¹) * (y ^ (2 * α) + 2 * y ^ α * Real.cos (α * Real.pi) + 1))) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      simp only [g, show 1 + c * y = c * (y + c⁻¹) by field_simp [hc.ne']; ring, div_eq_mul_inv,
        mul_inv]
      ring
    rw [hpull, stieltjes_integral_mittagLeffler hα.1 hα1 (inv_pos.mpr hc)]
    have hcα : c ^ α = s ^ α / |γ| := by
      simp only [c]
      rw [Real.div_rpow hspos.le (Real.rpow_pos_of_pos hγpos _).le,
        ← Real.rpow_mul hγpos.le, one_div_mul_cancel hα.1.ne', Real.rpow_one]
    have hcinv1 : c⁻¹ * (c⁻¹) ^ (α - 1) = (c ^ α)⁻¹ := by
      rw [Real.inv_rpow hc.le, Real.rpow_sub hc, Real.rpow_one]
      field_simp [hc.ne', (Real.rpow_pos_of_pos hc α).ne']
    rw [mul_div_assoc', hcinv1, Real.inv_rpow hc.le, hcα]
    have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hspos α
    field_simp [hγpos.ne', hsα.ne', (add_pos hγpos hsα).ne']

/-- Exact distribution theorem for Kozubowski's Mittag-Leffler generator (Eq. (33),
`sections/method.tex:230-235`): pushing forward the uniform distribution on $(0, 1)^2$ by
`kozubowskiSample α γ` recovers `ProbabilityTheory.mittagLefflerMeasure α |γ|` for all
$\alpha \in (0, 1]$ and $\gamma \ne 0$. -/
theorem map_kozubowskiSample_eq_mittagLefflerMeasure {α γ : ℝ} (hα : α ∈ Ioc 0 1) (hγ : γ ≠ 0) :
    unifSquare.map (fun p : ℝ × ℝ ↦ kozubowskiSample α γ p.1 p.2) =
      mittagLefflerMeasure α |γ| := by
  have _ := isProbabilityMeasure_volume_Ioo
  have _ := isProbabilityMeasure_unifSquare
  have hγpos : 0 < |γ| := abs_pos.mpr hγ
  have _ := isProbabilityMeasure_mittagLefflerMeasure hα hγpos
  let Z : ℝ × ℝ → ℝ := fun p ↦ kozubowskiSample α γ p.1 p.2
  have hZm : Measurable Z := measurable_kozubowskiSample α γ
  let μ₁ : Measure ℝ := unifSquare.map Z
  let μ₂ : Measure ℝ := mittagLefflerMeasure α |γ|
  have _ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (μ₁.map Real.toNNReal) :=
    (Measure.isProbabilityMeasure_map_iff continuous_real_toNNReal.measurable.aemeasurable).mpr
      inferInstance
  have _ : IsProbabilityMeasure (μ₂.map Real.toNNReal) :=
    (Measure.isProbabilityMeasure_map_iff continuous_real_toNNReal.measurable.aemeasurable).mpr
      inferInstance
  have hae₁ : ∀ᵐ t ∂μ₁, 0 ≤ t := by
    have h := (ae_map_iff hZm.aemeasurable (measurableSet_Ici (a := (0 : ℝ)))).mpr
      (ae_mem_unifSquare.mono fun p hp ↦ (kozubowskiSample_pos hα hγ hp.1 hp.2).le)
    exact h
  have hae₂ : ∀ᵐ t ∂μ₂, 0 ≤ t :=
    (ae_pos_mittagLefflerMeasure α |γ|).mono fun _ h ↦ h.le
  have hν_eq : μ₁.map Real.toNNReal = μ₂.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun k ↦ ?_
    have hce : Continuous (fun x : ℝ≥0 ↦ Real.exp (-((k : ℝ) * (x : ℝ)))) := by fun_prop
    rw [TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_apply,
      integral_map continuous_real_toNNReal.measurable.aemeasurable hce.aestronglyMeasurable,
      integral_map continuous_real_toNNReal.measurable.aemeasurable hce.aestronglyMeasurable]
    have h1 : ∫ t, Real.exp (-((k : ℝ) * (t.toNNReal : ℝ))) ∂μ₁ =
        |γ| / (|γ| + (k : ℝ) ^ α) := by
      have hcongr : ∫ t, Real.exp (-((k : ℝ) * (t.toNNReal : ℝ))) ∂μ₁ =
          ∫ t, Real.exp (-(k : ℝ) * t) ∂μ₁ :=
        integral_congr_ae (hae₁.mono fun t ht ↦ by
          dsimp only; rw [Real.coe_toNNReal t ht, ← neg_mul])
      rw [hcongr, show μ₁ = unifSquare.map Z from rfl, integral_map hZm.aemeasurable
        (by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-(k : ℝ) * t))).aestronglyMeasurable]
      exact integral_exp_neg_mul_kozubowskiSample hα hγ (Nat.cast_nonneg k)
    have h2 : ∫ t, Real.exp (-((k : ℝ) * (t.toNNReal : ℝ))) ∂μ₂ =
        |γ| / (|γ| + (k : ℝ) ^ α) := by
      have hcongr : ∫ t, Real.exp (-((k : ℝ) * (t.toNNReal : ℝ))) ∂μ₂ =
          ∫ t, Real.exp (-(k : ℝ) * t) ∂μ₂ :=
        integral_congr_ae (hae₂.mono fun t ht ↦ by
          dsimp only; rw [Real.coe_toNNReal t ht, ← neg_mul])
      rw [hcongr]
      exact integral_exp_neg_mul_mittagLefflerMeasure hα hγpos (Nat.cast_nonneg k)
    rw [h1, h2]
  have hback : ∀ (μ : Measure ℝ), (∀ᵐ t ∂μ, 0 ≤ t) →
      (μ.map Real.toNNReal).map NNReal.toReal = μ := fun μ hμ ↦ by
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
    have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[μ] id :=
      hμ.mono fun t ht ↦ Real.coe_toNNReal t ht
    rw [Measure.map_congr hae, Measure.map_id]
  exact (hback μ₁ hae₁).symm.trans ((congrArg (Measure.map NNReal.toReal) hν_eq).trans
    (hback μ₂ hae₂))

/-- Evaluation $E_2(-\pi^2) = \cos(\pi) = -1$ witnessing sign change and non-monotonicity of the
Mittag-Leffler function for $\alpha > 1$ (`sections/method.tex:235`). -/
theorem mittagLefflerOne_two_neg_pi_sq :
    Real.mittagLefflerOne 2 (-Real.pi ^ 2) = -1 := by
  rw [Real.mittagLefflerOne_def, Real.mittagLeffler_two_one_neg_sq, Real.cos_pi]

/-- For $\alpha = 2 > 1$, the map $t \mapsto E_2(-t)$ is not antitone on $[0, \infty)$
($E_2(-\pi^2) = -1 < 1 = E_2(-(2\pi)^2)$) and therefore cannot serve as a survival function of a
probability distribution (`sections/method.tex:235`). -/
theorem not_antitoneOn_mittagLefflerOne_two_neg :
    ¬ AntitoneOn (fun t : ℝ ↦ Real.mittagLefflerOne 2 (-t)) (Ici 0) := by
  intro hanti
  have hineq := hanti (sq_nonneg Real.pi) (sq_nonneg (2 * Real.pi))
    (by nlinarith [Real.pi_pos] : Real.pi ^ 2 ≤ (2 * Real.pi) ^ 2)
  have hv2 : Real.mittagLefflerOne 2 (-(2 * Real.pi) ^ 2) = 1 := by
    rw [Real.mittagLefflerOne_def, Real.mittagLeffler_two_one_neg_sq, Real.cos_two_pi]
  linarith [mittagLefflerOne_two_neg_pi_sq, hv2]

end KozubowskiSampling

end Papers.arxiv_2303_15458
