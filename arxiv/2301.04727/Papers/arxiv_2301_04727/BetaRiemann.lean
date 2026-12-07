module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iain Burge, Michel Barbeau, Joaquin
   Garcia-Alfaro, "A Quantum Algorithm for Shapley Value Estimation", arXiv:2301.04727 (v4),
   https://arxiv.org/abs/2301.04727v4, DOI: https://doi.org/10.1109/QCE57702.2023.00024. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitGates
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2301_04727.ShapleyValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beta Integrals, Trigonometric Riemann Sums, Controlled Rotations, and Shapley Weight Convergence

Formalization of the analytic and circuit-preparation core of Section VI
of Iain Burge, Michel Barbeau, and Joaquin Garcia-Alfaro, *Quantum Algorithms for Shapley Value
Calculation* (`arXiv:2301.04727v4`).

## Main declarations

- `Papers.arxiv_2301_04727.betaIntegrand`, `Papers.arxiv_2301_04727.betaIntegral`:
  the modified beta function $\beta_{n, m} = \int_0^1 x^m (1 - x)^{n - m} \, dx$ (Definition 5).
- `Papers.arxiv_2301_04727.betaIntegral_zero_right`,
  `Papers.arxiv_2301_04727.betaIntegral_self`,
  `Papers.arxiv_2301_04727.betaIntegral_succ`,
  `Papers.arxiv_2301_04727.betaIntegral_recurrence`: Lemma 1
  establishing the boundary values $\beta_{n, 0} = \beta_{n, n} = \frac{1}{n + 1}$ and recurrence
  $\beta_{n, m} = \frac{m}{n - (m - 1)} \beta_{n, m - 1}$.
- `Papers.arxiv_2301_04727.betaIntegral_eq_shapleyWeight`: Theorem 3 proving
  $\beta_{n, m} = \gamma(n, m)$ for $0 \le m \le n$.
- `Papers.arxiv_2301_04727.riemannSum`: general Riemann sum of a function on a partition
  (Definition 6).
- `Papers.arxiv_2301_04727.trigPartition`, `Papers.arxiv_2301_04727.trigWidth`,
  `Papers.arxiv_2301_04727.trigSample`: the trigonometric partition
  $t_\ell(k) = \sin^2(\pi k / 2^{\ell + 1})$, subinterval widths
  $w_\ell(k) = t_\ell(k + 1) - t_\ell(k)$, and sample heights $t'_\ell(k) = t_{\ell + 1}(2k + 1)$.
- `Papers.arxiv_2301_04727.ryGate`,
  `Papers.arxiv_2301_04727.controlledRotationAngle`,
  `Papers.arxiv_2301_04727.controlledRotationCircuit`,
  `Papers.arxiv_2301_04727.controlledRotationCircuit_mem_unitaryGroup`,
  `Papers.arxiv_2301_04727.controlledRotationCircuit_mulVec_single`,
  `Papers.arxiv_2301_04727.controlledRotationGateCount`: the complex single-qubit $R_y(\theta)$
  gate via `QuantumInformation.rotYBool` (`boolEquivFinTwo`) and the $\ell$-qubit controlled
  rotation circuit $R_\ell$ built from `QuantumInformation.controlledGate` (Figure 1).
- `Papers.arxiv_2301_04727.literalFig1Angle`,
  `Papers.arxiv_2301_04727.literalFig1Circuit`,
  `Papers.arxiv_2301_04727.not_literalFig1Circuit_eq_trigSample`,
  `Papers.arxiv_2301_04727.literalFig1Circuit_two_mulVec_zero_ne_controlledRotationCircuit`:
  formal verification of the Figure 1 (`main.tex:569`, `Images/controlledRotationCircuit.png`)
  doubled-angle / omitted-gate discrepancy at $\ell = 2, k = 0$.
- `Papers.arxiv_2301_04727.betaRiemannApprox`,
  `Papers.arxiv_2301_04727.abs_betaRiemannApprox_sub_shapleyWeight_le`,
  `Papers.arxiv_2301_04727.tendsto_betaRiemannApprox_shapleyWeight`: Theorem 4 proving that the
  trigonometric Riemann sum asymptotically approaches $\gamma(n, m)$ as $\ell \to \infty$, with
  explicit $O(2^{-\ell})$ convergence rate.
- `Papers.arxiv_2301_04727.betaRiemannApprox_two_two_zero`,
  `Papers.arxiv_2301_04727.betaRiemannApprox_two_two_one`,
  `Papers.arxiv_2301_04727.betaRiemannApprox_two_two_two`: exact closed-form radical evaluations
  for $\ell = 2$, $n = 2$.

## Source correspondence

- `main.tex`, Section VI:
  - Definition 5 (Beta function, lines 464–469): `betaIntegrand`, `betaIntegral`
  - Lemma 1 (`\label{lem:recurrence}`, lines 470–501): `betaIntegral_zero_right`,
    `betaIntegral_self`, `betaIntegral_succ`, `betaIntegral_recurrence`
  - Theorem 3 (lines 503–524): `betaIntegral_eq_shapleyWeight`
  - Definition 6 (Riemann sum, lines 528–534): `riemannSum`
  - Partition $P_\ell$, widths $w_\ell(k)$, sample points $t'_\ell(k)$ (lines 549–582):
    `trigPartition`, `trigWidth`, `trigSample`, `sum_trigWidth`, `trigSample_mem_Icc`
  - Figure 1 (`\label{fig:controlledRotationCircuit}`, lines 567–584): `ryGate`,
    `ryGate_mul_ryGate`, `ryGate_mem_unitaryGroup`, `QuantumInformation.controlledGate`,
    `controlledRotationAngle`, `controlledRotationCircuit`,
    `controlledRotationCircuit_mem_unitaryGroup`,
    `sum_testBit_mul_pi_div_pow_eq_controlledRotationAngle`,
    `controlledRotationCircuit_mulVec_single`, `controlledRotationGateCount`
  - Theorem 4 (`\label{eq:riemannSumApproachesGamma}`, lines 684–713): `trigWidth_le_pi_sq`,
    `betaRiemannApprox`, `abs_betaRiemannApprox_sub_shapleyWeight_le`,
    `tendsto_betaRiemannApprox_shapleyWeight`

## Formalization Notes

- Section VI, Figure 1 (`\label{fig:controlledRotationCircuit}`, `main.tex:569`,
  `Images/controlledRotationCircuit.png`, `arXiv:2301.04727v4`): the diagram literally labels
  only $\ell - 1$ controlled rotations $R_y(\pi/2), R_y(\pi/4), \dots, R_y(\pi/2^{\ell - 1})$
  followed by an unconditional $R_y(\pi/2^\ell)$ rotation, doubling every rotation angle by $2$
  and omitting the controlled $R_y(\pi/2^\ell)$ gate relative to the required target amplitudes
  $t'_\ell(k) = \sin^2(\pi(2k + 1) / 2^{\ell + 2})$ (`main.tex:578–580`). In particular, at
  $\ell = 2, k = 0$, the literal circuit yields $|1\rangle$-probability $\sin^2(\pi / 8) >
  \sin^2(\pi / 16) = t'_2(0)$ (`literalFig1Angle`, `literalFig1Circuit`,
  `not_literalFig1Circuit_eq_trigSample`,
  `literalFig1Circuit_two_mulVec_zero_ne_controlledRotationCircuit`).
-/

public section

namespace Papers.arxiv_2301_04727

open scoped Kronecker

/-! ### Definition 5, Lemma 1, and Theorem 3: The modified beta function $\beta_{n, m}$ -/

/-- The integrand $x^m (1 - x)^{n - m}$ of the modified beta function $\beta_{n, m}$. -/
def betaIntegrand (n m : ℕ) (x : ℝ) : ℝ :=
  x ^ m * (1 - x) ^ (n - m)

lemma betaIntegrand_def (n m : ℕ) (x : ℝ) :
    betaIntegrand n m x = x ^ m * (1 - x) ^ (n - m) := by rfl

@[simp]
lemma betaIntegrand_zero_right (n : ℕ) (x : ℝ) :
    betaIntegrand n 0 x = (1 - x) ^ n := by
  simp [betaIntegrand]

@[simp]
lemma betaIntegrand_self (n : ℕ) (x : ℝ) :
    betaIntegrand n n x = x ^ n := by
  simp [betaIntegrand]

lemma continuous_betaIntegrand (n m : ℕ) : Continuous (betaIntegrand n m) := by
  rw [show betaIntegrand n m = fun x ↦ x ^ m * (1 - x) ^ (n - m) from
    funext (betaIntegrand_def n m)]
  fun_prop

lemma intervalIntegrable_betaIntegrand (n m : ℕ) (a b : ℝ) :
    IntervalIntegrable (betaIntegrand n m) MeasureTheory.volume a b :=
  (continuous_betaIntegrand n m).intervalIntegrable a b

/-- **Definition 5** (Beta function, Section VI, line 464):
$$\beta_{n, m} = \int_0^1 x^m (1 - x)^{n - m} \, dx.$$ -/
noncomputable def betaIntegral (n m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, betaIntegrand n m x

lemma betaIntegral_def (n m : ℕ) :
    betaIntegral n m = ∫ x in (0 : ℝ)..1, betaIntegrand n m x := by rfl

/-- **Lemma 1, Case 1b** (`\label{lem:recurrence}`, line 474):
$\beta_{n, n} = \frac{1}{n + 1}$. -/
theorem betaIntegral_self (n : ℕ) :
    betaIntegral n n = 1 / ((n : ℝ) + 1) := by
  rw [betaIntegral_def]
  simp only [betaIntegrand_self, integral_pow]
  norm_num

/-- **Lemma 1, Case 1a** (`\label{lem:recurrence}`, line 474):
$\beta_{n, 0} = \frac{1}{n + 1}$. -/
theorem betaIntegral_zero_right (n : ℕ) :
    betaIntegral n 0 = 1 / ((n : ℝ) + 1) := by
  rw [betaIntegral_def]
  simp only [betaIntegrand_zero_right]
  have hcomp :=
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ n) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_self, sub_zero] at hcomp
  rw [hcomp, integral_pow]
  norm_num

/-- **Lemma 1, Case 2 (step form)** (`\label{lem:recurrence}`, line 476):
For $0 \le k < n$, $\beta_{n, k + 1} = \frac{k + 1}{n - k} \beta_{n, k}$. -/
theorem betaIntegral_succ {n k : ℕ} (hk : k < n) :
    betaIntegral n (k + 1) = (((k : ℝ) + 1) / ((n : ℝ) - (k : ℝ))) * betaIntegral n k := by
  have hk_le : k ≤ n := Nat.le_of_lt hk
  have hsub_pos : 0 < n - k := Nat.sub_pos_of_lt hk
  let F : ℝ → ℝ := fun x ↦ -(x ^ (k + 1) * (1 - x) ^ (n - k))
  let f : ℝ → ℝ := fun x ↦
    ((n : ℝ) - (k : ℝ)) * betaIntegrand n (k + 1) x - ((k : ℝ) + 1) * betaIntegrand n k x
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
      simpa using hasDerivAt_pow (k + 1) x
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (n - k))
        (((n - k : ℕ) : ℝ) * (1 - x) ^ (n - k - 1) * (-1)) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).pow (n - k)
    refine (h1.mul h2).neg.congr_deriv ?_
    dsimp [f, betaIntegrand]
    have hsub_one : n - k - 1 = n - (k + 1) := by omega
    rw [hsub_one, Nat.cast_sub hk_le]; push_cast; ring
  have hint_f : IntervalIntegrable f MeasureTheory.volume (0 : ℝ) 1 :=
    ((intervalIntegrable_betaIntegrand n (k + 1) 0 1).const_mul ((n : ℝ) - (k : ℝ))).sub
      ((intervalIntegrable_betaIntegrand n k 0 1).const_mul ((k : ℝ) + 1))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f
  have hF0 : F 0 = 0 := by dsimp [F]; rw [zero_pow (Nat.succ_ne_zero k), zero_mul, neg_zero]
  have hF1 : F 1 = 0 := by
    dsimp [F]; rw [sub_self, zero_pow (Nat.pos_iff_ne_zero.mp hsub_pos), mul_zero, neg_zero]
  rw [hF1, hF0, sub_self] at hFTC
  have hsplit : (∫ x in (0 : ℝ)..1, f x) =
      ((n : ℝ) - (k : ℝ)) * betaIntegral n (k + 1) - ((k : ℝ) + 1) * betaIntegral n k := by
    dsimp [f, betaIntegral]
    rw [intervalIntegral.integral_sub
      ((intervalIntegrable_betaIntegrand n (k + 1) 0 1).const_mul ((n : ℝ) - (k : ℝ)))
      ((intervalIntegrable_betaIntegrand n k 0 1).const_mul ((k : ℝ) + 1)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit] at hFTC
  have hsub_ne : (n : ℝ) - (k : ℝ) ≠ 0 := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
    linarith
  have hlin : ((n : ℝ) - (k : ℝ)) * betaIntegral n (k + 1) =
      ((k : ℝ) + 1) * betaIntegral n k := sub_eq_zero.mp hFTC
  calc
    betaIntegral n (k + 1) =
        (((n : ℝ) - (k : ℝ)) * betaIntegral n (k + 1)) / ((n : ℝ) - (k : ℝ)) := by
      rw [mul_div_cancel_left₀ _ hsub_ne]
    _ = (((k : ℝ) + 1) / ((n : ℝ) - (k : ℝ))) * betaIntegral n k := by
      rw [hlin, div_mul_eq_mul_div]

/-- **Lemma 1** (`\label{lem:recurrence}`, line 476):
For $0 < m \le n$, $\beta_{n, m} = \frac{m}{n - (m - 1)} \beta_{n, m - 1}$. -/
theorem betaIntegral_recurrence {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    betaIntegral n m = ((m : ℝ) / ((n : ℝ) - ((m : ℝ) - 1))) * betaIntegral n (m - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨k, rfl⟩
  have hk : k < n := hmn
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one, betaIntegral_succ hk]; push_cast; ring

/-- **Theorem 3** (Section VI, lines 503–505):
The beta function $\beta_{n, m}$ is equal to the Shapley weight function $\gamma(n, m)$
for all $0 \le m \le n$. -/
theorem betaIntegral_eq_shapleyWeight {n m : ℕ} (hmn : m ≤ n) :
    betaIntegral n m = shapleyWeight n m := by
  induction m with
  | zero =>
    rw [betaIntegral_zero_right, shapleyWeight_zero_right]
  | succ k ih =>
    have hk : k < n := hmn
    rw [betaIntegral_succ hk, ih (Nat.le_of_lt hk), ← shapleyWeight_succ hk]

/-! ### Definition 6 and trigonometric partition $P_\ell$ -/

/-- **Definition 6** (Riemann sum, Section VI, lines 528–534):
The Riemann sum $\sum_{k=0}^{s-1} (t_{k+1} - t_k) f(x_k)$ of a function $f$ with respect to
partition points $t$ and sample points $x$. -/
def riemannSum (f : ℝ → ℝ) (t x : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ k ∈ Finset.range s, (t (k + 1) - t k) * f (x k)

lemma riemannSum_def (f : ℝ → ℝ) (t x : ℕ → ℝ) (s : ℕ) :
    riemannSum f t x s = ∑ k ∈ Finset.range s, (t (k + 1) - t k) * f (x k) := by rfl

/-- The trigonometric partition point
$t_\ell(k) = \sin^2\left(\frac{\pi k}{2^{\ell + 1}}\right)$ for $k = 0, \dots, 2^\ell$
(Section VI, line 551). -/
noncomputable def trigPartition (ℓ k : ℕ) : ℝ :=
  Real.sin (Real.pi * (k : ℝ) / (2 : ℝ) ^ (ℓ + 1)) ^ 2

lemma trigPartition_def (ℓ k : ℕ) :
    trigPartition ℓ k = Real.sin (Real.pi * (k : ℝ) / (2 : ℝ) ^ (ℓ + 1)) ^ 2 := by rfl

/-- The width $w_\ell(k) = t_\ell(k + 1) - t_\ell(k)$ of the $k$-th subinterval of $P_\ell$
(Section VI, line 555). -/
noncomputable def trigWidth (ℓ k : ℕ) : ℝ :=
  trigPartition ℓ (k + 1) - trigPartition ℓ k

lemma trigWidth_def (ℓ k : ℕ) :
    trigWidth ℓ k = trigPartition ℓ (k + 1) - trigPartition ℓ k := by rfl

/-- The sample point $t'_\ell(k) = t_{\ell + 1}(2k + 1) =
\sin^2\left(\frac{\pi(2k + 1)}{2^{\ell + 2}}\right)$ for the $k$-th subinterval
(Section VI, line 580). -/
noncomputable def trigSample (ℓ k : ℕ) : ℝ :=
  trigPartition (ℓ + 1) (2 * k + 1)

lemma trigSample_def (ℓ k : ℕ) :
    trigSample ℓ k = trigPartition (ℓ + 1) (2 * k + 1) := by rfl

@[simp]
lemma trigPartition_zero (ℓ : ℕ) : trigPartition ℓ 0 = 0 := by
  simp [trigPartition]

@[simp]
lemma trigPartition_two_pow (ℓ : ℕ) : trigPartition ℓ (2 ^ ℓ) = 1 := by
  rw [trigPartition_def]
  have hpow : (2 : ℝ) ^ (ℓ + 1) = (2 : ℝ) ^ ℓ * 2 := by ring
  have h2ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  have harg : Real.pi * ((2 ^ ℓ : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 1) = Real.pi / 2 := by
    push_cast
    rw [hpow]
    field_simp
  rw [harg, Real.sin_pi_div_two, one_pow]

lemma trigPartition_nonneg (ℓ k : ℕ) : 0 ≤ trigPartition ℓ k :=
  sq_nonneg _

lemma trigPartition_le_one (ℓ k : ℕ) : trigPartition ℓ k ≤ 1 :=
  Real.sin_sq_le_one _

lemma trigSample_nonneg (ℓ k : ℕ) : 0 ≤ trigSample ℓ k :=
  trigPartition_nonneg (ℓ + 1) (2 * k + 1)

lemma trigSample_le_one (ℓ k : ℕ) : trigSample ℓ k ≤ 1 :=
  trigPartition_le_one (ℓ + 1) (2 * k + 1)

/-- The widths $w_\ell(k)$ sum to $1$ across $k \in \{0, \dots, 2^\ell - 1\}$. -/
@[simp]
theorem sum_trigWidth (ℓ : ℕ) :
    ∑ k ∈ Finset.range (2 ^ ℓ), trigWidth ℓ k = 1 := by
  simp_rw [trigWidth_def]
  rw [Finset.sum_range_sub (trigPartition ℓ) (2 ^ ℓ), trigPartition_two_pow,
    trigPartition_zero, sub_zero]

private lemma sin_sq_le_sin_sq_of_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi / 2) :
    Real.sin a ^ 2 ≤ Real.sin b ^ 2 := by
  have hsin_a : 0 ≤ Real.sin a :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha (hab.trans (hb.trans (by linarith [Real.pi_pos])))
  have hsin_le : Real.sin a ≤ Real.sin b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb hab
  exact pow_le_pow_left₀ hsin_a hsin_le 2

/-- For $0 \le k < 2^\ell$, $t_\ell(k) \le t'_\ell(k)$ (Section VI, line 581). -/
theorem trigPartition_le_trigSample {ℓ k : ℕ} (hk : k < 2 ^ ℓ) :
    trigPartition ℓ k ≤ trigSample ℓ k := by
  rw [trigPartition_def, trigSample_def, trigPartition_def]
  have hpow : (2 : ℝ) ^ (ℓ + 2) = (2 : ℝ) ^ (ℓ + 1) * 2 := by ring
  have ha : 0 ≤ Real.pi * (k : ℝ) / (2 : ℝ) ^ (ℓ + 1) := by positivity
  have hab : Real.pi * (k : ℝ) / (2 : ℝ) ^ (ℓ + 1) ≤
      Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 2) := by
    rw [hpow, div_mul_eq_div_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : (k : ℝ) * 2 ≤ ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpi : 0 ≤ Real.pi / (2 : ℝ) ^ (ℓ + 1) := by positivity
    calc
      Real.pi * (k : ℝ) / (2 : ℝ) ^ (ℓ + 1) * 2 =
          (Real.pi / (2 : ℝ) ^ (ℓ + 1)) * ((k : ℝ) * 2) := by ring
      _ ≤ (Real.pi / (2 : ℝ) ^ (ℓ + 1)) * ((2 * k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left this hpi
      _ = Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 1) := by ring
  have hb : Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 2) ≤ Real.pi / 2 := by
    have hk_cast : ((2 * k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) :=
      by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 ^ (ℓ + 1))
    rw [hpow, ← div_div]; gcongr
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
  exact sin_sq_le_sin_sq_of_Icc ha hab hb

/-- For $0 \le k < 2^\ell$, $t'_\ell(k) \le t_\ell(k + 1)$ (Section VI, line 581). -/
theorem trigSample_le_trigPartition_succ {ℓ k : ℕ} (hk : k < 2 ^ ℓ) :
    trigSample ℓ k ≤ trigPartition ℓ (k + 1) := by
  rw [trigSample_def, trigPartition_def, trigPartition_def]
  have hpow : (2 : ℝ) ^ (ℓ + 2) = (2 : ℝ) ^ (ℓ + 1) * 2 := by ring
  have ha : 0 ≤ Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 2) := by positivity
  have hab : Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 2) ≤
      Real.pi * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 1) := by
    rw [hpow, ← div_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : ((2 * k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * 2 := by push_cast; linarith
    have hpi : 0 ≤ Real.pi / (2 : ℝ) ^ (ℓ + 1) := by positivity
    calc
      Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 1) =
          (Real.pi / (2 : ℝ) ^ (ℓ + 1)) * ((2 * k + 1 : ℕ) : ℝ) := by ring
      _ ≤ (Real.pi / (2 : ℝ) ^ (ℓ + 1)) * (((k + 1 : ℕ) : ℝ) * 2) :=
        mul_le_mul_of_nonneg_left this hpi
      _ = Real.pi * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 1) * 2 := by ring
  have hb : Real.pi * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 1) ≤ Real.pi / 2 := by
    have hk_cast : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast (hk : k + 1 ≤ 2 ^ ℓ)
    have hpow' : (2 : ℝ) ^ (ℓ + 1) = (2 : ℝ) ^ ℓ * 2 := by ring
    rw [hpow', ← div_div]; gcongr
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
  exact sin_sq_le_sin_sq_of_Icc ha hab hb

/-- The sample point $t'_\ell(k)$ always lies in the subinterval
$[t_\ell(k), t_\ell(k + 1)]$ for $0 \le k < 2^\ell$ (Section VI, line 581). -/
theorem trigSample_mem_Icc {ℓ k : ℕ} (hk : k < 2 ^ ℓ) :
    trigSample ℓ k ∈ Set.Icc (trigPartition ℓ k) (trigPartition ℓ (k + 1)) :=
  ⟨trigPartition_le_trigSample hk, trigSample_le_trigPartition_succ hk⟩

theorem trigPartition_le_succ {ℓ k : ℕ} (hk : k < 2 ^ ℓ) :
    trigPartition ℓ k ≤ trigPartition ℓ (k + 1) :=
  (trigPartition_le_trigSample hk).trans (trigSample_le_trigPartition_succ hk)

theorem trigWidth_nonneg {ℓ k : ℕ} (hk : k < 2 ^ ℓ) : 0 ≤ trigWidth ℓ k :=
  sub_nonneg.mpr (trigPartition_le_succ hk)

/-! ### Mesh bound on $w_\ell(k)$ (Section VI, proof of Theorem 4) -/

/-- Trigonometric difference-of-squares identity:
$\sin^2 b - \sin^2 a = \sin(b - a) \sin(b + a)$. -/
lemma sin_sq_sub_sin_sq (a b : ℝ) :
    Real.sin b ^ 2 - Real.sin a ^ 2 = Real.sin (b - a) * Real.sin (b + a) := by
  rw [Real.sin_sub, Real.sin_add]
  have ha : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := Real.cos_sq' a
  have hb : Real.cos b ^ 2 = 1 - Real.sin b ^ 2 := Real.cos_sq' b
  calc
    Real.sin b ^ 2 - Real.sin a ^ 2 =
        Real.sin b ^ 2 * (1 - Real.sin a ^ 2) - (1 - Real.sin b ^ 2) * Real.sin a ^ 2 := by ring
    _ = Real.sin b ^ 2 * Real.cos a ^ 2 - Real.cos b ^ 2 * Real.sin a ^ 2 := by rw [ha, hb]
    _ = (Real.sin b * Real.cos a - Real.cos b * Real.sin a) *
          (Real.sin b * Real.cos a + Real.cos b * Real.sin a) := by ring

/-- The function $u \mapsto \sin^2 u$ is $1$-Lipschitz on $\mathbb{R}$:
$|\sin^2 b - \sin^2 a| \le |b - a|$. -/
lemma abs_sin_sq_sub_sin_sq_le (a b : ℝ) :
    |Real.sin b ^ 2 - Real.sin a ^ 2| ≤ |b - a| := by
  rw [sin_sq_sub_sin_sq, abs_mul]
  calc
    |Real.sin (b - a)| * |Real.sin (b + a)| ≤ |b - a| * 1 :=
      mul_le_mul Real.abs_sin_le_abs (Real.abs_sin_le_one (b + a)) (abs_nonneg _) (abs_nonneg _)
    _ = |b - a| := mul_one _

/-- For every $k$, the subinterval width satisfies
$|w_\ell(k)| \le \frac{\pi}{2^{\ell + 1}}$. -/
theorem abs_trigWidth_le (ℓ k : ℕ) : |trigWidth ℓ k| ≤ Real.pi / (2 : ℝ) ^ (ℓ + 1) := by
  rw [trigWidth_def, trigPartition_def, trigPartition_def]
  refine (abs_sin_sq_sub_sin_sq_le _ _).trans ?_
  have hdiff : Real.pi * ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 1) -
      Real.pi * (k : ℝ) / (2 : ℝ) ^ (ℓ + 1) = Real.pi / (2 : ℝ) ^ (ℓ + 1) := by push_cast; ring
  rw [hdiff, abs_of_pos (by positivity)]

/-- For all $\ell, k \in \mathbb{N}$, $w_\ell(k) \le \frac{\pi}{2^{\ell + 1}}$. -/
theorem trigWidth_le (ℓ k : ℕ) : trigWidth ℓ k ≤ Real.pi / (2 : ℝ) ^ (ℓ + 1) :=
  (le_abs_self _).trans (abs_trigWidth_le ℓ k)

/-- Bound on $w_\ell(k)$ from the proof of Theorem 4 (Section VI, line 702):
$$w_\ell(k) \le \frac{\pi^2}{2^{\ell + 2}}.$$ -/
theorem trigWidth_le_pi_sq (ℓ k : ℕ) :
    trigWidth ℓ k ≤ Real.pi ^ 2 / (2 : ℝ) ^ (ℓ + 2) := by
  refine (trigWidth_le ℓ k).trans ?_
  have hpow : (2 : ℝ) ^ (ℓ + 2) = (2 : ℝ) ^ (ℓ + 1) * 2 := by ring
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by positivity
  rw [hpow, ← div_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    Real.pi / (2 : ℝ) ^ (ℓ + 1) * 2 = (Real.pi * 2) / (2 : ℝ) ^ (ℓ + 1) := by ring
    _ ≤ (Real.pi * Real.pi) / (2 : ℝ) ^ (ℓ + 1) := by
      gcongr
    _ = Real.pi ^ 2 / (2 : ℝ) ^ (ℓ + 1) := by ring

/-! ### Figure 1: Controlled rotation circuit $R$ -/

/-- The single-qubit $Y$-rotation gate
$$R_y(\theta) = \begin{pmatrix} \cos(\theta / 2) & -\sin(\theta / 2) \\
\sin(\theta / 2) & \cos(\theta / 2) \end{pmatrix}$$
over $\mathbb{C}$ (Section VI, Figure 1 caption, line 570), obtained by reindexing
`QuantumInformation.rotYBool θ` via `QuantumInformation.boolEquivFinTwo`. -/
noncomputable def ryGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (QuantumInformation.rotYBool θ).reindex
    QuantumInformation.boolEquivFinTwo QuantumInformation.boolEquivFinTwo

lemma ryGate_def (θ : ℝ) :
    ryGate θ =
      (QuantumInformation.rotYBool θ).reindex
        QuantumInformation.boolEquivFinTwo QuantumInformation.boolEquivFinTwo := by rfl

@[simp] lemma ryGate_zero_zero (θ : ℝ) : ryGate θ 0 0 = ((Real.cos (θ / 2) : ℝ) : ℂ) := by
  simp [ryGate_def, QuantumInformation.boolEquivFinTwo_symm_zero,
    QuantumInformation.rotYBool_false_false]

@[simp] lemma ryGate_zero_one (θ : ℝ) : ryGate θ 0 1 = -((Real.sin (θ / 2) : ℝ) : ℂ) := by
  simp [ryGate_def, QuantumInformation.boolEquivFinTwo_symm_zero,
    QuantumInformation.boolEquivFinTwo_symm_one, QuantumInformation.rotYBool_false_true]

@[simp] lemma ryGate_one_zero (θ : ℝ) : ryGate θ 1 0 = ((Real.sin (θ / 2) : ℝ) : ℂ) := by
  simp [ryGate_def, QuantumInformation.boolEquivFinTwo_symm_zero,
    QuantumInformation.boolEquivFinTwo_symm_one, QuantumInformation.rotYBool_true_false]

@[simp] lemma ryGate_one_one (θ : ℝ) : ryGate θ 1 1 = ((Real.cos (θ / 2) : ℝ) : ℂ) := by
  simp [ryGate_def, QuantumInformation.boolEquivFinTwo_symm_one,
    QuantumInformation.rotYBool_true_true]

/-- Composition of $R_y$ rotation gates adds their rotation angles:
$R_y(\theta_1) R_y(\theta_2) = R_y(\theta_1 + \theta_2)$. -/
theorem ryGate_mul_ryGate (θ₁ θ₂ : ℝ) : ryGate θ₁ * ryGate θ₂ = ryGate (θ₁ + θ₂) := by
  have hadd : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hadd, Real.cos_add, Real.sin_add] <;> ring

@[simp]
lemma ryGate_zero : ryGate 0 = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

@[simp]
lemma star_ryGate (θ : ℝ) : star (ryGate θ) = ryGate (-θ) := by
  ext r c; revert r c
  rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
    simp only [Matrix.star_apply, ryGate_zero_zero, ryGate_zero_one, ryGate_one_zero,
      ryGate_one_one, star_neg, RCLike.star_def, Complex.conj_ofReal, neg_div, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg, neg_neg]

/-- Every $R_y(\theta)$ rotation gate is unitary. -/
theorem ryGate_mem_unitaryGroup (θ : ℝ) : ryGate θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [ryGate_def, QuantumInformation.reindex_mem_unitaryGroup_iff]
  exact QuantumInformation.rotYBool_mem_unitaryGroup θ

/-- The cumulative rotation angle $\theta_\ell(k) = \frac{\pi(2k + 1)}{2^{\ell + 1}}$ applied by
the controlled rotation circuit $R$ in Figure 1 when
the partition register is in basis state $|k\rangle_{\text{Pt}}$. -/
noncomputable def controlledRotationAngle (ℓ k : ℕ) : ℝ :=
  Real.pi * (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (ℓ + 1)

lemma controlledRotationAngle_def (ℓ k : ℕ) :
    controlledRotationAngle ℓ k = Real.pi * (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (ℓ + 1) := by rfl

/-- Applying the controlled rotation gate $R_y(\theta_\ell(k))$ to $|0\rangle = (1, 0)^T$ yields
$\sqrt{1 - t'_\ell(k)} |0\rangle + \sqrt{t'_\ell(k)} |1\rangle$ for $0 \le k < 2^\ell$
(Section VI, line 578 and Figure 1). -/
theorem ryGate_controlledRotationAngle_zero {ℓ k : ℕ} (hk : k < 2 ^ ℓ) :
    Matrix.mulVec (ryGate (controlledRotationAngle ℓ k)) ![(1 : ℂ), 0] =
      ![((Real.sqrt (1 - trigSample ℓ k) : ℝ) : ℂ),
        ((Real.sqrt (trigSample ℓ k) : ℝ) : ℂ)] := by
  let α : ℝ := Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (ℓ + 2)
  have hhalf : controlledRotationAngle ℓ k / 2 = α := by
    dsimp [controlledRotationAngle, α]; push_cast; ring
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le : α ≤ Real.pi / 2 := by
    have hk_cast : ((2 * k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) :=
      by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 ^ (ℓ + 1))
    have hpow : (2 : ℝ) ^ (ℓ + 2) = (2 : ℝ) ^ (ℓ + 1) * 2 := by ring
    dsimp [α]; rw [hpow, ← div_div]; gcongr
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
  have hsin_nonneg : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα_nonneg (hα_le.trans (by linarith [Real.pi_pos]))
  have hcos_nonneg : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα_le⟩
  have hsample : trigSample ℓ k = Real.sin α ^ 2 := by simp [trigSample, trigPartition, α]
  have h1sample : 1 - trigSample ℓ k = Real.cos α ^ 2 := by rw [hsample, ← Real.cos_sq' α]
  ext b; revert b; rw [Fin.forall_fin_two]; constructor
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, ryGate_zero_zero]
    rw [hhalf, h1sample, Real.sqrt_sq hcos_nonneg]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, ryGate_one_zero]
    rw [hhalf, hsample, Real.sqrt_sq hsin_nonneg]

/-- `EuclideanSpace` formulation of `ryGate_controlledRotationAngle_zero`. -/
theorem toEuclideanLin_ryGate_controlledRotationAngle_zero {ℓ k : ℕ} (hk : k < 2 ^ ℓ) :
    Matrix.toEuclideanLin (ryGate (controlledRotationAngle ℓ k))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
      ((Real.sqrt (1 - trigSample ℓ k) : ℝ) : ℂ) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        ((Real.sqrt (trigSample ℓ k) : ℝ) : ℂ) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  rw [Matrix.toLpLin_apply]
  have hsingle : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp = ![(1 : ℂ), 0] := by
    ext i; fin_cases i <;> simp
  rw [hsingle, ryGate_controlledRotationAngle_zero hk]; ext b; fin_cases b <;> simp

private lemma one_kronecker_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U : Matrix β β ℂ} (hU : U ∈ Matrix.unitaryGroup β ℂ) :
    ((1 : Matrix α α ℂ) ⊗ₖ U) ∈ Matrix.unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  rw [hU, Matrix.one_kronecker_one]

/-- The full $\ell$-qubit controlled rotation circuit $R_\ell$
(`main.tex:578`, corrected Figure 1 `\label{fig:controlledRotationCircuit}`), built from
`QuantumInformation.controlledGate`: $\ell$ controlled rotations $R_y(\pi / 2^{\ell - j})$
controlled on bit $j \in \{0, \dots, \ell - 1\}$ of $|k\rangle_{\text{Pt}}$ followed by an
unconditional $R_y(\pi / 2^{\ell + 1})$ gate on the target qubit. -/
noncomputable def controlledRotationCircuit (ℓ : ℕ) :
    Matrix (Fin (2 ^ ℓ) × Fin 2) (Fin (2 ^ ℓ) × Fin 2) ℂ :=
  ((1 : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℂ) ⊗ₖ ryGate (Real.pi / (2 : ℝ) ^ (ℓ + 1))) *
    ((List.range ℓ).map fun j ↦
      QuantumInformation.controlledGate (fun k : Fin (2 ^ ℓ) ↦ k.val.testBit j = true)
        (ryGate (Real.pi / (2 : ℝ) ^ (ℓ - j)))).prod

lemma controlledRotationCircuit_def (ℓ : ℕ) :
    controlledRotationCircuit ℓ =
      ((1 : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℂ) ⊗ₖ ryGate (Real.pi / (2 : ℝ) ^ (ℓ + 1))) *
        ((List.range ℓ).map fun j ↦
          QuantumInformation.controlledGate (fun k : Fin (2 ^ ℓ) ↦ k.val.testBit j = true)
            (ryGate (Real.pi / (2 : ℝ) ^ (ℓ - j)))).prod := by rfl

/-- Total number of single- and two-qubit rotation gates in `controlledRotationCircuit ℓ`:
$\ell$ controlled-$R_y$ gates plus one unconditional $R_y$ gate, i.e. $\ell + 1$ gates
(linear in $\ell = O(\log an)$, matching the $O(an \log an)$ gate count in `main.tex:584`). -/
def controlledRotationGateCount (ℓ : ℕ) : ℕ := ℓ + 1

lemma controlledRotationGateCount_def (ℓ : ℕ) :
    controlledRotationGateCount ℓ = ℓ + 1 := by rfl

/-- The full controlled rotation circuit `controlledRotationCircuit ℓ` is unitary. -/
theorem controlledRotationCircuit_mem_unitaryGroup (ℓ : ℕ) :
    controlledRotationCircuit ℓ ∈ Matrix.unitaryGroup (Fin (2 ^ ℓ) × Fin 2) ℂ := by
  rw [controlledRotationCircuit_def]
  refine Submonoid.mul_mem _ (one_kronecker_mem_unitaryGroup (ryGate_mem_unitaryGroup _)) ?_
  refine Submonoid.list_prod_mem _ fun g hg ↦ ?_
  rcases List.mem_map.mp hg with ⟨j, _, rfl⟩
  exact QuantumInformation.controlledGate_mem_unitaryGroup _ (ryGate_mem_unitaryGroup _)

/-- Binary-expansion angle identity: for $0 \le k < 2^\ell$, summing the unconditional angle
$\pi / 2^{\ell + 1}$ with the bit-controlled angles $\pi / 2^{\ell - j}$ equals
`controlledRotationAngle ℓ k`. -/
theorem sum_testBit_mul_pi_div_pow_eq_controlledRotationAngle {ℓ k : ℕ} (hk : k < 2 ^ ℓ) :
    Real.pi / (2 : ℝ) ^ (ℓ + 1) +
        ∑ j ∈ Finset.range ℓ, (if k.testBit j then Real.pi / (2 : ℝ) ^ (ℓ - j) else 0) =
      controlledRotationAngle ℓ k := by
  have hbits : ∑ j ∈ Finset.range ℓ, (if k.testBit j then 2 ^ j else 0) = k := by
    have hbn := QuantumInformation.bitsToNat_natToBits hk
    rw [QuantumInformation.bitsToNat_def] at hbn
    simp only [QuantumInformation.natToBits_apply] at hbn
    simpa [Fin.sum_univ_eq_sum_range (fun j ↦ if k.testBit j = true then 2 ^ j else 0)] using hbn
  have hnat : (∑ j ∈ Finset.range ℓ, (if k.testBit j then (2 : ℝ) ^ j else 0)) = (k : ℝ) := by
    exact_mod_cast hbits
  have hsum :
      (∑ j ∈ Finset.range ℓ, if k.testBit j then Real.pi / (2 : ℝ) ^ (ℓ - j) else 0) =
        (Real.pi / (2 : ℝ) ^ ℓ) * (k : ℝ) := by
    rw [← hnat, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hpow : (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (ℓ - j) * (2 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt (Finset.mem_range.mp hj))]
    cases k.testBit j
    · simp
    · simp only [↓reduceIte]
      have hne1 : (2 : ℝ) ^ (ℓ - j) ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ j ≠ 0 := by positivity
      rw [hpow]; field_simp
  rw [hsum, controlledRotationAngle_def, show (2 : ℝ) ^ (ℓ + 1) = (2 : ℝ) ^ ℓ * 2 by ring]
  field_simp; ring

private lemma list_prod_controlledGate_ryGate_apply (ℓ : ℕ) (idx : ℕ → ℕ) (ang : ℕ → ℝ) :
    ∀ (n : ℕ) (x y : Fin (2 ^ ℓ) × Fin 2),
      ((List.range n).map fun j ↦
        QuantumInformation.controlledGate (fun k : Fin (2 ^ ℓ) ↦ k.val.testBit (idx j) = true)
          (ryGate (ang j))).prod x y =
        if x.1 = y.1 then
          ryGate (∑ j ∈ Finset.range n, if x.1.val.testBit (idx j) then ang j else 0) x.2 y.2
        else 0
  | 0, ⟨k₁, b₁⟩, ⟨k₂, b₂⟩ => by
    by_cases hk : k₁ = k₂ <;> simp [Matrix.one_apply, Prod.ext_iff, hk]
  | n + 1, ⟨k₁, b₁⟩, ⟨k₂, b₂⟩ => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Matrix.mul_apply, Fintype.sum_prod_type]
    have ih := list_prod_controlledGate_ryGate_apply ℓ idx ang n
    by_cases hk : k₁ = k₂
    · subst hk
      rw [Finset.sum_eq_single k₁
        (fun x _ hx ↦ Finset.sum_eq_zero fun b _ ↦ by
          rw [ih (k₁, b₁) (x, b)]
          simp [Ne.symm hx])
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ k₁)))]
      have hsub (b : Fin 2) :
          ((List.range n).map fun j ↦
            QuantumInformation.controlledGate (fun k : Fin (2 ^ ℓ) ↦ k.val.testBit (idx j) = true)
              (ryGate (ang j))).prod (k₁, b₁) (k₁, b) =
            ryGate (∑ j ∈ Finset.range n, if k₁.val.testBit (idx j) then ang j else 0) b₁ b := by
        rw [ih (k₁, b₁) (k₁, b)]
        simp
      simp only [hsub, QuantumInformation.controlledGate_apply, ↓reduceIte]
      rw [Finset.sum_range_succ]
      cases hkbit : k₁.val.testBit (idx n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Matrix.one_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [↓reduceIte]
        rw [← Matrix.mul_apply, ryGate_mul_ryGate]
    · rw [Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_]
      · exact (ite_eq_right_iff.mpr fun h ↦ absurd h hk).symm
      · rw [ih (k₁, b₁) (x, b), QuantumInformation.controlledGate_apply]
        by_cases hx : k₁ = x
        · subst hx; simp [hk]
        · simp [hx]

private lemma one_kronecker_ryGate_mul_controlled {ℓ : ℕ} (θ : ℝ)
    (f : Fin (2 ^ ℓ) → ℝ) (A : Matrix (Fin (2 ^ ℓ) × Fin 2) (Fin (2 ^ ℓ) × Fin 2) ℂ)
    (hA : ∀ x y, A x y = if x.1 = y.1 then ryGate (f x.1) x.2 y.2 else 0)
    (x y : Fin (2 ^ ℓ) × Fin 2) :
    (((1 : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℂ) ⊗ₖ ryGate θ) * A) x y =
      if x.1 = y.1 then ryGate (θ + f x.1) x.2 y.2 else 0 := by
  rcases x with ⟨k₁, b₁⟩; rcases y with ⟨k₂, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Finset.sum_eq_single k₁
      (fun x _ hx ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [Ne.symm hx])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ k₁)))]
    simp only [↓reduceIte]
    have hmul : (∑ b : Fin 2,
        ((1 : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℂ) ⊗ₖ ryGate θ) (k₁, b₁) (k₁, b) *
          A (k₁, b) (k₁, b₂)) =
        (ryGate θ * ryGate (f k₁)) b₁ b₂ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, hA (k₁, b) (k₁, b₂)]
      simp
    rw [hmul, ryGate_mul_ryGate]
  · rw [Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    rw [Matrix.kronecker_apply, hA (x, b) (k₂, b₂)]
    by_cases hx : k₁ = x
    · subst hx; simp [hk]
    · simp [hx]

lemma controlledRotationCircuit_apply (ℓ : ℕ) (x y : Fin (2 ^ ℓ) × Fin 2) :
    controlledRotationCircuit ℓ x y =
      if x.1 = y.1 then ryGate (controlledRotationAngle ℓ x.1.val) x.2 y.2 else 0 := by
  rw [controlledRotationCircuit_def]
  have hprod := list_prod_controlledGate_ryGate_apply ℓ (fun j ↦ j)
    (fun j ↦ Real.pi / (2 : ℝ) ^ (ℓ - j)) ℓ
  refine (one_kronecker_ryGate_mul_controlled (Real.pi / (2 : ℝ) ^ (ℓ + 1))
    (fun k ↦ ∑ j ∈ Finset.range ℓ, if k.val.testBit j then Real.pi / (2 : ℝ) ^ (ℓ - j) else 0)
    _ hprod x y).trans ?_
  by_cases hxy : x.1 = y.1
  · have hangle := sum_testBit_mul_pi_div_pow_eq_controlledRotationAngle x.1.isLt
    simp only [hxy, ↓reduceIte, hxy ▸ hangle]
  · simp [hxy]

/-- **Circuit action on computational basis states** (Section VI, `main.tex:578`):
acting `controlledRotationCircuit ℓ` on $|k\rangle_{\text{Pt}} |0\rangle$ yields
$\sqrt{1 - t'_\ell(k)} |k, 0\rangle + \sqrt{t'_\ell(k)} |k, 1\rangle$. -/
theorem controlledRotationCircuit_mulVec_single (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    Matrix.mulVec (controlledRotationCircuit ℓ) (Pi.single (k, (0 : Fin 2)) (1 : ℂ)) =
      ((Real.sqrt (1 - trigSample ℓ k.val) : ℝ) : ℂ) •
          Pi.single (k, (0 : Fin 2)) (1 : ℂ) +
        ((Real.sqrt (trigSample ℓ k.val) : ℝ) : ℂ) •
          Pi.single (k, (1 : Fin 2)) (1 : ℂ) := by
  have hvec := ryGate_controlledRotationAngle_zero k.isLt
  have h0 : ryGate (controlledRotationAngle ℓ k.val) 0 0 =
      ((Real.sqrt (1 - trigSample ℓ k.val) : ℝ) : ℂ) := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hvec 0
  have h1 : ryGate (controlledRotationAngle ℓ k.val) 1 0 =
      ((Real.sqrt (trigSample ℓ k.val) : ℝ) : ℂ) := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hvec 1
  ext ⟨k', b'⟩
  dsimp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (k, (0 : Fin 2))]
  · simp only [Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      controlledRotationCircuit_apply]
    by_cases hk : k' = k
    · subst hk; fin_cases b' <;> simp [h0, h1]
    · simp [hk]
  · intro y _ hy; simp [hy]
  · intro hk0; exact False.elim (hk0 (Finset.mem_univ _))

/-- `EuclideanSpace` formulation of `controlledRotationCircuit_mulVec_single`. -/
theorem toEuclideanLin_controlledRotationCircuit_single (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    Matrix.toEuclideanLin (controlledRotationCircuit ℓ)
        (EuclideanSpace.single (k, (0 : Fin 2)) (1 : ℂ)) =
      ((Real.sqrt (1 - trigSample ℓ k.val) : ℝ) : ℂ) •
          EuclideanSpace.single (k, (0 : Fin 2)) (1 : ℂ) +
        ((Real.sqrt (trigSample ℓ k.val) : ℝ) : ℂ) •
          EuclideanSpace.single (k, (1 : Fin 2)) (1 : ℂ) := by
  rw [Matrix.toLpLin_apply]
  have hsingle : (EuclideanSpace.single (k, (0 : Fin 2)) (1 : ℂ)).ofLp =
      Pi.single (k, (0 : Fin 2)) (1 : ℂ) := by ext x; simp [Pi.single_apply]
  rw [hsingle, controlledRotationCircuit_mulVec_single]; ext x; simp [Pi.single_apply]

/-! ### Figure 1 (`main.tex:569`, `Images/controlledRotationCircuit.png`) source erratum -/

/-- The rotation angle literally depicted in Figure 1 (`Images/controlledRotationCircuit.png`):
only $\ell - 1$ controlled rotations $R_y(\pi / 2), \dots, R_y(\pi / 2^{\ell - 1})$ on the
higher-order bits plus an unconditional $R_y(\pi / 2^\ell)$, doubling every rotation angle by
$2$ relative to `controlledRotationAngle ℓ k`. -/
noncomputable def literalFig1Angle (ℓ k : ℕ) : ℝ :=
  Real.pi / (2 : ℝ) ^ ℓ +
    ∑ j ∈ Finset.range (ℓ - 1),
      if k.testBit (j + 1) then Real.pi / (2 : ℝ) ^ (ℓ - 1 - j) else 0

lemma literalFig1Angle_def (ℓ k : ℕ) :
    literalFig1Angle ℓ k = Real.pi / (2 : ℝ) ^ ℓ + ∑ j ∈ Finset.range (ℓ - 1),
      if k.testBit (j + 1) then Real.pi / (2 : ℝ) ^ (ℓ - 1 - j) else 0 := by rfl

/-- The unitary circuit literally depicted in Figure 1 (`Images/controlledRotationCircuit.png`,
`main.tex:569`), expressed via `QuantumInformation.controlledGate`. -/
noncomputable def literalFig1Circuit (ℓ : ℕ) :
    Matrix (Fin (2 ^ ℓ) × Fin 2) (Fin (2 ^ ℓ) × Fin 2) ℂ :=
  ((1 : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℂ) ⊗ₖ ryGate (Real.pi / (2 : ℝ) ^ ℓ)) *
    ((List.range (ℓ - 1)).map fun j ↦
      QuantumInformation.controlledGate (fun k : Fin (2 ^ ℓ) ↦ k.val.testBit (j + 1) = true)
        (ryGate (Real.pi / (2 : ℝ) ^ (ℓ - 1 - j)))).prod

lemma literalFig1Circuit_def (ℓ : ℕ) :
    literalFig1Circuit ℓ =
      ((1 : Matrix (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) ℂ) ⊗ₖ ryGate (Real.pi / (2 : ℝ) ^ ℓ)) *
        ((List.range (ℓ - 1)).map fun j ↦
          QuantumInformation.controlledGate (fun k : Fin (2 ^ ℓ) ↦ k.val.testBit (j + 1) = true)
            (ryGate (Real.pi / (2 : ℝ) ^ (ℓ - 1 - j)))).prod := by rfl

private lemma literalFig1Circuit_apply (ℓ : ℕ) (x y : Fin (2 ^ ℓ) × Fin 2) :
    literalFig1Circuit ℓ x y =
      if x.1 = y.1 then ryGate (literalFig1Angle ℓ x.1.val) x.2 y.2 else 0 := by
  rw [literalFig1Circuit_def]
  exact one_kronecker_ryGate_mul_controlled (Real.pi / (2 : ℝ) ^ ℓ)
    (fun k ↦ ∑ j ∈ Finset.range (ℓ - 1),
      if k.val.testBit (j + 1) then Real.pi / (2 : ℝ) ^ (ℓ - 1 - j) else 0)
    _ (list_prod_controlledGate_ryGate_apply ℓ (fun j ↦ j + 1)
        (fun j ↦ Real.pi / (2 : ℝ) ^ (ℓ - 1 - j)) (ℓ - 1)) x y

private lemma trigSample_two_zero_lt_sin_sq_pi_div_eight :
    trigSample 2 0 < Real.sin (Real.pi / 8) ^ 2 := by
  have hsample : trigSample 2 0 = Real.sin (Real.pi / 16) ^ 2 := by
    rw [trigSample_def, trigPartition_def]; congr 2; norm_num
  rw [hsample]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / 16) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (Real.pi / 16) < Real.sin (Real.pi / 8) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  exact pow_lt_pow_left₀ hsin_lt hsin_nonneg (by norm_num)

/-- **Figure 1 source erratum** (`main.tex:569`, `Images/controlledRotationCircuit.png`):
at $\ell = 2, k = 0$, the literal unconditional rotation $R_y(\pi / 2^2)$ depicted in Figure 1
applies half-angle $\pi / 8$, giving $|1\rangle$-probability $\sin^2(\pi / 8) >
\sin^2(\pi / 16) = t'_2(0)$, so it does not prepare
$\sqrt{1 - t'_2(0)} |0\rangle + \sqrt{t'_2(0)} |1\rangle$. -/
theorem not_literalFig1Circuit_eq_trigSample :
    Matrix.mulVec (ryGate (Real.pi / (2 : ℝ) ^ 2)) ![(1 : ℂ), 0] ≠
      ![((Real.sqrt (1 - trigSample 2 0) : ℝ) : ℂ),
        ((Real.sqrt (trigSample 2 0) : ℝ) : ℂ)] := by
  intro heq
  have h1 := congrArg Complex.re (congrFun heq 1)
  have harg : (Real.pi / (2 : ℝ) ^ 2) / 2 = Real.pi / 8 := by ring
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, ryGate_one_zero, harg,
    Complex.ofReal_re] at h1
  have hsq : Real.sin (Real.pi / 8) ^ 2 = trigSample 2 0 := by
    rw [h1, Real.sq_sqrt (trigSample_nonneg 2 0)]
  linarith [trigSample_two_zero_lt_sin_sq_pi_div_eight]

/-- Full-register form of the Figure 1 erratum at $\ell = 2, k = 0$: `literalFig1Circuit 2`
acting on $|0\rangle_{\text{Pt}} |0\rangle$ disagrees with `controlledRotationCircuit 2`. -/
theorem literalFig1Circuit_two_mulVec_zero_ne_controlledRotationCircuit :
    Matrix.mulVec (literalFig1Circuit 2)
        (Pi.single ((0 : Fin (2 ^ 2)), (0 : Fin 2)) (1 : ℂ)) ≠
      Matrix.mulVec (controlledRotationCircuit 2)
        (Pi.single ((0 : Fin (2 ^ 2)), (0 : Fin 2)) (1 : ℂ)) := by
  intro heq
  have h1 := congrArg Complex.re (congrFun heq ((0 : Fin (2 ^ 2)), (1 : Fin 2)))
  have hlit : (Matrix.mulVec (literalFig1Circuit 2)
      (Pi.single ((0 : Fin (2 ^ 2)), (0 : Fin 2)) (1 : ℂ))
      ((0 : Fin (2 ^ 2)), (1 : Fin 2))).re = Real.sin (Real.pi / 8) := by
    dsimp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ((0 : Fin (2 ^ 2)), (0 : Fin 2))]
    · have hang : literalFig1Angle 2 0 / 2 = Real.pi / 8 := by simp [literalFig1Angle_def]; ring
      simp [literalFig1Circuit_apply, hang]
    · intro y _ hy; simp [hy]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  have hcor : (Matrix.mulVec (controlledRotationCircuit 2)
      (Pi.single ((0 : Fin (2 ^ 2)), (0 : Fin 2)) (1 : ℂ))
      ((0 : Fin (2 ^ 2)), (1 : Fin 2))).re = Real.sqrt (trigSample 2 0) := by
    rw [controlledRotationCircuit_mulVec_single]; simp
  rw [hlit, hcor] at h1
  have hsq : Real.sin (Real.pi / 8) ^ 2 = trigSample 2 0 := by
    rw [h1, Real.sq_sqrt (trigSample_nonneg 2 0)]
  linarith [trigSample_two_zero_lt_sin_sq_pi_div_eight]

/-! ### Theorem 4: Asymptotic convergence of the trigonometric Riemann sum to $\gamma(n, m)$ -/

/-- The trigonometric Riemann sum
$$\sum_{k=0}^{2^\ell - 1} w_\ell(k) t'_\ell(k)^m (1 - t'_\ell(k))^{n - m}$$
approximating $\beta_{n, m} = \gamma(n, m)$ (Section VI, Equation (7), line 688). -/
noncomputable def betaRiemannApprox (ℓ n m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ ℓ), trigWidth ℓ k * betaIntegrand n m (trigSample ℓ k)

lemma betaRiemannApprox_def (ℓ n m : ℕ) :
    betaRiemannApprox ℓ n m =
      ∑ k ∈ Finset.range (2 ^ ℓ),
        trigWidth ℓ k * betaIntegrand n m (trigSample ℓ k) := by rfl

lemma betaRiemannApprox_eq_riemannSum (ℓ n m : ℕ) :
    betaRiemannApprox ℓ n m =
      riemannSum (betaIntegrand n m) (trigPartition ℓ) (trigSample ℓ) (2 ^ ℓ) := by rfl

private lemma abs_pow_sub_pow_le_of_unitInterval (r : ℕ) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |u ^ r - v ^ r| ≤ (r : ℝ) * |u - v| := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : u ^ (r + 1) - v ^ (r + 1) = u * (u ^ r - v ^ r) + (u - v) * v ^ r := by ring
    have hu_abs : |u| ≤ 1 := by rw [abs_of_nonneg hu0]; exact hu1
    have hv_pow_abs : |v ^ r| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hv0 r)]; exact pow_le_one₀ hv0 hv1
    calc
      |u ^ (r + 1) - v ^ (r + 1)| = |u * (u ^ r - v ^ r) + (u - v) * v ^ r| := by rw [hsplit]
      _ ≤ |u * (u ^ r - v ^ r)| + |(u - v) * v ^ r| := abs_add_le _ _
      _ = |u| * |u ^ r - v ^ r| + |u - v| * |v ^ r| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((r : ℝ) * |u - v|) + |u - v| * 1 := by gcongr
      _ = ((r + 1 : ℕ) : ℝ) * |u - v| := by push_cast; ring

/-- For $m \le n$, `betaIntegrand n m` is $n$-Lipschitz on $[0, 1]$. -/
lemma abs_betaIntegrand_sub_le {n m : ℕ} (hmn : m ≤ n) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |betaIntegrand n m x - betaIntegrand n m y| ≤ (n : ℝ) * |x - y| := by
  dsimp [betaIntegrand]
  have hsplit : x ^ m * (1 - x) ^ (n - m) - y ^ m * (1 - y) ^ (n - m) =
      x ^ m * ((1 - x) ^ (n - m) - (1 - y) ^ (n - m)) +
        (x ^ m - y ^ m) * (1 - y) ^ (n - m) := by ring
  have hx_pow : |x ^ m| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hx0 m)]; exact pow_le_one₀ hx0 hx1
  have hy_pow : |(1 - y) ^ (n - m)| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hy1) (n - m))]
    exact pow_le_one₀ (sub_nonneg.mpr hy1) (by linarith)
  have h1 : |(1 - x) ^ (n - m) - (1 - y) ^ (n - m)| ≤ ((n - m : ℕ) : ℝ) * |x - y| := by
    have hsub : |(1 - x) - (1 - y)| = |x - y| := by
      rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
    rw [← hsub]
    exact abs_pow_sub_pow_le_of_unitInterval (n - m)
      (sub_nonneg.mpr hx1) (by linarith) (sub_nonneg.mpr hy1) (by linarith)
  have h2 : |x ^ m - y ^ m| ≤ (m : ℝ) * |x - y| :=
    abs_pow_sub_pow_le_of_unitInterval m hx0 hx1 hy0 hy1
  calc
    |x ^ m * (1 - x) ^ (n - m) - y ^ m * (1 - y) ^ (n - m)| =
        |x ^ m * ((1 - x) ^ (n - m) - (1 - y) ^ (n - m)) +
          (x ^ m - y ^ m) * (1 - y) ^ (n - m)| := by rw [hsplit]
    _ ≤ |x ^ m * ((1 - x) ^ (n - m) - (1 - y) ^ (n - m))| +
          |(x ^ m - y ^ m) * (1 - y) ^ (n - m)| := abs_add_le _ _
    _ = |x ^ m| * |(1 - x) ^ (n - m) - (1 - y) ^ (n - m)| +
          |x ^ m - y ^ m| * |(1 - y) ^ (n - m)| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * (((n - m : ℕ) : ℝ) * |x - y|) + ((m : ℝ) * |x - y|) * 1 := by gcongr
    _ = (n : ℝ) * |x - y| := by rw [Nat.cast_sub hmn]; ring

/-- Quantitative error bound between the trigonometric Riemann sum `betaRiemannApprox ℓ n m`
and the exact beta integral $\beta_{n, m}$:
$$\left| \sum_{k=0}^{2^\ell - 1} w_\ell(k) t'_\ell(k)^m (1 - t'_\ell(k))^{n - m} - \beta_{n, m}
  \right| \le \frac{n \pi^2}{2^{\ell + 2}}.$$ -/
theorem abs_betaRiemannApprox_sub_betaIntegral_le {n m : ℕ} (hmn : m ≤ n) (ℓ : ℕ) :
    |betaRiemannApprox ℓ n m - betaIntegral n m| ≤ (n : ℝ) * Real.pi ^ 2 / (2 : ℝ) ^ (ℓ + 2) := by
  have hadj : (∑ k ∈ Finset.range (2 ^ ℓ),
      ∫ x in trigPartition ℓ k..trigPartition ℓ (k + 1), betaIntegrand n m x) =
      betaIntegral n m := by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := trigPartition ℓ) (n := 2 ^ ℓ)
      (fun k _ ↦ intervalIntegrable_betaIntegrand n m (trigPartition ℓ k) (trigPartition ℓ (k + 1)))
    simpa [trigPartition_zero, trigPartition_two_pow, betaIntegral_def] using this
  rw [betaRiemannApprox_def, ← hadj, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub_le : ∀ k ∈ Finset.range (2 ^ ℓ),
      |trigWidth ℓ k * betaIntegrand n m (trigSample ℓ k) -
        ∫ x in trigPartition ℓ k..trigPartition ℓ (k + 1), betaIntegrand n m x| ≤
      trigWidth ℓ k * ((n : ℝ) * Real.pi ^ 2 / (2 : ℝ) ^ (ℓ + 2)) := by
    intro k hk_mem
    have hk : k < 2 ^ ℓ := Finset.mem_range.mp hk_mem
    have hconst : trigWidth ℓ k * betaIntegrand n m (trigSample ℓ k) =
        ∫ _ in trigPartition ℓ k..trigPartition ℓ (k + 1), betaIntegrand n m (trigSample ℓ k) := by
      simp [trigWidth_def, smul_eq_mul]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_betaIntegrand n m (trigPartition ℓ k) (trigPartition ℓ (k + 1)))]
    have hle := trigPartition_le_succ hk
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    have hbound : ∀ x ∈ Set.Icc (trigPartition ℓ k) (trigPartition ℓ (k + 1)),
        |betaIntegrand n m (trigSample ℓ k) - betaIntegrand n m x| ≤
          (n : ℝ) * Real.pi ^ 2 / (2 : ℝ) ^ (ℓ + 2) := by
      intro x hx
      have hts := trigSample_mem_Icc hk
      have hx0 : 0 ≤ x := (trigPartition_nonneg ℓ k).trans hx.1
      have hx1 : x ≤ 1 := hx.2.trans (trigPartition_le_one ℓ (k + 1))
      have hdiff_le : |trigSample ℓ k - x| ≤ trigWidth ℓ k := by
        rw [abs_sub_le_iff]
        exact ⟨by linarith [hts.1, hts.2, hx.1, hx.2, trigWidth_def ℓ k],
          by linarith [hts.1, hts.2, hx.1, hx.2, trigWidth_def ℓ k]⟩
      calc
        |betaIntegrand n m (trigSample ℓ k) - betaIntegrand n m x| ≤
            (n : ℝ) * |trigSample ℓ k - x| :=
          abs_betaIntegrand_sub_le hmn (trigSample_nonneg ℓ k) (trigSample_le_one ℓ k) hx0 hx1
        _ ≤ (n : ℝ) * trigWidth ℓ k := by gcongr
        _ ≤ (n : ℝ) * (Real.pi ^ 2 / (2 : ℝ) ^ (ℓ + 2)) := by
          gcongr; exact trigWidth_le_pi_sq ℓ k
        _ = (n : ℝ) * Real.pi ^ 2 / (2 : ℝ) ^ (ℓ + 2) := by ring
    have hint_abs : IntervalIntegrable
        (fun x ↦ |betaIntegrand n m (trigSample ℓ k) - betaIntegrand n m x|)
        MeasureTheory.volume (trigPartition ℓ k) (trigPartition ℓ (k + 1)) :=
      ((continuous_const.sub (continuous_betaIntegrand n m)).abs).intervalIntegrable _ _
    have hint_le := intervalIntegral.integral_mono_on hle hint_abs intervalIntegrable_const hbound
    have hconst_int : (∫ _ in trigPartition ℓ k..trigPartition ℓ (k + 1),
        (n : ℝ) * Real.pi ^ 2 / (2 : ℝ) ^ (ℓ + 2)) =
        trigWidth ℓ k * ((n : ℝ) * Real.pi ^ 2 / (2 : ℝ) ^ (ℓ + 2)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, trigWidth_def]
    exact hint_le.trans_eq hconst_int
  refine (Finset.sum_le_sum hsub_le).trans ?_
  rw [← Finset.sum_mul, sum_trigWidth, one_mul]

/-- Quantitative error bound between `betaRiemannApprox ℓ n m` and the Shapley weight
$\gamma(n, m)$ for $0 \le m \le n$. -/
theorem abs_betaRiemannApprox_sub_shapleyWeight_le {n m : ℕ} (hmn : m ≤ n) (ℓ : ℕ) :
    |betaRiemannApprox ℓ n m - shapleyWeight n m| ≤ (n : ℝ) * Real.pi ^ 2 / (2 : ℝ) ^ (ℓ + 2) := by
  rw [← betaIntegral_eq_shapleyWeight hmn]; exact abs_betaRiemannApprox_sub_betaIntegral_le hmn ℓ

/-- **Theorem 4** (Section VI, lines 684–690):
The Riemann sum using partition $P_\ell$ to approximate the area under $x^m (1 - x)^{n - m}$
for $x \in [0, 1]$ asymptotically approaches $\gamma(n, m)$:
$$\lim_{\ell \to \infty} \sum_{k=0}^{2^\ell - 1} w_\ell(k) t'_\ell(k)^m (1 - t'_\ell(k))^{n - m}
  = \gamma(n, m).$$ -/
theorem tendsto_betaRiemannApprox_shapleyWeight {n m : ℕ} (hmn : m ≤ n) :
    Filter.Tendsto (fun ℓ ↦ betaRiemannApprox ℓ n m) Filter.atTop (nhds (shapleyWeight n m)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Filter.Tendsto (fun ℓ : ℕ ↦ (1 / 2 : ℝ) ^ ℓ) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have hbound : Filter.Tendsto (fun ℓ : ℕ ↦ ((n : ℝ) * Real.pi ^ 2 / 4) * ((1 / 2 : ℝ) ^ ℓ))
      Filter.atTop (nhds 0) := by simpa using hpow.const_mul ((n : ℝ) * Real.pi ^ 2 / 4)
  refine squeeze_zero (fun ℓ ↦ norm_nonneg _) (fun ℓ ↦ ?_) hbound
  rw [Real.norm_eq_abs]
  refine (abs_betaRiemannApprox_sub_shapleyWeight_le hmn ℓ).trans_eq ?_
  rw [pow_add, one_div_pow]; ring

/-! ### Exact closed-form evaluations for $\ell = 2$, $n = 2$ (Section VII and Appendix) -/

private lemma sin_sq_eq_half_sub (θ : ℝ) : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
  have h1 := Real.cos_two_mul' θ; have h2 := Real.sin_sq_add_cos_sq θ; linarith

private lemma sin_sq_mul_one_sub_sin_sq (θ : ℝ) :
    Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) = (1 - Real.cos (4 * θ)) / 8 := by
  have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := (Real.cos_sq' θ).symm
  have h2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have h3 : Real.sin (2 * θ) ^ 2 = (1 - Real.cos (2 * (2 * θ))) / 2 := sin_sq_eq_half_sub (2 * θ)
  rw [h1, show Real.sin θ ^ 2 * Real.cos θ ^ 2 = (2 * Real.sin θ * Real.cos θ) ^ 2 / 4 by ring,
    ← h2, h3, show 2 * (2 * θ) = 4 * θ by ring]
  ring

private lemma trigPartition_two_zero : trigPartition 2 0 = 0 := trigPartition_zero 2
private lemma trigPartition_two_one : trigPartition 2 1 = (2 - Real.sqrt 2) / 4 := by
  rw [trigPartition_def, sin_sq_eq_half_sub]
  have harg : 2 * (Real.pi * ((1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 + 1)) = Real.pi / 4 := by
    push_cast; ring
  rw [harg, Real.cos_pi_div_four]; ring
private lemma trigPartition_two_two : trigPartition 2 2 = 1 / 2 := by
  rw [trigPartition_def, sin_sq_eq_half_sub]
  have harg : 2 * (Real.pi * ((2 : ℕ) : ℝ) / (2 : ℝ) ^ (2 + 1)) = Real.pi / 2 := by
    push_cast; ring
  rw [harg, Real.cos_pi_div_two]; ring
private lemma trigPartition_two_three : trigPartition 2 3 = (2 + Real.sqrt 2) / 4 := by
  rw [trigPartition_def, sin_sq_eq_half_sub]
  have harg : 2 * (Real.pi * ((3 : ℕ) : ℝ) / (2 : ℝ) ^ (2 + 1)) = Real.pi - Real.pi / 4 := by
    push_cast; ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four]; ring
private lemma trigPartition_two_four : trigPartition 2 4 = 1 := trigPartition_two_pow 2

private lemma trigWidth_two_zero : trigWidth 2 0 = (2 - Real.sqrt 2) / 4 := by
  rw [trigWidth_def, trigPartition_two_one, trigPartition_two_zero, sub_zero]
private lemma trigWidth_two_one : trigWidth 2 1 = Real.sqrt 2 / 4 := by
  rw [trigWidth_def, trigPartition_two_two, trigPartition_two_one]; ring
private lemma trigWidth_two_two : trigWidth 2 2 = Real.sqrt 2 / 4 := by
  rw [trigWidth_def, trigPartition_two_three, trigPartition_two_two]; ring
private lemma trigWidth_two_three : trigWidth 2 3 = (2 - Real.sqrt 2) / 4 := by
  rw [trigWidth_def, trigPartition_two_four, trigPartition_two_three]; ring

/-- For $\ell = 2$ and $n = 2$, the middle Riemann weight ($m = 1$) equals
$\frac{4 - \sqrt{2}}{16} \approx 0.16161165\dots$ (Section VII, line 804). -/
theorem betaRiemannApprox_two_two_one :
    betaRiemannApprox 2 2 1 = (4 - Real.sqrt 2) / 16 := by
  rw [betaRiemannApprox_def, show (2 ^ 2 : ℕ) = 4 by rfl]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : betaIntegrand 2 1 (trigSample 2 0) = (2 - Real.sqrt 2) / 16 := by
    dsimp [betaIntegrand, trigSample, trigPartition]
    rw [pow_one, pow_one, sin_sq_mul_one_sub_sin_sq]
    have harg : 4 * (Real.pi * ((1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 + 1 + 1)) = Real.pi / 4 := by
      push_cast; ring
    rw [harg, Real.cos_pi_div_four]; ring
  have h1 : betaIntegrand 2 1 (trigSample 2 1) = (2 + Real.sqrt 2) / 16 := by
    dsimp [betaIntegrand, trigSample, trigPartition]
    rw [pow_one, pow_one, sin_sq_mul_one_sub_sin_sq]
    have harg : 4 * (Real.pi * 3 / (2 : ℝ) ^ 4) = Real.pi - Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  have h2 : betaIntegrand 2 1 (trigSample 2 2) = (2 + Real.sqrt 2) / 16 := by
    dsimp [betaIntegrand, trigSample, trigPartition]
    rw [pow_one, pow_one, sin_sq_mul_one_sub_sin_sq]
    have harg : 4 * (Real.pi * 5 / (2 : ℝ) ^ 4) = Real.pi / 4 + Real.pi := by ring
    rw [harg, Real.cos_add_pi, Real.cos_pi_div_four]; ring
  have h3 : betaIntegrand 2 1 (trigSample 2 3) = (2 - Real.sqrt 2) / 16 := by
    dsimp [betaIntegrand, trigSample, trigPartition]
    rw [pow_one, pow_one, sin_sq_mul_one_sub_sin_sq]
    have harg : 4 * (Real.pi * 7 / (2 : ℝ) ^ 4) = 2 * Real.pi - Real.pi / 4 := by ring
    rw [harg, Real.cos_two_pi_sub, Real.cos_pi_div_four]; ring
  rw [trigWidth_two_zero, trigWidth_two_one, trigWidth_two_two, trigWidth_two_three, h0, h1, h2, h3]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (2 / 32 : ℝ) * hsq

private lemma trigSample_two_reflect (k : ℕ) (hk : k ≤ 3) :
    trigSample 2 (3 - k) = 1 - trigSample 2 k := by
  dsimp [trigSample, trigPartition]
  have hcast : ((2 * (3 - k) + 1 : ℕ) : ℝ) = 7 - 2 * (k : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk]; push_cast; ring
  have harg : Real.pi * ((2 * (3 - k) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 + 1 + 1) =
      Real.pi / 2 - Real.pi * ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 + 1 + 1) := by
    rw [hcast]; push_cast; ring
  rw [harg, Real.sin_pi_div_two_sub, Real.cos_sq']

private lemma betaRiemannApprox_two_two_zero_eq_two :
    betaRiemannApprox 2 2 0 = betaRiemannApprox 2 2 2 := by
  rw [betaRiemannApprox_def, betaRiemannApprox_def]
  have h03 : trigSample 2 3 = 1 - trigSample 2 0 := trigSample_two_reflect 0 (by omega)
  have h12 : trigSample 2 2 = 1 - trigSample 2 1 := trigSample_two_reflect 1 (by omega)
  have hrange : (2 ^ 2 : ℕ) = 4 := by rfl
  rw [hrange]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    betaIntegrand_zero_right, betaIntegrand_self, trigWidth_two_zero, trigWidth_two_one,
    trigWidth_two_two, trigWidth_two_three]
  rw [h03, h12]; ring

private lemma sum_betaRiemannApprox_two_two :
    betaRiemannApprox 2 2 0 + 2 * betaRiemannApprox 2 2 1 + betaRiemannApprox 2 2 2 = 1 := by
  have hsum : betaRiemannApprox 2 2 0 + 2 * betaRiemannApprox 2 2 1 + betaRiemannApprox 2 2 2 =
      ∑ k ∈ Finset.range (2 ^ 2), trigWidth 2 k := by
    rw [betaRiemannApprox_def, betaRiemannApprox_def, betaRiemannApprox_def, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [betaIntegrand]; ring
  rw [hsum, sum_trigWidth]

/-- For $\ell = 2$ and $n = 2$, the $m = 0$ Riemann weight equals
$\frac{4 + \sqrt{2}}{16} \approx 0.33838835\dots$. -/
theorem betaRiemannApprox_two_two_zero : betaRiemannApprox 2 2 0 = (4 + Real.sqrt 2) / 16 := by
  have hsum := sum_betaRiemannApprox_two_two
  rw [← betaRiemannApprox_two_two_zero_eq_two, betaRiemannApprox_two_two_one] at hsum; linarith

/-- For $\ell = 2$ and $n = 2$, the $m = 2$ Riemann weight equals
$\frac{4 + \sqrt{2}}{16} \approx 0.33838835\dots$. -/
theorem betaRiemannApprox_two_two_two : betaRiemannApprox 2 2 2 = (4 + Real.sqrt 2) / 16 := by
  rw [← betaRiemannApprox_two_two_zero_eq_two, betaRiemannApprox_two_two_zero]

end Papers.arxiv_2301_04727
