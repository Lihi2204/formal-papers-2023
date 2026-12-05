module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanaa Zitane, Delfim F. M. Torres, "Finite
   time stability of tempered fractional systems with time delays", arXiv:2311.06608,
   https://arxiv.org/abs/2311.06608, DOI: https://doi.org/10.1016/j.chaos.2023.114265. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06608.DelayDependent
public import Papers.arxiv_2311_06608.DelayIndependent

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Illustrative Examples and Criterion Comparison

Formalizes Section 4 (Examples 1 and 2, and `\label{system2exp}`)
of Hanaa Zitane and Delfim F. M. Torres, *Finite time stability of tempered fractional systems with
time delays* (`arXiv:2311.06608`, `Zitane_Torres-rv3.tex`), together
with the half-integer Euler Gamma identity used in Example 2.

## Main declarations

- `Papers.arxiv_2311_06608.gamma_nat_add_half`, `Papers.arxiv_2311_06608.gamma_one_add_half`:
  closed-form half-integer Gamma identity
  $\Gamma(m + 1/2) = \sqrt{\pi}\,(2m)! / (2^{2m}\,m!)$ and $\Gamma(3/2) = \sqrt{\pi}/2$.
- `Papers.arxiv_2311_06608.example1MatrixA`, `Papers.arxiv_2311_06608.example1MatrixB`,
  `Papers.arxiv_2311_06608.example1NonlinEuclidean`,
  `Papers.arxiv_2311_06608.example1NonlinMaxNorm`: data of Example 1,
  together with largest singular values ($\sigma_0(A) = 2$, $\sigma_0(B) = 5$), maximum-norm
  operator norms ($\|A\|_\infty = 2$, $\|B\|_\infty = 7$), Lipschitz constant $L_f = 3$, failure
  of the delay-independent bound at $t = 3$, exact lower bound exceeding $60$ on the
  delay-dependent bound at $t = 3$, and trajectory bound $\|y(t)\| < 0.6$ on $[0, 3]$ for the
  prescribed zero initial history $\omega \equiv 0$.
- `Papers.arxiv_2311_06608.example2MatrixA`, `Papers.arxiv_2311_06608.example2MatrixB`,
  `Papers.arxiv_2311_06608.example2NonlinEuclidean`,
  `Papers.arxiv_2311_06608.example2NonlinMaxNorm`,
  `Papers.arxiv_2311_06608.example2HistoryEuclidean`,
  `Papers.arxiv_2311_06608.example2HistoryMaxNorm`: data of Example 2,
  together with largest singular values and maximum-norm operator norms
  ($\sigma_0(A) = \|A\|_\infty = 0.2$, $\sigma_0(B) = \|B\|_\infty = 0.1$), Lipschitz constant
  $L_f = 0.03$, initial-history norm bound $\|\omega\|_C < 0.02$, verification of the
  delay-independent criterion on $[0, 4]$, finite-time stability on $[0, 4]$ in both Euclidean and
  maximum norms, and failure of the delay-dependent bound on $[3.5, 4]$.

## Source correspondence

- `Zitane_Torres-rv3.tex` (`arXiv:2311.06608`):
  - Section 4, Example 1 (`\label{ex1}`, lines 834–918): `example1MatrixA`,
    `example1MatrixB`, `example1NonlinEuclidean`, `example1NonlinMaxNorm`,
    `example1_singularValues_A`, `example1_singularValues_B`, `example1_norm_maxNormMatrixCLM_A`,
    `example1_norm_maxNormMatrixCLM_B`, `example1_isTrajectoryLipschitz_euclidean`,
    `example1_isTrajectoryLipschitz_maxNorm`, `example1_not_delayIndepBound_le`,
    `example1_not_delayDepBound_le`, `example1_zeroHistory_norm_lt_euclidean`,
    `example1_zeroHistory_norm_lt_maxNorm`.
  - Section 4, Example 2 (`\label{system2exp}`, lines 926–1041): `gamma_nat_add_half`,
    `gamma_one_add_half`, `example2MatrixA`, `example2MatrixB`, `example2NonlinEuclidean`,
    `example2NonlinMaxNorm`, `example2HistoryEuclidean`, `example2HistoryMaxNorm`,
    `example2_singularValues_A`, `example2_singularValues_B`, `example2_norm_maxNormMatrixCLM_A`,
    `example2_norm_maxNormMatrixCLM_B`, `example2_isTrajectoryLipschitz_euclidean`,
    `example2_isTrajectoryLipschitz_maxNorm`, `example2_norm_history_euclidean_lt`,
    `example2_norm_history_maxNorm_lt`, `example2_delayIndepBound_le`,
    `example2_isFiniteTimeStable_euclidean`, `example2_isFiniteTimeStable_maxNorm`,
    `example2_not_delayDepBound_le`.

## Formalization Notes

- **Numerical evaluation of $\varPsi$, $\varPhi$, and $C_1(t)$ in Example 1 (lines 884–888)**:
  For $\alpha = 0.3$, $\tau = 0.2$, $\lambda_{\max}(A) = 2$, $\lambda_{\max}(B) = 5$, and
  $L_f = 3$, one has $g = 1.3$, $q = 13/3$, and
  $V = (\Gamma(0.09) / 1.3^{0.09})^{1/1.3} \approx 6.0439$, so the exact formulas `\eqref{Psi}` and
  `\eqref{phi}` evaluate to $\varPsi \approx 3.7007 \times 10^6$ and
  $\varPhi \approx 8.9872 \times 10^5$ rather than $\varPsi = 0.4945$ and $\varPhi = 0.1201$, and
  $C_1(3) > 60 = \varepsilon / \xi$ (`example1_not_delayDepBound_le`). For the prescribed zero
  initial history $\omega \equiv 0$ in `\eqref{system2a}`, the unique mild solution is
  $y \equiv 0$, which satisfies $\|y(t)\| < 0.6$ on $[0, 3]$
  (`example1_zeroHistory_norm_lt_euclidean`, `example1_zeroHistory_norm_lt_maxNorm`).
- **Minor typographical slips in Section 4**: In `\eqref{system2a}` (line 841), $e^{-0.8}t$ stands
  for $e^{-0.8 t}$ as in `\eqref{system2}`; in Example 2 (line 992), the second
  denominator/factorial in the half-integer Gamma identity writes $2n$ in place of $2m$
  (`gamma_nat_add_half`); and on lines 1017–1021, the displayed decimal approximations for
  $\varPsi$, $\varPhi$, and $C_1(t)$ differ from the exact values ($\varPsi \approx 0.2320$,
  $\varPhi \approx 0.00573$, $C_1(4) \approx 64.50$), while $C_1(t) > 10$ on $[3.5, 4]$ holds for
  both (`example2_not_delayDepBound_le`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_06608

/-! ### 1. Half-Integer Euler Gamma Identity -/

section GammaHalf

/-- Half-integer Euler Gamma identity: for every $m \in \mathbb{N}$,
$\Gamma(m + 1/2) = \frac{\sqrt{\pi}\,(2m)!}{2^{2m}\,m!}$. -/
theorem gamma_nat_add_half (m : ℕ) :
    Real.Gamma (m + 1 / 2 : ℝ) =
      Real.sqrt Real.pi * (Nat.factorial (2 * m) : ℝ) /
        ((2 : ℝ) ^ (2 * m) * (Nat.factorial m : ℝ)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_add, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero]
    rw [Real.Gamma_one_half_eq]
    ring
  | succ m ih =>
    have h_step : ((m + 1 : ℕ) : ℝ) + 1 / 2 = (m + 1 / 2 : ℝ) + 1 := by push_cast; ring
    have h_ne : (m + 1 / 2 : ℝ) ≠ 0 := by positivity
    rw [h_step, Real.Gamma_add_one h_ne, ih]
    have h_fac2 : (Nat.factorial (2 * (m + 1)) : ℝ) =
        (2 * m + 2 : ℝ) * (2 * m + 1 : ℝ) * (Nat.factorial (2 * m) : ℝ) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have h_fac1 : (Nat.factorial (m + 1) : ℝ) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have h_pow : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring
    rw [h_fac2, h_fac1, h_pow]
    have h_den1 : ((2 : ℝ) ^ (2 * m) * (Nat.factorial m : ℝ)) ≠ 0 := by positivity
    have h_den2 : (4 * (2 : ℝ) ^ (2 * m) * ((m + 1 : ℝ) * (Nat.factorial m : ℝ))) ≠ 0 := by
      positivity
    field_simp
    norm_num

/-- Evaluation of $\Gamma(1 + 1/2) = \sqrt{\pi}/2$. -/
theorem gamma_one_add_half : Real.Gamma (1 + 1 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  have h := gamma_nat_add_half 1
  simp only [Nat.cast_one, Nat.mul_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
    pow_two] at h
  linarith

end GammaHalf

/-! ### 2. Example 1 -/

section Example1

/-- State matrix $A = \begin{pmatrix} -2 & 0 \\ 0 & -2 \end{pmatrix}$ in Example 1. -/
def example1MatrixA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-2 : ℝ), 0], ![0, -2]]

/-- Delay matrix $B = \begin{pmatrix} 3 & -4 \\ 0 & 0 \end{pmatrix}$ in Example 1. -/
def example1MatrixB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 : ℝ), -4], ![0, 0]]

/-- Nonlinearity $f(t, y, z) = 2\sin(y) - 3\sin(z)$ on `EuclideanSpace ℝ (Fin 2)` in Example 1. -/
noncomputable def example1NonlinEuclidean (_ : ℝ) (y z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ 2 * Real.sin (y.ofLp i) - 3 * Real.sin (z.ofLp i)

/-- Nonlinearity $f(t, y, z) = 2\sin(y) - 3\sin(z)$ on `Fin 2 → ℝ` in Example 1. -/
noncomputable def example1NonlinMaxNorm (_ : ℝ) (y z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ 2 * Real.sin (y i) - 3 * Real.sin (z i)

private lemma singularValues_zero_eq_of_unit_witness
    (M : Matrix (Fin 2) (Fin 2) ℝ) {s : ℝ} (hs : 0 < s)
    (hub : ∀ x : EuclideanSpace ℝ (Fin 2), ‖euclideanMatrixCLM M x‖ ^ 2 ≤ (s * ‖x‖) ^ 2)
    (u : EuclideanSpace ℝ (Fin 2)) (hu_sq : ‖u‖ ^ 2 = 1 ^ 2)
    (hMu_sq : ‖euclideanMatrixCLM M u‖ ^ 2 = s ^ 2) :
    (Matrix.toEuclideanLin M).singularValues 0 = s := by
  rw [← norm_euclideanMatrixCLM_eq_singularValues_zero]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hs.le fun x ↦ ?_
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (hub x)
  · have hu_norm : ‖u‖ = 1 :=
      (pow_left_inj₀ (norm_nonneg u) zero_le_one two_ne_zero).mp hu_sq
    have hMu : ‖euclideanMatrixCLM M u‖ = s :=
      (pow_left_inj₀ (norm_nonneg _) hs.le two_ne_zero).mp hMu_sq
    calc s = ‖euclideanMatrixCLM M u‖ := hMu.symm
      _ ≤ ‖euclideanMatrixCLM M‖ * ‖u‖ := (euclideanMatrixCLM M).le_opNorm u
      _ = ‖euclideanMatrixCLM M‖ := by rw [hu_norm, mul_one]

/-- Largest singular value $\sigma_0(A) = 2$ for Example 1. -/
theorem example1_singularValues_A :
    (Matrix.toEuclideanLin example1MatrixA).singularValues 0 = 2 := by
  refine singularValues_zero_eq_of_unit_witness example1MatrixA (by norm_num)
    (fun x ↦ ?_) (WithLp.toLp 2 ![(1 : ℝ), 0]) ?_ ?_
  · rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, euclideanMatrixCLM_def, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, example1MatrixA, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    linarith
  · rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  · rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, euclideanMatrixCLM_def, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, example1MatrixA, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num

/-- Largest singular value $\sigma_0(B) = 5$ for Example 1. -/
theorem example1_singularValues_B :
    (Matrix.toEuclideanLin example1MatrixB).singularValues 0 = 5 :=
  singularValues_zero_matrix_three_neg_four

/-- Induced maximum-norm operator norm $\|A\|_\infty = 2$ for Example 1. -/
theorem example1_norm_maxNormMatrixCLM_A :
    ‖maxNormMatrixCLM example1MatrixA‖ = 2 := by
  rw [norm_maxNormMatrixCLM_eq_ciSup_row_sum]
  have hbdd : BddAbove (Set.range fun i : Fin 2 ↦ ∑ j : Fin 2, |example1MatrixA i j|) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ ?_
    fin_cases i <;> simp [example1MatrixA, Fin.sum_univ_two, Matrix.of_apply]
  · have h0 : ∑ j : Fin 2, |example1MatrixA 0 j| = 2 := by
      simp [example1MatrixA, Fin.sum_univ_two, Matrix.of_apply]
    exact h0.symm.trans_le (le_ciSup hbdd 0)

/-- Induced maximum-norm operator norm $\|B\|_\infty = 7$ for Example 1. -/
theorem example1_norm_maxNormMatrixCLM_B :
    ‖maxNormMatrixCLM example1MatrixB‖ = 7 := by
  rw [norm_maxNormMatrixCLM_eq_ciSup_row_sum]
  have hbdd : BddAbove (Set.range fun i : Fin 2 ↦ ∑ j : Fin 2, |example1MatrixB i j|) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ ?_
    fin_cases i
    · simp [example1MatrixB, Fin.sum_univ_two, Matrix.of_apply]; norm_num
    · simp [example1MatrixB, Fin.sum_univ_two, Matrix.of_apply]
  · have h0 : ∑ j : Fin 2, |example1MatrixB 0 j| = 7 := by
      simp [example1MatrixB, Fin.sum_univ_two, Matrix.of_apply]
      norm_num
    exact h0.symm.trans_le (le_ciSup hbdd 0)

/-- Equilibrium vanishing $f(t, 0, 0) = 0$ on `EuclideanSpace ℝ (Fin 2)` in Example 1. -/
theorem example1NonlinEuclidean_zero (t : ℝ) :
    example1NonlinEuclidean t 0 0 = 0 := by
  ext i
  simp [example1NonlinEuclidean]

/-- Equilibrium vanishing $f(t, 0, 0) = 0$ on `Fin 2 → ℝ` in Example 1. -/
theorem example1NonlinMaxNorm_zero (t : ℝ) :
    example1NonlinMaxNorm t 0 0 = 0 := by
  ext i
  simp [example1NonlinMaxNorm]

/-- Joint continuity of the Example 1 nonlinearity on `EuclideanSpace ℝ (Fin 2)`. -/
theorem example1NonlinEuclidean_continuousOn :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        example1NonlinEuclidean p.1 p.2.1 p.2.2)
      (Icc 0 3 ×ˢ univ ×ˢ univ) := by
  refine Continuous.continuousOn ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  dsimp
  fun_prop

/-- Joint continuity of the Example 1 nonlinearity on `Fin 2 → ℝ`. -/
theorem example1NonlinMaxNorm_continuousOn :
    ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ example1NonlinMaxNorm p.1 p.2.1 p.2.2)
      (Icc 0 3 ×ˢ univ ×ˢ univ) := by
  refine Continuous.continuousOn ?_
  rw [continuous_pi_iff]
  intro i
  simp only [example1NonlinMaxNorm]
  fun_prop

private lemma two_dim_euclidean_lipschitz_of_coord {L : ℝ} (hL : 0 ≤ L)
    {u₁ v₁ u₂ v₂ w : EuclideanSpace ℝ (Fin 2)}
    (hcoord : ∀ i : Fin 2, |w.ofLp i| ≤ L * (|u₁.ofLp i - u₂.ofLp i| + |v₁.ofLp i - v₂.ofLp i|)) :
    ‖w‖ ≤ L * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by
  have hsq : ‖w‖ ^ 2 ≤ (L * (‖u₁ - u₂‖ + ‖v₁ - v₂‖)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_u : (u₁.ofLp 0 - u₂.ofLp 0) ^ 2 + (u₁.ofLp 1 - u₂.ofLp 1) ^ 2 = ‖u₁ - u₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hsum_v : (v₁.ofLp 0 - v₂.ofLp 0) ^ 2 + (v₁.ofLp 1 - v₂.ofLp 1) ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hcs : |u₁.ofLp 0 - u₂.ofLp 0| * |v₁.ofLp 0 - v₂.ofLp 0| +
        |u₁.ofLp 1 - u₂.ofLp 1| * |v₁.ofLp 1 - v₂.ofLp 1| ≤ ‖u₁ - u₂‖ * ‖v₁ - v₂‖ := by
      have hcs_sq :
          (|u₁.ofLp 0 - u₂.ofLp 0| * |v₁.ofLp 0 - v₂.ofLp 0| +
            |u₁.ofLp 1 - u₂.ofLp 1| * |v₁.ofLp 1 - v₂.ofLp 1|) ^ 2 ≤
          (‖u₁ - u₂‖ * ‖v₁ - v₂‖) ^ 2 := by
        rw [mul_pow, ← hsum_u, ← hsum_v]
        nlinarith [sq_nonneg (|u₁.ofLp 0 - u₂.ofLp 0| * |v₁.ofLp 1 - v₂.ofLp 1| -
          |u₁.ofLp 1 - u₂.ofLp 1| * |v₁.ofLp 0 - v₂.ofLp 0|),
          sq_abs (u₁.ofLp 0 - u₂.ofLp 0), sq_abs (u₁.ofLp 1 - u₂.ofLp 1),
          sq_abs (v₁.ofLp 0 - v₂.ofLp 0), sq_abs (v₁.ofLp 1 - v₂.ofLp 1)]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hcs_sq
    have hci : ∀ i : Fin 2, ‖w.ofLp i‖ ^ 2 ≤
        L ^ 2 * ((u₁.ofLp i - u₂.ofLp i) ^ 2 + (v₁.ofLp i - v₂.ofLp i) ^ 2 +
          2 * |u₁.ofLp i - u₂.ofLp i| * |v₁.ofLp i - v₂.ofLp i|) := by
      intro i
      rw [Real.norm_eq_abs]
      calc |w.ofLp i| ^ 2
          ≤ (L * (|u₁.ofLp i - u₂.ofLp i| + |v₁.ofLp i - v₂.ofLp i|)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ = L ^ 2 * ((u₁.ofLp i - u₂.ofLp i) ^ 2 + (v₁.ofLp i - v₂.ofLp i) ^ 2 +
              2 * |u₁.ofLp i - u₂.ofLp i| * |v₁.ofLp i - v₂.ofLp i|) := by
            rw [mul_pow, add_sq, sq_abs, sq_abs]; ring
    rw [Fin.sum_univ_two, mul_pow, add_sq]
    nlinarith [hci 0, hci 1]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Trajectory Lipschitz property with $L_f = 3$ for Example 1 on `EuclideanSpace ℝ (Fin 2)`. -/
theorem example1_isTrajectoryLipschitz_euclidean :
    IsTrajectoryLipschitz (1 / 5) 3 3 example1NonlinEuclidean := by
  rw [isTrajectoryLipschitz_iff_pointwise (by norm_num)]
  intro t _ u₁ v₁ u₂ v₂
  refine two_dim_euclidean_lipschitz_of_coord (by norm_num) fun i ↦ ?_
  have hdiff : (example1NonlinEuclidean t u₁ v₁ - example1NonlinEuclidean t u₂ v₂).ofLp i =
      2 * (Real.sin (u₁.ofLp i) - Real.sin (u₂.ofLp i)) -
        3 * (Real.sin (v₁.ofLp i) - Real.sin (v₂.ofLp i)) := by
    simp [example1NonlinEuclidean]; ring
  rw [hdiff]
  have hy := Real.abs_sin_sub_sin_le (u₁.ofLp i) (u₂.ofLp i)
  have hz := Real.abs_sin_sub_sin_le (v₁.ofLp i) (v₂.ofLp i)
  calc |2 * (Real.sin (u₁.ofLp i) - Real.sin (u₂.ofLp i)) -
          3 * (Real.sin (v₁.ofLp i) - Real.sin (v₂.ofLp i))|
      ≤ |2 * (Real.sin (u₁.ofLp i) - Real.sin (u₂.ofLp i))| +
          |3 * (Real.sin (v₁.ofLp i) - Real.sin (v₂.ofLp i))| := abs_sub _ _
    _ = 2 * |Real.sin (u₁.ofLp i) - Real.sin (u₂.ofLp i)| +
          3 * |Real.sin (v₁.ofLp i) - Real.sin (v₂.ofLp i)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 2 * |u₁.ofLp i - u₂.ofLp i| + 3 * |v₁.ofLp i - v₂.ofLp i| := by linarith
    _ ≤ 3 * (|u₁.ofLp i - u₂.ofLp i| + |v₁.ofLp i - v₂.ofLp i|) := by
        linarith [abs_nonneg (u₁.ofLp i - u₂.ofLp i)]

/-- Trajectory Lipschitz property with $L_f = 3$ for Example 1 on `Fin 2 → ℝ`. -/
theorem example1_isTrajectoryLipschitz_maxNorm :
    IsTrajectoryLipschitz (1 / 5) 3 3 example1NonlinMaxNorm := by
  rw [isTrajectoryLipschitz_iff_pointwise (by norm_num)]
  intro t _ u₁ v₁ u₂ v₂
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hdiff : example1NonlinMaxNorm t u₁ v₁ i - example1NonlinMaxNorm t u₂ v₂ i =
      2 * (Real.sin (u₁ i) - Real.sin (u₂ i)) - 3 * (Real.sin (v₁ i) - Real.sin (v₂ i)) := by
    simp [example1NonlinMaxNorm]; ring
  rw [hdiff]
  have hy : |u₁ i - u₂ i| ≤ ‖u₁ - u₂‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (u₁ - u₂) i
  have hz : |v₁ i - v₂ i| ≤ ‖v₁ - v₂‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (v₁ - v₂) i
  calc |2 * (Real.sin (u₁ i) - Real.sin (u₂ i)) - 3 * (Real.sin (v₁ i) - Real.sin (v₂ i))|
      ≤ |2 * (Real.sin (u₁ i) - Real.sin (u₂ i))| +
          |3 * (Real.sin (v₁ i) - Real.sin (v₂ i))| := abs_sub _ _
    _ = 2 * |Real.sin (u₁ i) - Real.sin (u₂ i)| +
          3 * |Real.sin (v₁ i) - Real.sin (v₂ i)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 2 * |u₁ i - u₂ i| + 3 * |v₁ i - v₂ i| := by
        linarith [Real.abs_sin_sub_sin_le (u₁ i) (u₂ i),
          Real.abs_sin_sub_sin_le (v₁ i) (v₂ i)]
    _ ≤ 3 * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by linarith [norm_nonneg (u₁ - u₂)]

private lemma gamma_le_one_of_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    Real.Gamma x ≤ 1 := by
  have hconv := Real.convexOn_Gamma
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  have h2 : (2 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  have ha : 0 ≤ 2 - x := by linarith
  have hb : 0 ≤ x - 1 := by linarith
  have hab : (2 - x) + (x - 1) = 1 := by ring
  have hcomb : (2 - x) • (1 : ℝ) + (x - 1) • (2 : ℝ) = x := by simp; ring
  have h := hconv.2 h1 h2 ha hb hab
  rw [hcomb, smul_eq_mul, smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at h
  linarith

private lemma half_le_gamma_of_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 5 / 4) :
    (1 / 2 : ℝ) ≤ Real.Gamma x := by
  by_cases heq1 : x = 1
  · rw [heq1, Real.Gamma_one]; norm_num
  · have hconv := Real.convexOn_Gamma
    have hhalf : (1 / 2 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
    have hx : x ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
    have hx1_lt : 1 < x := lt_of_le_of_ne hx1 (Ne.symm heq1)
    have hslope := hconv.slope_mono_adjacent hhalf hx (by norm_num) hx1_lt
    rw [Real.Gamma_one, Real.Gamma_one_half_eq] at hslope
    have hsqrt_lt : Real.sqrt Real.pi < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
    have hx1_pos : 0 < x - 1 := sub_pos.mpr hx1_lt
    rw [le_div_iff₀ hx1_pos] at hslope
    norm_num at hslope
    nlinarith

private lemma three_quarters_le_gamma_nat_add_one (m : ℕ) :
    (3 / 4 : ℝ) ≤ Real.Gamma ((m : ℝ) + 1) := by
  induction m with
  | zero => simp; norm_num
  | succ m ih =>
    rw [Nat.cast_succ, show (m : ℝ) + 1 + 1 = ((m : ℝ) + 1) + 1 by ring]
    have hx1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Real.Gamma_add_one (by positivity)]
    nlinarith

private lemma three_quarters_le_gamma_nat_add_three_halves (m : ℕ) :
    (3 / 4 : ℝ) ≤ Real.Gamma ((m : ℝ) + 3 / 2) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_add, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hsqrt : (3 / 2 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    linarith
  | succ m ih =>
    rw [Nat.cast_succ, show (m : ℝ) + 1 + 3 / 2 = ((m : ℝ) + 3 / 2) + 1 by ring]
    have hx1 : (1 : ℝ) ≤ (m : ℝ) + 3 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Real.Gamma_add_one (by positivity)]
    nlinarith

private lemma three_quarters_le_gamma_half_mul_add_one (k : ℕ) :
    (3 / 4 : ℝ) ≤ Real.Gamma ((1 / 2 : ℝ) * (k : ℝ) + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have harg : (1 / 2 : ℝ) * (((m + m : ℕ) : ℝ)) + 1 = (m : ℝ) + 1 := by push_cast; ring
    rw [harg]
    exact three_quarters_le_gamma_nat_add_one m
  · have harg : (1 / 2 : ℝ) * (((2 * m + 1 : ℕ) : ℝ)) + 1 = (m : ℝ) + 3 / 2 := by
      push_cast; ring
    rw [harg]
    exact three_quarters_le_gamma_nat_add_three_halves m

/-- In Example 1, the delay-independent envelope $C_2(3)$ exceeds $\varepsilon / \xi = 60$, so the
delay-independent sufficient condition fails on $[0, 3]$. -/
theorem example1_not_delayIndepBound_le :
    60 < delayIndepBound (3 / 10) 7 3 3 := by
  rw [delayIndepBound_def]
  set z : ℝ := (7 + 2 * 3) * (3 : ℝ) ^ (3 / 10 : ℝ)
  have h3_ge_one : (1 : ℝ) ≤ (3 : ℝ) ^ (3 / 10 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hz_ge : (13 : ℝ) ≤ z := by dsimp [z]; linarith
  have hpref : (1 : ℝ) ≤ 1 + z / Real.Gamma (3 / 10 + 1) := by
    have hpos : 0 ≤ z / Real.Gamma (3 / 10 + 1) :=
      div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by norm_num)).le
    linarith
  have hML : (60 : ℝ) < Real.mittagLefflerOne (3 / 10) z := by
    have hsum := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 3 / 10) 1 z
    rw [Real.mittagLefflerOne_def, ← hsum.tsum_eq]
    have h3_term :
        z ^ 3 / Real.Gamma (3 / 10 * 3 + 1) ≤
          ∑' n : ℕ, z ^ n / Real.Gamma (3 / 10 * (n : ℝ) + 1) := by
      simpa using Summable.le_tsum hsum.summable 3 fun k _ ↦
        div_nonneg (pow_nonneg (by positivity) k) (Real.Gamma_pos_of_pos (by positivity)).le
    have hG_le : Real.Gamma (3 / 10 * 3 + 1) ≤ 1 := by
      rw [show (3 / 10 : ℝ) * 3 + 1 = 19 / 10 by norm_num]
      exact gamma_le_one_of_Icc (by norm_num) (by norm_num)
    have hG_pos : 0 < Real.Gamma (3 / 10 * 3 + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hnum_gt : (60 : ℝ) < z ^ 3 := by
      calc (60 : ℝ) < 13 ^ 3 := by norm_num
        _ ≤ z ^ 3 := pow_le_pow_left₀ (by norm_num) hz_ge 3
    have hdiv_gt : (60 : ℝ) < z ^ 3 / Real.Gamma (3 / 10 * 3 + 1) := by
      rw [lt_div_iff₀ hG_pos]
      nlinarith
    exact hdiv_gt.trans_le h3_term
  nlinarith

private lemma one_lt_delayDepV_three_tenths : (1 : ℝ) < delayDepV (3 / 10) := by
  rw [delayDepV_def]
  have hg_pos : 0 < holderExpG (3 / 10) := by rw [holderExpG_def]; norm_num
  refine Real.one_lt_rpow ?_ (by positivity)
  rw [one_lt_div (Real.rpow_pos_of_pos hg_pos _)]
  have hG_eq : Real.Gamma ((3 / 10 : ℝ) ^ 2) =
      Real.Gamma ((3 / 10 : ℝ) ^ 2 + 1) / (3 / 10 : ℝ) ^ 2 := by
    rw [Real.Gamma_add_one (by norm_num)]; field_simp
  have hG1_ge : (1 / 2 : ℝ) ≤ Real.Gamma ((3 / 10 : ℝ) ^ 2 + 1) :=
    half_le_gamma_of_Icc (by norm_num) (by norm_num)
  have hG_gt : (5 : ℝ) < Real.Gamma ((3 / 10 : ℝ) ^ 2) := by
    rw [hG_eq, lt_div_iff₀ (by norm_num)]; linarith
  have hpow_le : holderExpG (3 / 10) ^ ((3 / 10 : ℝ) ^ 2) ≤ 2 := by
    rw [holderExpG_def]
    calc ((1 + 3 / 10 : ℝ)) ^ ((3 / 10 : ℝ) ^ 2)
        ≤ ((1 + 3 / 10 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ 2 := by norm_num
  linarith

private lemma thirty_five_lt_delayDepPsi_ex1 :
    (35 : ℝ) < delayDepPsi (3 / 10) (1 / 5) 2 5 3 := by
  rw [delayDepPsi_def]
  have hq_val : holderExpQ (3 / 10) = 13 / 3 := by rw [holderExpQ_def]; norm_num
  have hVq_gt : (1 : ℝ) < delayDepV (3 / 10) ^ holderExpQ (3 / 10) :=
    Real.one_lt_rpow one_lt_delayDepV_three_tenths (by rw [hq_val]; positivity)
  have h3_gt : (37 : ℝ) < (3 : ℝ) ^ (1 / (3 / 10 : ℝ)) := by
    have h13 : (14 / 10 : ℝ) < (3 : ℝ) ^ (1 / 3 : ℝ) := by
      have hpow : ((14 / 10 : ℝ)) ^ (3 : ℕ) < ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hpow
    have hexp : (1 / (3 / 10 : ℝ)) = (3 : ℝ) + 1 / 3 := by norm_num
    rw [hexp, Real.rpow_add (by norm_num), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    nlinarith
  have hG_le : Real.Gamma (3 / 10) ≤ 7 / 2 := by
    have hG_eq : Real.Gamma (3 / 10) = Real.Gamma (3 / 10 + 1) / (3 / 10) := by
      rw [Real.Gamma_add_one (by norm_num)]; field_simp
    rw [hG_eq, div_le_iff₀ (by norm_num)]
    linarith [gamma_le_one_of_Icc (by norm_num : (1 : ℝ) ≤ 3 / 10 + 1) (by norm_num)]
  have hGq_le : Real.Gamma (3 / 10) ^ holderExpQ (3 / 10) ≤ 530 := by
    calc Real.Gamma (3 / 10) ^ holderExpQ (3 / 10)
        ≤ (7 / 2 : ℝ) ^ holderExpQ (3 / 10) :=
          Real.rpow_le_rpow (Real.Gamma_pos_of_pos (by norm_num)).le hG_le
            (by rw [hq_val]; positivity)
      _ ≤ (7 / 2 : ℝ) ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hq_val]; norm_num)
      _ = (7 / 2 : ℝ) ^ (5 : ℕ) := by rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      _ ≤ 530 := by norm_num
  have h5q_gt : (625 : ℝ) ≤ (2 + 3 : ℝ) ^ holderExpQ (3 / 10) := by
    calc (625 : ℝ) = (2 + 3 : ℝ) ^ (4 : ℕ) := by norm_num
      _ = (2 + 3 : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
      _ ≤ (2 + 3 : ℝ) ^ holderExpQ (3 / 10) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hq_val]; norm_num)
  have hB_nn : 0 ≤ (5 + 3 : ℝ) ^ holderExpQ (3 / 10) *
      Real.exp (-holderExpQ (3 / 10) * (1 / 5)) := by positivity
  have hG_den_pos : 0 < Real.Gamma (3 / 10) ^ holderExpQ (3 / 10) :=
    Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by norm_num)) _
  rw [lt_div_iff₀ hG_den_pos]
  have hsum_gt : (625 : ℝ) ≤
      (2 + 3 : ℝ) ^ holderExpQ (3 / 10) +
        (5 + 3 : ℝ) ^ holderExpQ (3 / 10) * Real.exp (-holderExpQ (3 / 10) * (1 / 5)) := by
    linarith
  have hprod1 : (23125 : ℝ) <
      (3 : ℝ) ^ (1 / (3 / 10 : ℝ)) *
        ((2 + 3 : ℝ) ^ holderExpQ (3 / 10) +
          (5 + 3 : ℝ) ^ holderExpQ (3 / 10) * Real.exp (-holderExpQ (3 / 10) * (1 / 5))) := by
    nlinarith
  have hprod2 : (23125 : ℝ) <
      (3 : ℝ) ^ (1 / (3 / 10 : ℝ)) *
        ((2 + 3 : ℝ) ^ holderExpQ (3 / 10) +
          (5 + 3 : ℝ) ^ holderExpQ (3 / 10) * Real.exp (-holderExpQ (3 / 10) * (1 / 5))) *
        delayDepV (3 / 10) ^ holderExpQ (3 / 10) := by
    nlinarith
  calc (35 : ℝ) * Real.Gamma (3 / 10) ^ holderExpQ (3 / 10)
      ≤ 35 * 530 := mul_le_mul_of_nonneg_left hGq_le (by norm_num)
    _ < 23125 := by norm_num
    _ < (3 : ℝ) ^ (1 / (3 / 10 : ℝ)) *
          ((2 + 3 : ℝ) ^ holderExpQ (3 / 10) +
            (5 + 3 : ℝ) ^ holderExpQ (3 / 10) * Real.exp (-holderExpQ (3 / 10) * (1 / 5))) *
          delayDepV (3 / 10) ^ holderExpQ (3 / 10) := hprod2

/-- In Example 1, the exact delay-dependent envelope $C_1(3)$ also exceeds $\varepsilon / \xi = 60$
because $V = (\Gamma(0.09)/1.3^{0.09})^{1/1.3} > 6$ yields $\varPsi > 35$. -/
theorem example1_not_delayDepBound_le :
    60 < delayDepBound (3 / 10) (1 / 5) 2 5 3 3 := by
  have hα : (0 : ℝ) < 3 / 10 := by norm_num
  have hq : holderExpQ (3 / 10) = 13 / 3 := by rw [holderExpQ_def]; norm_num
  have hΨ_init : (35 : ℝ) < delayDepPsi (3 / 10) (1 / 5) 2 5 3 := thirty_five_lt_delayDepPsi_ex1
  have hΦ_init : 0 ≤ delayDepPhi (3 / 10) (1 / 5) 5 3 :=
    delayDepPhi_nonneg hα (by norm_num) (by norm_num) (by norm_num)
  rw [delayDepBound_def, hq]
  set Ψ := delayDepPsi (3 / 10) (1 / 5) 2 5 3
  set Φ := delayDepPhi (3 / 10) (1 / 5) 5 3
  change (35 : ℝ) < Ψ at hΨ_init
  change 0 ≤ Φ at hΦ_init
  clear_value Ψ Φ
  have h60_le : (60 : ℝ) ≤ (777600000 : ℝ) ^ (1 / (13 / 3 : ℝ)) := by
    calc (60 : ℝ) = ((60 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ = (777600000 : ℝ) ^ (1 / 5 : ℝ) := by norm_num
      _ ≤ (777600000 : ℝ) ^ (1 / (13 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine h60_le.trans_lt (Real.rpow_lt_rpow (by norm_num) ?_ (by norm_num))
  have h3_gt : (1 : ℝ) < (3 : ℝ) ^ (1 / (3 / 10 : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have hexp_gt : (100000000000 : ℝ) < Real.exp ((Ψ + 13 / 3) * 3) := by
    have hone : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have harg : (40 : ℝ) ≤ (Ψ + 13 / 3) * 3 := by linarith
    calc (100000000000 : ℝ) < (2 : ℝ) ^ 40 := by norm_num
      _ ≤ (Real.exp 1) ^ 40 := pow_le_pow_left₀ (by norm_num) hone 40
      _ = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp ((Ψ + 13 / 3) * 3) := Real.exp_le_exp.mpr harg
  have h_coeff : Ψ < (3 : ℝ) ^ (1 / (3 / 10 : ℝ)) * Ψ + (13 / 3) * Φ + Ψ * Φ := by
    have h1 : Ψ < (3 : ℝ) ^ (1 / (3 / 10 : ℝ)) * Ψ := by
      calc Ψ = 1 * Ψ := by ring
        _ < (3 : ℝ) ^ (1 / (3 / 10 : ℝ)) * Ψ := mul_lt_mul_of_pos_right h3_gt (by linarith)
    have h2 : 0 ≤ (13 / 3 : ℝ) * Φ + Ψ * Φ := by positivity
    linarith
  have h_prod : Ψ * 100000000000 <
      ((3 : ℝ) ^ (1 / (3 / 10 : ℝ)) * Ψ + (13 / 3) * Φ + Ψ * Φ) *
        Real.exp ((Ψ + 13 / 3) * 3) :=
    mul_lt_mul'' h_coeff hexp_gt (by linarith) (by positivity)
  have h_den : 0 < (13 / 3 : ℝ) + Ψ := by linarith
  rw [lt_div_iff₀ h_den]
  have h_lin : (777600000 : ℝ) * (13 / 3 + Ψ) < Ψ * 100000000000 := by linarith
  have h_nonneg : 0 ≤ (3 : ℝ) ^ (1 / (3 / 10 : ℝ)) * (13 / 3 : ℝ) := by positivity
  exact (h_lin.trans h_prod).trans_le (le_add_of_nonneg_left h_nonneg)

/-- For the zero initial history $\omega \equiv 0$ prescribed in `\eqref{system2a}`, every mild
solution $y$ satisfies $y(t) = 0$ and $\|y(t)\| < 0.6$ for all $t \in [0, 3]$ on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem example1_zeroHistory_norm_lt_euclidean
    {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : IsMildSolution (3 / 10) (4 / 5) (1 / 5) 3
      (euclideanMatrixCLM example1MatrixA) (euclideanMatrixCLM example1MatrixB)
      example1NonlinEuclidean
      (ContinuousMap.const (Icc (-(1 / 5 : ℝ)) 0) (0 : EuclideanSpace ℝ (Fin 2))) y)
    {t : ℝ} (ht : t ∈ Icc 0 3) :
    ‖y t‖ < 3 / 5 := by
  have hzero : IsMildSolution (3 / 10) (4 / 5) (1 / 5) 3
      (euclideanMatrixCLM example1MatrixA) (euclideanMatrixCLM example1MatrixB)
      example1NonlinEuclidean
      (ContinuousMap.const (Icc (-(1 / 5 : ℝ)) 0) (0 : EuclideanSpace ℝ (Fin 2))) 0 := by
    rw [isMildSolution_iff]
    refine ⟨continuousOn_const, fun _ _ ↦ rfl, fun s _ ↦ ?_⟩
    have hfor : tfsForcing (euclideanMatrixCLM example1MatrixA)
        (euclideanMatrixCLM example1MatrixB) example1NonlinEuclidean (1 / 5) 0 = 0 := by
      ext r
      simp [tfsForcing_def, example1NonlinEuclidean_zero]
    rw [hfor]
    simp only [Pi.zero_apply, smul_zero, zero_add]
    exact (MeasureTheory.temperedRLIntegral_zero (3 / 10) (4 / 5) 0 s).symm
  have heq := isMildSolution_eqOn_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    example1NonlinEuclidean_continuousOn example1_isTrajectoryLipschitz_euclidean
    hy hzero ⟨by linarith [ht.1], ht.2⟩
  rw [heq, Pi.zero_apply, norm_zero]
  norm_num

/-- For the zero initial history $\omega \equiv 0$ prescribed in `\eqref{system2a}`, every mild
solution $y$ satisfies $y(t) = 0$ and $\|y(t)\|_\infty < 0.6$ for all $t \in [0, 3]$ on
`Fin 2 → ℝ`. -/
theorem example1_zeroHistory_norm_lt_maxNorm
    {y : ℝ → (Fin 2 → ℝ)}
    (hy : IsMildSolution (3 / 10) (4 / 5) (1 / 5) 3
      (maxNormMatrixCLM example1MatrixA) (maxNormMatrixCLM example1MatrixB)
      example1NonlinMaxNorm
      (ContinuousMap.const (Icc (-(1 / 5 : ℝ)) 0) (0 : Fin 2 → ℝ)) y)
    {t : ℝ} (ht : t ∈ Icc 0 3) :
    ‖y t‖ < 3 / 5 := by
  have hzero : IsMildSolution (3 / 10) (4 / 5) (1 / 5) 3
      (maxNormMatrixCLM example1MatrixA) (maxNormMatrixCLM example1MatrixB)
      example1NonlinMaxNorm
      (ContinuousMap.const (Icc (-(1 / 5 : ℝ)) 0) (0 : Fin 2 → ℝ)) 0 := by
    rw [isMildSolution_iff]
    refine ⟨continuousOn_const, fun _ _ ↦ rfl, fun s _ ↦ ?_⟩
    have hfor : tfsForcing (maxNormMatrixCLM example1MatrixA)
        (maxNormMatrixCLM example1MatrixB) example1NonlinMaxNorm (1 / 5) 0 = 0 := by
      ext r
      simp [tfsForcing_def, example1NonlinMaxNorm_zero]
    rw [hfor]
    simp only [Pi.zero_apply, smul_zero, zero_add]
    exact (MeasureTheory.temperedRLIntegral_zero (3 / 10) (4 / 5) 0 s).symm
  have heq := isMildSolution_eqOn_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    example1NonlinMaxNorm_continuousOn example1_isTrajectoryLipschitz_maxNorm
    hy hzero ⟨by linarith [ht.1], ht.2⟩
  rw [heq, Pi.zero_apply, norm_zero]
  norm_num

end Example1

/-! ### 3. Example 2 -/

section Example2

/-- State matrix $A = \begin{pmatrix} 0 & 0.2 \\ -0.15 & 0 \end{pmatrix}$ in Example 2. -/
noncomputable def example2MatrixA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 1 / 5], ![-3 / 20, 0]]

/-- Delay matrix $B = \begin{pmatrix} -0.1 & 0 \\ 0 & -0.09 \end{pmatrix}$ in Example 2. -/
noncomputable def example2MatrixB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 / 10 : ℝ), 0], ![0, -9 / 100]]

/-- Nonlinearity $f(t, y, z) = 0.03(y + \sin(z))$ on `EuclideanSpace ℝ (Fin 2)` in Example 2. -/
noncomputable def example2NonlinEuclidean (_ : ℝ) (y z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ (3 / 100 : ℝ) * (y.ofLp i + Real.sin (z.ofLp i))

/-- Nonlinearity $f(t, y, z) = 0.03(y + \sin(z))$ on `Fin 2 → ℝ` in Example 2. -/
noncomputable def example2NonlinMaxNorm (_ : ℝ) (y z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ (3 / 100 : ℝ) * (y i + Real.sin (z i))

/-- Initial history $\omega(t) = (0.01\cos(\pi t), 0.01)^\top$ on `EuclideanSpace ℝ (Fin 2)` in
Example 2. -/
noncomputable def example2HistoryEuclidean :
    C(Icc (-(1 / 5 : ℝ)) 0, EuclideanSpace ℝ (Fin 2)) where
  toFun t := WithLp.toLp 2 ![(1 / 100 : ℝ) * Real.cos (Real.pi * t.1), 1 / 100]
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · dsimp; fun_prop
    · dsimp; fun_prop

/-- Initial history $\omega(t) = (0.01\cos(\pi t), 0.01)^\top$ on `Fin 2 → ℝ` in Example 2. -/
noncomputable def example2HistoryMaxNorm :
    C(Icc (-(1 / 5 : ℝ)) 0, Fin 2 → ℝ) where
  toFun t := ![(1 / 100 : ℝ) * Real.cos (Real.pi * t.1), 1 / 100]
  continuous_toFun := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · dsimp; fun_prop
    · dsimp; fun_prop

/-- Largest singular value $\sigma_0(A) = 0.2$ for Example 2. -/
theorem example2_singularValues_A :
    (Matrix.toEuclideanLin example2MatrixA).singularValues 0 = 1 / 5 := by
  refine singularValues_zero_eq_of_unit_witness example2MatrixA (by norm_num)
    (fun x ↦ ?_) (WithLp.toLp 2 ![(0 : ℝ), 1]) ?_ ?_
  · rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, euclideanMatrixCLM_def, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, example2MatrixA, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0)]
  · rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  · rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, euclideanMatrixCLM_def, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, example2MatrixA, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num

/-- Largest singular value $\sigma_0(B) = 0.1$ for Example 2. -/
theorem example2_singularValues_B :
    (Matrix.toEuclideanLin example2MatrixB).singularValues 0 = 1 / 10 := by
  refine singularValues_zero_eq_of_unit_witness example2MatrixB (by norm_num)
    (fun x ↦ ?_) (WithLp.toLp 2 ![(1 : ℝ), 0]) ?_ ?_
  · rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, euclideanMatrixCLM_def, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, example2MatrixB, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 1)]
  · rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  · rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, euclideanMatrixCLM_def, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, example2MatrixB, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num

/-- Induced maximum-norm operator norm $\|A\|_\infty = 0.2$ for Example 2. -/
theorem example2_norm_maxNormMatrixCLM_A :
    ‖maxNormMatrixCLM example2MatrixA‖ = 1 / 5 := by
  rw [norm_maxNormMatrixCLM_eq_ciSup_row_sum]
  have hbdd : BddAbove (Set.range fun i : Fin 2 ↦ ∑ j : Fin 2, |example2MatrixA i j|) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ ?_
    fin_cases i
    · simp [example2MatrixA, Fin.sum_univ_two, Matrix.of_apply]
    · simp [example2MatrixA, Fin.sum_univ_two, Matrix.of_apply]; norm_num
  · have h0 : ∑ j : Fin 2, |example2MatrixA 0 j| = 1 / 5 := by
      simp [example2MatrixA, Fin.sum_univ_two, Matrix.of_apply]
    exact h0.symm.trans_le (le_ciSup hbdd 0)

/-- Induced maximum-norm operator norm $\|B\|_\infty = 0.1$ for Example 2. -/
theorem example2_norm_maxNormMatrixCLM_B :
    ‖maxNormMatrixCLM example2MatrixB‖ = 1 / 10 := by
  rw [norm_maxNormMatrixCLM_eq_ciSup_row_sum]
  have hbdd : BddAbove (Set.range fun i : Fin 2 ↦ ∑ j : Fin 2, |example2MatrixB i j|) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ ?_
    fin_cases i
    · simp [example2MatrixB, Fin.sum_univ_two, Matrix.of_apply]; norm_num
    · simp [example2MatrixB, Fin.sum_univ_two, Matrix.of_apply]; norm_num
  · have h0 : ∑ j : Fin 2, |example2MatrixB 0 j| = 1 / 10 := by
      simp [example2MatrixB, Fin.sum_univ_two, Matrix.of_apply]; norm_num
    exact h0.symm.trans_le (le_ciSup hbdd 0)

/-- Initial-history norm bound $\|\omega\|_C < 0.02$ on `EuclideanSpace ℝ (Fin 2)` in Example 2. -/
theorem example2_norm_history_euclidean_lt :
    ‖example2HistoryEuclidean‖ < 1 / 50 := by
  rw [ContinuousMap.norm_lt_iff _ (by norm_num)]
  intro t
  have hsq : ‖example2HistoryEuclidean t‖ ^ 2 < (1 / 50 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [example2HistoryEuclidean, ContinuousMap.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hcos : Real.cos (Real.pi * t.1) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Initial-history norm bound $\|\omega\|_C < 0.02$ on `Fin 2 → ℝ` in Example 2. -/
theorem example2_norm_history_maxNorm_lt :
    ‖example2HistoryMaxNorm‖ < 1 / 50 := by
  rw [ContinuousMap.norm_lt_iff _ (by norm_num)]
  intro t
  have hle : ‖example2HistoryMaxNorm t‖ ≤ 1 / 100 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · change |(1 / 100 : ℝ) * Real.cos (Real.pi * t.1)| ≤ 1 / 100
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
      nlinarith [Real.abs_cos_le_one (Real.pi * t.1)]
    · change |(1 / 100 : ℝ)| ≤ 1 / 100
      norm_num
  linarith

/-- Equilibrium vanishing $f(t, 0, 0) = 0$ on `EuclideanSpace ℝ (Fin 2)` in Example 2. -/
theorem example2NonlinEuclidean_zero (t : ℝ) :
    example2NonlinEuclidean t 0 0 = 0 := by
  ext i
  simp [example2NonlinEuclidean]

/-- Equilibrium vanishing $f(t, 0, 0) = 0$ on `Fin 2 → ℝ` in Example 2. -/
theorem example2NonlinMaxNorm_zero (t : ℝ) :
    example2NonlinMaxNorm t 0 0 = 0 := by
  ext i
  simp [example2NonlinMaxNorm]

/-- Joint continuity of the Example 2 nonlinearity on `EuclideanSpace ℝ (Fin 2)`. -/
theorem example2NonlinEuclidean_continuousOn :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        example2NonlinEuclidean p.1 p.2.1 p.2.2)
      (Icc 0 4 ×ˢ univ ×ˢ univ) := by
  refine Continuous.continuousOn ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  dsimp
  fun_prop

/-- Joint continuity of the Example 2 nonlinearity on `Fin 2 → ℝ`. -/
theorem example2NonlinMaxNorm_continuousOn :
    ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ example2NonlinMaxNorm p.1 p.2.1 p.2.2)
      (Icc 0 4 ×ˢ univ ×ˢ univ) := by
  refine Continuous.continuousOn ?_
  rw [continuous_pi_iff]
  intro i
  simp only [example2NonlinMaxNorm]
  fun_prop

/-- Trajectory Lipschitz property with $L_f = 0.03$ for Example 2 on `EuclideanSpace ℝ (Fin 2)`. -/
theorem example2_isTrajectoryLipschitz_euclidean :
    IsTrajectoryLipschitz (1 / 5) 4 (3 / 100) example2NonlinEuclidean := by
  rw [isTrajectoryLipschitz_iff_pointwise (by norm_num)]
  intro t _ u₁ v₁ u₂ v₂
  refine two_dim_euclidean_lipschitz_of_coord (by norm_num) fun i ↦ ?_
  have hdiff : (example2NonlinEuclidean t u₁ v₁ - example2NonlinEuclidean t u₂ v₂).ofLp i =
      (3 / 100 : ℝ) * ((u₁.ofLp i - u₂.ofLp i) +
        (Real.sin (v₁.ofLp i) - Real.sin (v₂.ofLp i))) := by
    simp [example2NonlinEuclidean]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 100)]
  have htri := abs_add_le (u₁.ofLp i - u₂.ofLp i)
    (Real.sin (v₁.ofLp i) - Real.sin (v₂.ofLp i))
  have hsin := Real.abs_sin_sub_sin_le (v₁.ofLp i) (v₂.ofLp i)
  nlinarith

/-- Trajectory Lipschitz property with $L_f = 0.03$ for Example 2 on `Fin 2 → ℝ`. -/
theorem example2_isTrajectoryLipschitz_maxNorm :
    IsTrajectoryLipschitz (1 / 5) 4 (3 / 100) example2NonlinMaxNorm := by
  rw [isTrajectoryLipschitz_iff_pointwise (by norm_num)]
  intro t _ u₁ v₁ u₂ v₂
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hdiff : example2NonlinMaxNorm t u₁ v₁ i - example2NonlinMaxNorm t u₂ v₂ i =
      (3 / 100 : ℝ) * ((u₁ i - u₂ i) + (Real.sin (v₁ i) - Real.sin (v₂ i))) := by
    simp [example2NonlinMaxNorm]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 100)]
  have hy : |u₁ i - u₂ i| ≤ ‖u₁ - u₂‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (u₁ - u₂) i
  have hz : |v₁ i - v₂ i| ≤ ‖v₁ - v₂‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (v₁ - v₂) i
  have htri := abs_add_le (u₁ i - u₂ i) (Real.sin (v₁ i) - Real.sin (v₂ i))
  have hsin := Real.abs_sin_sub_sin_le (v₁ i) (v₂ i)
  nlinarith

/-- In Example 2, the delay-independent envelope $C_2(t)$ satisfies
$C_2(t) \le 10 = \varepsilon / \xi$ for all $t \in [0, 4]$. -/
theorem example2_delayIndepBound_le :
    ∀ t ∈ Icc (0 : ℝ) 4, delayIndepBound (1 / 2) (3 / 10) (3 / 100) t ≤ 10 := by
  rw [forall_Icc_delayIndepBound_le_iff_at_right (by norm_num) (by norm_num) (by norm_num)]
  rw [delayIndepBound_def]
  have h4_rpow : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4_rpow]
  have hsqrt_pi_gt : (173 / 100 : ℝ) < Real.sqrt Real.pi := by
    have h1 : ((173 / 100 : ℝ)) ^ 2 < Real.pi := by linarith [Real.pi_gt_three]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100)]
    exact Real.sqrt_lt_sqrt (by positivity) h1
  have hG32 : Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2 := by
    rw [show (1 / 2 : ℝ) + 1 = 1 + 1 / 2 by norm_num]
    exact gamma_one_add_half
  have hG32_gt : (865 / 1000 : ℝ) < Real.Gamma (1 / 2 + 1) := by linarith
  have hpref_le :
      1 + (3 / 10 + 2 * (3 / 100)) * 2 / Real.Gamma (1 / 2 + 1) ≤ 185 / 100 := by
    have hdiv : (3 / 10 + 2 * (3 / 100 : ℝ)) * 2 / Real.Gamma (1 / 2 + 1) ≤ 85 / 100 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hz_eq : (3 / 10 + 2 * (3 / 100 : ℝ)) * 2 = 18 / 25 := by norm_num
  rw [hz_eq]
  have hML_le : Real.mittagLefflerOne (1 / 2) (18 / 25) ≤ 5 := by
    have hsum1 := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) 1 (18 / 25)
    have hsum2 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 18 / 25)
      (by norm_num : (18 / 25 : ℝ) < 1)).mul_left (4 / 3 : ℝ)
    rw [Real.mittagLefflerOne_def, ← hsum1.tsum_eq]
    have hle : (∑' k : ℕ, (18 / 25 : ℝ) ^ k / Real.Gamma (1 / 2 * (k : ℝ) + 1)) ≤
        ∑' k : ℕ, (4 / 3 : ℝ) * (18 / 25 : ℝ) ^ k := by
      refine hsum1.summable.tsum_le_tsum (fun k ↦ ?_) hsum2.summable
      have hG_ge := three_quarters_le_gamma_half_mul_add_one k
      calc (18 / 25 : ℝ) ^ k / Real.Gamma (1 / 2 * (k : ℝ) + 1)
          ≤ (18 / 25 : ℝ) ^ k / (3 / 4 : ℝ) :=
            div_le_div_of_nonneg_left (pow_nonneg (by norm_num) k) (by norm_num) hG_ge
        _ = (4 / 3 : ℝ) * (18 / 25 : ℝ) ^ k := by ring
    rw [hsum2.tsum_eq] at hle
    linarith
  have hML_nn : 0 ≤ Real.mittagLefflerOne (1 / 2) (18 / 25) := by
    have hsum1 := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) 1 (18 / 25)
    rw [Real.mittagLefflerOne_def, ← hsum1.tsum_eq]
    exact tsum_nonneg fun k ↦ div_nonneg (pow_nonneg (by norm_num) k)
      (Real.Gamma_pos_of_pos (by positivity)).le
  nlinarith

/-- By Theorem 2, system `\eqref{system2exp}` of Example 2 is finite-time stable with respect to
$(\xi = 0.02, \varepsilon = 0.2, [0, 4])$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem example2_isFiniteTimeStable_euclidean :
    IsFiniteTimeStable (1 / 2) (1 / 2) (1 / 5) 4 (1 / 50) (1 / 5)
      (euclideanMatrixCLM example2MatrixA) (euclideanMatrixCLM example2MatrixB)
      example2NonlinEuclidean := by
  refine isFiniteTimeStable_euclidean_of_delayIndepBound_le example2MatrixA example2MatrixB
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    example2NonlinEuclidean_continuousOn (fun t _ ↦ example2NonlinEuclidean_zero t)
    example2_isTrajectoryLipschitz_euclidean ?_
  rw [example2_singularValues_A, example2_singularValues_B]
  intro t ht
  have hb := example2_delayIndepBound_le t ht
  norm_num at hb ⊢
  exact hb

/-- By Theorem 2 (and Remark 6), system `\eqref{system2exp}` of Example 2 is finite-time stable
with respect to $(\xi = 0.02, \varepsilon = 0.2, [0, 4])$ on `Fin 2 → ℝ` equipped with the
maximum norm. -/
theorem example2_isFiniteTimeStable_maxNorm :
    IsFiniteTimeStable (1 / 2) (1 / 2) (1 / 5) 4 (1 / 50) (1 / 5)
      (maxNormMatrixCLM example2MatrixA) (maxNormMatrixCLM example2MatrixB)
      example2NonlinMaxNorm := by
  refine isFiniteTimeStable_maxNorm_of_delayIndepBound_le example2MatrixA example2MatrixB
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    example2NonlinMaxNorm_continuousOn (fun t _ ↦ example2NonlinMaxNorm_zero t)
    example2_isTrajectoryLipschitz_maxNorm ?_
  rw [example2_norm_maxNormMatrixCLM_A, example2_norm_maxNormMatrixCLM_B]
  intro t ht
  have hb := example2_delayIndepBound_le t ht
  norm_num at hb ⊢
  exact hb

private lemma one_lt_delayDepV_half : (1 : ℝ) < delayDepV (1 / 2) := by
  rw [delayDepV_def]
  have hg_pos : 0 < holderExpG (1 / 2) := by rw [holderExpG_def]; norm_num
  refine Real.one_lt_rpow ?_ (by positivity)
  rw [one_lt_div (Real.rpow_pos_of_pos hg_pos _)]
  have hG_eq : Real.Gamma ((1 / 2 : ℝ) ^ 2) =
      Real.Gamma ((1 / 2 : ℝ) ^ 2 + 1) / (1 / 2 : ℝ) ^ 2 := by
    rw [Real.Gamma_add_one (by norm_num)]; field_simp
  have hG1_ge : (1 / 2 : ℝ) ≤ Real.Gamma ((1 / 2 : ℝ) ^ 2 + 1) :=
    half_le_gamma_of_Icc (by norm_num) (by norm_num)
  have hG_ge : (2 : ℝ) ≤ Real.Gamma ((1 / 2 : ℝ) ^ 2) := by
    rw [hG_eq, le_div_iff₀ (by norm_num)]; linarith
  have hpow_lt : holderExpG (1 / 2) ^ ((1 / 2 : ℝ) ^ 2) < 2 := by
    rw [holderExpG_def]
    calc ((1 + 1 / 2 : ℝ)) ^ ((1 / 2 : ℝ) ^ 2)
        ≤ ((1 + 1 / 2 : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ < 2 := by norm_num
  linarith

private lemma one_hundredth_lt_delayDepPsi_ex2 :
    (1 / 100 : ℝ) < delayDepPsi (1 / 2) (1 / 5) (1 / 5) (1 / 10) (3 / 100) := by
  rw [delayDepPsi_def]
  have hq : holderExpQ (1 / 2) = 3 := by rw [holderExpQ_def]; norm_num
  rw [hq]
  have hV3_gt : (1 : ℝ) < delayDepV (1 / 2) ^ (3 : ℝ) :=
    Real.one_lt_rpow one_lt_delayDepV_half (by norm_num)
  have hG3_lt : Real.Gamma (1 / 2) ^ (3 : ℝ) < 8 := by
    rw [Real.Gamma_one_half_eq]
    have hsqrt_lt : Real.sqrt Real.pi < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
    calc Real.sqrt Real.pi ^ (3 : ℝ)
        = Real.sqrt Real.pi ^ (3 : ℕ) := Real.rpow_natCast _ 3
      _ < 2 ^ (3 : ℕ) := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num)
      _ = 8 := by norm_num
  have h3_eq : (3 : ℝ) ^ (1 / (1 / 2 : ℝ)) = 9 := by
    rw [show (1 / (1 / 2 : ℝ)) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hG_den_pos : 0 < Real.Gamma (1 / 2) ^ (3 : ℝ) :=
    Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by norm_num)) _
  rw [h3_eq, lt_div_iff₀ hG_den_pos]
  have hB_nn : 0 ≤ (1 / 10 + 3 / 100 : ℝ) ^ (3 : ℝ) * Real.exp (-3 * (1 / 5)) := by positivity
  have hA_val : (1 / 5 + 3 / 100 : ℝ) ^ (3 : ℝ) = (23 / 100 : ℝ) ^ 3 := by
    rw [show (1 / 5 + 3 / 100 : ℝ) = 23 / 100 by norm_num,
      show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hA_val]
  have hprod1 : (8 / 100 : ℝ) <
      9 * ((23 / 100 : ℝ) ^ 3 + (1 / 10 + 3 / 100 : ℝ) ^ (3 : ℝ) * Real.exp (-3 * (1 / 5))) := by
    linarith [show (8 / 100 : ℝ) < 9 * (23 / 100 : ℝ) ^ 3 by norm_num]
  have hprod2 : (8 / 100 : ℝ) <
      9 * ((23 / 100 : ℝ) ^ 3 + (1 / 10 + 3 / 100 : ℝ) ^ (3 : ℝ) * Real.exp (-3 * (1 / 5))) *
        delayDepV (1 / 2) ^ (3 : ℝ) := by
    calc (8 / 100 : ℝ) = (8 / 100) * 1 := by ring
      _ < 9 * ((23 / 100 : ℝ) ^ 3 + (1 / 10 + 3 / 100 : ℝ) ^ (3 : ℝ) * Real.exp (-3 * (1 / 5))) *
            delayDepV (1 / 2) ^ (3 : ℝ) :=
          mul_lt_mul'' hprod1 hV3_gt (by norm_num) (by positivity)
  calc (1 / 100 : ℝ) * Real.Gamma (1 / 2) ^ (3 : ℝ)
      ≤ (1 / 100) * 8 := mul_le_mul_of_nonneg_left hG3_lt.le (by norm_num)
    _ = 8 / 100 := by norm_num
    _ < 9 * ((23 / 100 : ℝ) ^ 3 + (1 / 10 + 3 / 100 : ℝ) ^ (3 : ℝ) * Real.exp (-3 * (1 / 5))) *
          delayDepV (1 / 2) ^ (3 : ℝ) := hprod2

/-- In Example 2, the delay-dependent envelope $C_1(t)$ exceeds $\varepsilon / \xi = 10$ for every
$t \in [3.5, 4]$, so Theorem 1's sufficient condition fails on $[0, 4]$. -/
theorem example2_not_delayDepBound_le :
    ∀ t ∈ Icc (7 / 2 : ℝ) 4, 10 < delayDepBound (1 / 2) (1 / 5) (1 / 5) (1 / 10) (3 / 100) t := by
  intro t ht
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hq : holderExpQ (1 / 2) = 3 := by rw [holderExpQ_def]; norm_num
  have hΨ_init : (1 / 100 : ℝ) < delayDepPsi (1 / 2) (1 / 5) (1 / 5) (1 / 10) (3 / 100) :=
    one_hundredth_lt_delayDepPsi_ex2
  have hΦ_init : 0 ≤ delayDepPhi (1 / 2) (1 / 5) (1 / 10) (3 / 100) :=
    delayDepPhi_nonneg hα (by norm_num) (by norm_num) (by norm_num)
  rw [delayDepBound_def, hq]
  set Ψ := delayDepPsi (1 / 2) (1 / 5) (1 / 5) (1 / 10) (3 / 100)
  set Φ := delayDepPhi (1 / 2) (1 / 5) (1 / 10) (3 / 100)
  change (1 / 100 : ℝ) < Ψ at hΨ_init
  change 0 ≤ Φ at hΦ_init
  clear_value Ψ Φ
  have h10_eq : (10 : ℝ) = (1000 : ℝ) ^ (1 / 3 : ℝ) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ = (1000 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
  rw [h10_eq]
  refine Real.rpow_lt_rpow (by norm_num) ?_ (by norm_num)
  have h3_eq : (3 : ℝ) ^ (1 / (1 / 2 : ℝ)) = 9 := by
    rw [show (1 / (1 / 2 : ℝ)) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h3_eq]
  have hexp_gt : (35000 : ℝ) < Real.exp ((Ψ + 3) * t) := by
    have hhalf : (79 / 48 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at h
      norm_num at h
      linarith
    have harg : (21 / 2 : ℝ) ≤ (Ψ + 3) * t := by
      have h1 : (3 : ℝ) ≤ Ψ + 3 := by linarith
      calc (21 / 2 : ℝ) = 3 * (7 / 2) := by norm_num
        _ ≤ (Ψ + 3) * t := mul_le_mul h1 ht.1 (by norm_num) (by linarith)
    calc (35000 : ℝ) < (79 / 48 : ℝ) ^ 21 := by norm_num
      _ ≤ Real.exp (1 / 2 : ℝ) ^ 21 := pow_le_pow_left₀ (by norm_num) hhalf 21
      _ = Real.exp (21 / 2 : ℝ) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      _ ≤ Real.exp ((Ψ + 3) * t) := Real.exp_le_exp.mpr harg
  have h_coeff : 9 * Ψ ≤ 9 * Ψ + 3 * Φ + Ψ * Φ := by
    have h1 : 0 ≤ 3 * Φ + Ψ * Φ := by positivity
    linarith
  have h_prod : 9 * Ψ * 35000 < (9 * Ψ + 3 * Φ + Ψ * Φ) * Real.exp ((Ψ + 3) * t) := by
    calc 9 * Ψ * 35000 < 9 * Ψ * Real.exp ((Ψ + 3) * t) :=
          mul_lt_mul_of_pos_left hexp_gt (by positivity)
      _ ≤ (9 * Ψ + 3 * Φ + Ψ * Φ) * Real.exp ((Ψ + 3) * t) :=
          mul_le_mul_of_nonneg_right h_coeff (Real.exp_pos _).le
  have h_den : 0 < 3 + Ψ := by linarith
  rw [lt_div_iff₀ h_den]
  have h_lin : (1000 : ℝ) * (3 + Ψ) < 9 * Ψ * 35000 := by linarith
  exact (h_lin.trans h_prod).trans_le (le_add_of_nonneg_left (by norm_num))

end Example2

end Papers.arxiv_2311_06608
