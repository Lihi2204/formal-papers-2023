module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Gluth, Thomas Guhr, Alfred Hucht,
   "Random Matrices and the Free Energy of Ising-Like Models with Disorder", arXiv:2312.13231
   (v1), https://arxiv.org/abs/2312.13231, DOI: https://doi.org/10.21468/SciPostPhys.17.4.122.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Papers.arxiv_2312_13231.CharacteristicFunction

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Probability.Independence.Basic

/-!
# Cumulants of Skew-Circulant Gaussian Disorder

This module formalizes Section 4 of Nils Gluth, Thomas Guhr, and Alfred Hucht,
*Random Matrices and the Free Energy of Ising-Like Models with Disorder* (`arXiv:2312.13231v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Parameter derivatives of `olverM` and single-mode CGF**
   (Section 4, Eqs. (51)–(53), (96)–(101), (108)):
   - `olverMParamDeriv j a b z` formalizes
     $\mathbf{M}^{(j,0,0)}(a, b, z) = \partial_a^j \mathbf{M}(a, b, z)$,
     with sign-alternation under negation (Eq. (53)), entireness in both $a$ and $z$, and termwise
     power-series differentiation at $b = 1$.
   - Reality and strict positivity of $\mathbf{M}(-t, 1, -x)$ for $x > 0$ and $t > -1$ via
     Kummer's first transformation, justifying the real-axis single-mode cumulant generating
     function `realModeCGF x t` and complex CGF `modeCGF x ξ`.
2. **Probabilistic cumulants of the single-mode and `M`-mode log-determinant**
   (Section 4, Eqs. (51)–(52), (65)–(67), (71)):
   - `rescaledCumulant j x` and `freeEnergyCumulant M j σ` (Eqs. (51)–(52), (71)), together with
     exact identification with `ProbabilityTheory.cumulant` of the single-mode logarithmic squared
     modulus $Y(w) = \log |1 + w|^2$ under the 2D complex Gaussian measure `modeGaussianMeasure σ`
     and its $(M / 2)$-fold independent product.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ContDiff Interval Nat Real Topology

namespace Papers.arxiv_2312_13231

/-! ### 1. Parameter Derivatives of `olverM`, Single-Mode CGF, and Cumulants (Section 4) -/

/-- `j`-th partial derivative of Olver's regularized confluent hypergeometric function with respect
to its first parameter: `𝐌^{(j,0,0)}(a, b, z) = ∂_a^j 𝐌(a, b, z)` (Eq. (53)). -/
def olverMParamDeriv (j : ℕ) (a b z : ℂ) : ℂ :=
  iteratedDeriv j (fun u : ℂ ↦ olverM u b z) a

/-- Unfolding identity for `olverMParamDeriv`. -/
theorem olverMParamDeriv_def (j : ℕ) (a b z : ℂ) :
    olverMParamDeriv j a b z = iteratedDeriv j (fun u : ℂ ↦ olverM u b z) a :=
  rfl

/-- Zeroth parameter derivative recovers `olverM`. -/
@[simp]
theorem olverMParamDeriv_zero_order (a b z : ℂ) :
    olverMParamDeriv 0 a b z = olverM a b z := by
  simp [olverMParamDeriv_def]

/-- At `z = 0`, `olverM u b 0 = (Complex.Gamma b)⁻¹` is independent of `u`, so all positive-order
parameter derivatives vanish. -/
@[simp]
theorem olverMParamDeriv_zero_right {j : ℕ} (hj : 1 ≤ j) (a b : ℂ) :
    olverMParamDeriv j a b 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [olverMParamDeriv_def, funext (fun u : ℂ ↦ olverM_zero_right u b), iteratedDeriv_succ']
  simp

private lemma differentiable_eval_ascPochhammer (n : ℕ) :
    Differentiable ℂ (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) := by
  induction n with
  | zero => simp [differentiable_const]
  | succ n ih =>
    rw [show (fun u : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval u) =
      fun u : ℂ ↦ (ascPochhammer ℂ n).eval u * (u + n) from funext (ascPochhammer_succ_eval n)]
    exact ih.mul (differentiable_id.add_const _)

private lemma analyticOnNhd_eval_ascPochhammer (n : ℕ) :
    AnalyticOnNhd ℂ (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) Set.univ :=
  (differentiable_eval_ascPochhammer n).differentiableOn.analyticOnNhd isOpen_univ

private lemma norm_iteratedDeriv_ascPochhammer_le_of_le (j : ℕ) {R : ℝ} (hR : 1 ≤ R)
    {u : ℂ} (hu : ‖u‖ ≤ R) (n : ℕ) :
    ‖iteratedDeriv j (fun w : ℂ ↦ (ascPochhammer ℂ n).eval w) u‖ ≤
      R ^ n * ((n : ℝ) ^ j * (n ! : ℝ)) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ m =>
      have h0 : (fun w : ℂ ↦ (ascPochhammer ℂ 0).eval w) = fun _ ↦ 1 := by ext w; simp
      rw [h0, iteratedDeriv_succ']; simp
  | succ n ih =>
    have hfun : (fun w : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval w) =
        fun w : ℂ ↦ (ascPochhammer ℂ n).eval w * (w + n) :=
      funext (ascPochhammer_succ_eval n)
    rw [hfun, iteratedDeriv_fun_mul
      ((analyticOnNhd_eval_ascPochhammer n u (Set.mem_univ u)).contDiffAt) (by fun_prop)]
    have hun : ‖u + n‖ ≤ R * ((n : ℝ) + 1) := by
      calc ‖u + n‖ ≤ ‖u‖ + ‖(n : ℂ)‖ := norm_add_le _ _
        _ ≤ R + R * (n : ℝ) := by
            rw [Complex.norm_natCast]
            exact add_le_add hu (le_mul_of_one_le_left (Nat.cast_nonneg _) hR)
        _ = R * ((n : ℝ) + 1) := by ring
    cases j with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.cast_one,
        tsub_zero, iteratedDeriv_zero, one_mul, pow_zero, zero_add, norm_mul, pow_succ,
        Nat.factorial_succ]
      have h0 : ‖(ascPochhammer ℂ n).eval u‖ ≤ R ^ n * (n ! : ℝ) := by simpa using ih 0
      push_cast
      calc ‖(ascPochhammer ℂ n).eval u‖ * ‖u + n‖
          ≤ (R ^ n * (n ! : ℝ)) * (R * ((n : ℝ) + 1)) :=
            mul_le_mul h0 hun (norm_nonneg _) (by positivity)
        _ = R ^ n * R * (((n : ℝ) + 1) * (n ! : ℝ)) := by ring
    | succ m =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hvanish : ∀ k ∈ Finset.range m,
          (((m + 1).choose k : ℂ) *
            iteratedDeriv k (fun w : ℂ ↦ (ascPochhammer ℂ n).eval w) u *
            iteratedDeriv (m + 1 - k) (fun w : ℂ ↦ w + (n : ℂ)) u) = 0 := by
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        obtain ⟨d, hd⟩ : ∃ d, m + 1 - k = d + 2 := ⟨m - 1 - k, by omega⟩
        have hd2 : iteratedDeriv (d + 2) (fun w : ℂ ↦ w + (n : ℂ)) u = 0 := by
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
          have hder : deriv (deriv (fun w : ℂ ↦ w + (n : ℂ))) = 0 := by
            ext w; rw [show deriv (fun z : ℂ ↦ z + (n : ℂ)) = fun _ ↦ (1 : ℂ) by ext z; simp]; simp
          rw [hder]; simp
        rw [hd, hd2, mul_zero]
      rw [Finset.sum_eq_zero hvanish, zero_add]
      have hd_one : iteratedDeriv 1 (fun w : ℂ ↦ w + (n : ℂ)) u = 1 := by
        rw [iteratedDeriv_one]; simp
      rw [show m + 1 - m = 1 by omega, show m + 1 - (m + 1) = 0 by omega,
        hd_one, iteratedDeriv_zero, Nat.choose_succ_self_right, Nat.choose_self]
      push_cast
      refine (norm_add_le _ _).trans ?_
      rw [mul_one, one_mul, norm_mul, norm_mul,
        show ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 by
          simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (m + 1)]
      have hbin : ((m : ℝ) + 1) * (n : ℝ) ^ m + (n : ℝ) ^ (m + 1) ≤ ((n : ℝ) + 1) ^ (m + 1) := by
        have h := add_pow (n : ℝ) (1 : ℝ) (m + 1)
        rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
        simp only [one_pow, mul_one, Nat.choose_self, tsub_self, pow_zero, Nat.cast_one,
          Nat.choose_succ_self_right, Nat.cast_add] at h
        have hnonneg : 0 ≤ ∑ i ∈ Finset.range m, (n : ℝ) ^ i * ((m + 1).choose i : ℝ) :=
          Finset.sum_nonneg fun i _ ↦ by positivity
        linarith
      have hpow_bin :
          ((m : ℝ) + 1) * (n : ℝ) ^ m + (n : ℝ) ^ (m + 1) * ((n : ℝ) + 1) ≤
            ((n : ℝ) + 1) ^ (m + 1) * ((n : ℝ) + 1) := by
        have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
        calc ((m : ℝ) + 1) * (n : ℝ) ^ m + (n : ℝ) ^ (m + 1) * ((n : ℝ) + 1)
            = (((m : ℝ) + 1) * (n : ℝ) ^ m + (n : ℝ) ^ (m + 1)) +
                (n : ℝ) ^ (m + 1) * (n : ℝ) := by ring
          _ ≤ ((n : ℝ) + 1) ^ (m + 1) + ((n : ℝ) + 1) ^ (m + 1) * (n : ℝ) := by gcongr
          _ = ((n : ℝ) + 1) ^ (m + 1) * ((n : ℝ) + 1) := by ring
      have hRn_le : R ^ n ≤ R ^ (n + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hR
      calc ((m : ℝ) + 1) * ‖iteratedDeriv m (fun w : ℂ ↦ (ascPochhammer ℂ n).eval w) u‖ +
            ‖iteratedDeriv (m + 1) (fun w : ℂ ↦ (ascPochhammer ℂ n).eval w) u‖ * ‖u + n‖
          ≤ ((m : ℝ) + 1) * (R ^ n * ((n : ℝ) ^ m * (n ! : ℝ))) +
              (R ^ n * ((n : ℝ) ^ (m + 1) * (n ! : ℝ))) * (R * ((n : ℝ) + 1)) := by
            gcongr; exacts [ih m, ih (m + 1)]
        _ ≤ ((m : ℝ) + 1) * (R ^ (n + 1) * ((n : ℝ) ^ m * (n ! : ℝ))) +
              (R ^ (n + 1) * ((n : ℝ) ^ (m + 1) * (n ! : ℝ))) * ((n : ℝ) + 1) := by
            have h2 : (R ^ n * ((n : ℝ) ^ (m + 1) * (n ! : ℝ))) * (R * ((n : ℝ) + 1)) =
                (R ^ (n + 1) * ((n : ℝ) ^ (m + 1) * (n ! : ℝ))) * ((n : ℝ) + 1) := by
              rw [pow_succ]; ring
            rw [h2]; gcongr
        _ = R ^ (n + 1) *
              (((m : ℝ) + 1) * (n : ℝ) ^ m + (n : ℝ) ^ (m + 1) * ((n : ℝ) + 1)) * (n ! : ℝ) := by
            ring
        _ ≤ R ^ (n + 1) * (((n : ℝ) + 1) ^ (m + 1) * ((n : ℝ) + 1)) * (n ! : ℝ) := by gcongr
        _ = R ^ (n + 1) * (((n + 1 : ℕ) : ℝ) ^ (m + 1) * ((n + 1).factorial : ℝ)) := by
            rw [Nat.factorial_succ]; simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
        _ = R ^ (n + 1) * (((n : ℝ) + 1) ^ (m + 1) * ((n + 1).factorial : ℝ)) := by
            push_cast; ring

private lemma summable_natCast_pow_div_factorial_mul_pow (j : ℕ) (r : ℝ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ j / (n ! : ℝ) * |r| ^ n := by
  induction j with
  | zero =>
    exact (Real.summable_pow_div_factorial |r|).congr fun n ↦ by simp [div_eq_mul_inv, mul_comm]
  | succ j ih =>
    rw [← summable_nat_add_iff 1, ← summable_nat_add_iff 1]
    have ih1 : Summable fun k : ℕ ↦
        (2 : ℝ) ^ j * |r| * (((k + 1 : ℕ) : ℝ) ^ j / ((k + 1).factorial : ℝ) * |r| ^ (k + 1)) :=
      ((summable_nat_add_iff 1).mpr ih).mul_left ((2 : ℝ) ^ j * |r|)
    refine ih1.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    have hk1 : ((k + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow : ((k + 1 + 1 : ℕ) : ℝ) ^ j ≤ (2 : ℝ) ^ j * ((k + 1 : ℕ) : ℝ) ^ j := by
      rw [← mul_pow]; gcongr
    have hpos_k2 : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcancel :
        ((k + 1 + 1 : ℕ) : ℝ) ^ (j + 1) / ((k + 1 + 1).factorial : ℝ) =
          ((k + 1 + 1 : ℕ) : ℝ) ^ j / ((k + 1).factorial : ℝ) := by
      rw [pow_succ', Nat.factorial_succ (k + 1), Nat.cast_mul,
        mul_div_mul_left _ _ hpos_k2]
    calc ((k + 1 + 1 : ℕ) : ℝ) ^ (j + 1) / ((k + 1 + 1).factorial : ℝ) * |r| ^ (k + 1 + 1)
        = (((k + 1 + 1 : ℕ) : ℝ) ^ j / ((k + 1).factorial : ℝ)) * (|r| * |r| ^ (k + 1)) := by
          rw [hcancel, pow_succ' _ (k + 1)]
      _ ≤ ((2 : ℝ) ^ j * ((k + 1 : ℕ) : ℝ) ^ j / ((k + 1).factorial : ℝ)) *
            (|r| * |r| ^ (k + 1)) := by gcongr
      _ = (2 : ℝ) ^ j * |r| *
            (((k + 1 : ℕ) : ℝ) ^ j / ((k + 1).factorial : ℝ) * |r| ^ (k + 1)) := by
          ring

private lemma differentiableAt_iteratedDeriv_ascPochhammer (j n : ℕ) (a : ℂ) :
    DifferentiableAt ℂ (iteratedDeriv j (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u)) a := by
  rw [iteratedDeriv_eq_iterate (𝕜 := ℂ)]
  exact ((analyticOnNhd_eval_ascPochhammer n).iterated_deriv j a (Set.mem_univ a)).differentiableAt

private lemma norm_olverMParamDeriv_term_le {j : ℕ} {R S : ℝ} (hR : 1 ≤ R) (_hS : 0 ≤ S)
    {w z : ℂ} (hw : ‖w‖ ≤ R) (hz : ‖z‖ ≤ S) (n : ℕ) :
    ‖(iteratedDeriv j (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) w / ((n ! : ℂ) ^ 2)) * z ^ n‖ ≤
      (n : ℝ) ^ j / (n ! : ℝ) * (R * S) ^ n := by
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_pow, sq]
  have hn_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  calc ‖iteratedDeriv j (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) w‖ /
          ((n ! : ℝ) * (n ! : ℝ)) * ‖z‖ ^ n
      ≤ (R ^ n * ((n : ℝ) ^ j * (n ! : ℝ))) / ((n ! : ℝ) * (n ! : ℝ)) * S ^ n := by
        gcongr; exact norm_iteratedDeriv_ascPochhammer_le_of_le j hR hw n
    _ = (n : ℝ) ^ j / (n ! : ℝ) * (R * S) ^ n := by
        rw [mul_pow]; field_simp [hn_pos.ne']

private lemma differentiableOn_olverMParamDeriv_left_ball (j : ℕ) (z : ℂ) {R : ℝ} (hR1 : 1 ≤ R) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' n : ℕ,
        (iteratedDeriv j (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) w / ((n ! : ℂ) ^ 2)) * z ^ n)
      (Metric.ball (0 : ℂ) R) := by
  let F : ℕ → ℂ → ℂ := fun n w ↦
    (iteratedDeriv j (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) w / ((n ! : ℂ) ^ 2)) * z ^ n
  have hF_diff (n : ℕ) : DifferentiableOn ℂ (F n) (Metric.ball (0 : ℂ) R) := fun w _ ↦
    ((differentiableAt_iteratedDeriv_ascPochhammer j n w).div_const _ |>.mul_const
      _).differentiableWithinAt
  have hu_sum : Summable fun n : ℕ ↦ (n : ℝ) ^ j / (n ! : ℝ) * (R * ‖z‖) ^ n := by
    simpa [abs_of_nonneg (mul_nonneg (zero_le_one.trans hR1) (norm_nonneg z))] using
      summable_natCast_pow_div_factorial_mul_pow j (R * ‖z‖)
  exact Complex.differentiableOn_tsum_of_summable_norm hu_sum hF_diff Metric.isOpen_ball
    fun n w hw ↦ norm_olverMParamDeriv_term_le hR1 (norm_nonneg z)
      (by simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hw).le) le_rfl n

private lemma hasSum_and_differentiableAt_olverMParamDeriv_one (j : ℕ) (a z : ℂ) :
    HasSum
        (fun n : ℕ ↦
          (iteratedDeriv j (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) a / ((n ! : ℂ) ^ 2)) * z ^ n)
        (olverMParamDeriv j a 1 z) ∧
      DifferentiableAt ℂ (fun u : ℂ ↦ olverMParamDeriv j u 1 z) a := by
  have hsum : ∀ (k : ℕ) (b : ℂ),
      HasSum
        (fun n : ℕ ↦
          (iteratedDeriv k (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) b / ((n ! : ℂ) ^ 2)) * z ^ n)
        (olverMParamDeriv k b 1 z) := by
    intro k; induction k with
    | zero =>
      intro b; simpa [olverMParamDeriv_zero_order] using
        (hasSum_olverM b 1 z).congr_fun fun n ↦ by
          rw [add_comm (1 : ℂ) n, Complex.Gamma_nat_eq_factorial, sq]
    | succ k ih =>
      intro b
      let R : ℝ := ‖b‖ + 2
      have hR1 : 1 ≤ R := by simp only [R]; linarith [norm_nonneg b]
      have hbU : b ∈ Metric.ball (0 : ℂ) R := by simp [R]
      let F : ℕ → ℂ → ℂ := fun n w ↦
        (iteratedDeriv k (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) w / ((n ! : ℂ) ^ 2)) * z ^ n
      have hF_diff (n : ℕ) : DifferentiableOn ℂ (F n) (Metric.ball (0 : ℂ) R) := fun w _ ↦
        ((differentiableAt_iteratedDeriv_ascPochhammer k n w).div_const _ |>.mul_const
          _).differentiableWithinAt
      have hu_sum : Summable fun n : ℕ ↦ (n : ℝ) ^ k / (n ! : ℝ) * (R * ‖z‖) ^ n := by
        simpa [abs_of_nonneg (mul_nonneg (zero_le_one.trans hR1) (norm_nonneg z))] using
          summable_natCast_pow_div_factorial_mul_pow k (R * ‖z‖)
      have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R →
          ‖F n w‖ ≤ (n : ℝ) ^ k / (n ! : ℝ) * (R * ‖z‖) ^ n := fun n w hw ↦
        norm_olverMParamDeriv_term_le hR1 (norm_nonneg z)
          (by simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hw).le) le_rfl n
      have hd := Complex.hasSum_deriv_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_le hbU
      have hev : (fun w : ℂ ↦ ∑' n : ℕ, F n w) =ᶠ[𝓝 b] fun w : ℂ ↦ olverMParamDeriv k w 1 z := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hbU] with w _ using (ih w).tsum_eq
      rw [olverMParamDeriv_def, iteratedDeriv_succ, ← funext (olverMParamDeriv_def k · 1 z),
        ← hev.deriv_eq]
      refine hd.congr_fun fun n ↦ ?_
      have h1 := ((differentiableAt_iteratedDeriv_ascPochhammer k n b).hasDerivAt.div_const
        ((n ! : ℂ) ^ 2)).mul_const (z ^ n)
      rw [iteratedDeriv_succ]; exact h1.deriv.symm
  refine ⟨hsum j a, ?_⟩
  let R : ℝ := ‖a‖ + 2
  have hd_on := differentiableOn_olverMParamDeriv_left_ball j z (R := R)
    (by dsimp only [R]; linarith [norm_nonneg a])
  have hev : (fun w : ℂ ↦ ∑' n : ℕ,
      (iteratedDeriv j (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) w / ((n ! : ℂ) ^ 2)) * z ^ n) =
      fun w : ℂ ↦ olverMParamDeriv j w 1 z := funext fun w ↦ (hsum j w).tsum_eq
  rw [hev] at hd_on
  exact hd_on.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

/-- Termwise series differentiation for `olverMParamDeriv j a 1 z` (Eqs. (53), (97)). -/
theorem hasSum_olverMParamDeriv_one (j : ℕ) (a z : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (iteratedDeriv j (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) a / ((n ! : ℂ) ^ 2)) * z ^ n)
      (olverMParamDeriv j a 1 z) :=
  (hasSum_and_differentiableAt_olverMParamDeriv_one j a z).1

/-- `u ↦ olverMParamDeriv j u 1 z` is entire on `ℂ` for every `j : ℕ` and `z : ℂ`. -/
theorem analyticOnNhd_olverMParamDeriv_one_left (j : ℕ) (z : ℂ) :
    AnalyticOnNhd ℂ (fun u : ℂ ↦ olverMParamDeriv j u 1 z) Set.univ :=
  DifferentiableOn.analyticOnNhd
    (fun a _ ↦ (hasSum_and_differentiableAt_olverMParamDeriv_one j a z).2.differentiableWithinAt)
    isOpen_univ

/-- `z ↦ olverMParamDeriv j a 1 z` is entire on `ℂ` for every `j : ℕ` and `a : ℂ`. -/
theorem analyticOnNhd_olverMParamDeriv_one (j : ℕ) (a : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ olverMParamDeriv j a 1 z) Set.univ := by
  refine DifferentiableOn.analyticOnNhd (fun z _ ↦ ?_) isOpen_univ
  let S : ℝ := ‖z‖ + 1
  have hS : 0 ≤ S := by positivity
  let R : ℝ := ‖a‖ + 2
  have hR1 : 1 ≤ R := by simp only [R]; linarith [norm_nonneg a]
  let F : ℕ → ℂ → ℂ := fun n w ↦
    (iteratedDeriv j (fun u : ℂ ↦ (ascPochhammer ℂ n).eval u) a / ((n ! : ℂ) ^ 2)) * w ^ n
  have hF_diff (n : ℕ) : DifferentiableOn ℂ (F n) (Metric.ball (0 : ℂ) S) := fun w _ ↦
    DifferentiableAt.differentiableWithinAt (by fun_prop)
  have hu_sum : Summable fun n : ℕ ↦ (n : ℝ) ^ j / (n ! : ℝ) * (R * S) ^ n := by
    simpa [abs_of_nonneg (mul_nonneg (zero_le_one.trans hR1) hS)] using
      summable_natCast_pow_div_factorial_mul_pow j (R * S)
  have hd_on := Complex.differentiableOn_tsum_of_summable_norm hu_sum hF_diff Metric.isOpen_ball
    fun n w hw ↦ norm_olverMParamDeriv_term_le hR1 hS (by simp only [R]; linarith)
      (by simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hw).le) n
  have hev : (fun w : ℂ ↦ ∑' n : ℕ, F n w) = fun w : ℂ ↦ olverMParamDeriv j a 1 w :=
    funext fun w ↦ (hasSum_olverMParamDeriv_one j a w).tsum_eq
  rw [hev] at hd_on
  exact (hd_on.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [S]))).differentiableWithinAt

/-- Chain-rule identity for parameter derivatives of `ξ ↦ olverM (-ξ) 1 z` (Eq. (53)):
`∂_ξ^j 𝐌(-ξ, 1, z) = (-1)^j 𝐌^{(j,0,0)}(-ξ, 1, z)`. -/
theorem iteratedDeriv_olverM_neg_one (j : ℕ) (ξ z : ℂ) :
    iteratedDeriv j (fun u : ℂ ↦ olverM (-u) 1 z) ξ =
      (-1 : ℂ) ^ j * olverMParamDeriv j (-ξ) 1 z := by
  induction j generalizing ξ with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih, deriv_const_mul_field]
    have hdiff : DifferentiableAt ℂ (fun u : ℂ ↦ olverMParamDeriv j u 1 z) (-ξ) :=
      (analyticOnNhd_olverMParamDeriv_one_left j z (-ξ) (Set.mem_univ _)).differentiableAt
    rw [← Function.comp_def (fun u : ℂ ↦ olverMParamDeriv j u 1 z) (fun u : ℂ ↦ -u),
      deriv_comp ξ hdiff differentiable_neg.differentiableAt, deriv_neg,
      olverMParamDeriv_def (j + 1), iteratedDeriv_succ, ← funext (olverMParamDeriv_def j · 1 z),
      pow_succ]; ring

/-- Origin evaluation `∂_ξ^j 𝐌(-ξ, 1, z)|_{ξ = 0} = (-1)^j 𝐌^{(j,0,0)}(0, 1, z)` (Eq. (53)). -/
theorem iteratedDeriv_olverM_neg_one_zero (j : ℕ) (z : ℂ) :
    iteratedDeriv j (fun u : ℂ ↦ olverM (-u) 1 z) 0 =
      (-1 : ℂ) ^ j * olverMParamDeriv j 0 1 z := by
  simpa using iteratedDeriv_olverM_neg_one j 0 z

/-- For real parameters `a, b, x : ℝ`, `olverM a b x` is real-valued. -/
theorem olverM_ofReal_im (a b x : ℝ) :
    (olverM (a : ℂ) (b : ℂ) (x : ℂ)).im = 0 := by
  have h := olverM_conj (a : ℂ) (b : ℂ) (x : ℂ)
  simp only [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

/-- For `0 ≤ x` and `-1 < t`, `(olverM (-(t : ℂ)) 1 (-(x : ℂ))).re` is strictly positive
(via Kummer's first transformation `𝐌(-t, 1, -x) = e^{-x} 𝐌(t + 1, 1, x)`). -/
theorem olverM_neg_one_neg_re_pos {t x : ℝ} (ht : -1 < t) (hx : 0 ≤ x) :
    0 < (olverM (-(t : ℂ)) 1 (-(x : ℂ))).re := by
  have hkum := olverM_kummer_transform_general (-(t : ℂ)) 1 (-(x : ℂ))
  have hsub : (1 : ℂ) - -(t : ℂ) = ((t + 1 : ℝ) : ℂ) := by push_cast; ring
  have hneg : -(-(x : ℂ)) = (x : ℂ) := neg_neg _
  rw [hsub, hneg] at hkum
  have him : (olverM ((t + 1 : ℝ) : ℂ) 1 (x : ℂ)).im = 0 := by
    simpa using olverM_ofReal_im (t + 1) 1 x
  have hre_eq : (olverM (-(t : ℂ)) 1 (-(x : ℂ))).re =
      Real.exp (-x) * (olverM ((t + 1 : ℝ) : ℂ) 1 (x : ℂ)).re := by
    have h1 := congr_arg Complex.re hkum
    rw [mul_re, show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im] at h1
    simpa [him] using h1
  rw [hre_eq]
  refine mul_pos (Real.exp_pos _) ?_
  have hsum := Complex.hasSum_re (hasSum_olverM ((t + 1 : ℝ) : ℂ) 1 (x : ℂ))
  have hterm_nonneg : ∀ n : ℕ, 0 ≤
      (((ascPochhammer ℂ n).eval ((t + 1 : ℝ) : ℂ) /
        ((n ! : ℂ) * Complex.Gamma (1 + n)) * (x : ℂ) ^ n).re) := by
    intro n
    have hpoch : ((ascPochhammer ℂ n).eval ((t + 1 : ℝ) : ℂ)) =
        (((ascPochhammer ℝ n).eval (t + 1) : ℝ) : ℂ) := by
      clear * -; induction n with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_eval, ih]; push_cast; rw [ascPochhammer_succ_eval]; push_cast; ring
    have hpoch_pos : 0 < (ascPochhammer ℝ n).eval (t + 1) := by
      clear * - ht; induction n with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_eval]
        exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hgam : Complex.Gamma (1 + (n : ℂ)) = ((n ! : ℝ) : ℂ) := by
      rw [add_comm, Complex.Gamma_nat_eq_factorial, Complex.ofReal_natCast]
    rw [hpoch, hgam, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]; positivity
  have h0 : (((ascPochhammer ℂ 0).eval ((t + 1 : ℝ) : ℂ) /
      ((0 ! : ℂ) * Complex.Gamma (1 + (0 : ℕ))) * (x : ℂ) ^ 0).re) = 1 := by simp
  exact hasSum_lt (f := fun _ : ℕ ↦ (0 : ℝ)) (i := 0) hterm_nonneg (by linarith) hasSum_zero hsum

/-- Real-axis single-mode cumulant generating function (log-MGF) for inverse disorder variance
`x = 1 / (2 σ²) > 0` and `t > -1`:
`K̃(t; x) = -t log x + log Γ(t + 1) + log Re 𝐌(-t, 1, -x)` (Eq. (51)). -/
def realModeCGF (x t : ℝ) : ℝ :=
  -t * Real.log x + Real.log (Real.Gamma (t + 1)) +
    Real.log (olverM (-(t : ℂ)) 1 (-(x : ℂ))).re

/-- Unfolding identity for `realModeCGF`. -/
theorem realModeCGF_def (x t : ℝ) :
    realModeCGF x t =
      -t * Real.log x + Real.log (Real.Gamma (t + 1)) +
        Real.log (olverM (-(t : ℂ)) 1 (-(x : ℂ))).re :=
  rfl

/-- Complex single-mode cumulant generating function near `ξ = 0` for `x > 0`:
`K̃(ξ; x) = -ξ log x + log Γ(ξ + 1) + log 𝐌(-ξ, 1, -x)` (Eq. (51)). -/
def modeCGF (x : ℝ) (ξ : ℂ) : ℂ :=
  -ξ * Complex.log x + Complex.log (Complex.Gamma (ξ + 1)) +
    Complex.log (olverM (-ξ) 1 (-x))

/-- Unfolding identity for `modeCGF`. -/
theorem modeCGF_def (x : ℝ) (ξ : ℂ) :
    modeCGF x ξ =
      -ξ * Complex.log x + Complex.log (Complex.Gamma (ξ + 1)) +
        Complex.log (olverM (-ξ) 1 (-x)) :=
  rfl

/-- On the real axis `t > -1` with `0 < x`, `modeCGF x (t : ℂ)` coincides with
`(realModeCGF x t : ℂ)`. -/
theorem modeCGF_ofReal {x t : ℝ} (hx : 0 < x) (ht : -1 < t) :
    modeCGF x (t : ℂ) = (realModeCGF x t : ℂ) := by
  have ht1 : 0 < t + 1 := by linarith
  have hpos := olverM_neg_one_neg_re_pos ht hx.le
  have him : (olverM (-(t : ℂ)) 1 (-(x : ℂ))).im = 0 := by
    have h := olverM_ofReal_im (-t) 1 (-x); simpa using h
  have holv_eq : olverM (-(t : ℂ)) 1 (-(x : ℂ)) =
      (((olverM (-(t : ℂ)) 1 (-(x : ℂ))).re : ℝ) : ℂ) :=
    Complex.ext rfl him
  rw [modeCGF_def, realModeCGF_def, ← Complex.ofReal_log hx.le,
    show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, ← Complex.ofReal_log (Real.Gamma_pos_of_pos ht1).le,
    holv_eq, ← Complex.ofReal_log hpos.le, Complex.ofReal_re]
  push_cast; ring_nf

/-- Rescaled `j`-th cumulant `κ̃_j(x) = ∂_t^j K̃(t; x)|_{t = 0}` of a single disorder mode
with parameter `x = 1 / (2 σ²)` (Eqs. (51)–(52), (71)). -/
def rescaledCumulant (j : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv j (realModeCGF x) 0

/-- Unfolding identity for `rescaledCumulant`. -/
theorem rescaledCumulant_def (j : ℕ) (x : ℝ) :
    rescaledCumulant j x = iteratedDeriv j (realModeCGF x) 0 :=
  rfl

/-- `j`-th cumulant `κ_j(M, σ) = (M / 2) κ̃_j(1 / (2 σ²))` of the log-determinant free energy
for `M`-dimensional skew-circulant Gaussian disorder with variance parameter `σ` (Eq. (52)). -/
def freeEnergyCumulant (M j : ℕ) (σ : ℝ) : ℝ :=
  ((M : ℝ) / 2) * rescaledCumulant j (1 / (2 * σ ^ 2))

/-- Unfolding identity for `freeEnergyCumulant`. -/
theorem freeEnergyCumulant_def (M j : ℕ) (σ : ℝ) :
    freeEnergyCumulant M j σ = ((M : ℝ) / 2) * rescaledCumulant j (1 / (2 * σ ^ 2)) :=
  rfl

/-- Centered 2D isotropic complex Gaussian measure on `ℂ` with component variance `σ ^ 2`,
having Lebesgue density `(2 π σ²)⁻¹ exp(-|w|² / (2 σ²))` (Eq. (36)). -/
def modeGaussianMeasure (σ : ℝ) : Measure ℂ :=
  volume.withDensity fun w : ℂ ↦
    ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2)))

/-- Unfolding identity for `modeGaussianMeasure`. -/
theorem modeGaussianMeasure_def (σ : ℝ) :
    modeGaussianMeasure σ =
      volume.withDensity fun w : ℂ ↦
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))) :=
  rfl

/-- Single-mode logarithmic squared modulus `Y(w) = log |1 + w|²` (Eq. (65)). -/
def modeLogNormSq (w : ℂ) : ℝ :=
  Real.log (Complex.normSq (1 + w))

/-- Unfolding identity for `modeLogNormSq`. -/
theorem modeLogNormSq_def (w : ℂ) :
    modeLogNormSq w = Real.log (Complex.normSq (1 + w)) :=
  rfl

private lemma integrableOn_rpow_mul_exp_neg_mul_besselI_zero {t z : ℝ} (ht : -1 < t) (hz : 0 < z) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ t * Real.exp (-u) * Real.besselI 0 (2 * Real.sqrt (z * u))) (Ioi 0) := by
  have hbI : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have hcont : ContinuousOn
      (fun u : ℝ ↦ u ^ t * Real.exp (-u) * Real.besselI 0 (2 * Real.sqrt (z * u))) (Ioi 0) :=
    fun u (hu : 0 < u) ↦ (((Real.continuousAt_rpow_const u t (Or.inl hu.ne')).mul
      (Real.continuous_exp.comp continuous_neg).continuousAt).mul
      (hbI.comp (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.mul continuous_id)))).continuousAt).continuousWithinAt
  have hgam : IntegrableOn (fun u : ℝ ↦ Real.exp (2 * z) *
      (Real.exp (-(1 / 2) * u) * u ^ ((t + 1) - 1))) (Ioi 0) := by
    have h0 := Real.GammaIntegral_convergent (s := t + 1) (by linarith)
    have hsub := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ ((t + 1) - 1)) 0 (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by simpa using h0)
    have hconst_ne : (1 / 2 : ℝ) ^ t ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    refine IntegrableOn.congr_fun (hsub.const_mul (Real.exp (2 * z) / (1 / 2 : ℝ) ^ t))
      (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    rw [add_sub_cancel_right, Real.mul_rpow (by norm_num) hu.le,
      show -(1 / 2 * u) = -(1 / 2) * u by ring]
    field_simp [hconst_ne]
  refine hgam.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
    (Real.besselI_zero_left_pos _).le)]
  have hI0 := Real.abs_besselI_zero_le_exp_abs (2 * Real.sqrt (z * u))
  rw [abs_of_pos (Real.besselI_zero_left_pos _), abs_of_nonneg (by positivity)] at hI0
  have hamgm : 2 * Real.sqrt (z * u) ≤ u / 2 + 2 * z := by
    have hsq : 0 ≤ (Real.sqrt u - 2 * Real.sqrt z) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (z * u) = Real.sqrt z * Real.sqrt u := Real.sqrt_mul hz.le u
    have h1 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
    have h2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
    nlinarith
  rw [add_sub_cancel_right]
  calc u ^ t * Real.exp (-u) * Real.besselI 0 (2 * Real.sqrt (z * u))
      ≤ u ^ t * Real.exp (-u) * Real.exp (u / 2 + 2 * z) := by
        gcongr; exact hI0.trans (Real.exp_le_exp.mpr hamgm)
    _ = Real.exp (2 * z) * (Real.exp (-(1 / 2) * u) * u ^ t) := by
        rw [mul_assoc (u ^ t), ← Real.exp_add,
          show -u + (u / 2 + 2 * z) = 2 * z + -(1 / 2) * u by ring, Real.exp_add]; ring

private lemma radial_laplace_besselI_integral_real {t z : ℝ} (ht : -1 < t) (hz : 0 < z) :
    ∫ u in Set.Ioi (0 : ℝ),
        u ^ t * Real.exp (-u) * Real.besselI 0 (2 * Real.sqrt (z * u)) =
      Real.Gamma (t + 1) * (olverM ((t + 1 : ℝ) : ℂ) 1 (z : ℂ)).re := by
  let F : ℕ → ℝ → ℝ := fun j u ↦
    (z ^ j / ((j ! : ℝ) * (j ! : ℝ))) * (Real.exp (-u) * u ^ (t + (j : ℝ)))
  have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) (volume.restrict (Ioi (0 : ℝ))) := fun j ↦ by
    have hrpow : ContinuousOn (fun u : ℝ ↦ u ^ (t + (j : ℝ))) (Ioi (0 : ℝ)) := fun u hu ↦
      (Real.continuousAt_rpow_const u (t + (j : ℝ))
        (Or.inl (Set.mem_Ioi.mp hu).ne')).continuousWithinAt
    exact (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).mul
      hrpow)).aestronglyMeasurable measurableSet_Ioi
  have h_bessel : ∀ u : ℝ, 0 < u →
      HasSum (fun j : ℕ ↦ F j u)
        (u ^ t * Real.exp (-u) * Real.besselI 0 (2 * Real.sqrt (z * u))) := by
    intro u hu
    have h0 :=
      (Real.hasSum_besselI_natCast 0 (2 * Real.sqrt (z * u))).mul_left (u ^ t * Real.exp (-u))
    simp only [Nat.cast_zero] at h0
    refine h0.congr_fun fun j ↦ ?_
    dsimp only [F]
    have hsqrt : ((2 * Real.sqrt (z * u)) / 2) ^ (2 * j + 0) = z ^ j * u ^ j := by
      have hdiv : (2 * Real.sqrt (z * u)) / 2 = Real.sqrt (z * u) := by ring
      rw [hdiv, add_zero, pow_mul, Real.sq_sqrt (by positivity), mul_pow]
    rw [hsqrt, add_zero, Real.rpow_add hu, Real.rpow_natCast]; ring
  have h_bound : ∀ j : ℕ, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖F j u‖ ≤ F j u := by
    intro j; filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
  have b_summable : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), Summable (fun j ↦ F j u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (h_bessel u hu).summable
  have b_integrable : Integrable (fun u ↦ ∑' j, F j u) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_rpow_mul_exp_neg_mul_besselI_zero ht hz).congr_fun
      (fun u hu ↦ ((h_bessel u hu).tsum_eq).symm) measurableSet_Ioi
  have hsum_int := MeasureTheory.hasSum_integral_of_dominated_convergence F hF_meas h_bound
    b_summable b_integrable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using h_bessel u hu)
  have htarget := (Complex.hasSum_re (hasSum_olverM ((t + 1 : ℝ) : ℂ) 1 (z : ℂ))).mul_left
    (Real.Gamma (t + 1))
  refine hsum_int.unique (htarget.congr_fun fun j ↦ ?_)
  dsimp only [F]; rw [integral_const_mul]
  have hgam_int : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (t + (j : ℝ)) =
      Real.Gamma (t + 1 + (j : ℝ)) := by
    rw [show t + 1 + (j : ℝ) = t + ((j : ℝ) + 1) by ring,
      Real.Gamma_eq_integral (by linarith [Nat.cast_nonneg (α := ℝ) j])]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by congr 2; ring
  have hpoch : ((ascPochhammer ℂ j).eval ((t + 1 : ℝ) : ℂ)) =
      (((ascPochhammer ℝ j).eval (t + 1) : ℝ) : ℂ) := by
    clear * -
    induction j with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ih]; push_cast; rw [ascPochhammer_succ_eval]; push_cast; ring
  have hpoch_gam : Real.Gamma (t + 1) * (ascPochhammer ℝ j).eval (t + 1) =
      Real.Gamma (t + 1 + (j : ℝ)) := by
    have h := Real.Gamma_add_nat_div_Gamma_eq (t + 1) (n := j)
      fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [(div_eq_iff (Real.Gamma_pos_of_pos (by linarith)).ne').mp h]
  have h1j : Complex.Gamma (1 + (j : ℂ)) = ((j ! : ℝ) : ℂ) := by
    rw [add_comm, Complex.Gamma_nat_eq_factorial, Complex.ofReal_natCast]
  rw [hgam_int, ← hpoch_gam, hpoch, h1j, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]; ring

private lemma polarCoord_symm_normSq_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    0 < Complex.normSq ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) := by
  refine Complex.normSq_pos.mpr fun h0 ↦ ?_
  have hnorm := congr_arg norm h0
  have hunit : ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ = 1 := by
    rw [← Complex.exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hunit, mul_one, norm_zero] at hnorm
  exact absurd hnorm hr.ne'

private lemma single_mode_real_power_integral {t σ : ℝ} (ht : -1 < t) (hσ : 0 < σ) :
    ∫ w : ℂ, ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))) *
        (Complex.normSq (1 + w)) ^ t =
      (2 * σ ^ 2) ^ t * Real.Gamma (t + 1) *
        (olverM (-(t : ℂ)) 1 (-(1 / (2 * σ ^ 2) : ℝ))).re := by
  let f : ℂ → ℝ := fun w ↦
    ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))) *
      (Complex.normSq (1 + w)) ^ t
  let g : ℂ → ℝ := fun w ↦
    ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq (w - 1) / (2 * σ ^ 2))) *
      (Complex.normSq w) ^ t
  have htrans : ∫ w : ℂ, f w = ∫ w : ℂ, g w := by
    rw [← integral_sub_right_eq_self f (1 : ℂ)]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by
      dsimp only [f, g]; rw [show (1 : ℂ) + (w - 1) = w by ring])
  let radIntegrand : ℝ → ℝ := fun r ↦
    (σ ^ 2)⁻¹ * Real.exp (-(1 / (2 * σ ^ 2))) *
      (r * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselI 0 (r / σ ^ 2)) * (r ^ 2) ^ t
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫ θ in Ioo (-Real.pi) Real.pi, r • g (Complex.polarCoord.symm (r, θ))) =
        radIntegrand r := by
    intro r (hr : 0 < r)
    have hsymm_eq : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) = r * Complex.exp (Complex.I * θ) :=
      fun θ ↦ by rw [Complex.polarCoord_symm_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    have hnsq_r : ∀ θ : ℝ, Complex.normSq (Complex.polarCoord.symm (r, θ)) = r ^ 2 := fun θ ↦ by
      rw [hsymm_eq, Complex.normSq_mul, Complex.normSq_ofReal, mul_comm Complex.I,
        Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, sq]
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hcongr : (∫ θ in (-Real.pi)..Real.pi, r • g (Complex.polarCoord.symm (r, θ))) =
        ∫ θ in (-Real.pi)..Real.pi,
          (r * (2 * Real.pi * σ ^ 2)⁻¹ * (r ^ 2) ^ t) *
            Real.exp (-Complex.normSq (r * Complex.exp (Complex.I * θ) - 1) / (2 * σ ^ 2)) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp only [g, smul_eq_mul]; rw [hnsq_r, hsymm_eq]; ring
    have hang := angular_gaussian_integral_eq_besselI r σ 0 hσ.ne'
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← neg_div] at hang
    rw [hcongr, intervalIntegral.integral_const_mul, hang]
    have hexp_split : Real.exp (-(r ^ 2 + 1) / (2 * σ ^ 2)) =
        Real.exp (-(1 / (2 * σ ^ 2))) * Real.exp (-r ^ 2 / (2 * σ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [radIntegrand]; rw [hexp_split]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hσ.ne']
  let radMap : ℝ → ℝ := fun r ↦ r ^ 2 / (2 * σ ^ 2)
  have himg : radMap '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi, radMap]
    refine ⟨fun ⟨r, hr, hru⟩ ↦ hru ▸ by positivity, fun hu ↦
      ⟨Real.sqrt (2 * σ ^ 2 * u), by positivity, ?_⟩⟩
    rw [Real.sq_sqrt (by positivity)]; field_simp [hσ.ne']
  have hinj : InjOn radMap (Ioi (0 : ℝ)) := by
    intro r₁ (hr₁ : 0 < r₁) r₂ (hr₂ : 0 < r₂) h; dsimp [radMap] at h
    have h2σ : 2 * σ ^ 2 ≠ 0 := by positivity
    have hsq : r₁ ^ 2 = r₂ ^ 2 := by field_simp [h2σ] at h; exact h
    nlinarith
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt radMap (r / σ ^ 2) (Ioi (0 : ℝ)) r := by
    intro r _
    refine (((hasDerivAt_id' r).pow 2).div_const (2 * σ ^ 2)).congr_deriv ?_ |>.hasDerivWithinAt
    simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    field_simp [hσ.ne', h2]
  let h_u : ℝ → ℝ := fun u ↦ Real.exp (-(1 / (2 * σ ^ 2))) * (2 * σ ^ 2) ^ t *
    (u ^ t * Real.exp (-u) * Real.besselI 0 (2 * Real.sqrt ((1 / (2 * σ ^ 2)) * u)))
  have hrad_match : ∀ r ∈ Ioi (0 : ℝ), |r / σ ^ 2| • h_u (radMap r) = radIntegrand r := by
    intro r (hr : 0 < r); dsimp only [h_u, radMap, radIntegrand]
    rw [abs_of_pos (by positivity : 0 < r / σ ^ 2), smul_eq_mul]
    have hsqrt : 2 * Real.sqrt ((1 / (2 * σ ^ 2)) * (r ^ 2 / (2 * σ ^ 2))) = r / σ ^ 2 := by
      have hsq : (1 / (2 * σ ^ 2)) * (r ^ 2 / (2 * σ ^ 2)) = (r / (2 * σ ^ 2)) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by positivity)]; field_simp [hσ.ne']
    have hrpow : (r ^ 2) ^ t = (2 * σ ^ 2) ^ t * (r ^ 2 / (2 * σ ^ 2)) ^ t := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp [hσ.ne']
    rw [hsqrt, hrpow]; field_simp [hσ.ne']
  have hdom_rad : IntegrableOn radIntegrand (Ioi 0) :=
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv hinj h_u).mp (himg.symm ▸
        (integrableOn_rpow_mul_exp_neg_mul_besselI_zero ht (by positivity)).const_mul _)).congr_fun
      hrad_match measurableSet_Ioi
  change ∫ w : ℂ, f w = _
  rw [htrans, ← Complex.integral_comp_polarCoord_symm g]
  have hcont_pol : ∀ (r θ : ℝ), 0 < r →
      ContinuousAt (fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p)) (r, θ) := by
    intro r θ hr; dsimp only [g, smul_eq_mul]; simp_rw [Complex.polarCoord_symm_apply]
    refine continuous_fst.continuousAt.mul ((continuousAt_const.mul
      (Real.continuous_exp.continuousAt.comp (ContinuousAt.div_const
        (ContinuousAt.neg (Complex.continuous_normSq.continuousAt.comp (by fun_prop))) _))).mul ?_)
    exact ContinuousAt.rpow_const (Complex.continuous_normSq.continuousAt.comp (by fun_prop))
      (Or.inl (polarCoord_symm_normSq_pos hr θ).ne')
  have hpolar_int :
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p)) polarCoord.target := by
    rw [polarCoord_target]
    have hnn : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        0 ≤ p.1 • g (Complex.polarCoord.symm p) := fun p hp ↦ by
      dsimp only [g, smul_eq_mul]
      exact mul_nonneg hp.1.le (mul_nonneg (by positivity)
        (Real.rpow_nonneg (Complex.normSq_nonneg _) _))
    have hinner_int : ∀ r ∈ Ioi (0 : ℝ),
        IntegrableOn (fun θ : ℝ ↦ r • g (Complex.polarCoord.symm (r, θ)))
          (Ioo (-Real.pi) Real.pi) := fun r hr ↦
      (ContinuousOn.integrableOn_Icc fun θ _ ↦
        ((hcont_pol r θ hr).comp
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt).mono_set
        Ioo_subset_Icc_self
    refine ⟨ContinuousOn.aestronglyMeasurable
      (fun p hp ↦ (hcont_pol p.1 p.2 hp.1).continuousWithinAt)
      (measurableSet_Ioi.prod measurableSet_Ioo), ?_⟩
    rw [HasFiniteIntegral, Measure.volume_eq_prod, setLIntegral_prod _ (by
      have hmc : Measurable fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p) := by
        dsimp only [g, smul_eq_mul]; simp_rw [Complex.polarCoord_symm_apply]; fun_prop
      exact hmc.eNorm.aemeasurable)]
    have hton_congr :
        (∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ‖r • g (Complex.polarCoord.symm (r, θ))‖ₑ) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (radIntegrand r) :=
      setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        have hcongr_θ :
            (∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖r • g (Complex.polarCoord.symm (r, θ))‖ₑ) =
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (r • g (Complex.polarCoord.symm (r, θ))) :=
          setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦
            Real.eNorm_eq_ofReal (hnn (r, θ) ⟨hr, hθ⟩)
        rw [hcongr_θ, ← hinner r hr, ofReal_integral_eq_lintegral_ofReal (hinner_int r hr)
          ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦ hnn (r, θ) ⟨hr, hθ⟩)]
    rw [hton_congr]
    have hfin := hdom_rad.2; rw [HasFiniteIntegral] at hfin
    refine (setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_).trans_lt hfin
    dsimp only [radIntegrand]; have := Real.besselI_zero_left_pos (r / σ ^ 2)
    exact (Real.eNorm_eq_ofReal (by positivity)).symm
  rw [polarCoord_target] at hpolar_int
  rw [polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod (fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p)) hpolar_int,
    setIntegral_congr_fun measurableSet_Ioi hinner]
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj h_u
  rw [himg] at hsub
  have hrad_eq : ∫ r in Ioi (0 : ℝ), radIntegrand r =
      Real.exp (-(1 / (2 * σ ^ 2))) * (2 * σ ^ 2) ^ t *
        ∫ u in Ioi (0 : ℝ),
          u ^ t * Real.exp (-u) * Real.besselI 0 (2 * Real.sqrt ((1 / (2 * σ ^ 2)) * u)) := by
    rw [← integral_const_mul]
    exact (setIntegral_congr_fun measurableSet_Ioi
      fun r hr ↦ (hrad_match r hr).symm).trans hsub.symm
  rw [hrad_eq, radial_laplace_besselI_integral_real ht (by positivity : 0 < 1 / (2 * σ ^ 2))]
  have hkum := olverM_kummer_transform_general
    ((t + 1 : ℝ) : ℂ) 1 ((1 / (2 * σ ^ 2) : ℝ) : ℂ)
  rw [show (1 : ℂ) - ((t + 1 : ℝ) : ℂ) = -(t : ℂ) by push_cast; ring] at hkum
  have him : (olverM (-(t : ℂ)) 1 (-(1 / (2 * σ ^ 2) : ℝ))).im = 0 := by
    have h := olverM_ofReal_im (-t) 1 (-(1 / (2 * σ ^ 2))); simpa using h
  have hkum_re : (olverM ((t + 1 : ℝ) : ℂ) 1 ((1 / (2 * σ ^ 2) : ℝ) : ℂ)).re =
      Real.exp (1 / (2 * σ ^ 2)) * (olverM (-(t : ℂ)) 1 (-(1 / (2 * σ ^ 2) : ℝ))).re := by
    have h1 := congr_arg Complex.re hkum
    rw [mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im] at h1; simpa [him] using h1
  rw [hkum_re, ← mul_assoc, ← mul_assoc,
    show Real.exp (-(1 / (2 * σ ^ 2))) * (2 * σ ^ 2) ^ t * Real.Gamma (t + 1) *
        Real.exp (1 / (2 * σ ^ 2)) =
      (Real.exp (-(1 / (2 * σ ^ 2))) * Real.exp (1 / (2 * σ ^ 2))) *
        ((2 * σ ^ 2) ^ t * Real.Gamma (t + 1)) by ring,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_assoc]

/-- For `0 < σ`, `modeGaussianMeasure σ` is a probability measure on `ℂ`. -/
theorem isProbabilityMeasure_modeGaussianMeasure {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (modeGaussianMeasure σ) := by
  refine ⟨?_⟩
  rw [modeGaussianMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint0 := single_mode_real_power_integral (t := 0) (by norm_num) hσ
  simp only [Real.rpow_zero, mul_one, zero_add, Real.Gamma_one, Complex.ofReal_zero, neg_zero,
    olverM_zero_left, Complex.Gamma_one, inv_one, Complex.one_re] at hint0
  have hint_pos : Integrable
      (fun w : ℂ ↦ (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))) := by
    refine Integrable.const_mul ?_ _
    have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
    have hprod : Integrable (fun p : ℝ × ℝ ↦
        Real.exp (-(1 / (2 * σ ^ 2)) * p.1 ^ 2) * Real.exp (-(1 / (2 * σ ^ 2)) * p.2 ^ 2)) :=
      (integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      (g := fun w : ℂ ↦ Real.exp (-Complex.normSq w / (2 * σ ^ 2)))
      measurableEquivRealProd.symm.measurableEmbedding]
    refine hprod.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, measurableEquivRealProd_symm_apply]
    rw [← Real.exp_add, Complex.normSq_mk]; congr 1; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint_pos
    (Eventually.of_forall fun _ ↦ by positivity), hint0, ENNReal.ofReal_one]

private lemma modeGaussianDensity_mul_exp_modeLogNormSq_ae (t σ : ℝ) :
    (fun w : ℂ ↦ ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))) *
        Real.exp (t * modeLogNormSq w)) =ᵐ[volume]
      fun w : ℂ ↦ ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))) *
        (Complex.normSq (1 + w)) ^ t := by
  have hae : ∀ᵐ w : ℂ ∂volume, w ≠ -1 := by
    rw [ae_iff, show {w : ℂ | ¬ w ≠ -1} = {(-1 : ℂ)} by ext w; simp]; simp
  filter_upwards [hae] with w hw
  have hnsq : 0 < Complex.normSq (1 + w) :=
    Complex.normSq_pos.mpr fun h0 ↦ hw (by linear_combination h0)
  dsimp only [modeLogNormSq]; rw [mul_comm t, Real.exp_mul, Real.exp_log hnsq]

/-- Single-mode MGF, CGF, and `ProbabilityTheory.cumulant` bridge (Eqs. (51)–(52), (65)–(67)):
for `0 < σ`, `0 ∈ interior (integrableExpSet modeLogNormSq (modeGaussianMeasure σ))` and every
cumulant of `modeLogNormSq` under `modeGaussianMeasure σ` equals
`rescaledCumulant j (1 / (2 * σ ^ 2))`. -/
theorem mgf_modeLogNormSq_eq {t σ : ℝ} (ht : -1 < t) (hσ : 0 < σ) :
    ProbabilityTheory.mgf modeLogNormSq (modeGaussianMeasure σ) t =
      (2 * σ ^ 2) ^ t * Real.Gamma (t + 1) *
        (olverM (-(t : ℂ)) 1 (-(1 / (2 * σ ^ 2) : ℝ))).re := by
  dsimp only [ProbabilityTheory.mgf]
  rw [modeGaussianMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable fun w : ℂ ↦
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))))
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew : (fun w : ℂ ↦
      (ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ *
        Real.exp (-Complex.normSq w / (2 * σ ^ 2)))).toReal •
        Real.exp (t * modeLogNormSq w)) =
      fun w : ℂ ↦ ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))) *
        Real.exp (t * modeLogNormSq w) := by
    ext w
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [hrew, integral_congr_ae (modeGaussianDensity_mul_exp_modeLogNormSq_ae t σ),
    single_mode_real_power_integral ht hσ]

/-- On `(-1, ∞)`, the cumulant generating function of `modeLogNormSq` under `modeGaussianMeasure σ`
coincides with `realModeCGF (1 / (2 * σ ^ 2))`. -/
theorem cgf_modeLogNormSq_eq_realModeCGF {t σ : ℝ} (ht : -1 < t) (hσ : 0 < σ) :
    ProbabilityTheory.cgf modeLogNormSq (modeGaussianMeasure σ) t =
      realModeCGF (1 / (2 * σ ^ 2)) t := by
  have h2σ : 0 < 2 * σ ^ 2 := by positivity
  have ht1 : 0 < t + 1 := by linarith
  have holv := olverM_neg_one_neg_re_pos ht (by positivity : 0 ≤ 1 / (2 * σ ^ 2))
  rw [ProbabilityTheory.cgf, mgf_modeLogNormSq_eq ht hσ,
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos h2σ _) (Real.Gamma_pos_of_pos ht1)).ne' holv.ne',
    Real.log_mul (Real.rpow_pos_of_pos h2σ _).ne' (Real.Gamma_pos_of_pos ht1).ne',
    Real.log_rpow h2σ, realModeCGF_def, one_div, Real.log_inv]
  ring

/-- `0` lies in the interior of
`ProbabilityTheory.integrableExpSet modeLogNormSq (modeGaussianMeasure σ)`. -/
theorem zero_mem_interior_integrableExpSet_modeLogNormSq {σ : ℝ} (hσ : 0 < σ) :
    (0 : ℝ) ∈
      interior (ProbabilityTheory.integrableExpSet modeLogNormSq (modeGaussianMeasure σ)) := by
  refine interior_maximal (fun t (ht : t ∈ Set.Ioi (-1 : ℝ)) ↦ ?_) isOpen_Ioi
    (by norm_num : (-1 : ℝ) < 0)
  have ht' : -1 < t := Set.mem_Ioi.mp ht
  rw [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq, modeGaussianMeasure,
    integrable_withDensity_iff
      (by fun_prop : Measurable fun w : ℂ ↦
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))))
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun w : ℂ ↦ Real.exp (t * modeLogNormSq w) *
      (ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ *
        Real.exp (-Complex.normSq w / (2 * σ ^ 2)))).toReal) =ᵐ[volume]
      fun w : ℂ ↦ ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))) *
        (Complex.normSq (1 + w)) ^ t :=
    (modeGaussianDensity_mul_exp_modeLogNormSq_ae t σ).mono fun w h ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (by positivity), mul_comm]
      exact h
  rw [integrable_congr hcongr]
  have hpos_val : 0 < (2 * σ ^ 2) ^ t * Real.Gamma (t + 1) *
      (olverM (-(t : ℂ)) 1 (-(1 / (2 * σ ^ 2) : ℝ))).re :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith)))
      (olverM_neg_one_neg_re_pos ht' (by positivity))
  by_contra hnot
  have hzero := integral_undef hnot
  rw [single_mode_real_power_integral ht' hσ] at hzero
  linarith

/-- Every `j`-th classical cumulant of `modeLogNormSq` under `modeGaussianMeasure σ` equals
`rescaledCumulant j (1 / (2 * σ ^ 2))`. -/
theorem cumulant_modeLogNormSq_eq_rescaledCumulant {σ : ℝ} (hσ : 0 < σ) (j : ℕ) :
    ProbabilityTheory.cumulant modeLogNormSq j (modeGaussianMeasure σ) =
      rescaledCumulant j (1 / (2 * σ ^ 2)) := by
  have hev : ProbabilityTheory.cgf modeLogNormSq (modeGaussianMeasure σ) =ᶠ[𝓝 0]
      realModeCGF (1 / (2 * σ ^ 2)) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    exact cgf_modeLogNormSq_eq_realModeCGF ht hσ
  rw [ProbabilityTheory.cumulant_def, rescaledCumulant_def, hev.iteratedDeriv_eq j]

/-- For even `M`, the `j`-th cumulant of the `(M / 2)`-fold independent sum of single-mode log
squared moduli under `Measure.pi (fun _ : Fin (M / 2) ↦ modeGaussianMeasure σ)` equals
`freeEnergyCumulant M j σ` (Eqs. (52), (65)–(67)). -/
theorem cumulant_pi_modeLogNormSq_eq_freeEnergyCumulant {M : ℕ} (hM : Even M) {σ : ℝ} (hσ : 0 < σ)
    (j : ℕ) :
    ProbabilityTheory.cumulant
      (fun eigS : Fin (M / 2) → ℂ ↦ ∑ i : Fin (M / 2), modeLogNormSq (eigS i))
      j (Measure.pi fun _ : Fin (M / 2) ↦ modeGaussianMeasure σ) =
      freeEnergyCumulant M j σ := by
  have : IsProbabilityMeasure (modeGaussianMeasure σ) := isProbabilityMeasure_modeGaussianMeasure hσ
  have hm : Measurable modeLogNormSq :=
    Real.measurable_log.comp
      (Complex.continuous_normSq.measurable.comp (measurable_const.add measurable_id))
  have hind : iIndepFun (fun (i : Fin (M / 2)) (eigS : Fin (M / 2) → ℂ) ↦ modeLogNormSq (eigS i))
      (Measure.pi fun _ : Fin (M / 2) ↦ modeGaussianMeasure σ) :=
    iIndepFun_pi fun _ ↦ hm.aemeasurable
  have hid : ∀ i : Fin (M / 2),
      IdentDistrib (fun eigS : Fin (M / 2) → ℂ ↦ modeLogNormSq (eigS i)) modeLogNormSq
        (Measure.pi fun _ : Fin (M / 2) ↦ modeGaussianMeasure σ) (modeGaussianMeasure σ) := fun i ↦
    { aemeasurable_fst := (hm.comp (measurable_pi_apply i)).aemeasurable
      aemeasurable_snd := hm.aemeasurable
      map_eq := by
        change Measure.map (modeLogNormSq ∘ fun eigS : Fin (M / 2) → ℂ ↦ eigS i) _ = _
        rw [← Measure.map_map hm (measurable_pi_apply i),
          (measurePreserving_eval (fun _ : Fin (M / 2) ↦ modeGaussianMeasure σ) i).map_eq] }
  have hdom : ∀ i ∈ (Finset.univ : Finset (Fin (M / 2))),
      (0 : ℝ) ∈ interior (integrableExpSet (fun eigS : Fin (M / 2) → ℂ ↦ modeLogNormSq (eigS i))
        (Measure.pi fun _ : Fin (M / 2) ↦ modeGaussianMeasure σ)) := fun i _ ↦ by
    have hset : integrableExpSet (fun eigS : Fin (M / 2) → ℂ ↦ modeLogNormSq (eigS i))
        (Measure.pi fun _ : Fin (M / 2) ↦ modeGaussianMeasure σ) =
        integrableExpSet modeLogNormSq (modeGaussianMeasure σ) := by
      ext t; simp only [integrableExpSet, Set.mem_ofPred_eq]
      exact ((hid i).comp (Real.measurable_exp.comp
        (measurable_const.mul measurable_id))).integrable_iff
    rw [hset]; exact zero_mem_interior_integrableExpSet_modeLogNormSq hσ
  rw [hind.cumulant_fun_sum hdom j]
  simp_rw [fun i ↦ ProbabilityTheory.cumulant_congr_identDistrib (hid i) j]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    cumulant_modeLogNormSq_eq_rescaledCumulant hσ j, freeEnergyCumulant_def]
  obtain ⟨k, rfl⟩ := hM
  rw [show (k + k) / 2 = k by omega]; push_cast; ring


end Papers.arxiv_2312_13231

end
