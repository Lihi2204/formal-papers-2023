module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyuan Zhang, Tamer Başar, "Revisiting
   LQR Control from the Perspective of Receding-Horizon Policy Gradient", arXiv:2302.13144,
   https://arxiv.org/abs/2302.13144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.Perturbation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2302_13144.Formulation
public import Papers.arxiv_2302_13144.FiniteHorizonFormulation

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Finite-Horizon LQR Approximation, Closed-Loop Stability, and Riccati Difference Error Bounds

Quantitative non-asymptotic approximation bounds between the finite-horizon discrete-time LQR
feedback gain $K_0^*$ and the infinite-horizon optimal stabilizing LQR feedback gain $K^*$ under
the terminal-state Loewner ordering $Q_N \succeq P^*$, closed-loop Schur stability of $K_0^*$
inside the weighted gain-perturbation ball, and explicit counterexamples to two unqualified claims
in `arXiv:2302.13144`.

## Main declarations

- `Papers.arxiv_2302_13144.finiteApproxHorizon`,
  `Papers.arxiv_2302_13144.finiteApproxHorizon_def`,
  `Papers.arxiv_2302_13144.finiteApproxHorizon_apply`: logarithmic horizon threshold
  $N_0(\varepsilon)$ for $\varepsilon$-accurate finite-horizon LQR policy approximation.
- `Papers.arxiv_2302_13144.rde_riccati_error_le`: geometric spectral-norm error bound on the
  Riccati difference iteration $\|P_t^* - P^*\|_2 \le \kappa_{P^*} \|A_K^*\|_*^{2(N-t)}
  \|Q_N - P^*\|_*$ when $Q_N \succeq P^*$.
- `Papers.arxiv_2302_13144.finiteOptGain_sub_infOptGain_le`: Lipschitz operator-norm bound
  between finite-horizon and infinite-horizon optimal LQR feedback gains.
- `Papers.arxiv_2302_13144.theorem_finite_approximation`,
  `Papers.arxiv_2302_13144.theorem_finite_approximation_gain`: non-asymptotic
  $\varepsilon$-closeness $\|K_0^* - K^*\|_2 \le \varepsilon$ for all horizons
  $N \ge \max\{1, N_0(\varepsilon)\}$ under $Q_N \succeq P^*$.
- `Papers.arxiv_2302_13144.finiteOptGain_zero_isSchurStable`,
  `Papers.arxiv_2302_13144.finiteOptGain_zero_mem_stabilizingPolicies`: closed-loop Schur
  stability of $K_0^* \in \mathcal{K}$ when $\sqrt{\kappa_{P^*}} \|B\|_2 \varepsilon <
  1 - \|A_K^*\|_*$.
- `Papers.arxiv_2302_13144.erratum_theorem_3_1_counterexample`: `Fin 1` counterexample showing
  that without $Q_N \succeq P^*$, the horizon formula $N_0(\varepsilon)$ can fail for $Q_N = 0$.
- `Papers.arxiv_2302_13144.erratum_appendix_a_weighted_norm_monotone_counterexample`: `Fin 2`
  counterexample showing that one-step contraction $\|\tilde{P}_t\|_* \le \|\overline{A}\|_*^2
  \|\tilde{P}_{t+1}\|_*$ in the $P^*$-weighted operator norm fails for non-commuting matrices even
  when $Q_N \succeq P^*$.

## Source correspondence

Formalizes Section 3.1 and Appendix A of Zhang & Başar (`arXiv:2302.13144`):
- `algorithm.tex` (`\label{eqn:N0}`, and the closed-loop
  stability ball discussion immediately following Theorem 3.1).
- `appendix.tex`.

## Formalization Notes

2. **Missing terminal-weight ordering $Q_N \succeq P^*$ in Theorem 3.1 (`algorithm.tex`)**:
Section 2.2 (`formulation.tex`) specifies only
   $Q_N \succeq 0$, and Theorem 3.1 states that $N \ge N_0(\varepsilon)$ suffices for
   $\|K_0^* - K^*\|_2 \le \varepsilon$ without requiring $Q_N \succeq P^*$. For the `Fin 1`
   system $(A, B, Q, R) = (1, 1, 1, 1)$ with $Q_N = 0$ and stabilizing DARE solution
   $P^* = \frac{1 + \sqrt{5}}{2}$, taking $\varepsilon = \frac{5\sqrt{5} - 11}{2} > 0$ gives
   $N_0(\varepsilon) = 2$, whereas at $N = 2$ one has $P_1^* = 1$, $K_0^* = \frac{1}{2}$, and
   $\|K_0^* - K^*\|_2 = \frac{\sqrt{5} - 2}{2} > \varepsilon$
   (`erratum_theorem_3_1_counterexample`). Adding $Q_N \succeq P^*$ (and $N \ge 1$) repairs
   Theorem 3.1 (`theorem_finite_approximation`).
3. **Invalid one-step weighted-norm inequality in Appendix A (`appendix.tex`, proof of
   Theorem 3.1)**:
   Appendix A claims that $0 \preceq \tilde{P}_t \preceq \overline{A}^\top \tilde{P}_{t+1}
   \overline{A}$ implies $\|\tilde{P}_t\|_* \le \|\overline{A}\|_*^2 \|\tilde{P}_{t+1}\|_*$ in the
   $P^*$-weighted operator norm $\|X\|_* = \|(P^*)^{1/2} X (P^*)^{-1/2}\|_2$. Because
   $(P^*)^{1/2} X (P^*)^{-1/2}$ is not symmetric in general when $X$ and $P^*$ do not commute,
   Loewner monotonicity does not preserve $\|\cdot\|_*$, and transposition of $\overline{A}$
   does not preserve $\|\cdot\|_*$. On `Fin 2` with
   $A = \begin{pmatrix} 0 & 2/5 \\ 0 & 0 \end{pmatrix}$,
   $B = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, $Q = \mathrm{diag}(1, 2498/25)$, $R = (1)$,
   $P^* = \mathrm{diag}(1, 100)$, and $Q_N = \mathrm{diag}(2, 100) \succeq P^*$, one has
   $\|\overline{A}\|_*^2 \|Q_N - P^*\|_* \le \frac{1}{2500} < \frac{2}{75} \le
   \|\mathcal{T}(Q_N) - P^*\|_*$
   (`erratum_appendix_a_weighted_norm_monotone_counterexample`). Propagating the Loewner
   congruence bound $0 \preceq \tilde{P}_t \preceq (\overline{A}^\top)^{N-t} (Q_N - P^*)
   \overline{A}^{N-t}$ first and converting to spectral norm via $\kappa_{P^*}$ yields the valid
   bound `rde_riccati_error_le`.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2302_13144

section ScopedL2Operator

open scoped Matrix.Norms.L2Operator

private lemma eigenvalues₀_last_pos' {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {W : Matrix k k ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvalues₀
      ⟨Fintype.card k - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hW.eigenvalues_pos _

/-! ### Finite-Horizon Approximation Formula and Convergence Bounds -/

/-- Logarithmic horizon threshold $N_0(\varepsilon)$ guaranteeing $\varepsilon$-closeness of the
initial finite-horizon LQR feedback gain to the infinite-horizon optimal stabilizing gain when
$Q_N \succeq P^*$. -/
noncomputable def finiteApproxHorizon
    {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (QN Pstar : Matrix n n ℝ)
    (hR : R.PosDef) (ε : ℝ) : ℝ :=
  let Kstar := Matrix.lqrGain A B R Pstar
  let AKstar := A - B * Kstar
  (1 / 2 : ℝ) *
    (Real.log (Matrix.weightedOpNorm Pstar (QN - Pstar) *
        Pstar.l2CondNumber * ‖AKstar‖ * ‖B‖ /
        (ε * hR.isHermitian.eigenvalues₀
          ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) /
      Real.log (1 / Matrix.weightedOpNorm Pstar AKstar)) + 1

/-- Definitional formula for `finiteApproxHorizon`. -/
theorem finiteApproxHorizon_def
    {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (QN Pstar : Matrix n n ℝ)
    (hR : R.PosDef) (ε : ℝ) :
    finiteApproxHorizon A B R QN Pstar hR ε =
      let Kstar := Matrix.lqrGain A B R Pstar
      let AKstar := A - B * Kstar
      (1 / 2 : ℝ) *
        (Real.log (Matrix.weightedOpNorm Pstar (QN - Pstar) *
            Pstar.l2CondNumber * ‖AKstar‖ * ‖B‖ /
            (ε * hR.isHermitian.eigenvalues₀
          ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) /
          Real.log (1 / Matrix.weightedOpNorm Pstar AKstar)) + 1 := rfl

/-- Expanded evaluation lemma for `finiteApproxHorizon`. -/
@[simp, grind =]
lemma finiteApproxHorizon_apply
    {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (QN Pstar : Matrix n n ℝ)
    (hR : R.PosDef) (ε : ℝ) :
    finiteApproxHorizon A B R QN Pstar hR ε =
      (1 / 2 : ℝ) *
        (Real.log (Matrix.weightedOpNorm Pstar (QN - Pstar) *
            Pstar.l2CondNumber *
            ‖A - B * Matrix.lqrGain A B R Pstar‖ * ‖B‖ /
            (ε * hR.isHermitian.eigenvalues₀
          ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) /
          Real.log (1 / Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar))) +
        1 := rfl

/-- Geometric spectral-norm convergence bound on the Riccati difference iterates relative to a
positive-semidefinite DARE solution $P^*$ when $Q \succ 0$, $R \succ 0$, and $Q_N \succeq P^*$. -/
theorem rde_riccati_error_le
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    {t N : ℕ} (htN : t ≤ N) :
    ‖Matrix.riccatiIter A B Q R QN (N - t) - Pstar‖ ≤
      Pstar.l2CondNumber *
        Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar) ^ (2 * (N - t)) *
        Matrix.weightedOpNorm Pstar (QN - Pstar) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' htN
  rw [hk, Nat.add_sub_cancel]
  exact Matrix.l2_opNorm_riccatiIter_sub_dare_le A B hQ hR hP hdare hQN k

/-- Lipschitz operator-norm bound on the difference between the finite-horizon optimal LQR gain at
stage $t < N$ and the infinite-horizon optimal LQR gain. -/
theorem finiteOptGain_sub_infOptGain_le
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hQN : QN.PosSemidef) {t N : ℕ} (htN : t < N) :
    ‖Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - (t + 1))) -
        Matrix.lqrGain A B R Pstar‖ ≤
      (‖A - B * Matrix.lqrGain A B R Pstar‖ * ‖B‖ /
        hR.isHermitian.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
        ‖Matrix.riccatiIter A B Q R QN (N - (t + 1)) - Pstar‖ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt htN)
  rw [hk, Nat.add_sub_cancel]
  exact Matrix.l2_opNorm_lqrGain_sub_le A B hR
    (Matrix.posSemidef_riccatiIter A B hQ hR hQN k) hP

/-- **Finite-horizon LQR policy approximation**: when $Q \succ 0$, $R \succ 0$, $P^* \succeq 0$
solves the DARE, and $Q_N \succeq P^*$, every horizon $N \ge \max\{1, N_0(\varepsilon)\}$ yields
$\|K_0^* - K^*\|_2 \le \varepsilon$ for any $\varepsilon > 0$. -/
theorem theorem_finite_approximation
    {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN1 : 1 ≤ N)
    (hN0 : (N : ℝ) ≥ finiteApproxHorizon A B R QN Pstar hR ε) :
    ‖Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1)) -
        Matrix.lqrGain A B R Pstar‖ ≤ ε := by
  have hP_pos : Pstar.PosDef := Matrix.posDef_of_dare_of_posDef hQ hR hP hdare
  have hQN_psd : QN.PosSemidef := add_sub_cancel Pstar QN ▸ hP.add hQN
  set Kstar := Matrix.lqrGain A B R Pstar
  set AKstar := A - B * Kstar
  set r := Matrix.weightedOpNorm Pstar AKstar
  set d := Matrix.weightedOpNorm Pstar (QN - Pstar)
  set κ := Pstar.l2CondNumber
  set rmin := hR.isHermitian.eigenvalues₀
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set C := d * κ * ‖AKstar‖ * ‖B‖
  have hrmin_pos : 0 < rmin := eigenvalues₀_last_pos' hR
  have hgain_le := finiteOptGain_sub_infOptGain_le A B hQ.posSemidef hR hP hQN_psd hN1
  have hricc_le := rde_riccati_error_le A B hQ hR hP hdare hQN hN1
  have hcomb :
      ‖Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1)) - Kstar‖ ≤
        (C * r ^ (2 * (N - 1))) / rmin := by
    calc ‖Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1)) - Kstar‖
        ≤ (‖AKstar‖ * ‖B‖ / rmin) *
            ‖Matrix.riccatiIter A B Q R QN (N - 1) - Pstar‖ := hgain_le
      _ ≤ (‖AKstar‖ * ‖B‖ / rmin) * (κ * r ^ (2 * (N - 1)) * d) :=
          mul_le_mul_of_nonneg_left hricc_le (by positivity)
      _ = (C * r ^ (2 * (N - 1))) / rmin := by dsimp [C]; ring
  have hnum_le : C * r ^ (2 * (N - 1)) ≤ ε * rmin := by
    have hr_nonneg : 0 ≤ r := Matrix.weightedOpNorm_nonneg Pstar AKstar
    have hr_lt_one : r < 1 := Matrix.weightedOpNorm_closedLoop_lt_one_of_dare hQ hR hP hdare
    have hd_nonneg : 0 ≤ d := Matrix.weightedOpNorm_nonneg Pstar (QN - Pstar)
    have hκ_pos : 0 < κ := zero_lt_one.trans_le (Matrix.one_le_l2CondNumber hP_pos.isUnit)
    have hC_nonneg : 0 ≤ C := by positivity
    rcases eq_or_lt_of_le hC_nonneg with hC0 | hC_pos
    · rw [← hC0, zero_mul]; positivity
    · have hr_ne : r ≠ 0 := by
        intro hr0
        have hAK_le : ‖AKstar‖ ≤ 0 := by
          simpa [r, hr0] using
            Matrix.l2_opNorm_le_sqrt_l2CondNumber_mul_weightedOpNorm hP_pos AKstar
        have hAK_eq : ‖AKstar‖ = 0 := le_antisymm hAK_le (norm_nonneg _)
        have hC_eq : C = 0 := by simp [C, hAK_eq]
        linarith
      have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
      rw [finiteApproxHorizon_def] at hN0
      set k : ℕ := N - 1
      have hk_cast : (k : ℝ) = (N : ℝ) - 1 := by
        dsimp [k]; rw [Nat.cast_sub hN1, Nat.cast_one]
      have hdiv_le : Real.log (C / (ε * rmin)) / Real.log (1 / r) ≤ 2 * (k : ℝ) := by
        change 1 / 2 * (Real.log (C / (ε * rmin)) / Real.log (1 / r)) + 1 ≤ (N : ℝ) at hN0
        linarith
      have hlog_inv_pos : 0 < Real.log (1 / r) :=
        Real.log_pos (one_lt_one_div hr_pos hr_lt_one)
      have hlog_le : Real.log (C / (ε * rmin)) ≤ 2 * (k : ℝ) * Real.log (1 / r) :=
        (div_le_iff₀ hlog_inv_pos).mp hdiv_le
      have hpow_log : Real.log (r ^ (2 * k)) ≤ Real.log ((ε * rmin) / C) := by
        rw [one_div, Real.log_inv] at hlog_le
        rw [Real.log_pow, ← inv_div C (ε * rmin), Real.log_inv]
        push_cast
        linarith
      have hpow_le : r ^ (2 * k) ≤ (ε * rmin) / C :=
        (Real.log_le_log_iff (pow_pos hr_pos (2 * k))
          (div_pos (mul_pos hε hrmin_pos) hC_pos)).mp hpow_log
      exact (le_div_iff₀' hC_pos).mp hpow_le
  exact hcomb.trans ((div_le_iff₀ hrmin_pos).mpr hnum_le)

/-- **Closed-loop Schur stability of the finite-horizon policy**: under the hypotheses of
`theorem_finite_approximation`, if $\sqrt{\kappa_{P^*}} \|B\|_2 \varepsilon < 1 - \|A_K^*\|_*$,
then $A - B K_0^*$ is Schur stable. -/
theorem finiteOptGain_zero_isSchurStable
    {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN1 : 1 ≤ N)
    (hN0 : (N : ℝ) ≥ finiteApproxHorizon A B R QN Pstar hR ε)
    (hball : √(Pstar.l2CondNumber) * ‖B‖ * ε <
      1 - Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar)) :
    (A - B * Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1))).IsSchurStable := by
  have hP_pos : Pstar.PosDef := Matrix.posDef_of_dare_of_posDef hQ hR hP hdare
  have hgain :
      ‖Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1)) -
          Matrix.lqrGain A B R Pstar‖ ≤ ε :=
    theorem_finite_approximation A B hQ hR hP hdare hQN hε hN1 hN0
  have hpert :
      √(Pstar.l2CondNumber) * ‖B‖ *
          ‖Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1)) -
            Matrix.lqrGain A B R Pstar‖ <
        1 - Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar) := by
    have hle :
        √(Pstar.l2CondNumber) * ‖B‖ *
            ‖Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1)) -
              Matrix.lqrGain A B R Pstar‖ ≤
          √(Pstar.l2CondNumber) * ‖B‖ * ε :=
      mul_le_mul_of_nonneg_left hgain (by positivity)
    exact lt_of_le_of_lt hle hball
  exact (Matrix.isSchurStable_closedLoop_of_l2_opNorm_sub A B (Matrix.lqrGain A B R Pstar)
    (Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1))) hP_pos hpert).2

/-- **Finite-horizon LQR policy approximation (in terms of `finiteOptGain`)**: when $Q \succ 0$,
$R \succ 0$, $P^* \succeq 0$ solves the DARE, and $Q_N \succeq P^*$, every horizon
$N \ge \max\{1, N_0(\varepsilon)\}$ yields $\|K_0^* - K^*\|_2 \le \varepsilon$ for any
$\varepsilon > 0$. -/
theorem theorem_finite_approximation_gain
    {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN1 : 1 ≤ N)
    (hN0 : (N : ℝ) ≥ finiteApproxHorizon A B R QN Pstar hR ε) :
    ‖finiteOptGain A B Q R QN N 0 - Matrix.lqrGain A B R Pstar‖ ≤ ε :=
  theorem_finite_approximation A B hQ hR hP hdare hQN hε hN1 hN0

/-- **Closed-loop stability membership for `finiteOptGain`**: under the hypotheses of
`theorem_finite_approximation`, if $\sqrt{\kappa_{P^*}} \|B\|_2 \varepsilon < 1 - \|A_K^*\|_*$,
then `finiteOptGain A B Q R QN N 0 ∈ stabilizingPolicies A B`. -/
theorem finiteOptGain_zero_mem_stabilizingPolicies
    {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN1 : 1 ≤ N)
    (hN0 : (N : ℝ) ≥ finiteApproxHorizon A B R QN Pstar hR ε)
    (hball : √(Pstar.l2CondNumber) * ‖B‖ * ε <
      1 - Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar)) :
    finiteOptGain A B Q R QN N 0 ∈ stabilizingPolicies A B :=
  finiteOptGain_zero_isSchurStable A B hQ hR hP hdare hQN hε hN1 hN0 hball

/-! ### Compiled-Source Discrepancy Counterexamples -/

section CounterexampleHelpers

private lemma l2_opNorm_smul_one_fin1 (a : ℝ) :
    ‖a • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |a| := by
  have hdiag : a • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ a) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  simp

private lemma weightedOpNorm_smul_one_fin1 {p : ℝ} (hp : 0 < p) (a : ℝ) :
    Matrix.weightedOpNorm (p • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (a • 1) = |a| := by
  set One1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hD_psd : (√p • One1).PosSemidef := by
    have hdiag : √p • One1 = Matrix.diagonal (fun _ ↦ √p) := by
      ext i j; fin_cases i; fin_cases j; simp [One1]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro _; exact Real.sqrt_nonneg p
  have hP_psd : (p • One1).PosSemidef := (Matrix.PosDef.one.smul hp).posSemidef
  have hsqrt : CFC.sqrt (p • One1) = √p • One1 := by
    rw [CFC.sqrt_eq_iff (p • One1) (√p • One1) hP_psd.nonneg hD_psd.nonneg]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt hp.le]
  have hsqrt_pos : 0 < √p := Real.sqrt_pos.mpr hp
  have hsqrt_inv : (CFC.sqrt (p • One1))⁻¹ = (√p)⁻¹ • One1 := by
    rw [hsqrt]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hsqrt_pos.ne',
      one_smul]
  rw [Matrix.weightedOpNorm_def, hsqrt_inv, hsqrt]
  have hconj : (√p • One1) * (a • One1) * ((√p)⁻¹ • One1) = a • One1 := by
    simp only [One1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    field_simp [hsqrt_pos.ne']
  rw [hconj]
  exact l2_opNorm_smul_one_fin1 a



private lemma l2_opNorm_fin2_le_of_sq_le (M : Matrix (Fin 2) (Fin 2) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ x y : ℝ, (M 0 0 * x + M 0 1 * y) ^ 2 + (M 1 0 * x + M 1 1 * y) ^ 2 ≤
      C ^ 2 * (x ^ 2 + y ^ 2)) :
    ‖M‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have h0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) 0 = M 0 0 * v 0 + M 0 1 * v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1]
    exact hquad (v 0) (v 1)
  exact le_of_sq_le_sq hsq (by positivity)

end CounterexampleHelpers

/-- **Erratum 2 counterexample (Theorem 3.1 without $Q_N \succeq P^*$)**: on `Fin 1` with
$A = B = Q = R = 1$, $Q_N = 0 \succeq 0$, stabilizing DARE solution $P^* = \frac{1 + \sqrt{5}}{2}$,
and $\varepsilon = \frac{5\sqrt{5} - 11}{2} > 0$, one has $\|A_K^*\|_* < 1$ and
$N_0(\varepsilon) = 2$, so $N = 2$ satisfies $1 \le N$ and $(N : \mathbb{R}) \ge N_0(\varepsilon)$,
yet $\|K_0^* - K^*\|_2 = \frac{\sqrt{5} - 2}{2} > \varepsilon$. -/
theorem erratum_theorem_3_1_counterexample :
    ∃ (A B Q QN Pstar : Matrix (Fin 1) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (hR : R.PosDef) (ε : ℝ) (N : ℕ),
      Matrix.IsStabilizable A B ∧
        Q.PosDef ∧
        Pstar.PosDef ∧
        QN.PosSemidef ∧
        Matrix.IsStabilizingDARE A B Q R Pstar ∧
        Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar) < 1 ∧
        0 < ε ∧
        1 ≤ N ∧
        (N : ℝ) ≥ finiteApproxHorizon A B R QN Pstar hR ε ∧
        ε < ‖Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN (N - 1)) -
          Matrix.lqrGain A B R Pstar‖ := by
  let One1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Zero1 : Matrix (Fin 1) (Fin 1) ℝ := 0
  set φ : ℝ := (1 + √5) / 2
  have hsqrt_pos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hφ_pos : 0 < φ := by dsimp [φ]; linarith
  have h1φ_pos : 0 < 1 + φ := by linarith
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hQ : One1.PosDef := Matrix.PosDef.one
  have hR : One1.PosDef := Matrix.PosDef.one
  have hQN : Zero1.PosSemidef := Matrix.PosSemidef.zero
  have hPstar : (φ • One1).PosDef := Matrix.PosDef.one.smul hφ_pos
  have hS : Matrix.lqrControlHessian One1 One1 (φ • One1) = (1 + φ) • One1 := by
    rw [Matrix.lqrControlHessian_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      add_smul, one_smul]
  have hSinv : (Matrix.lqrControlHessian One1 One1 (φ • One1))⁻¹ = (1 + φ)⁻¹ • One1 := by
    rw [hS]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ h1φ_pos.ne',
      one_smul]
  have hdare : Matrix.riccatiStep One1 One1 One1 One1 (φ • One1) = φ • One1 := by
    rw [Matrix.riccatiStep_def, hSinv]
    simp only [One1, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ) + φ • 1 = (1 + φ) • 1 by rw [add_smul, one_smul],
      ← sub_smul]
    congr 1
    field_simp [h1φ_pos.ne']
    linarith [hφ_sq]
  have hstab : Matrix.IsStabilizingDARE One1 One1 One1 One1 (φ • One1) :=
    ⟨hPstar.posSemidef, hdare,
      Matrix.isSchurStable_closedLoop_of_dare hQ hR hPstar.posSemidef hdare⟩
  have hgain : Matrix.lqrGain One1 One1 One1 (φ • One1) = ((1 + φ)⁻¹ * φ) • One1 := by
    rw [Matrix.lqrGain_def, hSinv]
    simp only [One1, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul, mul_comm φ]
  have hAK : One1 - One1 * Matrix.lqrGain One1 One1 One1 (φ • One1) = (1 + φ)⁻¹ • One1 := by
    rw [Matrix.one_mul, hgain,
      show One1 - ((1 + φ)⁻¹ * φ) • One1 = (1 - (1 + φ)⁻¹ * φ) • One1 by rw [sub_smul, one_smul]]
    congr 1
    field_simp [h1φ_pos.ne']
    ring
  have hwop_AK :
      Matrix.weightedOpNorm (φ • One1)
        (One1 - One1 * Matrix.lqrGain One1 One1 One1 (φ • One1)) = (1 + φ)⁻¹ := by
    rw [hAK, weightedOpNorm_smul_one_fin1 hφ_pos, abs_of_pos (inv_pos.mpr h1φ_pos)]
  have hwop_lt :
      Matrix.weightedOpNorm (φ • One1)
        (One1 - One1 * Matrix.lqrGain One1 One1 One1 (φ • One1)) < 1 := by
    rw [hwop_AK]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  set ε : ℝ := (5 * √5 - 11) / 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have hlt : 11 < 5 * √5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    linarith
  have hN0_eq : finiteApproxHorizon One1 One1 One1 Zero1 (φ • One1) hR ε = 2 := by
    rw [finiteApproxHorizon_def]
    change (1 / 2 : ℝ) *
      (Real.log (Matrix.weightedOpNorm (φ • One1) (Zero1 - φ • One1) *
          (φ • One1).l2CondNumber *
          ‖One1 - One1 * Matrix.lqrGain One1 One1 One1 (φ • One1)‖ * ‖One1‖ /
          (ε * hR.isHermitian.eigenvalues₀
            ⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) /
        Real.log (1 / Matrix.weightedOpNorm (φ • One1)
          (One1 - One1 * Matrix.lqrGain One1 One1 One1 (φ • One1)))) + 1 = 2
    have hwop_diff : Matrix.weightedOpNorm (φ • One1) (Zero1 - φ • One1) = φ := by
      have hsub : Zero1 - φ • One1 = (-φ) • One1 := by simp [Zero1]
      rw [hsub, weightedOpNorm_smul_one_fin1 hφ_pos, abs_neg, abs_of_pos hφ_pos]
    have hcond : (φ • One1).l2CondNumber = 1 := by
      have hinv_φ : (φ • One1)⁻¹ = φ⁻¹ • One1 := by
        refine Matrix.inv_eq_left_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hφ_pos.ne',
          one_smul]
      rw [Matrix.l2CondNumber_def, hinv_φ, l2_opNorm_smul_one_fin1, l2_opNorm_smul_one_fin1,
        abs_of_pos hφ_pos, abs_of_pos (inv_pos.mpr hφ_pos), mul_inv_cancel₀ hφ_pos.ne']
    have hAK_norm : ‖One1 - One1 * Matrix.lqrGain One1 One1 One1 (φ • One1)‖ = (1 + φ)⁻¹ := by
      rw [hAK, l2_opNorm_smul_one_fin1, abs_of_pos (inv_pos.mpr h1φ_pos)]
    have hB_norm : ‖One1‖ = 1 := by
      simpa only [one_smul, abs_one] using l2_opNorm_smul_one_fin1 1
    have hR_min :
        hR.isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 1 := by
      have h0_eq :
          (⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
            Fin (Fintype.card (Fin 1))) = ⟨0, Fintype.card_pos⟩ := Fin.ext rfl
      rw [h0_eq, ← Matrix.l2_opNorm_eq_eigenvalues₀_zero hR.posSemidef]
      simpa only [one_smul, abs_one] using l2_opNorm_smul_one_fin1 1
    rw [hwop_diff, hcond, hAK_norm, hB_norm, hR_min, hwop_AK, div_inv_eq_mul, one_mul]
    have hnum_sq : φ * 1 * (1 + φ)⁻¹ * 1 / (ε * 1) = (1 + φ) ^ 2 := by
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hcube5 : √5 ^ 3 = 5 * √5 := by
        calc √5 ^ 3 = √5 ^ 2 * √5 := by ring
          _ = 5 * √5 := by rw [hsq5]
      have hquad5 : √5 ^ 4 = 25 := by
        calc √5 ^ 4 = (√5 ^ 2) ^ 2 := by ring
          _ = 25 := by rw [hsq5]; norm_num
      field_simp [h1φ_pos.ne', hε_ne]
      dsimp [φ, ε]
      ring_nf
      rw [hcube5, hquad5, hsq5]
      ring
    rw [hnum_sq, Real.log_pow]
    have hlog_ne : Real.log (1 + φ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    push_cast
    field_simp [hlog_ne]
    ring
  have hP1 : Matrix.riccatiIter One1 One1 One1 One1 Zero1 (2 - 1) = One1 := by
    rw [show 2 - 1 = 1 from rfl, Matrix.riccatiIter_succ, Matrix.riccatiIter_zero,
      Matrix.riccatiStep_def]
    simp [Zero1, One1]
  have hK0 : Matrix.lqrGain One1 One1 One1
      (Matrix.riccatiIter One1 One1 One1 One1 Zero1 (2 - 1)) = (1 / 2 : ℝ) • One1 := by
    rw [hP1, Matrix.lqrGain_def]
    have hS1 : Matrix.lqrControlHessian One1 One1 One1 = (2 : ℝ) • One1 := by
      rw [Matrix.lqrControlHessian_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
        two_smul]
    have hS1_inv : (Matrix.lqrControlHessian One1 One1 One1)⁻¹ = (1 / 2 : ℝ) • One1 := by
      rw [hS1]
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    rw [hS1_inv]
    simp [One1]
  have herr_gt : ε < ‖Matrix.lqrGain One1 One1 One1
      (Matrix.riccatiIter One1 One1 One1 One1 Zero1 (2 - 1)) -
      Matrix.lqrGain One1 One1 One1 (φ • One1)‖ := by
    rw [hK0, hgain, ← sub_smul, l2_opNorm_smul_one_fin1]
    have hval : 1 / 2 - (1 + φ)⁻¹ * φ = (2 - √5) / 2 := by
      field_simp [h1φ_pos.ne']
      dsimp [φ]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    rw [hval, abs_of_neg (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)])]
    dsimp [ε]
    have hlt80 : 4 * √5 < 9 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    linarith
  exact ⟨One1, One1, One1, Zero1, φ • One1, One1, hR, ε, 2, ⟨_, hstab.2.2⟩, hQ, hPstar, hQN,
    hstab, hwop_lt, hε_pos, by decide, by rw [hN0_eq]; norm_num, herr_gt⟩

/-- **Erratum 3 counterexample (Appendix A weighted-norm one-step monotonicity)**: on `Fin 2` with
non-commuting system matrices $A = \begin{pmatrix} 0 & 2/5 \\ 0 & 0 \end{pmatrix}$,
$B = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, $Q = \mathrm{diag}(1, 2498/25)$, $R = (1)$,
stabilizing DARE solution $P^* = \mathrm{diag}(1, 100)$, and terminal weight
$Q_N = \mathrm{diag}(2, 100) \succeq P^*$, one has
$\|\overline{A}\|_*^2 \|Q_N - P^*\|_* < \|\mathcal{T}_{A, B, Q, R}(Q_N) - P^*\|_*$. -/
theorem erratum_appendix_a_weighted_norm_monotone_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (Q : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (Pstar QN : Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.IsStabilizable A B ∧
        Q.PosDef ∧
        R.PosDef ∧
        Matrix.IsStabilizingDARE A B Q R Pstar ∧
        (QN - Pstar).PosSemidef ∧
        Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar) ^ 2 *
          Matrix.weightedOpNorm Pstar (QN - Pstar) <
          Matrix.weightedOpNorm Pstar (Matrix.riccatiStep A B Q R QN - Pstar) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2 / 5], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2498 / 25]]
  let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let Pstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 100]]
  let QN : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 100]]
  have hQ_diag : Q = Matrix.diagonal ![1, 2498 / 25] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ : Q.PosDef := by
    rw [hQ_diag, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hR_one : R = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [R]
  have hR : R.PosDef := by
    rw [hR_one]; exact Matrix.PosDef.one
  have hPstar_diag : Pstar = Matrix.diagonal ![1, 100] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pstar]
  have hPstar : Pstar.PosDef := by
    rw [hPstar_diag, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hQN_sub_diag : QN - Pstar = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [QN, Pstar]; norm_num
  have hQN_sub : (QN - Pstar).PosSemidef := by
    rw [hQN_sub_diag, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hSP_inv : (Matrix.lqrControlHessian B R Pstar)⁻¹ = Matrix.of ![![(1 / 2 : ℝ)]] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.lqrControlHessian_def]
    ext i j; fin_cases i; fin_cases j
    simp [B, R, Pstar, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdare : Matrix.riccatiStep A B Q R Pstar = Pstar := by
    rw [Matrix.riccatiStep_def, hSP_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Q, Pstar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hstab : Matrix.IsStabilizingDARE A B Q R Pstar :=
    ⟨hPstar.posSemidef, hdare,
      Matrix.isSchurStable_closedLoop_of_dare hQ hR hPstar.posSemidef hdare⟩
  have hsqrtP : CFC.sqrt Pstar = Matrix.diagonal ![1, 10] := by
    have hD_psd : (Matrix.diagonal ![(1 : ℝ), 10]).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
    rw [CFC.sqrt_eq_iff Pstar (Matrix.diagonal ![1, 10]) hPstar.posSemidef.nonneg hD_psd.nonneg,
      Matrix.diagonal_mul_diagonal, hPstar_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hsqrtP_inv : (CFC.sqrt Pstar)⁻¹ = Matrix.diagonal ![1, 1 / 10] := by
    rw [hsqrtP]
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hKstar : Matrix.lqrGain A B R Pstar = Matrix.of ![![0, 1 / 5]] := by
    rw [Matrix.lqrGain_def, hSP_inv]
    ext i j; fin_cases i; fin_cases j <;>
      simp [A, B, Pstar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hAK_conj :
      CFC.sqrt Pstar * (A - B * Matrix.lqrGain A B R Pstar) * (CFC.sqrt Pstar)⁻¹ =
        Matrix.of ![![0, 1 / 50], ![0, 0]] := by
    rw [hKstar, hsqrtP_inv, hsqrtP]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hwop_AK :
      Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar) ≤ 1 / 50 := by
    rw [Matrix.weightedOpNorm_def, hAK_conj]
    refine l2_opNorm_fin2_le_of_sq_le _ (by norm_num) fun x y ↦ ?_
    simp
    nlinarith [sq_nonneg x]
  have hdiff_conj :
      CFC.sqrt Pstar * (QN - Pstar) * (CFC.sqrt Pstar)⁻¹ =
        Matrix.of ![![1, 0], ![0, 0]] := by
    rw [hsqrtP_inv, hsqrtP]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [QN, Pstar, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hwop_diff : Matrix.weightedOpNorm Pstar (QN - Pstar) ≤ 1 := by
    rw [Matrix.weightedOpNorm_def, hdiff_conj]
    refine l2_opNorm_fin2_le_of_sq_le _ zero_le_one fun x y ↦ ?_
    simp
    nlinarith [sq_nonneg y]
  have hSQN_inv : (Matrix.lqrControlHessian B R QN)⁻¹ = Matrix.of ![![(1 / 3 : ℝ)]] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.lqrControlHessian_def]
    ext i j; fin_cases i; fin_cases j
    simp [B, R, QN, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hstep_conj :
      CFC.sqrt Pstar * (Matrix.riccatiStep A B Q R QN - Pstar) * (CFC.sqrt Pstar)⁻¹ =
        Matrix.of ![![0, 0], ![0, 2 / 75]] := by
    rw [Matrix.riccatiStep_def, hSQN_inv, hsqrtP_inv, hsqrtP]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Q, Pstar, QN, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hwop_step :
      2 / 75 ≤ Matrix.weightedOpNorm Pstar (Matrix.riccatiStep A B Q R QN - Pstar) := by
    rw [Matrix.weightedOpNorm_def, hstep_conj]
    have h11 := Matrix.norm_apply_le_l2_opNorm
      (Matrix.of ![![(0 : ℝ), 0], ![0, 2 / 75]]) 1 1
    simpa [Real.norm_eq_abs] using h11
  have hrhs_le :
      Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar) ^ 2 *
        Matrix.weightedOpNorm Pstar (QN - Pstar) ≤ 1 / 2500 := by
    have hsq_le :
        Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar) ^ 2 ≤
          (1 / 50 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Matrix.weightedOpNorm_nonneg _ _) hwop_AK 2
    calc Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar) ^ 2 *
          Matrix.weightedOpNorm Pstar (QN - Pstar)
        ≤ (1 / 50 : ℝ) ^ 2 * 1 :=
          mul_le_mul hsq_le hwop_diff (Matrix.weightedOpNorm_nonneg _ _) (by norm_num)
      _ = 1 / 2500 := by norm_num
  exact ⟨A, B, Q, R, Pstar, QN, ⟨_, hstab.2.2⟩, hQ, hR, hstab, hQN_sub, by linarith⟩

end ScopedL2Operator

end Papers.arxiv_2302_13144
