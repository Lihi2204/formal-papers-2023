module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K Mishra, Pushpak Jagtap,
   "Approximation-free control for unknown systems with performance and input constraints",
   arXiv:2304.11198, https://arxiv.org/abs/2304.11198. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11198.System

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Stability Analysis and Main Tracking Theorem

This module formalizes Section IV and Appendix A of Mishra and Jagtap (`arXiv:2304.11198`),
establishing Lemmas 1–5
and Theorem 1.

## Main declarations

- `Papers.arxiv_2304_11198.lemma2_bounds`: Lemma 2, establishing
  $|z_i(t)| < \psi_i(t)$, $|\xi_i(t)| < \psi_i(t) + \bar{v}_{i-1}$, and
  $|f_i(\bar{\xi}_i(t))| \le k_i \|\delta_i\|$ on $[0, t^*)$ whenever $\theta_i(t) \in (-1, 1)$.
- `Papers.arxiv_2304_11198.lemma3_virtualInputDeriv_bound`: Lemma 3,
  establishing $|\dot{\upsilon}_i(t)| \le r_i$ on $[0, t^*)$ by backstepping induction.
- `Papers.arxiv_2304_11198.lemma1_signal_bounds`: Lemma 1, establishing
  uniform boundedness ($\mathcal{L}^\infty([0, t^*))$) of all closed-loop signals
  $\upsilon_i, z_i, \xi_i, f_i, g_i, \dot{z}_i, \dot{\theta}_i, \dot{\upsilon}_i$ on $[0, t^*)$.
- `Papers.arxiv_2304_11198.lemma4_upper_transgression`,
  `lemma5_lower_transgression`: Lemmas 4 and 5, giving derivative and $\liminf$/$\limsup$
  inequalities at a boundary
  transgression instant.
- `Papers.arxiv_2304_11198.theorem1_pic_tracking`: Theorem 1, proving that
  under Assumptions 1–4, feasibility condition `\eqref{cond}`, and initial condition
  `\eqref{trivcond}`, $|z_1(t)| < \psi_1(t)$, $|\upsilon(t)| < \bar{\upsilon}$, and all closed-loop
  signals remain uniformly bounded for all $t \ge 0$.
- `Papers.arxiv_2304_11198.feasibleInitialStateSet`,
  `Papers.arxiv_2304_11198.theorem1_of_mem_feasibleInitialStateSet`: viable set of initial states
  $x_0 = \xi(0)$ (`main.tex:105, 125, 159, 606-617`) under $p_i = |z_i(0)| + \Delta_i$ and the
  corresponding tracking corollary.

## Source correspondence

- `main.tex` (`arXiv:2304.11198`, Section I `105, 125`, Section II
  `159`, Section III `\label{thm}`, Section IV `\label{lemmab}`–`\label{lemmasup}` and
  `\label{sec:stability analysis}`, Section V `606-617`, Appendix A `\label{lemma1}`).

## Formalization notes

- In Lemma 3 (`\eqref{z1bbbb}`, `\eqref{z1bbbbn}`), the strict inequality
  $|\dot{z}_i| < \varphi_i$ relies on $\bar{g}_i > 0$ (since $|\upsilon_i| < \bar{v}_i$); for
  $\bar{g}_i \ge 0$, the non-strict bound $|\dot{z}_i| \le \varphi_i$ holds unconditionally and
  yields the stated conclusion $|\dot{\upsilon}_i| \le r_i$. See `## Formalization Notes` in
  `Papers/arxiv_2304_11198/README.md`.
-/

public section

namespace Papers.arxiv_2304_11198

open Filter Topology

/-! ### Nonnegativity of recursive feasibility bounds -/

/-- Nonnegativity of `k i` implied by `HasLinearGrowthBound f k`. -/
theorem linearGrowthBound_nonneg {n : ℕ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ} {k : Fin n → ℝ}
    (ha1 : HasLinearGrowthBound f k) (i : Fin n) : 0 ≤ k i := by
  let v : EuclideanSpace ℝ (Fin (i.1 + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin (i.1 + 1)) ↦ w ⟨0, Nat.succ_pos _⟩) h0
    simp [v] at h1
  have h := (hasLinearGrowthBound_iff f k).mp ha1 i v
  exact nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) h) (norm_pos_iff.mpr hv_ne)

/-- Nonnegativity of `dBar i` implied by `HasDisturbanceBounds d dBar`. -/
theorem disturbanceBound_nonneg {n : ℕ} {d : Fin n → ℝ → ℝ} {dBar : Fin n → ℝ}
    (ha4 : HasDisturbanceBounds d dBar) (i : Fin n) : 0 ≤ dBar i :=
  le_trans (abs_nonneg (d i 0)) ((hasDisturbanceBounds_iff d dBar).mp ha4 i 0 le_rfl)

/-- Nonnegativity of `r0` implied by `HasTrajectoryBounds yd yd' vBar0 r0`. -/
theorem trajectoryDerivBound_nonneg {yd yd' : ℝ → ℝ} {vBar0 r0 : ℝ}
    (ha3 : HasTrajectoryBounds yd yd' vBar0 r0) : 0 ≤ r0 :=
  le_trans (abs_nonneg (yd' 0))
    (((hasTrajectoryBounds_iff yd yd' vBar0 r0).mp ha3).2.2.2.2 0 le_rfl)

/-- Nonnegativity of `feasibilityPhi` and `feasibilityRate` for all $i : \mathrm{Fin}\, n$. -/
theorem feasibilityPhi_and_rate_nonneg {n : ℕ} {k dBar gUpper p q μ vBar c : Fin n → ℝ}
    {vBar0 r0 : ℝ} (hk : ∀ i, 0 ≤ k i) (hd : ∀ i, 0 ≤ dBar i) (hg : ∀ i, 0 ≤ gUpper i)
    (hq0 : ∀ i, 0 < q i) (hq : ∀ i, q i ≤ p i) (hμ : ∀ i, 0 < μ i)
    (hv : ∀ i, 0 < vBar i) (hr0 : 0 ≤ r0) (i : Fin n) :
    0 ≤ feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i ∧
      0 ≤ feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 i := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    let idx : Fin n := ⟨0, hm⟩
    have hφ : 0 ≤ feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 idx := by
      simp only [idx]
      rw [feasibilityPhi_zero]
      have h1 : 0 ≤ k ⟨0, hm⟩ * ‖feasibilityDelta p vBar0 vBar ⟨0, hm⟩‖ :=
        mul_nonneg (hk _) (norm_nonneg _)
      have h2 : 0 ≤ if hm1 : 1 < n then gUpper ⟨0, hm⟩ * p ⟨1, hm1⟩ else 0 := by
        split_ifs with h1'
        · exact mul_nonneg (hg _) (lt_of_lt_of_le (hq0 _) (hq _)).le
        · exact le_rfl
      have h3 : 0 ≤ gUpper ⟨0, hm⟩ * vBar ⟨0, hm⟩ := mul_nonneg (hg _) (hv _).le
      linarith [hd ⟨0, hm⟩]
    have hr : 0 ≤ feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 idx := by
      rw [feasibilityRate_eq]
      have hp_pos : 0 < p idx := lt_of_lt_of_le (hq0 idx) (hq idx)
      have hterm1 : 0 ≤ feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 idx / q idx :=
        div_nonneg hφ (hq0 idx).le
      have hterm2 : 0 ≤ μ idx * (p idx - q idx) / p idx :=
        div_nonneg (mul_nonneg (hμ idx).le (sub_nonneg.mpr (hq idx))) hp_pos.le
      exact mul_nonneg (add_nonneg hterm1 hterm2) (abs_nonneg _)
    exact ⟨hφ, hr⟩
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have ih' := ih hm'
    let idx : Fin n := ⟨m + 1, hm⟩
    have hφ : 0 ≤ feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 idx := by
      simp only [idx]
      rw [feasibilityPhi_succ]
      have h1 : 0 ≤ k ⟨m + 1, hm⟩ * ‖feasibilityDelta p vBar0 vBar ⟨m + 1, hm⟩‖ :=
        mul_nonneg (hk _) (norm_nonneg _)
      have h2 : 0 ≤ if hm1 : m + 2 < n then gUpper ⟨m + 1, hm⟩ * p ⟨m + 2, hm1⟩ else 0 := by
        split_ifs with hm2
        · exact mul_nonneg (hg _) (lt_of_lt_of_le (hq0 _) (hq _)).le
        · exact le_rfl
      have h3 : 0 ≤ gUpper ⟨m + 1, hm⟩ * vBar ⟨m + 1, hm⟩ := mul_nonneg (hg _) (hv _).le
      have hrprev : 0 ≤ feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 ⟨m, hm'⟩ :=
        ih'.2
      linarith [hd ⟨m + 1, hm⟩]
    have hr : 0 ≤ feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 idx := by
      rw [feasibilityRate_eq]
      have hp_pos : 0 < p idx := lt_of_lt_of_le (hq0 idx) (hq idx)
      have hterm1 : 0 ≤ feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 idx / q idx :=
        div_nonneg hφ (hq0 idx).le
      have hterm2 : 0 ≤ μ idx * (p idx - q idx) / p idx :=
        div_nonneg (mul_nonneg (hμ idx).le (sub_nonneg.mpr (hq idx))) hp_pos.le
      exact mul_nonneg (add_nonneg hterm1 hterm2) (abs_nonneg _)
    exact ⟨hφ, hr⟩

/-! ### Lemma 2: Signal bounds from $\theta_i(t) \in \bar{\mathbb{X}}$ -/

/-- Lemma 2: For any $t^* > 0$, if $\theta_i(t) \in (-1, 1)$ for all
$(t, i) \in [0, t^*) \times \mathrm{Fin}\, n$, then for all
$(t, i) \in [0, t^*) \times \mathrm{Fin}\, n$:
1. $|z_i(t)| < \psi_i(t)$,
2. $|\xi_i(t)| < \psi_i(t) + \bar{v}_{i-1}$, and
3. $|f_i(\bar{\xi}_i(t))| \le k_i \|\delta_i\|$. -/
theorem lemma2_bounds {n : ℕ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ}
    {k p q μ vBar c : Fin n → ℝ} {yd yd' : ℝ → ℝ} {vBar0 r0 : ℝ}
    {ξ : ℝ → Fin n → ℝ} {tStar : ℝ}
    (ha1 : HasLinearGrowthBound f k) (ha3 : HasTrajectoryBounds yd yd' vBar0 r0)
    (hq0 : ∀ i : Fin n, 0 < q i) (hq : ∀ i : Fin n, q i ≤ p i)
    (hμ : ∀ i : Fin n, 0 < μ i) (hv : ∀ i : Fin n, 0 < vBar i)
    (hθ : ∀ t ∈ Set.Ico 0 tStar, ∀ i : Fin n,
      auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) ∈
        openUnitInterval) :
    ∀ t ∈ Set.Ico 0 tStar, ∀ i : Fin n,
      |backstepError p q μ vBar c yd ξ i t| < perfFun (p i) (q i) (μ i) t ∧
        |ξ t i| < perfFun (p i) (q i) (μ i) t +
          (if _h : i.1 = 0 then vBar0
           else vBar ⟨i.1 - 1, by omega⟩) ∧
        |f i (prefixVec (ξ t) i)| ≤ k i * ‖feasibilityDelta p vBar0 vBar i‖ := by
  intro t ht i
  have hz : ∀ j : Fin n, |backstepError p q μ vBar c yd ξ j t| < perfFun (p j) (q j) (μ j) t :=
    fun j ↦ abs_lt_of_auxError_mem (perfFun_pos (hq0 j) (hq j) (hμ j) ht.1) (hθ t ht j)
  have hξ : ∀ j : Fin n, |ξ t j| < perfFun (p j) (q j) (μ j) t +
      (if _h : j.1 = 0 then vBar0
       else vBar ⟨j.1 - 1, by omega⟩) := by
    intro j
    rcases j with ⟨m, hm⟩
    cases m with
    | zero =>
      simp only [↓reduceDIte]
      rw [state_eq_backstepError_add_yd p q μ vBar c yd ξ hm t]
      calc
        |backstepError p q μ vBar c yd ξ ⟨0, hm⟩ t + yd t| ≤
            |backstepError p q μ vBar c yd ξ ⟨0, hm⟩ t| + |yd t| := abs_add_le _ _
        _ < perfFun (p ⟨0, hm⟩) (q ⟨0, hm⟩) (μ ⟨0, hm⟩) t + vBar0 :=
          add_lt_add_of_lt_of_le (hz ⟨0, hm⟩)
            (((hasTrajectoryBounds_iff yd yd' vBar0 r0).mp ha3).2.2.2.1 t ht.1)
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      rw [state_succ_eq_backstepError_add_virtualInput p q μ vBar c yd ξ m hm t]
      have hu : |virtualInput p q μ vBar c yd ξ ⟨m, Nat.lt_of_succ_lt hm⟩ t| <
          vBar ⟨m, Nat.lt_of_succ_lt hm⟩ := by
        rw [virtualInput_eq]
        exact abs_approxFreeCtrl_lt (hv _)
      calc
        |backstepError p q μ vBar c yd ξ ⟨m + 1, hm⟩ t +
            virtualInput p q μ vBar c yd ξ ⟨m, Nat.lt_of_succ_lt hm⟩ t| ≤
            |backstepError p q μ vBar c yd ξ ⟨m + 1, hm⟩ t| +
              |virtualInput p q μ vBar c yd ξ ⟨m, Nat.lt_of_succ_lt hm⟩ t| := abs_add_le _ _
        _ < perfFun (p ⟨m + 1, hm⟩) (q ⟨m + 1, hm⟩) (μ ⟨m + 1, hm⟩) t +
              vBar ⟨m, Nat.lt_of_succ_lt hm⟩ :=
          add_lt_add (hz ⟨m + 1, hm⟩) hu
  have hnorm : ‖prefixVec (ξ t) i‖ ≤ ‖feasibilityDelta p vBar0 vBar i‖ := by
    refine norm_le_norm_of_abs_le _ _ fun j ↦ ?_
    let idx : Fin n := ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩
    have hξj := (hξ idx).le
    have hψj := (perfFun_mem_Icc (hq idx) (hμ idx) ht.1).2
    rcases j with ⟨jm, hjm⟩
    cases jm with
    | zero =>
      simp only [prefixVec_apply, Fin.zero_eta, feasibilityDelta_zero, Fin.val_zero, idx,
        ↓reduceDIte] at hξj ⊢
      linarith
    | succ jm =>
      simp only [prefixVec_apply, feasibilityDelta_succ, idx, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceDIte, Nat.add_sub_cancel] at hξj ⊢
      linarith
  have hf : |f i (prefixVec (ξ t) i)| ≤ k i * ‖feasibilityDelta p vBar0 vBar i‖ :=
    le_trans ((hasLinearGrowthBound_iff f k).mp ha1 i (prefixVec (ξ t) i))
      (mul_le_mul_of_nonneg_left hnorm (linearGrowthBound_nonneg ha1 i))
  exact ⟨hz i, hξ i, hf⟩

/-! ### Lemma 3: Recursive derivative bounds $|\dot{\upsilon}_i| \le r_i$ -/

/-- Lemma 3: For any $t^* > 0$, if $\theta_i(t) \in (-1, 1)$ for all
$(t, i) \in [0, t^*) \times \mathrm{Fin}\, n$, then for all
$(t, i) \in [0, t^*) \times \mathrm{Fin}\, n$:
- $|\dot{z}_i(t)| \le \varphi_i$, and
- $|\dot{\upsilon}_i(t)| \le r_i$. -/
theorem lemma3_virtualInputDeriv_bound {n : ℕ}
    {f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ}
    {d : Fin n → ℝ → ℝ} {k dBar gLower gUpper p q μ vBar c : Fin n → ℝ}
    {yd yd' : ℝ → ℝ} {vBar0 r0 : ℝ}
    {ξ : ℝ → Fin n → ℝ} {tStar : ℝ}
    (ha1 : HasLinearGrowthBound f k) (ha2 : HasGainBounds g gLower gUpper)
    (ha3 : HasTrajectoryBounds yd yd' vBar0 r0) (ha4 : HasDisturbanceBounds d dBar)
    (hq0 : ∀ i : Fin n, 0 < q i) (hq : ∀ i : Fin n, q i ≤ p i)
    (hμ : ∀ i : Fin n, 0 < μ i) (hv : ∀ i : Fin n, 0 < vBar i)
    (hc : ∀ i : Fin n, 0 < c i)
    (hθ : ∀ t ∈ Set.Ico 0 tStar, ∀ i : Fin n,
      auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) ∈
        openUnitInterval) :
    ∀ t ∈ Set.Ico 0 tStar, ∀ i : Fin n,
      |backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t| ≤
          feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i ∧
        |virtualInputDeriv f g d p q μ vBar c yd yd' ξ i t| ≤
          feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 i := by
  have hlem2 := lemma2_bounds ha1 ha3 hq0 hq hμ hv hθ
  have hstep : ∀ (t : ℝ) (ht : t ∈ Set.Ico 0 tStar) (i : Fin n),
      |backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t| ≤
        feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i →
      |virtualInputDeriv f g d p q μ vBar c yd yd' ξ i t| ≤
        feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 i := by
    intro t ht i hdz
    have hψ_pos : 0 < perfFun (p i) (q i) (μ i) t := perfFun_pos (hq0 i) (hq i) (hμ i) ht.1
    have hψ_ge : q i ≤ perfFun (p i) (q i) (μ i) t := (perfFun_mem_Icc (hq i) (hμ i) ht.1).1
    have hp_pos : 0 < p i := lt_of_lt_of_le (hq0 i) (hq i)
    have hθ_abs :
        |auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t)| ≤ 1 :=
      (mem_openUnitInterval_iff.mp (hθ t ht i)).le
    have hlog := deriv_perfFun_div_perfFun_mem_Icc (hq0 i) (hq i) (hμ i) ht.1
    have hlog_abs : |deriv (perfFun (p i) (q i) (μ i)) t / perfFun (p i) (q i) (μ i) t| ≤
        μ i * (p i - q i) / p i := by
      rw [abs_of_nonpos hlog.2]
      have hneg : -(μ i * (q i - p i) / p i) = μ i * (p i - q i) / p i := by ring
      linarith [hlog.1]
    have hterm1 : |backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t /
        perfFun (p i) (q i) (μ i) t| ≤
        feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i / q i := by
      rw [abs_div, abs_of_pos hψ_pos]
      exact div_le_div₀ (le_trans (abs_nonneg _) hdz) hdz (hq0 i) hψ_ge
    have hterm2 : |auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
        deriv (perfFun (p i) (q i) (μ i)) t / perfFun (p i) (q i) (μ i) t| ≤
        μ i * (p i - q i) / p i := by
      have heq : auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
          deriv (perfFun (p i) (q i) (μ i)) t / perfFun (p i) (q i) (μ i) t =
          auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
            (deriv (perfFun (p i) (q i) (μ i)) t / perfFun (p i) (q i) (μ i) t) := by ring
      rw [heq, abs_mul]
      calc
        |auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t)| *
            |deriv (perfFun (p i) (q i) (μ i)) t / perfFun (p i) (q i) (μ i) t| ≤
            1 * (μ i * (p i - q i) / p i) :=
          mul_le_mul hθ_abs hlog_abs (abs_nonneg _) zero_le_one
        _ = μ i * (p i - q i) / p i := one_mul _
    have hdθ : |(backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t -
        auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
          deriv (perfFun (p i) (q i) (μ i)) t) / perfFun (p i) (q i) (μ i) t| ≤
        feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i / q i +
          μ i * (p i - q i) / p i := by
      have hsplit : (backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t -
          auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
            deriv (perfFun (p i) (q i) (μ i)) t) / perfFun (p i) (q i) (μ i) t =
          backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t / perfFun (p i) (q i) (μ i) t -
            auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
              deriv (perfFun (p i) (q i) (μ i)) t / perfFun (p i) (q i) (μ i) t := by ring
      rw [hsplit]
      exact le_trans (abs_sub _ _) (add_le_add hterm1 hterm2)
    rw [virtualInputDeriv_eq f g d p q μ vBar c yd yd' ξ i t hψ_pos.ne', abs_mul,
      feasibilityRate_eq, mul_comm]
    exact mul_le_mul hdθ (abs_ctrlGain_le_abs_phiLower (hv i) (hc i) (hθ t ht i))
      (abs_nonneg _) (le_trans (abs_nonneg _) hdθ)
  have hg_abs : ∀ (j : Fin n) (v : EuclideanSpace ℝ (Fin (j.1 + 1))), |g j v| ≤ gUpper j := by
    intro j v
    rcases (hasGainBounds_iff g gLower gUpper).mp ha2 j v with ⟨hgl, hglv, hguv⟩
    rw [abs_of_nonneg (le_trans hgl hglv)]
    exact hguv
  intro t ht i
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    let idx : Fin n := ⟨0, hm⟩
    have hf0 := (hlem2 t ht idx).2.2
    have hg0 := hg_abs idx (prefixVec (ξ t) idx)
    have hu0 : |virtualInput p q μ vBar c yd ξ idx t| ≤ vBar idx := by
      rw [virtualInput_eq]
      exact (abs_approxFreeCtrl_lt (hv idx)).le
    have hd0 := (hasDisturbanceBounds_iff d dBar).mp ha4 idx t ht.1
    have hyd0 := ((hasTrajectoryBounds_iff yd yd' vBar0 r0).mp ha3).2.2.2.2 t ht.1
    have hdz : |backstepErrorDeriv f g d p q μ vBar c yd yd' ξ idx t| ≤
        feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 idx := by
      by_cases h1 : 1 < n
      · rw [backstepErrorDeriv_of_lt f g d p q μ vBar c yd yd' ξ 0 h1 t,
          feasibilityPhi_zero_of_one_lt k dBar gUpper p q μ vBar c vBar0 r0 h1]
        simp only [↓reduceIte]
        have hz1 : |backstepError p q μ vBar c yd ξ ⟨1, h1⟩ t| ≤ p ⟨1, h1⟩ :=
          le_trans (hlem2 t ht ⟨1, h1⟩).1.le (perfFun_mem_Icc (hq ⟨1, h1⟩) (hμ ⟨1, h1⟩) ht.1).2
        have hgz : |g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨1, h1⟩ t| ≤
            gUpper idx * p ⟨1, h1⟩ := by
          rw [abs_mul]
          exact mul_le_mul hg0 hz1 (abs_nonneg _) (le_trans (abs_nonneg _) hg0)
        have hgu : |g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t| ≤
            gUpper idx * vBar idx := by
          rw [abs_mul]
          exact mul_le_mul hg0 hu0 (abs_nonneg _) (le_trans (abs_nonneg _) hg0)
        calc
          |f idx (prefixVec (ξ t) idx) +
              g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨1, h1⟩ t +
              g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t +
              d idx t - yd' t| ≤
              |f idx (prefixVec (ξ t) idx)| +
                |g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨1, h1⟩ t| +
                |g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t| +
                |d idx t| + |yd' t| := by
            linarith [abs_sub (f idx (prefixVec (ξ t) idx) +
              g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨1, h1⟩ t +
              g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t + d idx t) (yd' t),
              abs_add_le (f idx (prefixVec (ξ t) idx) +
                g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨1, h1⟩ t +
                g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t) (d idx t),
              abs_add_le (f idx (prefixVec (ξ t) idx) +
                g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨1, h1⟩ t)
                (g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t),
              abs_add_le (f idx (prefixVec (ξ t) idx))
                (g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨1, h1⟩ t)]
          _ ≤ k idx * ‖feasibilityDelta p vBar0 vBar idx‖ + dBar idx +
                gUpper idx * p ⟨1, h1⟩ + gUpper idx * vBar idx + r0 := by linarith
      · have hn1 : n = 1 := by omega
        rw [backstepErrorDeriv_last f g d p q μ vBar c yd yd' ξ 0 hm h1 t,
          feasibilityPhi_zero_of_eq_one k dBar gUpper p q μ vBar c vBar0 r0 hn1]
        simp only [↓reduceIte]
        have hgu : |g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t| ≤
            gUpper idx * vBar idx := by
          rw [abs_mul]
          exact mul_le_mul hg0 hu0 (abs_nonneg _) (le_trans (abs_nonneg _) hg0)
        calc
          |f idx (prefixVec (ξ t) idx) +
              g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t +
              d idx t - yd' t| ≤
              |f idx (prefixVec (ξ t) idx)| +
                |g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t| +
                |d idx t| + |yd' t| := by
            linarith [abs_sub (f idx (prefixVec (ξ t) idx) +
              g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t + d idx t) (yd' t),
              abs_add_le (f idx (prefixVec (ξ t) idx) +
                g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t) (d idx t),
              abs_add_le (f idx (prefixVec (ξ t) idx))
                (g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t)]
          _ ≤ k idx * ‖feasibilityDelta p vBar0 vBar idx‖ + dBar idx +
                gUpper idx * vBar idx + r0 := by linarith
    exact ⟨hdz, hstep t ht idx hdz⟩
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have ih' := ih hm'
    let idx : Fin n := ⟨m + 1, hm⟩
    have hfm := (hlem2 t ht idx).2.2
    have hgm := hg_abs idx (prefixVec (ξ t) idx)
    have hum : |virtualInput p q μ vBar c yd ξ idx t| ≤ vBar idx := by
      rw [virtualInput_eq]
      exact (abs_approxFreeCtrl_lt (hv idx)).le
    have hdm := (hasDisturbanceBounds_iff d dBar).mp ha4 idx t ht.1
    have hdz : |backstepErrorDeriv f g d p q μ vBar c yd yd' ξ idx t| ≤
        feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 idx := by
      by_cases hm2 : m + 2 < n
      · rw [backstepErrorDeriv_of_lt f g d p q μ vBar c yd yd' ξ (m + 1) hm2 t,
          feasibilityPhi_succ_of_lt k dBar gUpper p q μ vBar c vBar0 r0 m hm2]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hz2 : |backstepError p q μ vBar c yd ξ ⟨m + 2, hm2⟩ t| ≤ p ⟨m + 2, hm2⟩ :=
          le_trans (hlem2 t ht ⟨m + 2, hm2⟩).1.le
            (perfFun_mem_Icc (hq ⟨m + 2, hm2⟩) (hμ ⟨m + 2, hm2⟩) ht.1).2
        have hgz : |g idx (prefixVec (ξ t) idx) *
            backstepError p q μ vBar c yd ξ ⟨m + 2, hm2⟩ t| ≤ gUpper idx * p ⟨m + 2, hm2⟩ := by
          rw [abs_mul]
          exact mul_le_mul hgm hz2 (abs_nonneg _) (le_trans (abs_nonneg _) hgm)
        have hgu : |g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t| ≤
            gUpper idx * vBar idx := by
          rw [abs_mul]
          exact mul_le_mul hgm hum (abs_nonneg _) (le_trans (abs_nonneg _) hgm)
        calc
          |f idx (prefixVec (ξ t) idx) +
              g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨m + 2, hm2⟩ t +
              g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t +
              d idx t - virtualInputDeriv f g d p q μ vBar c yd yd' ξ ⟨m, hm'⟩ t| ≤
              |f idx (prefixVec (ξ t) idx)| +
                |g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨m + 2, hm2⟩ t| +
                |g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t| +
                |d idx t| + |virtualInputDeriv f g d p q μ vBar c yd yd' ξ ⟨m, hm'⟩ t| := by
            linarith [abs_sub (f idx (prefixVec (ξ t) idx) +
              g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨m + 2, hm2⟩ t +
              g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t + d idx t)
              (virtualInputDeriv f g d p q μ vBar c yd yd' ξ ⟨m, hm'⟩ t),
              abs_add_le (f idx (prefixVec (ξ t) idx) +
                g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨m + 2, hm2⟩ t +
                g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t) (d idx t),
              abs_add_le (f idx (prefixVec (ξ t) idx) +
                g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨m + 2, hm2⟩ t)
                (g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t),
              abs_add_le (f idx (prefixVec (ξ t) idx))
                (g idx (prefixVec (ξ t) idx) * backstepError p q μ vBar c yd ξ ⟨m + 2, hm2⟩ t)]
          _ ≤ k idx * ‖feasibilityDelta p vBar0 vBar idx‖ + dBar idx +
                gUpper idx * p ⟨m + 2, hm2⟩ + gUpper idx * vBar idx +
                feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 ⟨m, hm'⟩ := by
            linarith [ih'.2]
      · rw [backstepErrorDeriv_last f g d p q μ vBar c yd yd' ξ (m + 1) hm hm2 t,
          feasibilityPhi_succ_of_eq k dBar gUpper p q μ vBar c vBar0 r0 m hm hm2]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hgu : |g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t| ≤
            gUpper idx * vBar idx := by
          rw [abs_mul]
          exact mul_le_mul hgm hum (abs_nonneg _) (le_trans (abs_nonneg _) hgm)
        calc
          |f idx (prefixVec (ξ t) idx) +
              g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t +
              d idx t - virtualInputDeriv f g d p q μ vBar c yd yd' ξ ⟨m, hm'⟩ t| ≤
              |f idx (prefixVec (ξ t) idx)| +
                |g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t| +
                |d idx t| + |virtualInputDeriv f g d p q μ vBar c yd yd' ξ ⟨m, hm'⟩ t| := by
            linarith [abs_sub (f idx (prefixVec (ξ t) idx) +
              g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t + d idx t)
              (virtualInputDeriv f g d p q μ vBar c yd yd' ξ ⟨m, hm'⟩ t),
              abs_add_le (f idx (prefixVec (ξ t) idx) +
                g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t) (d idx t),
              abs_add_le (f idx (prefixVec (ξ t) idx))
                (g idx (prefixVec (ξ t) idx) * virtualInput p q μ vBar c yd ξ idx t)]
          _ ≤ k idx * ‖feasibilityDelta p vBar0 vBar idx‖ + dBar idx +
                gUpper idx * vBar idx +
                feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 ⟨m, hm'⟩ := by
            linarith [ih'.2]
    exact ⟨hdz, hstep t ht idx hdz⟩

/-! ### Lemma 1: Boundedness of all closed-loop signals on $[0, t^*)$ -/

/-- Lemma 1: For any $t^* > 0$, if $\theta_i(t) \in (-1, 1)$ for all
$(t, i) \in [0, t^*) \times \mathrm{Fin}\, n$, then all closed-loop signals
$\upsilon_i, z_i, \xi_i, f_i(\bar{\xi}_i), g_i(\bar{\xi}_i)$,
$\dot{z}_i, \dot{\theta}_i, \dot{\upsilon}_i$
are uniformly bounded on $[0, t^*) \times \mathrm{Fin}\, n$ (hence lie in $\mathcal{L}^\infty$). -/
theorem lemma1_signal_bounds {n : ℕ}
    {f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ}
    {d : Fin n → ℝ → ℝ} {k dBar gLower gUpper p q μ vBar c : Fin n → ℝ}
    {yd yd' : ℝ → ℝ} {vBar0 r0 : ℝ}
    {ξ : ℝ → Fin n → ℝ} {tStar : ℝ}
    (ha1 : HasLinearGrowthBound f k) (ha2 : HasGainBounds g gLower gUpper)
    (ha3 : HasTrajectoryBounds yd yd' vBar0 r0) (ha4 : HasDisturbanceBounds d dBar)
    (hq0 : ∀ i : Fin n, 0 < q i) (hq : ∀ i : Fin n, q i ≤ p i)
    (hμ : ∀ i : Fin n, 0 < μ i) (hv : ∀ i : Fin n, 0 < vBar i)
    (hc : ∀ i : Fin n, 0 < c i)
    (hθ : ∀ t ∈ Set.Ico 0 tStar, ∀ i : Fin n,
      auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) ∈
        openUnitInterval) :
    ∀ t ∈ Set.Ico 0 tStar, ∀ i : Fin n,
      |virtualInput p q μ vBar c yd ξ i t| < vBar i ∧
        |backstepError p q μ vBar c yd ξ i t| < p i ∧
        |ξ t i| < p i +
          (if _h : i.1 = 0 then vBar0
           else vBar ⟨i.1 - 1, by omega⟩) ∧
        |f i (prefixVec (ξ t) i)| ≤ k i * ‖feasibilityDelta p vBar0 vBar i‖ ∧
        |g i (prefixVec (ξ t) i)| ≤ gUpper i ∧
        |backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t| ≤
          feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i ∧
        |(backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t -
            auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
              deriv (perfFun (p i) (q i) (μ i)) t) / perfFun (p i) (q i) (μ i) t| ≤
          feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i / q i +
            μ i * (p i - q i) / p i ∧
        |virtualInputDeriv f g d p q μ vBar c yd yd' ξ i t| ≤
          feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 i := by
  have hlem2 := lemma2_bounds ha1 ha3 hq0 hq hμ hv hθ
  have hlem3 := lemma3_virtualInputDeriv_bound ha1 ha2 ha3 ha4 hq0 hq hμ hv hc hθ
  intro t ht i
  have hψ := perfFun_mem_Icc (hq i) (hμ i) ht.1
  have hψ_pos : 0 < perfFun (p i) (q i) (μ i) t := lt_of_lt_of_le (hq0 i) hψ.1
  have hp_pos : 0 < p i := lt_of_lt_of_le (hq0 i) (hq i)
  have hu : |virtualInput p q μ vBar c yd ξ i t| < vBar i := by
    rw [virtualInput_eq]
    exact abs_approxFreeCtrl_lt (hv i)
  have hz : |backstepError p q μ vBar c yd ξ i t| < p i :=
    lt_of_lt_of_le (hlem2 t ht i).1 hψ.2
  have hξ : |ξ t i| < p i +
      (if h : i.1 = 0 then vBar0
       else vBar ⟨i.1 - 1, by omega⟩) := by
    linarith [(hlem2 t ht i).2.1, hψ.2]
  have hg : |g i (prefixVec (ξ t) i)| ≤ gUpper i := by
    rcases (hasGainBounds_iff g gLower gUpper).mp ha2 i (prefixVec (ξ t) i) with ⟨hgl, hglv, hguv⟩
    rw [abs_of_nonneg (le_trans hgl hglv)]
    exact hguv
  have hdθ : |(backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t -
      auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
        deriv (perfFun (p i) (q i) (μ i)) t) / perfFun (p i) (q i) (μ i) t| ≤
      feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i / q i +
        μ i * (p i - q i) / p i := by
    have hsplit : (backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t -
        auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
          deriv (perfFun (p i) (q i) (μ i)) t) / perfFun (p i) (q i) (μ i) t =
        backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t / perfFun (p i) (q i) (μ i) t -
          auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
            (deriv (perfFun (p i) (q i) (μ i)) t / perfFun (p i) (q i) (μ i) t) := by ring
    rw [hsplit]
    have h1 : |backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t /
        perfFun (p i) (q i) (μ i) t| ≤
        feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i / q i := by
      rw [abs_div, abs_of_pos hψ_pos]
      exact div_le_div₀ (le_trans (abs_nonneg _) (hlem3 t ht i).1) (hlem3 t ht i).1 (hq0 i) hψ.1
    have hlog := deriv_perfFun_div_perfFun_mem_Icc (hq0 i) (hq i) (hμ i) ht.1
    have hlog_abs : |deriv (perfFun (p i) (q i) (μ i)) t / perfFun (p i) (q i) (μ i) t| ≤
        μ i * (p i - q i) / p i := by
      rw [abs_of_nonpos hlog.2]
      have hneg : -(μ i * (q i - p i) / p i) = μ i * (p i - q i) / p i := by ring
      linarith [hlog.1]
    have hθ_abs :
        |auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t)| ≤ 1 :=
      (mem_openUnitInterval_iff.mp (hθ t ht i)).le
    have h2 : |auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
        (deriv (perfFun (p i) (q i) (μ i)) t / perfFun (p i) (q i) (μ i) t)| ≤
        μ i * (p i - q i) / p i := by
      rw [abs_mul]
      calc
        |auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t)| *
            |deriv (perfFun (p i) (q i) (μ i)) t / perfFun (p i) (q i) (μ i) t| ≤
            1 * (μ i * (p i - q i) / p i) :=
          mul_le_mul hθ_abs hlog_abs (abs_nonneg _) zero_le_one
        _ = μ i * (p i - q i) / p i := one_mul _
    exact le_trans (abs_sub _ _) (add_le_add h1 h2)
  exact ⟨hu, hz, hξ, (hlem2 t ht i).2.2, hg, (hlem3 t ht i).1, hdθ, (hlem3 t ht i).2⟩

/-! ### Lemmas 4 and 5: Transgression inequalities -/

/-- Lemma 4: If $z(t) < \psi(t)$ on $[0, t_1)$ ($t_1 > 0$) and $z$
transgresses its upper bound at $t_1$ ($z(t_1) = \psi(t_1)$), then:
1. At $t_1$, $\dot{z}(t_1) \ge \dot{\psi}(t_1) \ge \mu(q - p)$,
2. For every $\delta > 0$, there exists $\tau \in (\max(0, t_1 - \delta), t_1)$ with
   $\dot{z}(\tau) > \mu(q - p)$, and
3. Whenever $\dot{z}$ is bounded above on $(0, t_1)$,
   $\limsup_{t \uparrow t_1} \dot{z}(t) \ge \mu(q - p)$ (`\eqref{infproof1}`). -/
theorem lemma4_upper_transgression {z z' : ℝ → ℝ} {p q μ t1 : ℝ}
    (ht1 : 0 < t1) (hq : q ≤ p) (hμ : 0 < μ)
    (hz_deriv : ∀ t ∈ Set.Icc 0 t1, HasDerivWithinAt z (z' t) (Set.Ici 0) t)
    (hz_lt : ∀ t ∈ Set.Ico 0 t1, z t < perfFun p q μ t)
    (hz_eq : z t1 = perfFun p q μ t1) :
    μ * (q - p) ≤ z' t1 ∧
      (∀ δ : ℝ, 0 < δ → ∃ τ ∈ Set.Ioo (max 0 (t1 - δ)) t1, μ * (q - p) < z' τ) ∧
      ((∃ C : ℝ, ∀ t ∈ Set.Ioo 0 t1, z' t ≤ C) → μ * (q - p) ≤ limsup z' (𝓝[<] t1)) := by
  let diff : ℝ → ℝ := fun t ↦ z t - perfFun p q μ t
  let diff' : ℝ → ℝ := fun t ↦ z' t - deriv (perfFun p q μ) t
  have hz_deriv_at : ∀ t ∈ Set.Ioc 0 t1, HasDerivAt z (z' t) t :=
    fun t ht ↦ (hz_deriv t ⟨ht.1.le, ht.2⟩).hasDerivAt (Ici_mem_nhds ht.1)
  have hdiff_deriv_at : ∀ t ∈ Set.Ioc 0 t1, HasDerivAt diff (diff' t) t := by
    intro t ht
    have hψd := hasDerivAt_perfFun p q μ t
    rw [← deriv_perfFun_eq] at hψd
    exact (hz_deriv_at t ht).sub hψd
  have hz_cont_Icc : ContinuousOn z (Set.Icc 0 t1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact (hz_deriv 0 ⟨le_rfl, ht1.le⟩).continuousWithinAt.mono Set.Icc_subset_Ici_self
    · exact (hz_deriv_at t ⟨ht_pos, ht.2⟩).continuousAt.continuousWithinAt
  have hdiff_cont_Icc : ContinuousOn diff (Set.Icc 0 t1) :=
    hz_cont_Icc.sub fun t _ ↦ (hasDerivAt_perfFun p q μ t).continuousAt.continuousWithinAt
  have hdiff_t1 : diff t1 = 0 := sub_eq_zero.mpr hz_eq
  have hdiff_neg : ∀ t ∈ Set.Ico 0 t1, diff t < 0 := fun t ht ↦ sub_neg.mpr (hz_lt t ht)
  have hdψ_t1 : μ * (q - p) ≤ deriv (perfFun p q μ) t1 :=
    (deriv_perfFun_mem_Icc hq hμ ht1.le).1
  have hpart1 : μ * (q - p) ≤ z' t1 := by
    have ht1_mem : t1 ∈ Set.Ioc 0 t1 := ⟨ht1, le_rfl⟩
    have hlim : Tendsto (slope diff t1) (𝓝[<] t1) (𝓝 (diff' t1)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hdiff_deriv_at t1 ht1_mem)).mono_left
        (nhdsWithin_mono t1 fun _ (hx : _ < t1) ↦ ne_of_lt hx)
    have hev : ∀ᶠ t in 𝓝[<] t1, 0 ≤ slope diff t1 t := by
      have hopen : Set.Ioo 0 t1 ∈ 𝓝[<] t1 := Ioo_mem_nhdsLT ht1
      filter_upwards [hopen] with t ht
      rw [slope_def_field]
      have hd1 : diff t - diff t1 < 0 := by
        rw [hdiff_t1, sub_zero]
        exact hdiff_neg t ⟨ht.1.le, ht.2⟩
      have hd2 : t - t1 < 0 := sub_neg.mpr ht.2
      exact (div_pos_of_neg_of_neg hd1 hd2).le
    have hnonneg : 0 ≤ diff' t1 := ge_of_tendsto hlim hev
    dsimp only [diff'] at hnonneg
    linarith
  have hpart2 : ∀ δ : ℝ, 0 < δ → ∃ τ ∈ Set.Ioo (max 0 (t1 - δ)) t1, μ * (q - p) < z' τ := by
    intro δ hδ
    set a := max 0 (t1 - δ)
    have ha0 : 0 ≤ a := le_max_left 0 (t1 - δ)
    have hat1 : a < t1 := max_lt ht1 (sub_lt_self t1 hδ)
    have hcont : ContinuousOn diff (Set.Icc a t1) :=
      hdiff_cont_Icc.mono (Set.Icc_subset_Icc_left ha0)
    have hd_open : ∀ t ∈ Set.Ioo a t1, HasDerivAt diff (diff' t) t :=
      fun t ht ↦ hdiff_deriv_at t ⟨lt_of_le_of_lt ha0 ht.1, ht.2.le⟩
    obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope diff diff' hat1 hcont hd_open
    have hda : diff a < 0 := hdiff_neg a ⟨ha0, hat1⟩
    have hnum : 0 < diff t1 - diff a := by linarith [hdiff_t1]
    have hden : 0 < t1 - a := sub_pos.mpr hat1
    have hpos : 0 < diff' τ := by
      rw [hslope]
      exact div_pos hnum hden
    have hdψ_τ : μ * (q - p) ≤ deriv (perfFun p q μ) τ :=
      (deriv_perfFun_mem_Icc hq hμ (le_trans ha0 hτ.1.le)).1
    dsimp only [diff'] at hpos
    exact ⟨τ, hτ, by linarith⟩
  have hpart3 : (∃ C : ℝ, ∀ t ∈ Set.Ioo 0 t1, z' t ≤ C) → μ * (q - p) ≤ limsup z' (𝓝[<] t1) := by
    rintro ⟨C, hC⟩
    refine le_limsup_of_frequently_le ?_ ?_
    · rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
      obtain ⟨τ, hτ, hτ_gt⟩ := hpart2 δ hδ
      have hmem : τ ∈ U := by
        refine hsub ⟨?_, hτ.2⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2), neg_sub]
        have hlt : t1 - δ < τ := (max_lt_iff.mp hτ.1).2
        linarith
      exact ⟨τ, hmem, hτ_gt.le⟩
    · refine ⟨C, Filter.eventually_map.mpr ?_⟩
      filter_upwards [Ioo_mem_nhdsLT ht1] with t ht
      exact hC t ht
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Lemma 5: If $-\psi(t) < z(t)$ on $[0, t_1)$ ($t_1 > 0$) and $z$
transgresses its lower bound at $t_1$ ($z(t_1) = -\psi(t_1)$), then:
1. At $t_1$, $\dot{z}(t_1) \le -\dot{\psi}(t_1) \le -\mu(q - p)$,
2. For every $\delta > 0$, there exists $\tau \in (\max(0, t_1 - \delta), t_1)$ with
   $\dot{z}(\tau) < -\mu(q - p)$, and
3. Whenever $\dot{z}$ is bounded below on $(0, t_1)$,
   $\liminf_{t \uparrow t_1} \dot{z}(t) \le -\mu(q - p)$ (`\eqref{supproof1}`). -/
theorem lemma5_lower_transgression {z z' : ℝ → ℝ} {p q μ t1 : ℝ}
    (ht1 : 0 < t1) (hq : q ≤ p) (hμ : 0 < μ)
    (hz_deriv : ∀ t ∈ Set.Icc 0 t1, HasDerivWithinAt z (z' t) (Set.Ici 0) t)
    (hz_gt : ∀ t ∈ Set.Ico 0 t1, -perfFun p q μ t < z t)
    (hz_eq : z t1 = -perfFun p q μ t1) :
    z' t1 ≤ -(μ * (q - p)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ τ ∈ Set.Ioo (max 0 (t1 - δ)) t1, z' τ < -(μ * (q - p))) ∧
      ((∃ C : ℝ, ∀ t ∈ Set.Ioo 0 t1, C ≤ z' t) → liminf z' (𝓝[<] t1) ≤ -(μ * (q - p))) := by
  let sumf : ℝ → ℝ := fun t ↦ z t + perfFun p q μ t
  let sumf' : ℝ → ℝ := fun t ↦ z' t + deriv (perfFun p q μ) t
  have hz_deriv_at : ∀ t ∈ Set.Ioc 0 t1, HasDerivAt z (z' t) t :=
    fun t ht ↦ (hz_deriv t ⟨ht.1.le, ht.2⟩).hasDerivAt (Ici_mem_nhds ht.1)
  have hsum_deriv_at : ∀ t ∈ Set.Ioc 0 t1, HasDerivAt sumf (sumf' t) t := by
    intro t ht
    have hψd := hasDerivAt_perfFun p q μ t
    rw [← deriv_perfFun_eq] at hψd
    exact (hz_deriv_at t ht).add hψd
  have hz_cont_Icc : ContinuousOn z (Set.Icc 0 t1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact (hz_deriv 0 ⟨le_rfl, ht1.le⟩).continuousWithinAt.mono Set.Icc_subset_Ici_self
    · exact (hz_deriv_at t ⟨ht_pos, ht.2⟩).continuousAt.continuousWithinAt
  have hsum_cont_Icc : ContinuousOn sumf (Set.Icc 0 t1) :=
    hz_cont_Icc.add fun t _ ↦ (hasDerivAt_perfFun p q μ t).continuousAt.continuousWithinAt
  have hsum_t1 : sumf t1 = 0 := add_eq_zero_iff_eq_neg.mpr hz_eq
  have hsum_pos : ∀ t ∈ Set.Ico 0 t1, 0 < sumf t := fun t ht ↦ neg_lt_iff_pos_add.mp (hz_gt t ht)
  have hdψ_t1 : μ * (q - p) ≤ deriv (perfFun p q μ) t1 :=
    (deriv_perfFun_mem_Icc hq hμ ht1.le).1
  have hpart1 : z' t1 ≤ -(μ * (q - p)) := by
    have ht1_mem : t1 ∈ Set.Ioc 0 t1 := ⟨ht1, le_rfl⟩
    have hlim : Tendsto (slope sumf t1) (𝓝[<] t1) (𝓝 (sumf' t1)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hsum_deriv_at t1 ht1_mem)).mono_left
        (nhdsWithin_mono t1 fun _ (hx : _ < t1) ↦ ne_of_lt hx)
    have hev : ∀ᶠ t in 𝓝[<] t1, slope sumf t1 t ≤ 0 := by
      have hopen : Set.Ioo 0 t1 ∈ 𝓝[<] t1 := Ioo_mem_nhdsLT ht1
      filter_upwards [hopen] with t ht
      rw [slope_def_field]
      have hd1 : 0 < sumf t - sumf t1 := by rw [hsum_t1, sub_zero]; exact hsum_pos t ⟨ht.1.le, ht.2⟩
      have hd2 : t - t1 < 0 := sub_neg.mpr ht.2
      exact (div_neg_of_pos_of_neg hd1 hd2).le
    have hnonpos : sumf' t1 ≤ 0 := le_of_tendsto hlim hev
    dsimp only [sumf'] at hnonpos
    linarith
  have hpart2 : ∀ δ : ℝ, 0 < δ → ∃ τ ∈ Set.Ioo (max 0 (t1 - δ)) t1, z' τ < -(μ * (q - p)) := by
    intro δ hδ
    set a := max 0 (t1 - δ)
    have ha0 : 0 ≤ a := le_max_left 0 (t1 - δ)
    have hat1 : a < t1 := max_lt ht1 (sub_lt_self t1 hδ)
    have hcont : ContinuousOn sumf (Set.Icc a t1) :=
      hsum_cont_Icc.mono (Set.Icc_subset_Icc_left ha0)
    have hd_open : ∀ t ∈ Set.Ioo a t1, HasDerivAt sumf (sumf' t) t :=
      fun t ht ↦ hsum_deriv_at t ⟨lt_of_le_of_lt ha0 ht.1, ht.2.le⟩
    obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope sumf sumf' hat1 hcont hd_open
    have hda : 0 < sumf a := hsum_pos a ⟨ha0, hat1⟩
    have hnum : sumf t1 - sumf a < 0 := by linarith [hsum_t1]
    have hden : 0 < t1 - a := sub_pos.mpr hat1
    have hneg : sumf' τ < 0 := by
      rw [hslope]
      exact div_neg_of_neg_of_pos hnum hden
    have hdψ_τ : μ * (q - p) ≤ deriv (perfFun p q μ) τ :=
      (deriv_perfFun_mem_Icc hq hμ (le_trans ha0 hτ.1.le)).1
    dsimp only [sumf'] at hneg
    exact ⟨τ, hτ, by linarith⟩
  have hpart3 : (∃ C : ℝ, ∀ t ∈ Set.Ioo 0 t1, C ≤ z' t) → liminf z' (𝓝[<] t1) ≤ -(μ * (q - p)) := by
    rintro ⟨C, hC⟩
    refine liminf_le_of_frequently_le ?_ ?_
    · rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
      obtain ⟨τ, hτ, hτ_lt⟩ := hpart2 δ hδ
      have hmem : τ ∈ U := by
        refine hsub ⟨?_, hτ.2⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2), neg_sub]
        have hlt : t1 - δ < τ := (max_lt_iff.mp hτ.1).2
        linarith
      exact ⟨τ, hmem, hτ_lt.le⟩
    · refine ⟨C, Filter.eventually_map.mpr ?_⟩
      filter_upwards [Ioo_mem_nhdsLT ht1] with t ht
      exact hC t ht
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### Theorem 1: Prescribed performance and input constraint satisfaction -/

/-- Theorem 1: Consider the pure-feedback nonlinear system `\eqref{sys1}`
satisfying Assumptions 1–4 (`\label{a1}`–`\label{a4}`), with virtual controls and actual control
input `\eqref{vi}`. If the design parameters satisfy the recursive feasibility condition
`\eqref{cond}` and initial condition `\eqref{trivcond}` ($|z_i(0)| < \psi_i(0) = p_i$), then
for all $t \ge 0$:
1. The tracking error satisfies $|z_1(t)| < \psi_1(t)$,
2. The control input satisfies $|\upsilon(t)| < \bar{\upsilon}$,
3. Every backstep error satisfies $|z_i(t)| < \psi_i(t)$, and
4. All closed-loop signals $\upsilon_i, z_i, \xi_i, f_i(\bar{\xi}_i), g_i(\bar{\xi}_i)$,
   $\dot{z}_i, \dot{\theta}_i, \dot{\upsilon}_i$ remain uniformly bounded on
   $[0, \infty) \times \mathrm{Fin}\, n$. -/
theorem theorem1_pic_tracking {n : ℕ} (hn : 0 < n)
    {f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ}
    {d : Fin n → ℝ → ℝ} {k dBar gLower gUpper p q μ vBar c : Fin n → ℝ}
    {yd yd' : ℝ → ℝ} {vBar0 r0 : ℝ}
    {ξ : ℝ → Fin n → ℝ}
    (ha1 : HasLinearGrowthBound f k) (ha2 : HasGainBounds g gLower gUpper)
    (ha3 : HasTrajectoryBounds yd yd' vBar0 r0) (ha4 : HasDisturbanceBounds d dBar)
    (hq0 : ∀ i : Fin n, 0 < q i) (hq : ∀ i : Fin n, q i ≤ p i)
    (hμ : ∀ i : Fin n, 0 < μ i) (hv : ∀ i : Fin n, 0 < vBar i)
    (hc : ∀ i : Fin n, 0 < c i)
    (hfeas : IsFeasibleDesign k dBar gLower gUpper p q μ vBar c vBar0 r0)
    (hinit : IsInitiallyWithinBounds p q μ vBar c yd ξ)
    (hsol : IsPureFeedbackSolution f g d
      (virtualInput p q μ vBar c yd ξ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ξ) :
    (∀ t : ℝ, 0 ≤ t →
      |backstepError p q μ vBar c yd ξ ⟨0, hn⟩ t| <
        perfFun (p ⟨0, hn⟩) (q ⟨0, hn⟩) (μ ⟨0, hn⟩) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      |virtualInput p q μ vBar c yd ξ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ t| <
        vBar ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ i : Fin n,
      |backstepError p q μ vBar c yd ξ i t| < perfFun (p i) (q i) (μ i) t) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ i : Fin n,
      |virtualInput p q μ vBar c yd ξ i t| < vBar i ∧
        |backstepError p q μ vBar c yd ξ i t| < p i ∧
        |ξ t i| < p i +
          (if _h : i.1 = 0 then vBar0
           else vBar ⟨i.1 - 1, by omega⟩) ∧
        |f i (prefixVec (ξ t) i)| ≤ k i * ‖feasibilityDelta p vBar0 vBar i‖ ∧
        |g i (prefixVec (ξ t) i)| ≤ gUpper i ∧
        |backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t| ≤
          feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i ∧
        |(backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t -
            auxError (backstepError p q μ vBar c yd ξ i t) (perfFun (p i) (q i) (μ i) t) *
              deriv (perfFun (p i) (q i) (μ i)) t) / perfFun (p i) (q i) (μ i) t| ≤
          feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 i / q i +
            μ i * (p i - q i) / p i ∧
        |virtualInputDeriv f g d p q μ vBar c yd yd' ξ i t| ≤
          feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0 i) := by
  let z : Fin n → ℝ → ℝ := fun i t ↦ backstepError p q μ vBar c yd ξ i t
  let ψ : Fin n → ℝ → ℝ := fun i t ↦ perfFun (p i) (q i) (μ i) t
  let u : Fin n → ℝ → ℝ := fun i t ↦ virtualInput p q μ vBar c yd ξ i t
  let z' : Fin n → ℝ → ℝ := fun i t ↦ backstepErrorDeriv f g d p q μ vBar c yd yd' ξ i t
  let u' : Fin n → ℝ → ℝ := fun i t ↦ virtualInputDeriv f g d p q μ vBar c yd yd' ξ i t
  have hsol' : ∀ h0 : 0 < n, IsPureFeedbackSolution f g d
      (virtualInput p q μ vBar c yd ξ ⟨n - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩) ξ :=
    fun _ ↦ hsol
  have hyd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt yd (yd' t) (Set.Ici 0) t :=
    ((hasTrajectoryBounds_iff yd yd' vBar0 r0).mp ha3).2.2.1
  have hc_ne : ∀ i : Fin n, c i ≠ 0 := fun i ↦ (hc i).ne'
  have hderiv_of_θ : ∀ (t : ℝ), 0 ≤ t → ∀ i : Fin n,
      (∀ j : Fin n, j.1 ≤ i.1 → auxError (z j t) (ψ j t) ∈ openUnitInterval) →
      HasDerivWithinAt (z i) (z' i t) (Set.Ici 0) t ∧
        HasDerivWithinAt (u i) (u' i t) (Set.Ici 0) t :=
    fun t ht i hθ ↦ hasDerivWithinAt_backstepError_and_virtualInput
      f g d p q μ vBar c yd yd' ξ hsol' hyd hq0 hq hμ hc_ne t ht i hθ
  have hcont_ψ : ∀ (t : ℝ) (i : Fin n), ContinuousAt (ψ i) t :=
    fun t i ↦ (hasDerivAt_perfFun (p i) (q i) (μ i) t).continuousAt
  have h_all_z : ∀ (t : ℝ), 0 ≤ t → ∀ i : Fin n, |z i t| < ψ i t := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ i : Fin n, ψ i t ≤ |z i t|}
    have hS_ne : S.Nonempty := by
      rcases hnot with ⟨t, ht, i, hi⟩
      exact ⟨t, ht, i, hi⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
    set t1 : ℝ := sInf S
    have ht1_nonneg : 0 ≤ t1 := le_csInf hS_ne fun _ ht ↦ ht.1
    have h_before : ∀ t ∈ Set.Ico 0 t1, ∀ i : Fin n, |z i t| < ψ i t := by
      intro t ht i
      by_contra hge
      push Not at hge
      have htS : t ∈ S := ⟨ht.1, i, hge⟩
      exact not_le_of_gt ht.2 (csInf_le hS_bdd htS)
    have hθ_0 : ∀ i : Fin n, auxError (z i 0) (ψ i 0) ∈ openUnitInterval :=
      fun i ↦ auxError_mem_of_abs_lt ((isInitiallyWithinBounds_iff p q μ vBar c yd ξ).mp hinit i)
    have ht1_pos : 0 < t1 := by
      have hev0 : ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, ∀ i : Fin n, |z i t| < ψ i t := by
        refine eventually_all.mpr fun i ↦ ?_
        have hci : ContinuousWithinAt (fun t ↦ |z i t| - ψ i t) (Set.Ici 0) 0 :=
          (hderiv_of_θ 0 le_rfl i (fun j _ ↦ hθ_0 j)).1.continuousWithinAt.abs.sub
            (hcont_ψ 0 i).continuousWithinAt
        have h0i : |z i 0| - ψ i 0 < 0 :=
          sub_neg.mpr ((isInitiallyWithinBounds_iff p q μ vBar c yd ξ).mp hinit i)
        filter_upwards [hci.eventually (Iio_mem_nhds h0i)] with t ht
        exact sub_neg.mp ht
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev0
      have hδ_le : δ ≤ t1 := by
        refine le_csInf hS_ne fun t ht ↦ ?_
        by_contra hlt
        push Not at hlt
        have hmem : t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ici 0 := by
          refine ⟨?_, ht.1⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact hlt
        rcases ht.2 with ⟨i, hi⟩
        exact not_lt_of_ge hi (hball hmem i)
      exact lt_of_lt_of_le hδ hδ_le
    have hθ_before : ∀ t ∈ Set.Ico 0 t1, ∀ i : Fin n,
        auxError (z i t) (ψ i t) ∈ openUnitInterval :=
      fun t ht i ↦ auxError_mem_of_abs_lt (h_before t ht i)
    have hderiv_before : ∀ t ∈ Set.Ico 0 t1, ∀ i : Fin n,
        HasDerivWithinAt (z i) (z' i t) (Set.Ici 0) t ∧
          HasDerivWithinAt (u i) (u' i t) (Set.Ici 0) t :=
      fun t ht i ↦ hderiv_of_θ t ht.1 i (fun j _ ↦ hθ_before t ht j)
    have hlem2 := lemma2_bounds ha1 ha3 hq0 hq hμ hv hθ_before
    have hlem3 := lemma3_virtualInputDeriv_bound ha1 ha2 ha3 ha4 hq0 hq hμ hv hc hθ_before
    have h_at_t1 : ∀ (m : ℕ) (hm : m < n),
        ContinuousAt (z ⟨m, hm⟩) t1 ∧ |z ⟨m, hm⟩ t1| < ψ ⟨m, hm⟩ t1 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        let m0 : Fin n := ⟨m, hm⟩
        have hcont_m0 : ContinuousAt (z m0) t1 := by
          cases m with
          | zero =>
            have hξ0 :=
              (((isPureFeedbackSolution_def _ _ _ _ _).mp hsol m0 t1 ht1_nonneg).hasDerivAt
                (Ici_mem_nhds ht1_pos)).continuousAt
            have heq_fn : z m0 = fun s ↦ ξ s m0 - yd s := by
              ext s; exact backstepError_zero p q μ vBar c yd ξ hm s
            rw [heq_fn]
            exact hξ0.sub ((hyd t1 ht1_nonneg).hasDerivAt (Ici_mem_nhds ht1_pos)).continuousAt
          | succ m' =>
            have hm' : m' < n := Nat.lt_of_succ_lt hm
            have hθ_prev :
                ∀ j : Fin n, j.1 ≤ m' → auxError (z j t1) (ψ j t1) ∈ openUnitInterval :=
              fun j hj ↦ auxError_mem_of_abs_lt
                (ih j.1 (Nat.lt_succ_of_le hj) j.2).2
            have hu_prev :=
              ((hderiv_of_θ t1 ht1_nonneg ⟨m', hm'⟩ hθ_prev).2.hasDerivAt
                (Ici_mem_nhds ht1_pos)).continuousAt
            have hξs :=
              (((isPureFeedbackSolution_def _ _ _ _ _).mp hsol m0 t1 ht1_nonneg).hasDerivAt
                (Ici_mem_nhds ht1_pos)).continuousAt
            have heq_fn : z m0 = fun s ↦ ξ s m0 - u ⟨m', hm'⟩ s := by
              ext s; exact backstepError_succ p q μ vBar c yd ξ m' hm s
            rw [heq_fn]
            exact hξs.sub hu_prev
        have hm0_le : |z m0 t1| ≤ ψ m0 t1 := by
          have hlim : Tendsto (fun t ↦ |z m0 t| - ψ m0 t) (𝓝[<] t1)
              (𝓝 (|z m0 t1| - ψ m0 t1)) :=
            (hcont_m0.abs.sub (hcont_ψ t1 m0)).tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ t in 𝓝[<] t1, |z m0 t| - ψ m0 t ≤ 0 := by
            filter_upwards [Ioo_mem_nhdsLT ht1_pos] with t ht
            exact sub_nonpos.mpr (h_before t ⟨ht.1.le, ht.2⟩ m0).le
          exact sub_nonpos.mp (le_of_tendsto hlim hev)
        have hm0_lt : |z m0 t1| < ψ m0 t1 := by
          by_contra hm0_not_lt
          have hm0_eq : |z m0 t1| = ψ m0 t1 := le_antisymm hm0_le (le_of_not_gt hm0_not_lt)
          have hψ_m0_pos : 0 < ψ m0 t1 := perfFun_pos (hq0 m0) (hq m0) (hμ m0) ht1_nonneg
          have hfeas_m0 :=
            (isFeasibleDesign_iff k dBar gLower gUpper p q μ vBar c vBar0 r0).mp hfeas m0
          have hz_upper_bound : ∀ t ∈ Set.Ico 0 t1,
              z' m0 t ≤ (feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 m0 -
                gUpper m0 * vBar m0) + g m0 (prefixVec (ξ t) m0) * u m0 t := by
            intro t ht
            have hf_le : f m0 (prefixVec (ξ t) m0) ≤
                k m0 * ‖feasibilityDelta p vBar0 vBar m0‖ :=
              le_trans (le_abs_self _) (hlem2 t ht m0).2.2
            have hd_le : d m0 t ≤ dBar m0 :=
              le_trans (le_abs_self _) ((hasDisturbanceBounds_iff d dBar).mp ha4 m0 t ht.1)
            by_cases hsucc : m + 1 < n
            · have hz_next : z ⟨m + 1, hsucc⟩ t ≤ p ⟨m + 1, hsucc⟩ :=
                le_trans (le_abs_self _)
                  (le_trans (hlem2 t ht ⟨m + 1, hsucc⟩).1.le
                    (perfFun_mem_Icc (hq ⟨m + 1, hsucc⟩) (hμ ⟨m + 1, hsucc⟩) ht.1).2)
              have hp_next_pos : 0 < p ⟨m + 1, hsucc⟩ :=
                lt_of_lt_of_le (hq0 ⟨m + 1, hsucc⟩) (hq ⟨m + 1, hsucc⟩)
              rcases (hasGainBounds_iff g gLower gUpper).mp ha2 m0 (prefixVec (ξ t) m0) with
                ⟨hgl, hglv, hguv⟩
              have hg_nonneg : 0 ≤ g m0 (prefixVec (ξ t) m0) := le_trans hgl hglv
              have hgz_le : g m0 (prefixVec (ξ t) m0) * z ⟨m + 1, hsucc⟩ t ≤
                  gUpper m0 * p ⟨m + 1, hsucc⟩ :=
                le_trans (mul_le_mul_of_nonneg_left hz_next hg_nonneg)
                  (mul_le_mul_of_nonneg_right hguv hp_next_pos.le)
              cases m with
              | zero =>
                have hyd_le : -yd' t ≤ r0 := le_trans (neg_le_abs _)
                  (((hasTrajectoryBounds_iff yd yd' vBar0 r0).mp ha3).2.2.2.2 t ht.1)
                have hdz := backstepErrorDeriv_of_lt f g d p q μ vBar c yd yd' ξ 0 hsucc t
                have hφ := feasibilityPhi_zero_of_one_lt k dBar gUpper p q μ vBar c vBar0 r0 hsucc
                simp only [zero_add, ↓reduceIte] at hdz
                dsimp only [z', u, m0] at hdz hφ hf_le hd_le hgz_le ⊢
                linarith
              | succ m' =>
                have hu'_le : -u' ⟨m', Nat.lt_of_succ_lt hm⟩ t ≤
                    feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0
                      ⟨m', Nat.lt_of_succ_lt hm⟩ :=
                  le_trans (neg_le_abs _) (hlem3 t ht ⟨m', Nat.lt_of_succ_lt hm⟩).2
                have hdz := backstepErrorDeriv_of_lt f g d p q μ vBar c yd yd' ξ (m' + 1) hsucc t
                have hφ := feasibilityPhi_succ_of_lt k dBar gUpper p q μ vBar c vBar0 r0 m' hsucc
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel] at hdz
                dsimp only [z', u, u', m0] at hdz hφ hf_le hd_le hgz_le hu'_le ⊢
                linarith
            · cases m with
              | zero =>
                have hyd_le : -yd' t ≤ r0 := le_trans (neg_le_abs _)
                  (((hasTrajectoryBounds_iff yd yd' vBar0 r0).mp ha3).2.2.2.2 t ht.1)
                have hdz := backstepErrorDeriv_last f g d p q μ vBar c yd yd' ξ 0 hm hsucc t
                have hφ := feasibilityPhi_zero_of_eq_one k dBar gUpper p q μ vBar c vBar0 r0
                  (by omega)
                simp only [↓reduceIte] at hdz
                dsimp only [z', u, m0] at hdz hφ hf_le hd_le ⊢
                linarith
              | succ m' =>
                have hu'_le : -u' ⟨m', Nat.lt_of_succ_lt hm⟩ t ≤
                    feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0
                      ⟨m', Nat.lt_of_succ_lt hm⟩ :=
                  le_trans (neg_le_abs _) (hlem3 t ht ⟨m', Nat.lt_of_succ_lt hm⟩).2
                have hdz := backstepErrorDeriv_last f g d p q μ vBar c yd yd' ξ (m' + 1) hm hsucc t
                have hφ := feasibilityPhi_succ_of_eq k dBar gUpper p q μ vBar c vBar0 r0 m' hm hsucc
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel] at hdz
                dsimp only [z', u, u', m0] at hdz hφ hf_le hd_le hu'_le ⊢
                linarith
          have hz_lower_bound : ∀ t ∈ Set.Ico 0 t1,
              -(feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 m0 -
                gUpper m0 * vBar m0) + g m0 (prefixVec (ξ t) m0) * u m0 t ≤ z' m0 t := by
            intro t ht
            have hf_ge : -(k m0 * ‖feasibilityDelta p vBar0 vBar m0‖) ≤
                f m0 (prefixVec (ξ t) m0) :=
              neg_le_of_abs_le (hlem2 t ht m0).2.2
            have hd_ge : -dBar m0 ≤ d m0 t :=
              neg_le_of_abs_le ((hasDisturbanceBounds_iff d dBar).mp ha4 m0 t ht.1)
            by_cases hsucc : m + 1 < n
            · have hz_next : -p ⟨m + 1, hsucc⟩ ≤ z ⟨m + 1, hsucc⟩ t :=
                neg_le_of_abs_le
                  (le_trans (hlem2 t ht ⟨m + 1, hsucc⟩).1.le
                    (perfFun_mem_Icc (hq ⟨m + 1, hsucc⟩) (hμ ⟨m + 1, hsucc⟩) ht.1).2)
              have hp_next_pos : 0 < p ⟨m + 1, hsucc⟩ :=
                lt_of_lt_of_le (hq0 ⟨m + 1, hsucc⟩) (hq ⟨m + 1, hsucc⟩)
              rcases (hasGainBounds_iff g gLower gUpper).mp ha2 m0 (prefixVec (ξ t) m0) with
                ⟨hgl, hglv, hguv⟩
              have hg_nonneg : 0 ≤ g m0 (prefixVec (ξ t) m0) := le_trans hgl hglv
              have hgz_ge : -(gUpper m0 * p ⟨m + 1, hsucc⟩) ≤
                  g m0 (prefixVec (ξ t) m0) * z ⟨m + 1, hsucc⟩ t := by
                calc
                  -(gUpper m0 * p ⟨m + 1, hsucc⟩) = gUpper m0 * (-p ⟨m + 1, hsucc⟩) := by ring
                  _ ≤ g m0 (prefixVec (ξ t) m0) * (-p ⟨m + 1, hsucc⟩) :=
                    mul_le_mul_of_nonpos_right hguv (neg_nonpos.mpr hp_next_pos.le)
                  _ ≤ g m0 (prefixVec (ξ t) m0) * z ⟨m + 1, hsucc⟩ t :=
                    mul_le_mul_of_nonneg_left hz_next hg_nonneg
              cases m with
              | zero =>
                have hyd_ge : -r0 ≤ -yd' t := neg_le_neg (le_trans (le_abs_self _)
                  (((hasTrajectoryBounds_iff yd yd' vBar0 r0).mp ha3).2.2.2.2 t ht.1))
                have hdz := backstepErrorDeriv_of_lt f g d p q μ vBar c yd yd' ξ 0 hsucc t
                have hφ := feasibilityPhi_zero_of_one_lt k dBar gUpper p q μ vBar c vBar0 r0 hsucc
                simp only [zero_add, ↓reduceIte] at hdz
                dsimp only [z', u, m0] at hdz hφ hf_ge hd_ge hgz_ge ⊢
                linarith
              | succ m' =>
                have hu'_ge :
                    -feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0
                      ⟨m', Nat.lt_of_succ_lt hm⟩ ≤
                      -u' ⟨m', Nat.lt_of_succ_lt hm⟩ t :=
                  neg_le_neg (le_trans (le_abs_self _) (hlem3 t ht ⟨m', Nat.lt_of_succ_lt hm⟩).2)
                have hdz := backstepErrorDeriv_of_lt f g d p q μ vBar c yd yd' ξ (m' + 1) hsucc t
                have hφ := feasibilityPhi_succ_of_lt k dBar gUpper p q μ vBar c vBar0 r0 m' hsucc
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel] at hdz
                dsimp only [z', u, u', m0] at hdz hφ hf_ge hd_ge hgz_ge hu'_ge ⊢
                linarith
            · cases m with
              | zero =>
                have hyd_ge : -r0 ≤ -yd' t := neg_le_neg (le_trans (le_abs_self _)
                  (((hasTrajectoryBounds_iff yd yd' vBar0 r0).mp ha3).2.2.2.2 t ht.1))
                have hdz := backstepErrorDeriv_last f g d p q μ vBar c yd yd' ξ 0 hm hsucc t
                have hφ := feasibilityPhi_zero_of_eq_one k dBar gUpper p q μ vBar c vBar0 r0
                  (by omega)
                simp only [↓reduceIte] at hdz
                dsimp only [z', u, m0] at hdz hφ hf_ge hd_ge ⊢
                linarith
              | succ m' =>
                have hu'_ge :
                    -feasibilityRate k dBar gUpper p q μ vBar c vBar0 r0
                      ⟨m', Nat.lt_of_succ_lt hm⟩ ≤
                      -u' ⟨m', Nat.lt_of_succ_lt hm⟩ t :=
                  neg_le_neg (le_trans (le_abs_self _) (hlem3 t ht ⟨m', Nat.lt_of_succ_lt hm⟩).2)
                have hdz := backstepErrorDeriv_last f g d p q μ vBar c yd yd' ξ (m' + 1) hm hsucc t
                have hφ := feasibilityPhi_succ_of_eq k dBar gUpper p q μ vBar c vBar0 r0 m' hm hsucc
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel] at hdz
                dsimp only [z', u, u', m0] at hdz hφ hf_ge hd_ge hu'_ge ⊢
                linarith
          have hderiv_z_t1 : HasDerivAt (z m0) (z' m0 t1) t1 := by
            cases m with
            | zero =>
              have hsub :=
                (((isPureFeedbackSolution_def _ _ _ _ _).mp hsol m0 t1 ht1_nonneg).hasDerivAt
                  (Ici_mem_nhds ht1_pos)).sub
                  ((hyd t1 ht1_nonneg).hasDerivAt (Ici_mem_nhds ht1_pos))
              have heq_fn : z m0 = fun s ↦ ξ s m0 - yd s := by
                ext s; exact backstepError_zero p q μ vBar c yd ξ hm s
              rw [heq_fn]
              convert hsub using 1
              by_cases h1 : 1 < n
              · rw [show z' m0 t1 = backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨0, hm⟩ t1
                    from rfl,
                  backstepErrorDeriv_of_lt f g d p q μ vBar c yd yd' ξ 0 h1 t1]
                simp only [m0, h1, ↓reduceDIte, ↓reduceIte]
                rw [state_succ_eq_backstepError_add_virtualInput p q μ vBar c yd ξ 0 h1 t1]
                ring
              · have hn1 : n - 1 = 0 := by omega
                have hid : (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n) = ⟨0, hm⟩ := by
                  ext; exact hn1
                rw [show z' m0 t1 = backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨0, hm⟩ t1
                    from rfl,
                  backstepErrorDeriv_last f g d p q μ vBar c yd yd' ξ 0 hm h1 t1]
                simp only [m0, h1, hid, ↓reduceDIte, ↓reduceIte]
            | succ m' =>
              have hm' : m' < n := Nat.lt_of_succ_lt hm
              have hθ_prev :
                  ∀ j : Fin n, j.1 ≤ m' → auxError (z j t1) (ψ j t1) ∈ openUnitInterval :=
                fun j hj ↦ auxError_mem_of_abs_lt
                  (ih j.1 (Nat.lt_succ_of_le hj) j.2).2
              have hsub :=
                (((isPureFeedbackSolution_def _ _ _ _ _).mp hsol m0 t1 ht1_nonneg).hasDerivAt
                  (Ici_mem_nhds ht1_pos)).sub
                  ((hderiv_of_θ t1 ht1_nonneg ⟨m', hm'⟩ hθ_prev).2.hasDerivAt
                    (Ici_mem_nhds ht1_pos))
              have heq_fn : z m0 = fun s ↦ ξ s m0 - u ⟨m', hm'⟩ s := by
                ext s; exact backstepError_succ p q μ vBar c yd ξ m' hm s
              rw [heq_fn]
              convert hsub using 1
              by_cases hm2 : m' + 1 + 1 < n
              · rw [show z' m0 t1 =
                    backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨m' + 1, hm⟩ t1 from rfl,
                  backstepErrorDeriv_of_lt f g d p q μ vBar c yd yd' ξ (m' + 1) hm2 t1]
                simp only [m0, hm2, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  ↓reduceIte, Nat.add_sub_cancel, u']
                rw [state_succ_eq_backstepError_add_virtualInput p q μ vBar c yd ξ (m' + 1) hm2 t1]
                ring
              · have hnm : n - 1 = m' + 1 := by omega
                have hid : (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n) = ⟨m' + 1, hm⟩ := by
                  ext; exact hnm
                rw [show z' m0 t1 =
                    backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨m' + 1, hm⟩ t1 from rfl,
                  backstepErrorDeriv_last f g d p q μ vBar c yd yd' ξ (m' + 1) hm hm2 t1]
                simp only [m0, hm2, hid, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  ↓reduceIte, Nat.add_sub_cancel, u']
          have hderiv_Icc : ∀ t ∈ Set.Icc 0 t1,
            HasDerivWithinAt (z m0) (z' m0 t) (Set.Ici 0) t := by
            intro t ht
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · exact hderiv_z_t1.hasDerivWithinAt
            · exact (hderiv_before t ⟨ht.1, hlt⟩ m0).1
          rcases (abs_eq hψ_m0_pos.le).mp hm0_eq with htop | hbot
          · -- Case 1: upper transgression z m0 t1 = ψ m0 t1
            have hθ_lim : Tendsto (fun t ↦ auxError (z m0 t) (ψ m0 t)) (𝓝[<] t1) (𝓝[<] 1) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
              · simp only [auxError_def]
                have hdiv : Tendsto (fun t ↦ z m0 t / ψ m0 t) (𝓝 t1) (𝓝 (z m0 t1 / ψ m0 t1)) :=
                  hcont_m0.tendsto.div (hcont_ψ t1 m0).tendsto hψ_m0_pos.ne'
                rw [htop, div_self hψ_m0_pos.ne'] at hdiv
                exact hdiv.mono_left nhdsWithin_le_nhds
              · filter_upwards [Ioo_mem_nhdsLT ht1_pos] with t ht
                exact (abs_lt.mp (mem_openUnitInterval_iff.mp (hθ_before t ⟨ht.1.le, ht.2⟩ m0))).2
            have hu_lim : Tendsto (u m0) (𝓝[<] t1) (𝓝 (-vBar m0)) := by
              have hu_eq : u m0 = approxFreeCtrl (vBar m0) (c m0) ∘
                  fun t ↦ auxError (z m0 t) (ψ m0 t) := by
                ext t; exact virtualInput_eq p q μ vBar c yd ξ m0 t
              rw [hu_eq]
              exact (tendsto_approxFreeCtrl_one (hc m0)).comp hθ_lim
            have hrhs_lim : Tendsto
                (fun t ↦ (feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 m0 -
                  gUpper m0 * vBar m0) + gLower m0 * u m0 t)
                (𝓝[<] t1)
                (𝓝 ((feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 m0 -
                  gUpper m0 * vBar m0) + gLower m0 * (-vBar m0))) :=
              tendsto_const_nhds.add (hu_lim.const_mul (gLower m0))
            have hlim_lt : (feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 m0 -
                gUpper m0 * vBar m0) + gLower m0 * (-vBar m0) <
                μ m0 * (q m0 - p m0) := by
              linarith
            have hev_lt : ∀ᶠ t in 𝓝[<] t1, z' m0 t < μ m0 * (q m0 - p m0) := by
              have hev_rhs := hrhs_lim.eventually (Iio_mem_nhds hlim_lt)
              have hev_u : ∀ᶠ t in 𝓝[<] t1, u m0 t < 0 :=
                hu_lim.eventually (Iio_mem_nhds (neg_lt_zero.mpr (hv m0)))
              filter_upwards [Ioo_mem_nhdsLT ht1_pos, hev_rhs, hev_u] with t ht hrhs hu_neg
              have hgl := ((hasGainBounds_iff g gLower gUpper).mp ha2 m0 (prefixVec (ξ t) m0)).2.1
              have hgu_le : g m0 (prefixVec (ξ t) m0) * u m0 t ≤ gLower m0 * u m0 t :=
                mul_le_mul_of_nonpos_right hgl hu_neg.le
              linarith [hz_upper_bound t ⟨ht.1.le, ht.2⟩]
            obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_lt
            have hlem4 := (lemma4_upper_transgression ht1_pos (hq m0) (hμ m0)
              hderiv_Icc (fun t ht ↦ (abs_lt.mp (h_before t ht m0)).2) htop).2.1 δ hδ
            rcases hlem4 with ⟨τ, hτ, hτ_gt⟩
            have hmem : τ ∈ Metric.ball t1 δ ∩ Set.Iio t1 := by
              refine ⟨?_, hτ.2⟩
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2), neg_sub]
              linarith [(max_lt_iff.mp hτ.1).2]
            exact not_lt_of_gt hτ_gt (hball hmem)
          · -- Case 2: lower transgression z m0 t1 = -ψ m0 t1
            have hθ_lim : Tendsto (fun t ↦ auxError (z m0 t) (ψ m0 t)) (𝓝[<] t1) (𝓝[>] (-1)) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
              · simp only [auxError_def]
                have hdiv : Tendsto (fun t ↦ z m0 t / ψ m0 t) (𝓝 t1) (𝓝 (z m0 t1 / ψ m0 t1)) :=
                  hcont_m0.tendsto.div (hcont_ψ t1 m0).tendsto hψ_m0_pos.ne'
                rw [hbot, neg_div, div_self hψ_m0_pos.ne'] at hdiv
                exact hdiv.mono_left nhdsWithin_le_nhds
              · filter_upwards [Ioo_mem_nhdsLT ht1_pos] with t ht
                exact (abs_lt.mp (mem_openUnitInterval_iff.mp (hθ_before t ⟨ht.1.le, ht.2⟩ m0))).1
            have hu_lim : Tendsto (u m0) (𝓝[<] t1) (𝓝 (vBar m0)) := by
              have hu_eq : u m0 = approxFreeCtrl (vBar m0) (c m0) ∘
                  fun t ↦ auxError (z m0 t) (ψ m0 t) := by
                ext t; exact virtualInput_eq p q μ vBar c yd ξ m0 t
              rw [hu_eq]
              exact (tendsto_approxFreeCtrl_neg_one (hc m0)).comp hθ_lim
            have hlhs_lim : Tendsto
                (fun t ↦ -(feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 m0 -
                  gUpper m0 * vBar m0) + gLower m0 * u m0 t)
                (𝓝[<] t1)
                (𝓝 (-(feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 m0 -
                  gUpper m0 * vBar m0) + gLower m0 * vBar m0)) :=
              tendsto_const_nhds.add (hu_lim.const_mul (gLower m0))
            have hlim_gt : -(μ m0 * (q m0 - p m0)) <
                -(feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 m0 -
                  gUpper m0 * vBar m0) + gLower m0 * vBar m0 := by
              linarith
            have hev_gt : ∀ᶠ t in 𝓝[<] t1, -(μ m0 * (q m0 - p m0)) < z' m0 t := by
              have hev_lhs := hlhs_lim.eventually (Ioi_mem_nhds hlim_gt)
              have hev_u : ∀ᶠ t in 𝓝[<] t1, 0 < u m0 t :=
                hu_lim.eventually (Ioi_mem_nhds (hv m0))
              filter_upwards [Ioo_mem_nhdsLT ht1_pos, hev_lhs, hev_u] with t ht hlhs hu_pos
              have hgl := ((hasGainBounds_iff g gLower gUpper).mp ha2 m0 (prefixVec (ξ t) m0)).2.1
              have hgl_le : gLower m0 * u m0 t ≤ g m0 (prefixVec (ξ t) m0) * u m0 t :=
                mul_le_mul_of_nonneg_right hgl hu_pos.le
              linarith [hz_lower_bound t ⟨ht.1.le, ht.2⟩]
            obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_gt
            have hlem5 := (lemma5_lower_transgression ht1_pos (hq m0) (hμ m0)
              hderiv_Icc (fun t ht ↦ (abs_lt.mp (h_before t ht m0)).1) hbot).2.1 δ hδ
            rcases hlem5 with ⟨τ, hτ, hτ_lt⟩
            have hmem : τ ∈ Metric.ball t1 δ ∩ Set.Iio t1 := by
              refine ⟨?_, hτ.2⟩
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2), neg_sub]
              linarith [(max_lt_iff.mp hτ.1).2]
            exact not_lt_of_gt hτ_lt (hball hmem)
        exact ⟨hcont_m0, hm0_lt⟩
    have hev1 : ∀ᶠ t in 𝓝 t1, ∀ i : Fin n, |z i t| < ψ i t := by
      refine eventually_all.mpr fun i ↦ ?_
      have hci : ContinuousAt (fun t ↦ |z i t| - ψ i t) t1 :=
        (h_at_t1 i.1 i.2).1.abs.sub (hcont_ψ t1 i)
      have h1i : |z i t1| - ψ i t1 < 0 := sub_neg.mpr (h_at_t1 i.1 i.2).2
      filter_upwards [hci.eventually (Iio_mem_nhds h1i)] with t ht
      exact sub_neg.mp ht
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev1
    obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t1 hε)
    have ht1_le_s : t1 ≤ s := csInf_le hS_bdd hsS
    have hdist : dist s t1 < ε := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht1_le_s)]
      linarith
    rcases hsS.2 with ⟨i, hi⟩
    exact not_lt_of_ge hi (hball hdist i)
  refine ⟨fun t ht ↦ h_all_z t ht ⟨0, hn⟩, ?_, h_all_z, ?_⟩
  · intro t ht
    rw [virtualInput_eq]
    exact abs_approxFreeCtrl_lt (hv ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
  · intro t ht i
    have hθ_all : ∀ s ∈ Set.Ico 0 (t + 1), ∀ j : Fin n,
        auxError (backstepError p q μ vBar c yd ξ j s) (perfFun (p j) (q j) (μ j) s) ∈
          openUnitInterval :=
      fun s hs j ↦ auxError_mem_of_abs_lt (h_all_z s hs.1 j)
    exact lemma1_signal_bounds ha1 ha2 ha3 ha4 hq0 hq hμ hv hc hθ_all t
      ⟨ht, lt_add_one t⟩ i

/-! ### Viable initial-state set and tracking corollary (`main.tex:105, 125, 159, 606-617`) -/

/-- Viable set of initial states $x_0 = \xi(0) \in \mathbb{R}^n$ (`main.tex:105, 125, 159, 606-617`)
for which the parametrized performance bounds $p_i(x_0) = |z_i(0)| + \Delta_i$ satisfy the
feasibility condition `\eqref{cond}`. -/
def feasibleInitialStateSet {n : ℕ} (k dBar gLower gUpper q μ vBar c : Fin n → ℝ)
    (yd0 vBar0 r0 : ℝ) (Δ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x0 : Fin n → ℝ |
    IsFeasibleDesign k dBar gLower gUpper (parametrizedP vBar c yd0 x0 Δ) q μ vBar c vBar0 r0}

/-- Membership characterization for `feasibleInitialStateSet`. -/
@[simp]
theorem mem_feasibleInitialStateSet_iff {n : ℕ} (k dBar gLower gUpper q μ vBar c : Fin n → ℝ)
    (yd0 vBar0 r0 : ℝ) (Δ x0 : Fin n → ℝ) :
    x0 ∈ feasibleInitialStateSet k dBar gLower gUpper q μ vBar c yd0 vBar0 r0 Δ ↔
      IsFeasibleDesign k dBar gLower gUpper (parametrizedP vBar c yd0 x0 Δ) q μ vBar c vBar0 r0 :=
  Iff.rfl

/-- Corollary of Theorem 1 (`main.tex:105, 125, 159, 606-617`): whenever the initial state
$\xi(0)$ lies in `feasibleInitialStateSet` with transient margins $\Delta_i \ge q_i > 0$,
choosing $p_i = |z_i(0)| + \Delta_i$ yields all four prescribed-performance, input-constraint,
and signal-boundedness guarantees of `theorem1_pic_tracking`. -/
theorem theorem1_of_mem_feasibleInitialStateSet {n : ℕ} (hn : 0 < n)
    {f g : ∀ i : Fin n, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ}
    {d : Fin n → ℝ → ℝ} {k dBar gLower gUpper q μ vBar c Δ : Fin n → ℝ}
    {yd yd' : ℝ → ℝ} {vBar0 r0 : ℝ}
    {ξ : ℝ → Fin n → ℝ}
    (ha1 : HasLinearGrowthBound f k) (ha2 : HasGainBounds g gLower gUpper)
    (ha3 : HasTrajectoryBounds yd yd' vBar0 r0) (ha4 : HasDisturbanceBounds d dBar)
    (hq0 : ∀ i : Fin n, 0 < q i) (hqΔ : ∀ i : Fin n, q i ≤ Δ i)
    (hμ : ∀ i : Fin n, 0 < μ i) (hv : ∀ i : Fin n, 0 < vBar i)
    (hc : ∀ i : Fin n, 0 < c i)
    (hx0 : ξ 0 ∈ feasibleInitialStateSet k dBar gLower gUpper q μ vBar c (yd 0) vBar0 r0 Δ)
    (hsol : IsPureFeedbackSolution f g d
      (virtualInput (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c yd ξ
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ξ) :
    (∀ t : ℝ, 0 ≤ t →
      |backstepError (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c yd ξ ⟨0, hn⟩ t| <
        perfFun (parametrizedP vBar c (yd 0) (ξ 0) Δ ⟨0, hn⟩)
          (q ⟨0, hn⟩) (μ ⟨0, hn⟩) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      |virtualInput (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c yd ξ
          ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ t| <
        vBar ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ i : Fin n,
      |backstepError (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c yd ξ i t| <
        perfFun (parametrizedP vBar c (yd 0) (ξ 0) Δ i) (q i) (μ i) t) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ i : Fin n,
      |virtualInput (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c yd ξ i t| < vBar i ∧
        |backstepError (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c yd ξ i t| <
          parametrizedP vBar c (yd 0) (ξ 0) Δ i ∧
        |ξ t i| < parametrizedP vBar c (yd 0) (ξ 0) Δ i +
          (if _h : i.1 = 0 then vBar0
           else vBar ⟨i.1 - 1, by omega⟩) ∧
        |f i (prefixVec (ξ t) i)| ≤
          k i * ‖feasibilityDelta (parametrizedP vBar c (yd 0) (ξ 0) Δ) vBar0 vBar i‖ ∧
        |g i (prefixVec (ξ t) i)| ≤ gUpper i ∧
        |backstepErrorDeriv f g d (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c yd yd' ξ i t| ≤
          feasibilityPhi k dBar gUpper
            (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c vBar0 r0 i ∧
        |(backstepErrorDeriv f g d (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c yd yd' ξ i t -
            auxError
              (backstepError (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c yd ξ i t)
              (perfFun (parametrizedP vBar c (yd 0) (ξ 0) Δ i) (q i) (μ i) t) *
              deriv (perfFun (parametrizedP vBar c (yd 0) (ξ 0) Δ i) (q i) (μ i)) t) /
            perfFun (parametrizedP vBar c (yd 0) (ξ 0) Δ i) (q i) (μ i) t| ≤
          feasibilityPhi k dBar gUpper
              (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c vBar0 r0 i / q i +
            μ i * (parametrizedP vBar c (yd 0) (ξ 0) Δ i - q i) /
              parametrizedP vBar c (yd 0) (ξ 0) Δ i ∧
        |virtualInputDeriv f g d (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c yd yd' ξ i t| ≤
          feasibilityRate k dBar gUpper
            (parametrizedP vBar c (yd 0) (ξ 0) Δ) q μ vBar c vBar0 r0 i) := by
  have hq : ∀ i : Fin n, q i ≤ parametrizedP vBar c (yd 0) (ξ 0) Δ i :=
    q_le_parametrizedP vBar c (yd 0) (ξ 0) Δ q hqΔ
  have hΔ : ∀ i : Fin n, 0 < Δ i := fun i ↦ lt_of_lt_of_le (hq0 i) (hqΔ i)
  have hinit := isInitiallyWithinBounds_of_parametrizedP q μ vBar c yd (ξ 0) Δ ξ rfl hΔ
  exact theorem1_pic_tracking hn ha1 ha2 ha3 ha4 hq0 hq hμ hv hc
    ((mem_feasibleInitialStateSet_iff k dBar gLower gUpper q μ vBar c (yd 0) vBar0 r0 Δ (ξ 0)).mp
      hx0)
    hinit hsol

end Papers.arxiv_2304_11198
