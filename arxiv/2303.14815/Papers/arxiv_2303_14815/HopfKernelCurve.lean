module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Henrik Nevermann, Claudius Gros,
   "Mapping dynamical systems with distributed time delays to sets of ordinary differential
   equations", arXiv:2303.14815 (v2), https://arxiv.org/abs/2303.14815, DOI:
   https://doi.org/10.1088/1751-8121/acea06. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14815.HopfBifurcation

import Aesop.BuiltinRules
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

/-!
# Finite-$N$ Hopf Curve and Subcritical Stability (`arXiv:2303.14815v2`)

Formalization of the finite-$N$ primary Hopf bifurcation curve ($\theta_N$, $q_N$,
$T_{\mathrm{Hopf}}^{(N)}$) for $0 \le b < a$, relative critical-delay deviation
$\mu(T_{\mathrm{Hopf}})$, exact root and stability theorems for the $(N + 1)$-dimensional
kernel-series ODE approximation, the $b = 0$ specialization used for `\eqref{eq:ikeda}` in
Section 5, and the $N = 3$ benchmark from Section 3.1 of Nevermann and Gros, *Mapping dynamical
systems with distributed time delays to sets of ordinary differential equations*
(`arXiv:2303.14815v2`).

The $N \to \infty$ asymptotics and Section 6 Appendix $1/N$ shift coefficient $k_1$ are proved in
`Papers/arxiv_2303_14815/HopfAsymptotics.lean`.

## Main declarations

- `Papers.arxiv_2303_14815.hopfKernelPhase`, `Papers.arxiv_2303_14815.hopfKernelAngle`,
  `Papers.arxiv_2303_14815.hopfKernelFreq`, `Papers.arxiv_2303_14815.hopfKernelDelay`,
  `Papers.arxiv_2303_14815.hopfRelDeviation`: phase-balance function $g_N(\theta)$, primary
  phase angle $\theta_N \in [\pi / (2 N), \pi / (N + 1)]$, angular frequency $q_N = a
  \sin(N \theta_N) \cos^N(\theta_N)$, critical delay $T_{\mathrm{Hopf}}^{(N)} = N \tan(\theta_N)
  / q_N$, and relative deviation $\mu(T_{\mathrm{Hopf}}) = |T_{\mathrm{Hopf}} -
  T_{\mathrm{Hopf}}^{(N)}| / T_{\mathrm{Hopf}}$.
- `Papers.arxiv_2303_14815.odeCharPolyFun_hopfKernelDelay`,
  `Papers.arxiv_2303_14815.re_neg_of_odeCharPolyFun_eq_zero_of_gt_cos_pow`,
  `Papers.arxiv_2303_14815.re_neg_of_odeCharPolyFun_eq_zero_of_lt_hopfKernelDelay`,
  `Papers.arxiv_2303_14815.hopfKernelDelay_benchmark_three`,
  `Papers.arxiv_2303_14815.hopfKernelDelay_zero_right`,
  `Papers.arxiv_2303_14815.hopfKernelDelay_two_one_zero`: exact purely imaginary root at
  $T_{\mathrm{Hopf}}^{(N)}$, unconditional stability for $b / a > \cos^{N+1}(\pi / (N+1))$,
  subcritical Hurwitz stability for $0 < T < T_{\mathrm{Hopf}}^{(N)}$ ($0 \le b < a$), benchmark
  $T_{\mathrm{Hopf}}^{(3)}(0.4, 0.1) = 30$, and closed-form $b = 0$ curve including
  $T_{\mathrm{Hopf}}^{(2)}(1, 0) = 4$.

## Source correspondence

`paper.tex` (`arXiv:2303.14815v2`):
- `\label{sec:local_regime}` (Section 3.1, lines 612–690): `\eqref{eq:ode_characteristic_eq}`,
  `\eqref{eq:mu_hopf}`.
- `\label{sec:chaotic_diffusion}` (Section 5, lines 1135–1145): $a = 1, b = 0$ specialization for
  `\eqref{eq:ikeda}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_14815

open scoped Topology

/-! ### 5. Finite-$N$ Primary Hopf Curve and Subcritical Stability -/

/-- Phase-balance function $g_N(\theta) = -\cos(N \theta) \cos^N(\theta)$ governing the finite-$N$
primary Hopf curve on $[\pi / (2 N), \pi / (N + 1)]$. -/
noncomputable def hopfKernelPhase (N : ℕ) (θ : ℝ) : ℝ :=
  -Real.cos ((N : ℝ) * θ) * (Real.cos θ) ^ N

theorem hopfKernelPhase_def (N : ℕ) (θ : ℝ) :
    hopfKernelPhase N θ = -Real.cos ((N : ℝ) * θ) * (Real.cos θ) ^ N := by
  rfl

private lemma continuous_hopfKernelPhase (N : ℕ) : Continuous (hopfKernelPhase N) := by
  rw [funext (hopfKernelPhase_def N)]
  fun_prop

private lemma hopfKernelPhase_left {N : ℕ} (hN : 2 ≤ N) :
    hopfKernelPhase N (Real.pi / (2 * (N : ℝ))) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hopfKernelPhase_def]
  have harg : (N : ℝ) * (Real.pi / (2 * (N : ℝ))) = Real.pi / 2 := by
    field_simp [hN0]
  rw [harg, Real.cos_pi_div_two]
  simp

private lemma hopfKernelPhase_right (N : ℕ) :
    hopfKernelPhase N (Real.pi / ((N : ℝ) + 1)) =
      (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) := by
  rw [hopfKernelPhase_def]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have harg : (N : ℝ) * (Real.pi / ((N : ℝ) + 1)) =
      Real.pi - Real.pi / ((N : ℝ) + 1) := by
    field_simp [hN1]
    ring
  rw [harg, Real.cos_pi_sub, neg_neg, pow_succ']

private lemma hasDerivAt_hopfKernelPhase {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    HasDerivAt (hopfKernelPhase N)
      ((N : ℝ) * (Real.cos θ) ^ (N - 1) * Real.sin (((N : ℝ) + 1) * θ)) θ := by
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.cos ((N : ℝ) * t))
      (-((-Real.sin ((N : ℝ) * θ)) * (N : ℝ))) θ := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * t) (N : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (N : ℝ)
    exact ((Real.hasDerivAt_cos ((N : ℝ) * θ)).comp θ hmul).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ (Real.cos t) ^ N)
      ((N : ℝ) * (Real.cos θ) ^ (N - 1) * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).pow N
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  have hpow : (Real.cos θ) ^ N = Real.cos θ * (Real.cos θ) ^ (N - 1) := by
    conv_lhs => rw [← hN1, pow_succ']
  have hsin : Real.sin (((N : ℝ) + 1) * θ) =
      Real.sin ((N : ℝ) * θ) * Real.cos θ + Real.cos ((N : ℝ) * θ) * Real.sin θ := by
    rw [show ((N : ℝ) + 1) * θ = (N : ℝ) * θ + θ by ring, Real.sin_add]
  rw [hsin]
  calc -((-Real.sin ((N : ℝ) * θ)) * (N : ℝ)) * (Real.cos θ) ^ N +
        (-Real.cos ((N : ℝ) * θ)) * ((N : ℝ) * (Real.cos θ) ^ (N - 1) * (-Real.sin θ))
    _ = (N : ℝ) * Real.sin ((N : ℝ) * θ) * (Real.cos θ * (Real.cos θ) ^ (N - 1)) +
          (N : ℝ) * Real.cos ((N : ℝ) * θ) * Real.sin θ * (Real.cos θ) ^ (N - 1) := by
        rw [← hpow]; ring
    _ = (N : ℝ) * (Real.cos θ) ^ (N - 1) *
          (Real.sin ((N : ℝ) * θ) * Real.cos θ + Real.cos ((N : ℝ) * θ) * Real.sin θ) := by
        ring

private lemma strictMonoOn_hopfKernelPhase {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (hopfKernelPhase N)
      (Set.Icc (Real.pi / (2 * (N : ℝ))) (Real.pi / ((N : ℝ) + 1))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun θ : ℝ ↦ (N : ℝ) * (Real.cos θ) ^ (N - 1) * Real.sin (((N : ℝ) + 1) * θ))
    (convex_Icc (Real.pi / (2 * (N : ℝ))) (Real.pi / ((N : ℝ) + 1)))
    (continuous_hopfKernelPhase N).continuousOn ?_ ?_
  · intro θ _
    exact (hasDerivAt_hopfKernelPhase (by omega) θ).hasDerivWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    have hθ_pos : 0 < θ := lt_trans (by positivity) hθ.1
    have hθ_lt_pi2 : θ < Real.pi / 2 := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ N + 1)
      have hdiv : Real.pi / ((N : ℝ) + 1) < Real.pi / 2 :=
        div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
      exact hθ.2.trans hdiv
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_pi2⟩
    have hN1θ_pos : 0 < ((N : ℝ) + 1) * θ := mul_pos hN1_pos hθ_pos
    have hN1θ_lt_pi : ((N : ℝ) + 1) * θ < Real.pi := by
      calc ((N : ℝ) + 1) * θ
        _ < ((N : ℝ) + 1) * (Real.pi / ((N : ℝ) + 1)) := mul_lt_mul_of_pos_left hθ.2 hN1_pos
        _ = Real.pi := mul_div_cancel₀ _ hN1_pos.ne'
    have hsin_pos : 0 < Real.sin (((N : ℝ) + 1) * θ) :=
      Real.sin_pos_of_pos_of_lt_pi hN1θ_pos hN1θ_lt_pi
    positivity

private lemma hopfKernelPhase_exists_unique {N : ℕ} (hN : 2 ≤ N) {a b : ℝ}
    (hb : 0 ≤ b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1)) :
    ∃! θ, θ ∈ Set.Icc (Real.pi / (2 * (N : ℝ))) (Real.pi / ((N : ℝ) + 1)) ∧
      hopfKernelPhase N θ = b / a := by
  have ha : 0 < a := hb.trans_lt hba
  have hle_end : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / ((N : ℝ) + 1) := by
    have h2 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * N)
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h2
  have hmem : b / a ∈ Set.Icc (hopfKernelPhase N (Real.pi / (2 * (N : ℝ))))
      (hopfKernelPhase N (Real.pi / ((N : ℝ) + 1))) := by
    rw [hopfKernelPhase_left hN, hopfKernelPhase_right N]
    exact ⟨div_nonneg hb ha.le, hle⟩
  obtain ⟨θ, hθ_Icc, hθ_eq⟩ := intermediate_value_Icc hle_end
    (continuous_hopfKernelPhase N).continuousOn hmem
  refine ⟨θ, ⟨hθ_Icc, hθ_eq⟩, fun θ' ⟨hθ'_Icc, hθ'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_hopfKernelPhase hN).injOn hθ'_Icc hθ_Icc (hθ'_eq.trans hθ_eq.symm)

/-- Phase angle $\theta_N \in [\pi / (2 N), \pi / (N + 1)]$ solving
$-\cos(N \theta_N) \cos^N(\theta_N) = b / a$ on the primary finite-$N$ Hopf branch when
$N \ge 2$, $0 \le b < a$, and $b / a \le \cos^{N+1}(\pi / (N + 1))$. -/
noncomputable def hopfKernelAngle (N : ℕ) (a b : ℝ) : ℝ :=
  if h : 2 ≤ N ∧ 0 ≤ b ∧ b < a ∧ b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) then
    Classical.choose (hopfKernelPhase_exists_unique h.1 h.2.1 h.2.2.1 h.2.2.2).exists
  else 0

/-- For $N \ge 2$, $0 \le b < a$, and $b / a \le \cos^{N + 1}(\pi / (N + 1))$, the primary phase
angle `hopfKernelAngle N a b` lies in $[\pi / (2 N), \pi / (N + 1)]$. -/
theorem hopfKernelAngle_mem_Icc {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1)) :
    hopfKernelAngle N a b ∈ Set.Icc (Real.pi / (2 * (N : ℝ))) (Real.pi / ((N : ℝ) + 1)) := by
  have h : 2 ≤ N ∧ 0 ≤ b ∧ b < a ∧ b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) :=
    ⟨hN, hb, hba, hle⟩
  dsimp only [hopfKernelAngle]
  split_ifs
  exact (Classical.choose_spec (hopfKernelPhase_exists_unique hN hb hba hle).exists).1

/-- For $N \ge 2$, $0 \le b < a$, and $b / a \le \cos^{N + 1}(\pi / (N + 1))$,
`hopfKernelAngle N a b` solves `hopfKernelPhase N θ = b / a`. -/
theorem hopfKernelPhase_hopfKernelAngle {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1)) :
    hopfKernelPhase N (hopfKernelAngle N a b) = b / a := by
  have h : 2 ≤ N ∧ 0 ≤ b ∧ b < a ∧ b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) :=
    ⟨hN, hb, hba, hle⟩
  dsimp only [hopfKernelAngle]
  split_ifs
  exact (Classical.choose_spec (hopfKernelPhase_exists_unique hN hb hba hle).exists).2

/-- For $N \ge 2$, $0 < b < a$, and $b / a \le \cos^{N + 1}(\pi / (N + 1))$, the primary phase angle
`hopfKernelAngle N a b` lies in $(\pi / (2 N), \pi / (N + 1)]$. -/
theorem hopfKernelAngle_mem_Ioc {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1)) :
    hopfKernelAngle N a b ∈ Set.Ioc (Real.pi / (2 * (N : ℝ))) (Real.pi / ((N : ℝ) + 1)) := by
  have hIcc := hopfKernelAngle_mem_Icc hN hb.le hba hle
  have hphase := hopfKernelPhase_hopfKernelAngle hN hb.le hba hle
  have ha : 0 < a := hb.trans hba
  have hne : hopfKernelAngle N a b ≠ Real.pi / (2 * (N : ℝ)) := by
    intro heq
    rw [heq, hopfKernelPhase_left hN] at hphase
    linarith [div_pos hb ha]
  exact ⟨lt_of_le_of_ne hIcc.1 hne.symm, hIcc.2⟩

/-- Uniqueness characterization of `hopfKernelAngle N a b` as the unique solution of
`hopfKernelPhase N θ = b / a` in $[\pi / (2 N), \pi / (N + 1)]$ when $N \ge 2$, $0 \le b < a$, and
$b / a \le \cos^{N + 1}(\pi / (N + 1))$. -/
theorem hopfKernelAngle_eq_of_eq {N : ℕ} (hN : 2 ≤ N) {a b θ : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1))
    (hmem : θ ∈ Set.Icc (Real.pi / (2 * (N : ℝ))) (Real.pi / ((N : ℝ) + 1)))
    (heq : hopfKernelPhase N θ = b / a) :
    hopfKernelAngle N a b = θ := by
  exact (hopfKernelPhase_exists_unique hN hb hba hle).unique
    ⟨hopfKernelAngle_mem_Icc hN hb hba hle, hopfKernelPhase_hopfKernelAngle hN hb hba hle⟩
    ⟨hmem, heq⟩

/-- Finite-$N$ primary Hopf angular frequency $q_N = a \sin(N \theta_N) \cos^N(\theta_N)$. -/
noncomputable def hopfKernelFreq (N : ℕ) (a b : ℝ) : ℝ :=
  a * Real.sin ((N : ℝ) * hopfKernelAngle N a b) * (Real.cos (hopfKernelAngle N a b)) ^ N

theorem hopfKernelFreq_def (N : ℕ) (a b : ℝ) :
    hopfKernelFreq N a b =
      a * Real.sin ((N : ℝ) * hopfKernelAngle N a b) * (Real.cos (hopfKernelAngle N a b)) ^ N := by
  rfl

/-- Finite-$N$ primary Hopf critical delay $T_{\mathrm{Hopf}}^{(N)} = N \tan(\theta_N) / q_N$. -/
noncomputable def hopfKernelDelay (N : ℕ) (a b : ℝ) : ℝ :=
  (N : ℝ) * Real.tan (hopfKernelAngle N a b) / hopfKernelFreq N a b

theorem hopfKernelDelay_def (N : ℕ) (a b : ℝ) :
    hopfKernelDelay N a b =
      (N : ℝ) * Real.tan (hopfKernelAngle N a b) / hopfKernelFreq N a b := by
  rfl

/-- Relative critical-delay deviation
$\mu(T_{\mathrm{Hopf}}) = |T_{\mathrm{Hopf}} - T_{\mathrm{Hopf}}^{(N)}| / T_{\mathrm{Hopf}}$. -/
noncomputable def hopfRelDeviation (N : ℕ) (a b : ℝ) : ℝ :=
  |hopfCriticalDelay a b - hopfKernelDelay N a b| / hopfCriticalDelay a b

theorem hopfRelDeviation_def (N : ℕ) (a b : ℝ) :
    hopfRelDeviation N a b =
      |hopfCriticalDelay a b - hopfKernelDelay N a b| / hopfCriticalDelay a b := by
  rfl

/-- For $N \ge 2$, $0 \le b < a$, and $b / a \le \cos^{N + 1}(\pi / (N + 1))$, the primary phase
angle satisfies `hopfKernelAngle N a b < π / 2`. -/
theorem hopfKernelAngle_lt_pi_div_two {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1)) :
    hopfKernelAngle N a b < Real.pi / 2 := by
  have hmem := hopfKernelAngle_mem_Icc hN hb hba hle
  have h3 : (3 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ N + 1)
  have hlt : Real.pi / ((N : ℝ) + 1) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  exact lt_of_le_of_lt hmem.2 hlt

/-- For $N \ge 2$, $0 \le b < a$, and $b / a \le \cos^{N + 1}(\pi / (N + 1))$, the primary phase
angle `hopfKernelAngle N a b` is strictly positive. -/
theorem hopfKernelAngle_pos {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1)) :
    0 < hopfKernelAngle N a b := by
  have hmem := hopfKernelAngle_mem_Icc hN hb hba hle
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact lt_of_lt_of_le (by positivity) hmem.1

/-- For $N \ge 2$, $0 < b < a$, and $b / a \le \cos^{N + 1}(\pi / (N + 1))$, the scaled phase angle
$N \theta_N$ lies strictly between $\pi / 2$ and $\pi$. -/
theorem mul_hopfKernelAngle_mem_Ioo {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1)) :
    (N : ℝ) * hopfKernelAngle N a b ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  have hmem := hopfKernelAngle_mem_Ioc hN hb hba hle
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · calc Real.pi / 2
      _ = (N : ℝ) * (Real.pi / (2 * (N : ℝ))) := by field_simp [hN_pos.ne']
      _ < (N : ℝ) * hopfKernelAngle N a b := mul_lt_mul_of_pos_left hmem.1 hN_pos
  · calc (N : ℝ) * hopfKernelAngle N a b
      _ ≤ (N : ℝ) * (Real.pi / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hmem.2 hN_pos.le
      _ < ((N : ℝ) + 1) * (Real.pi / ((N : ℝ) + 1)) := by
          exact mul_lt_mul_of_pos_right (by linarith) (div_pos Real.pi_pos (by positivity))
      _ = Real.pi := mul_div_cancel₀ _ (by positivity)

/-- For $N \ge 2$, $0 \le b < a$, and $b / a \le \cos^{N + 1}(\pi / (N + 1))$, the scaled phase
angle $N \theta_N$ lies in $[\pi / 2, \pi)$. -/
theorem mul_hopfKernelAngle_mem_Ico {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1)) :
    (N : ℝ) * hopfKernelAngle N a b ∈ Set.Ico (Real.pi / 2) Real.pi := by
  have hmem := hopfKernelAngle_mem_Icc hN hb hba hle
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · calc Real.pi / 2
      _ = (N : ℝ) * (Real.pi / (2 * (N : ℝ))) := by field_simp [hN_pos.ne']
      _ ≤ (N : ℝ) * hopfKernelAngle N a b := mul_le_mul_of_nonneg_left hmem.1 hN_pos.le
  · calc (N : ℝ) * hopfKernelAngle N a b
      _ ≤ (N : ℝ) * (Real.pi / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hmem.2 hN_pos.le
      _ < ((N : ℝ) + 1) * (Real.pi / ((N : ℝ) + 1)) := by
          exact mul_lt_mul_of_pos_right (by linarith) (div_pos Real.pi_pos (by positivity))
      _ = Real.pi := mul_div_cancel₀ _ (by positivity)

/-- For $N \ge 2$, $0 \le b < a$, and $b / a \le \cos^{N + 1}(\pi / (N + 1))$, the finite-$N$ Hopf
angular frequency `hopfKernelFreq N a b` is strictly positive. -/
theorem hopfKernelFreq_pos {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1)) :
    0 < hopfKernelFreq N a b := by
  have ha : 0 < a := hb.trans_lt hba
  have hθ0 := hopfKernelAngle_pos hN hb hba hle
  have hθ2 := hopfKernelAngle_lt_pi_div_two hN hb hba hle
  have hcos : 0 < Real.cos (hopfKernelAngle N a b) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  have hNθ := mul_hopfKernelAngle_mem_Ico hN hb hba hle
  have hsin : 0 < Real.sin ((N : ℝ) * hopfKernelAngle N a b) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le (by positivity) hNθ.1) hNθ.2
  rw [hopfKernelFreq_def]
  positivity

/-- For $N \ge 2$, $0 \le b < a$, and $b / a \le \cos^{N + 1}(\pi / (N + 1))$, the finite-$N$ Hopf
critical delay `hopfKernelDelay N a b` is strictly positive. -/
theorem hopfKernelDelay_pos {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1)) :
    0 < hopfKernelDelay N a b := by
  rw [hopfKernelDelay_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have htan : 0 < Real.tan (hopfKernelAngle N a b) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (hopfKernelAngle_pos hN hb hba hle)
      (hopfKernelAngle_lt_pi_div_two hN hb hba hle)
  exact div_pos (mul_pos hN_pos htan) (hopfKernelFreq_pos hN hb hba hle)

/-- For $N \ge 2$, $0 \le b < a$, and $b / a \le \cos^{N + 1}(\pi / (N + 1))$, the finite-$N$ Hopf
frequency satisfies $q_N^2 + b^2 = a^2 \cos^{2 N}(\theta_N)$. -/
theorem hopfKernelFreq_sq_add_sq {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1)) :
    (hopfKernelFreq N a b) ^ 2 + b ^ 2 =
      a ^ 2 * (Real.cos (hopfKernelAngle N a b)) ^ (2 * N) := by
  have ha : 0 < a := hb.trans_lt hba
  set θ := hopfKernelAngle N a b
  have hb_eq : b = -a * Real.cos ((N : ℝ) * θ) * (Real.cos θ) ^ N := by
    have h := hopfKernelPhase_hopfKernelAngle hN hb hba hle
    rw [hopfKernelPhase_def, eq_div_iff ha.ne'] at h
    linarith
  rw [hopfKernelFreq_def]
  calc (a * Real.sin ((N : ℝ) * θ) * (Real.cos θ) ^ N) ^ 2 + b ^ 2
    _ = (a * Real.sin ((N : ℝ) * θ) * (Real.cos θ) ^ N) ^ 2 +
          (-a * Real.cos ((N : ℝ) * θ) * (Real.cos θ) ^ N) ^ 2 := by rw [hb_eq]
    _ = a ^ 2 * ((Real.cos θ) ^ N) ^ 2 *
          (Real.sin ((N : ℝ) * θ) ^ 2 + Real.cos ((N : ℝ) * θ) ^ 2) := by ring
    _ = a ^ 2 * (Real.cos θ) ^ (2 * N) := by
        rw [Real.sin_sq_add_cos_sq, mul_one, ← pow_mul, mul_comm N 2]

/-- At $T = T_{\mathrm{Hopf}}^{(N)}$, the finite-$N$ characteristic polynomial vanishes at the
purely imaginary frequency $i q_N$. -/
theorem odeCharPolyFun_hopfKernelDelay {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1)) :
    odeCharPolyFun N (hopfKernelDelay N a b) a b
      (Complex.I * (hopfKernelFreq N a b : ℂ)) = 0 := by
  have ha : 0 < a := hb.trans_lt hba
  set θ := hopfKernelAngle N a b
  set q := hopfKernelFreq N a b
  set T := hopfKernelDelay N a b
  have hθ_pos : 0 < θ := hopfKernelAngle_pos hN hb hba hle
  have hθ_lt : θ < Real.pi / 2 := hopfKernelAngle_lt_pi_div_two hN hb hba hle
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hq_pos : 0 < q := hopfKernelFreq_pos hN hb hba hle
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTqN : (T / (N : ℝ)) * q = Real.tan θ := by
    rw [show T = hopfKernelDelay N a b from rfl, hopfKernelDelay_def]
    have hq' : hopfKernelFreq N a b ≠ 0 := hq_pos.ne'
    have hθ' : hopfKernelAngle N a b = θ := rfl
    rw [hθ']
    change (N : ℝ) * Real.tan θ / q / (N : ℝ) * q = Real.tan θ
    field_simp [hq_pos.ne', hN_pos.ne']
  have hbase : 1 + ((T / (N : ℝ) : ℝ) : ℂ) * (Complex.I * (q : ℂ)) =
      ((Real.cos θ : ℝ) : ℂ)⁻¹ *
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    have hre : (((T / (N : ℝ) : ℝ) : ℂ) * (Complex.I * (q : ℂ))) =
        Complex.I * ((Real.tan θ : ℝ) : ℂ) := by
      rw [← hTqN]
      push_cast
      ring
    rw [hre, Real.tan_eq_sin_div_cos]
    have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    calc (1 : ℂ) + Complex.I * (((Real.sin θ / Real.cos θ : ℝ) : ℂ))
      _ = (1 : ℂ) + Complex.I * ((Real.sin θ : ℂ) / (Real.cos θ : ℂ)) := by push_cast; rfl
      _ = ((Real.cos θ : ℝ) : ℂ)⁻¹ * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
          field_simp [hcos_ne]
  have hcis : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ N =
      (Real.cos ((N : ℝ) * θ) : ℂ) + (Real.sin ((N : ℝ) * θ) : ℂ) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
      Complex.cos_add_sin_mul_I_pow N (θ : ℂ)
  have hpow : (1 + ((T / (N : ℝ) : ℝ) : ℂ) * (Complex.I * (q : ℂ))) ^ N =
      ((Real.cos θ : ℂ) ^ N)⁻¹ *
        ((Real.cos ((N : ℝ) * θ) : ℂ) + (Real.sin ((N : ℝ) * θ) : ℂ) * Complex.I) := by
    rw [hbase, mul_pow, inv_pow, hcis]
  have hb_eq : b = -a * Real.cos ((N : ℝ) * θ) * (Real.cos θ) ^ N := by
    have h := hopfKernelPhase_hopfKernelAngle hN hb hba hle
    rw [hopfKernelPhase_def, eq_div_iff ha.ne'] at h
    linarith
  have hq_eq : q = a * Real.sin ((N : ℝ) * θ) * (Real.cos θ) ^ N := by
    rw [show q = hopfKernelFreq N a b from rfl, hopfKernelFreq_def]
  have hbz : (b : ℂ) + Complex.I * (q : ℂ) =
      (a : ℂ) * ((Real.cos θ : ℂ) ^ N) *
        (-(Real.cos ((N : ℝ) * θ) : ℂ) + (Real.sin ((N : ℝ) * θ) : ℂ) * Complex.I) := by
    rw [hb_eq, hq_eq]
    push_cast
    ring
  rw [odeCharPolyFun_def, hbz, hpow]
  have hcos_pow_ne : ((Real.cos θ : ℂ) ^ N) ≠ 0 :=
    pow_ne_zero N (Complex.ofReal_ne_zero.mpr hcos_pos.ne')
  have htrig : ((Real.cos ((N : ℝ) * θ) : ℂ) ^ 2 + (Real.sin ((N : ℝ) * θ) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ((N : ℝ) * θ)
  calc (a : ℂ) * (Real.cos θ : ℂ) ^ N *
        (-(Real.cos ((N : ℝ) * θ) : ℂ) + (Real.sin ((N : ℝ) * θ) : ℂ) * Complex.I) *
        (((Real.cos θ : ℂ) ^ N)⁻¹ *
          ((Real.cos ((N : ℝ) * θ) : ℂ) + (Real.sin ((N : ℝ) * θ) : ℂ) * Complex.I)) + (a : ℂ)
    _ = (a : ℂ) * (((Real.cos θ : ℂ) ^ N) * ((Real.cos θ : ℂ) ^ N)⁻¹) *
          (-((Real.cos ((N : ℝ) * θ) : ℂ) ^ 2 + (Real.sin ((N : ℝ) * θ) : ℂ) ^ 2)) +
        (a : ℂ) := by
          ring_nf
          simp [Complex.I_sq]
          ring
    _ = (a : ℂ) * 1 * (-1) + (a : ℂ) := by rw [mul_inv_cancel₀ hcos_pow_ne, htrig]
    _ = 0 := by ring

private lemma hopfKernelPhase_le_on_right {N : ℕ} (hN : 2 ≤ N) {θ : ℝ}
    (hθ1 : Real.pi / ((N : ℝ) + 1) ≤ θ) (hθ2 : θ ≤ Real.pi / 2) :
    hopfKernelPhase N θ ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  by_cases hN2 : N = 2
  · subst hN2
    have hanti : AntitoneOn (hopfKernelPhase 2)
        (Set.Icc (Real.pi / ((2 : ℕ) + 1 : ℝ)) (Real.pi / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t : ℝ ↦ (2 : ℝ) * (Real.cos t) ^ (2 - 1) * Real.sin (((2 : ℕ) + 1 : ℝ) * t))
        (convex_Icc _ _) (continuous_hopfKernelPhase 2).continuousOn ?_ ?_
      · intro t _
        exact (hasDerivAt_hopfKernelPhase (by decide : 1 ≤ 2) t).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hcos : 0 ≤ Real.cos t :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2.le⟩
        have h3t_ge : Real.pi ≤ ((2 : ℕ) + 1 : ℝ) * t := by
          have ht1 : Real.pi / ((2 : ℕ) + 1 : ℝ) < t := ht.1
          have h3pos : (0 : ℝ) < ((2 : ℕ) + 1 : ℝ) := by norm_num
          calc Real.pi = ((2 : ℕ) + 1 : ℝ) * (Real.pi / ((2 : ℕ) + 1 : ℝ)) := by
                field_simp [h3pos.ne']
            _ ≤ ((2 : ℕ) + 1 : ℝ) * t := mul_le_mul_of_nonneg_left ht1.le h3pos.le
        have h3t_le : ((2 : ℕ) + 1 : ℝ) * t ≤ 2 * Real.pi := by
          have ht2 : t < Real.pi / 2 := ht.2
          norm_num
          linarith
        have hsin : Real.sin (((2 : ℕ) + 1 : ℝ) * t) ≤ 0 := by
          have hsin_nn : 0 ≤ Real.sin (((2 : ℕ) + 1 : ℝ) * t - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at hsin_nn
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by norm_num) (pow_nonneg hcos _)) hsin
    have hle := hanti ⟨le_rfl, by gcongr; norm_num⟩ ⟨hθ1, hθ2⟩ hθ1
    rw [hopfKernelPhase_right 2] at hle
    exact hle
  · have hN3 : 3 ≤ N := by omega
    have h2pi_le : 2 * Real.pi / ((N : ℝ) + 1) ≤ Real.pi / 2 := by
      have h4 : (4 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ N + 1)
      rw [div_le_div_iff₀ hN1_pos (by norm_num)]
      nlinarith [Real.pi_pos]
    rcases le_or_gt θ (2 * Real.pi / ((N : ℝ) + 1)) with hθ_mid | hθ_mid
    · have hanti : AntitoneOn (hopfKernelPhase N)
          (Set.Icc (Real.pi / ((N : ℝ) + 1)) (2 * Real.pi / ((N : ℝ) + 1))) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos
          (f' := fun t : ℝ ↦ (N : ℝ) * (Real.cos t) ^ (N - 1) * Real.sin (((N : ℝ) + 1) * t))
          (convex_Icc _ _) (continuous_hopfKernelPhase N).continuousOn ?_ ?_
        · intro t _
          exact (hasDerivAt_hopfKernelPhase (by omega) t).hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht_le_pi2 : t ≤ Real.pi / 2 := ht.2.le.trans h2pi_le
          have ht_pos : 0 < t := lt_trans (by positivity) ht.1
          have hcos : 0 ≤ Real.cos t :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht_le_pi2⟩
          have hN1t_ge : Real.pi ≤ ((N : ℝ) + 1) * t := by
            calc Real.pi = ((N : ℝ) + 1) * (Real.pi / ((N : ℝ) + 1)) :=
                  (mul_div_cancel₀ _ hN1_pos.ne').symm
              _ ≤ ((N : ℝ) + 1) * t := mul_le_mul_of_nonneg_left ht.1.le hN1_pos.le
          have hN1t_le : ((N : ℝ) + 1) * t ≤ 2 * Real.pi := by
            calc ((N : ℝ) + 1) * t
              _ ≤ ((N : ℝ) + 1) * (2 * Real.pi / ((N : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left ht.2.le hN1_pos.le
              _ = 2 * Real.pi := by field_simp [hN1_pos.ne']
          have hsin : Real.sin (((N : ℝ) + 1) * t) ≤ 0 := by
            have hsin_nn : 0 ≤ Real.sin (((N : ℝ) + 1) * t - Real.pi) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            rw [Real.sin_sub_pi] at hsin_nn
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hcos _)) hsin
      have hle := hanti ⟨le_rfl, by gcongr; linarith [Real.pi_pos]⟩ ⟨hθ1, hθ_mid⟩ hθ1
      simpa [hopfKernelPhase_right N] using hle
    · have hθ_nonneg : 0 ≤ θ := le_trans (by positivity) hθ1
      have hcos_θ_nonneg : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ2⟩
      have h2pi_nonneg : 0 ≤ 2 * Real.pi / ((N : ℝ) + 1) := by positivity
      have hcos_θ_le : Real.cos θ ≤ Real.cos (2 * Real.pi / ((N : ℝ) + 1)) :=
        Real.antitoneOn_cos ⟨h2pi_nonneg, h2pi_le.trans (by linarith [Real.pi_pos])⟩
          ⟨hθ_nonneg, hθ2.trans (by linarith [Real.pi_pos])⟩ hθ_mid.le
      have hcos_2_nonneg : 0 ≤ Real.cos (2 * Real.pi / ((N : ℝ) + 1)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2pi_le⟩
      have hcos_2_le_sq :
          Real.cos (2 * Real.pi / ((N : ℝ) + 1)) ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ 2 := by
        rw [show 2 * Real.pi / ((N : ℝ) + 1) = 2 * (Real.pi / ((N : ℝ) + 1)) by ring,
          Real.cos_two_mul]
        nlinarith [Real.cos_le_one (Real.pi / ((N : ℝ) + 1)),
          Real.neg_one_le_cos (Real.pi / ((N : ℝ) + 1))]
      have hc1_nonneg : 0 ≤ Real.cos (Real.pi / ((N : ℝ) + 1)) := by
        apply Real.cos_nonneg_of_mem_Icc
        have hpi1_le : Real.pi / ((N : ℝ) + 1) ≤ Real.pi / 2 :=
          le_trans (by gcongr; linarith [Real.pi_pos]) h2pi_le
        have hpi1_nonneg : 0 ≤ Real.pi / ((N : ℝ) + 1) := by positivity
        exact ⟨by linarith [Real.pi_pos], hpi1_le⟩
      have hc1_le_one : Real.cos (Real.pi / ((N : ℝ) + 1)) ≤ 1 := Real.cos_le_one _
      have hpow_le : (Real.cos θ) ^ N ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (2 * N) := by
        calc (Real.cos θ) ^ N
          _ ≤ (Real.cos (2 * Real.pi / ((N : ℝ) + 1))) ^ N :=
              pow_le_pow_left₀ hcos_θ_nonneg hcos_θ_le N
          _ ≤ ((Real.cos (Real.pi / ((N : ℝ) + 1))) ^ 2) ^ N :=
              pow_le_pow_left₀ hcos_2_nonneg hcos_2_le_sq N
          _ = (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (2 * N) := by rw [← pow_mul, mul_comm 2 N]
      have hpow_le2 : (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (2 * N) ≤
          (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) :=
        pow_le_pow_of_le_one hc1_nonneg hc1_le_one (by omega)
      calc hopfKernelPhase N θ
        _ = (-Real.cos ((N : ℝ) * θ)) * (Real.cos θ) ^ N := rfl
        _ ≤ 1 * (Real.cos θ) ^ N := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hcos_θ_nonneg N)
            linarith [Real.neg_one_le_cos ((N : ℝ) * θ)]
        _ = (Real.cos θ) ^ N := one_mul _
        _ ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) := hpow_le.trans hpow_le2

private lemma hopfKernelPhase_le_max {N : ℕ} (hN : 2 ≤ N) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ Real.pi / 2) :
    hopfKernelPhase N θ ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc1_nonneg : 0 ≤ Real.cos (Real.pi / ((N : ℝ) + 1)) := by
    apply Real.cos_nonneg_of_mem_Icc
    have h2 : (N : ℝ) + 1 ≥ 3 := by exact_mod_cast (by omega : N + 1 ≥ 3)
    have hle : Real.pi / ((N : ℝ) + 1) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hpos : 0 ≤ Real.pi / ((N : ℝ) + 1) := by positivity
    exact ⟨by linarith [Real.pi_pos], hle⟩
  rcases le_or_gt θ (Real.pi / (2 * (N : ℝ))) with hleft | hmid
  · have hNθ_nonneg : 0 ≤ (N : ℝ) * θ := mul_nonneg hN_pos.le hθ0
    have hNθ_le : (N : ℝ) * θ ≤ Real.pi / 2 := by
      calc (N : ℝ) * θ
        _ ≤ (N : ℝ) * (Real.pi / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left hleft hN_pos.le
        _ = Real.pi / 2 := by field_simp [hN_pos.ne']
    have hcosN_nonneg : 0 ≤ Real.cos ((N : ℝ) * θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hNθ_le⟩
    have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ2⟩
    have hphase_nonpos : hopfKernelPhase N θ ≤ 0 := by
      rw [hopfKernelPhase_def]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcosN_nonneg) (pow_nonneg hcos_nonneg N)
    exact hphase_nonpos.trans (pow_nonneg hc1_nonneg _)
  · rcases le_or_gt θ (Real.pi / ((N : ℝ) + 1)) with hmid2 | hright
    · have h2N : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * N)
      have hleft_le_right : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h2N
      have hle := (strictMonoOn_hopfKernelPhase hN).monotoneOn
        ⟨hmid.le, hmid2⟩ ⟨hleft_le_right, le_rfl⟩ hmid2
      simpa [hopfKernelPhase_right N] using hle
    · exact hopfKernelPhase_le_on_right hN hright.le hθ2

private lemma trig_system_of_odeCharPolyFun_eq_zero
    {N : ℕ} (hN : 1 ≤ N) {a b T : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hT : 0 < T)
    {w : ℂ} (hw : odeCharPolyFun N T a b w = 0) (hp : 0 ≤ w.re) (hq : 0 < w.im) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      Real.tan θ = (T / (N : ℝ)) * w.im / (1 + (T / (N : ℝ)) * w.re) ∧
      b + w.re ≤ a * (-Real.cos ((N : ℝ) * θ)) * (Real.cos θ) ^ N ∧
      w.im ≤ a * Real.sin ((N : ℝ) * θ) * (Real.cos θ) ^ N ∧
      0 ≤ -Real.cos ((N : ℝ) * θ) ∧
      0 < Real.sin ((N : ℝ) * θ) := by
  set τ : ℝ := T / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ_pos : 0 < τ := div_pos hT hN_pos
  set x : ℝ := 1 + τ * w.re
  set y : ℝ := τ * w.im
  have hx_ge : 1 ≤ x := by nlinarith
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := mul_pos hτ_pos hq
  set θ : ℝ := Real.arctan (y / x)
  have hθ_pos : 0 < θ := Real.arctan_pos.mpr (div_pos hy_pos hx_pos)
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have htan : Real.tan θ = y / x := Real.tan_arctan (y / x)
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  set r : ℝ := x / Real.cos θ
  have hr_ge : 1 ≤ r := by
    rw [le_div_iff₀ hcos_pos, one_mul]
    exact (Real.cos_le_one θ).trans hx_ge
  have hr_pos : 0 < r := by linarith
  have hw_eq : (1 + (τ : ℂ) * w) =
      (r : ℂ) * (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    have hre : (1 + (τ : ℂ) * w).re = r * Real.cos θ := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rw [show r = x / Real.cos θ from rfl, div_mul_cancel₀ _ hcos_pos.ne']
    have him : (1 + (τ : ℂ) * w).im = r * Real.sin θ := by
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_add]
      have hmul : y = x * (Real.sin θ / Real.cos θ) := by
        rw [← Real.tan_eq_sin_div_cos, htan, mul_div_cancel₀ _ hx_pos.ne']
      calc τ * w.im = y := rfl
        _ = x * (Real.sin θ / Real.cos θ) := hmul
        _ = r * Real.sin θ := by rw [show r = x / Real.cos θ from rfl]; ring
    apply Complex.ext
    · rw [hre, Complex.mul_re]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    · rw [him, Complex.mul_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, zero_mul]
  have hpow : (1 + (τ : ℂ) * w) ^ N =
      ((r ^ N : ℝ) : ℂ) *
        ((Real.cos ((N : ℝ) * θ) : ℂ) + (Real.sin ((N : ℝ) * θ) : ℂ) * Complex.I) := by
    rw [hw_eq, mul_pow]
    congr 1
    · push_cast; rfl
    · simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
        Complex.cos_add_sin_mul_I_pow N (θ : ℂ)
  have hprod : ((b : ℂ) + w) *
      ((Real.cos ((N : ℝ) * θ) : ℂ) + (Real.sin ((N : ℝ) * θ) : ℂ) * Complex.I) =
      (-(a / r ^ N : ℝ) : ℂ) := by
    rw [odeCharPolyFun_def] at hw
    have hmul : ((b : ℂ) + w) * (1 + (τ : ℂ) * w) ^ N = -(a : ℂ) := by
      linear_combination hw
    rw [hpow] at hmul
    have hrN_ne : (r ^ N : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero N hr_pos.ne')
    calc ((b : ℂ) + w) *
          ((Real.cos ((N : ℝ) * θ) : ℂ) + (Real.sin ((N : ℝ) * θ) : ℂ) * Complex.I)
      _ = (((b : ℂ) + w) * (((r ^ N : ℝ) : ℂ) *
            ((Real.cos ((N : ℝ) * θ) : ℂ) + (Real.sin ((N : ℝ) * θ) : ℂ) * Complex.I))) /
            ((r ^ N : ℝ) : ℂ) := by field_simp [hrN_ne]
      _ = -(a : ℂ) / ((r ^ N : ℝ) : ℂ) := by rw [hmul]
      _ = (-(a / r ^ N : ℝ) : ℂ) := by push_cast; ring
  have hre_sys : (b + w.re) * Real.cos ((N : ℝ) * θ) - w.im * Real.sin ((N : ℝ) * θ) =
      -(a / r ^ N) := by
    have h0 := congrArg Complex.re hprod
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, mul_zero, mul_one, sub_zero, add_zero, zero_add] at h0
    exact h0
  have him_sys : (b + w.re) * Real.sin ((N : ℝ) * θ) + w.im * Real.cos ((N : ℝ) * θ) = 0 := by
    have h0 := congrArg Complex.im hprod
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, neg_zero] at h0
    exact h0
  have hsq_id := Real.cos_sq_add_sin_sq ((N : ℝ) * θ)
  have hbw_eq : b + w.re = -(a / r ^ N) * Real.cos ((N : ℝ) * θ) := by
    calc b + w.re
      _ = (b + w.re) * (Real.cos ((N : ℝ) * θ) ^ 2 + Real.sin ((N : ℝ) * θ) ^ 2) := by
          rw [hsq_id, mul_one]
      _ = Real.cos ((N : ℝ) * θ) *
            ((b + w.re) * Real.cos ((N : ℝ) * θ) - w.im * Real.sin ((N : ℝ) * θ)) +
          Real.sin ((N : ℝ) * θ) *
            ((b + w.re) * Real.sin ((N : ℝ) * θ) + w.im * Real.cos ((N : ℝ) * θ)) := by ring
      _ = -(a / r ^ N) * Real.cos ((N : ℝ) * θ) := by rw [hre_sys, him_sys]; ring
  have hwim_eq : w.im = (a / r ^ N) * Real.sin ((N : ℝ) * θ) := by
    calc w.im
      _ = w.im * (Real.cos ((N : ℝ) * θ) ^ 2 + Real.sin ((N : ℝ) * θ) ^ 2) := by
          rw [hsq_id, mul_one]
      _ = -Real.sin ((N : ℝ) * θ) *
            ((b + w.re) * Real.cos ((N : ℝ) * θ) - w.im * Real.sin ((N : ℝ) * θ)) +
          Real.cos ((N : ℝ) * θ) *
            ((b + w.re) * Real.sin ((N : ℝ) * θ) + w.im * Real.cos ((N : ℝ) * θ)) := by ring
      _ = (a / r ^ N) * Real.sin ((N : ℝ) * θ) := by rw [hre_sys, him_sys]; ring
  have hrN_inv_le : 1 / r ^ N ≤ (Real.cos θ) ^ N := by
    rw [one_div, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    rw [inv_le_iff_one_le_mul₀ hr_pos, show r = x / Real.cos θ from rfl,
      mul_div_cancel₀ _ hcos_pos.ne']
    exact hx_ge
  have har_pos : 0 < a / r ^ N := div_pos ha (pow_pos hr_pos N)
  have hnegcos_nonneg : 0 ≤ -Real.cos ((N : ℝ) * θ) := by
    have hnn : 0 ≤ b + w.re := by linarith
    have heq : (a / r ^ N) * (-Real.cos ((N : ℝ) * θ)) = b + w.re := by linarith
    nlinarith
  have hsinN_pos : 0 < Real.sin ((N : ℝ) * θ) := by nlinarith
  refine ⟨θ, ⟨hθ_pos, hθ_lt⟩, htan, ?_, ?_, hnegcos_nonneg, hsinN_pos⟩
  · calc b + w.re
      _ = (a / r ^ N) * (-Real.cos ((N : ℝ) * θ)) := by linarith
      _ = a * (1 / r ^ N) * (-Real.cos ((N : ℝ) * θ)) := by ring
      _ ≤ a * (Real.cos θ) ^ N * (-Real.cos ((N : ℝ) * θ)) := by gcongr
      _ = a * (-Real.cos ((N : ℝ) * θ)) * (Real.cos θ) ^ N := by ring
  · calc w.im
      _ = a * (1 / r ^ N) * Real.sin ((N : ℝ) * θ) := by rw [hwim_eq]; ring
      _ ≤ a * (Real.cos θ) ^ N * Real.sin ((N : ℝ) * θ) := by gcongr
      _ = a * Real.sin ((N : ℝ) * θ) * (Real.cos θ) ^ N := by ring

/-- When $b / a > \cos^{N + 1}(\pi / (N + 1))$ (with $N \ge 2$, $0 < b < a$, $0 < T$), the
finite-$N$ ODE approximation is unconditionally stable for all delays $T > 0$ (no Hopf bifurcation
occurs). -/
theorem re_neg_of_odeCharPolyFun_eq_zero_of_gt_cos_pow
    {N : ℕ} (hN : 2 ≤ N) {a b T : ℝ} (hb : 0 < b) (hba : b < a) (hT : 0 < T)
    (hgt : (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) < b / a)
    {z : ℂ} (hz : odeCharPolyFun N T a b z = 0) : z.re < 0 := by
  have ha : 0 < a := hb.trans hba
  suffices haux : ∀ w : ℂ, odeCharPolyFun N T a b w = 0 → 0 ≤ w.im → w.re < 0 by
    rcases le_or_gt 0 z.im with hzim | hzim
    · exact haux z hz hzim
    · have hz' : odeCharPolyFun N T a b (starRingEnd ℂ z) = 0 := by
        rw [odeCharPolyFun_conj, hz, map_zero]
      simpa using haux (starRingEnd ℂ z) hz' (by simpa using hzim.le)
  intro w hw hwim
  by_contra! hp
  rcases hwim.eq_or_lt with hwim0 | hwim_pos
  · have hw_real : w = (w.re : ℂ) := Complex.ext rfl hwim0.symm
    have hre := congrArg Complex.re hw
    rw [odeCharPolyFun_def, hw_real] at hre
    have hpos : 0 < (b + w.re) * (1 + (T / (N : ℝ)) * w.re) ^ N + a := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    norm_cast at hre
    linarith
  · obtain ⟨θ, ⟨hθ0, hθ2⟩, _, hre_le, _, _, _⟩ :=
      trig_system_of_odeCharPolyFun_eq_zero (by omega) ha hb.le hT hw hp hwim_pos
    have hphase_le := hopfKernelPhase_le_max hN hθ0.le hθ2.le
    rw [hopfKernelPhase_def] at hphase_le
    have hba_le : b / a ≤ -Real.cos ((N : ℝ) * θ) * (Real.cos θ) ^ N := by
      rw [div_le_iff₀ ha]
      linarith
    linarith

/-- Subcritical Hurwitz stability for the finite-$N$ ODE approximation: for $N \ge 2$,
$0 \le b < a$, $b / a \le \cos^{N + 1}(\pi / (N + 1))$, and $0 < T < T_{\mathrm{Hopf}}^{(N)}$,
every root of $P_N(z) = 0$ has strictly negative real part. -/
theorem re_neg_of_odeCharPolyFun_eq_zero_of_lt_hopfKernelDelay
    {N : ℕ} (hN : 2 ≤ N) {a b T : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (hle : b / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1))
    (hT₀ : 0 < T) (hT : T < hopfKernelDelay N a b)
    {z : ℂ} (hz : odeCharPolyFun N T a b z = 0) : z.re < 0 := by
  have ha : 0 < a := hb.trans_lt hba
  suffices haux : ∀ w : ℂ, odeCharPolyFun N T a b w = 0 → 0 ≤ w.im → w.re < 0 by
    rcases le_or_gt 0 z.im with hzim | hzim
    · exact haux z hz hzim
    · have hz' : odeCharPolyFun N T a b (starRingEnd ℂ z) = 0 := by
        rw [odeCharPolyFun_conj, hz, map_zero]
      simpa using haux (starRingEnd ℂ z) hz' (by simpa using hzim.le)
  intro w hw hwim
  by_contra! hp
  rcases hwim.eq_or_lt with hwim0 | hwim_pos
  · have hw_real : w = (w.re : ℂ) := Complex.ext rfl hwim0.symm
    have hre := congrArg Complex.re hw
    rw [odeCharPolyFun_def, hw_real] at hre
    have hpos : 0 < (b + w.re) * (1 + (T / (N : ℝ)) * w.re) ^ N + a := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    norm_cast at hre
    linarith
  · obtain ⟨θ, ⟨hθ0, hθ2⟩, htan_eq, hre_le, him_le, hnegcos_nonneg, hsinN_pos⟩ :=
      trig_system_of_odeCharPolyFun_eq_zero (by omega) ha hb hT₀ hw hp hwim_pos
    set θN := hopfKernelAngle N a b
    set qN := hopfKernelFreq N a b
    have hθN_mem := hopfKernelAngle_mem_Icc hN hb hba hle
    have hθN_lt : θN < Real.pi / 2 := hopfKernelAngle_lt_pi_div_two hN hb hba hle
    have hθN_pos : 0 < θN := hopfKernelAngle_pos hN hb hba hle
    have hθN_le_θ : θN ≤ θ := by
      rcases le_or_gt θ (Real.pi / ((N : ℝ) + 1)) with hθ_le | hθ_gt
      · have hphase_ge : hopfKernelPhase N θN ≤ hopfKernelPhase N θ := by
          rw [hopfKernelPhase_hopfKernelAngle hN hb hba hle, hopfKernelPhase_def, div_le_iff₀ ha]
          linarith
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hθ_ge_left : Real.pi / (2 * (N : ℝ)) ≤ θ := by
          by_contra! hlt_left
          have hNθ_pos : 0 < (N : ℝ) * θ := mul_pos hN_pos hθ0
          have hNθ_lt : (N : ℝ) * θ < Real.pi / 2 := by
            calc (N : ℝ) * θ
              _ < (N : ℝ) * (Real.pi / (2 * (N : ℝ))) := mul_lt_mul_of_pos_left hlt_left hN_pos
              _ = Real.pi / 2 := by field_simp [hN_pos.ne']
          have hcos_pos : 0 < Real.cos ((N : ℝ) * θ) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hNθ_lt⟩
          linarith
        exact (strictMonoOn_hopfKernelPhase hN).le_iff_le
          hθN_mem ⟨hθ_ge_left, hθ_le⟩ |>.mp hphase_ge
      · exact hθN_mem.2.trans hθ_gt.le
    have hcos_θ_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
    have hcos_θN_pos : 0 < Real.cos θN := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθN_lt⟩
    have hcos_le : Real.cos θ ≤ Real.cos θN :=
      Real.antitoneOn_cos ⟨hθN_pos.le, hθN_lt.le.trans (by linarith [Real.pi_pos])⟩
        ⟨hθ0.le, hθ2.le.trans (by linarith [Real.pi_pos])⟩ hθN_le_θ
    have htan_le : Real.tan θN ≤ Real.tan θ := by
      rcases hθN_le_θ.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hθN_lt⟩
          ⟨by linarith [Real.pi_pos], hθ2⟩ hlt).le
    have hqN_pos : 0 < qN := hopfKernelFreq_pos hN hb hba hle
    have hsq_bound :
        (a * Real.sin ((N : ℝ) * θ) * (Real.cos θ) ^ N) ^ 2 + b ^ 2 ≤ qN ^ 2 + b ^ 2 := by
      have h1 : (a * Real.sin ((N : ℝ) * θ) * (Real.cos θ) ^ N) ^ 2 +
            (a * (-Real.cos ((N : ℝ) * θ)) * (Real.cos θ) ^ N) ^ 2 =
          a ^ 2 * (Real.cos θ) ^ (2 * N) := by
        calc (a * Real.sin ((N : ℝ) * θ) * (Real.cos θ) ^ N) ^ 2 +
              (a * (-Real.cos ((N : ℝ) * θ)) * (Real.cos θ) ^ N) ^ 2
          _ = a ^ 2 * ((Real.cos θ) ^ N) ^ 2 *
                (Real.sin ((N : ℝ) * θ) ^ 2 + Real.cos ((N : ℝ) * θ) ^ 2) := by ring
          _ = a ^ 2 * (Real.cos θ) ^ (2 * N) := by
              rw [Real.sin_sq_add_cos_sq, mul_one, ← pow_mul, mul_comm N 2]
      have h2 : a ^ 2 * (Real.cos θ) ^ (2 * N) ≤ a ^ 2 * (Real.cos θN) ^ (2 * N) := by gcongr
      have h3 := hopfKernelFreq_sq_add_sq hN hb hba hle
      have h4 : b ^ 2 ≤ (a * (-Real.cos ((N : ℝ) * θ)) * (Real.cos θ) ^ N) ^ 2 :=
        pow_le_pow_left₀ hb (by linarith) 2
      linarith
    have hwim_le_qN : w.im ≤ qN := by
      have hsq_le : (a * Real.sin ((N : ℝ) * θ) * (Real.cos θ) ^ N) ^ 2 ≤ qN ^ 2 := by linarith
      have h1 : a * Real.sin ((N : ℝ) * θ) * (Real.cos θ) ^ N ≤ qN := by
        nlinarith [sq_nonneg (qN - a * Real.sin ((N : ℝ) * θ) * (Real.cos θ) ^ N)]
      exact him_le.trans h1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_ge : (N : ℝ) ≤ (N : ℝ) + T * w.re := by nlinarith
    have hT_ge : hopfKernelDelay N a b ≤ T := by
      have hprod1 : (N : ℝ) * Real.tan θN ≤ (N : ℝ) * Real.tan θ :=
        mul_le_mul_of_nonneg_left htan_le hN_pos.le
      have hprod2 : ((N : ℝ) + T * w.re) * Real.tan θ = T * w.im := by
        rw [htan_eq]
        have hpos_den : 0 < 1 + (T / (N : ℝ)) * w.re := by positivity
        field_simp [hN_pos.ne', hpos_den.ne']
      have htan_nonneg : 0 ≤ Real.tan θ :=
        (Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ2).le
      have hprod3 : (N : ℝ) * Real.tan θ ≤ ((N : ℝ) + T * w.re) * Real.tan θ :=
        mul_le_mul_of_nonneg_right hden_ge htan_nonneg
      have hprod4 : (N : ℝ) * Real.tan θN ≤ T * qN := by
        have : T * w.im ≤ T * qN := mul_le_mul_of_nonneg_left hwim_le_qN hT₀.le
        linarith
      rw [hopfKernelDelay_def, div_le_iff₀ hqN_pos]
      exact hprod4
    linarith

/-- Exact finite-$N$ benchmark at $N = 3$, $a = 0.4$, $b = 0.1$:
$\theta_3 = \pi / 4$, $q_3 = 0.1$, and $T_{\mathrm{Hopf}}^{(3)} = 30$. -/
theorem hopfKernelDelay_benchmark_three :
    hopfKernelAngle 3 (2 / 5) (1 / 10) = Real.pi / 4 ∧
      hopfKernelFreq 3 (2 / 5) (1 / 10) = 1 / 10 ∧
      hopfKernelDelay 3 (2 / 5) (1 / 10) = 30 := by
  have hcos_pi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have harg4 : Real.pi / (((3 : ℕ) : ℝ) + 1) = Real.pi / 4 := by norm_num
  have hpow4 : (Real.cos (Real.pi / (((3 : ℕ) : ℝ) + 1))) ^ (3 + 1) = 1 / 4 := by
    rw [harg4, hcos_pi4, div_pow, show (Real.sqrt 2) ^ (3 + 1) = (Real.sqrt 2 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hle : (1 / 10 : ℝ) / (2 / 5) ≤ (Real.cos (Real.pi / (((3 : ℕ) : ℝ) + 1))) ^ (3 + 1) := by
    rw [hpow4]
    norm_num
  have hmem : Real.pi / 4 ∈ Set.Icc (Real.pi / (2 * ((3 : ℕ) : ℝ)))
      (Real.pi / (((3 : ℕ) : ℝ) + 1)) := by
    constructor
    · refine div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by norm_num)
    · norm_num
  have hphase : hopfKernelPhase 3 (Real.pi / 4) = (1 / 10 : ℝ) / (2 / 5) := by
    rw [hopfKernelPhase_def]
    have hcos3 : Real.cos (((3 : ℕ) : ℝ) * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
      rw [show ((3 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by norm_num; ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
    rw [hcos3, hcos_pi4]
    calc -(-(Real.sqrt 2 / 2)) * (Real.sqrt 2 / 2) ^ 3
      _ = (Real.sqrt 2 ^ 2) ^ 2 / 16 := by ring
      _ = 1 / 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      _ = (1 / 10 : ℝ) / (2 / 5) := by norm_num
  have hθ : hopfKernelAngle 3 (2 / 5) (1 / 10) = Real.pi / 4 :=
    hopfKernelAngle_eq_of_eq (by omega) (by norm_num) (by norm_num) hle hmem hphase
  have hsin3 : Real.sin (((3 : ℕ) : ℝ) * (Real.pi / 4)) = Real.sqrt 2 / 2 := by
    rw [show ((3 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by norm_num; ring,
      Real.sin_pi_sub, Real.sin_pi_div_four]
  have hq : hopfKernelFreq 3 (2 / 5) (1 / 10) = 1 / 10 := by
    rw [hopfKernelFreq_def, hθ, hsin3, hcos_pi4]
    calc (2 / 5 : ℝ) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) ^ 3
      _ = (2 / 5 : ℝ) * (Real.sqrt 2 ^ 2) ^ 2 / 16 := by ring
      _ = 1 / 10 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hT : hopfKernelDelay 3 (2 / 5) (1 / 10) = 30 := by
    rw [hopfKernelDelay_def, hθ, Real.tan_pi_div_four, hq]
    norm_num
  exact ⟨hθ, hq, hT⟩

/-- When $b = 0$, $N \ge 2$, and $a > 0$, the primary finite-$N$ Hopf phase angle
`hopfKernelAngle N a 0` equals $\pi / (2 N)$. -/
theorem hopfKernelAngle_zero_right {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 < a) :
    hopfKernelAngle N a 0 = Real.pi / (2 * (N : ℝ)) := by
  have hcos_nn : 0 ≤ Real.cos (Real.pi / ((N : ℝ) + 1)) := by
    apply Real.cos_nonneg_of_mem_Icc
    have h2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ N + 1)
    have hle : Real.pi / ((N : ℝ) + 1) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2
    have hpos : 0 ≤ Real.pi / ((N : ℝ) + 1) := by positivity
    exact ⟨by linarith [Real.pi_pos], hle⟩
  have hle : (0 : ℝ) / a ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) := by
    rw [zero_div]
    exact pow_nonneg hcos_nn _
  have hmem : Real.pi / (2 * (N : ℝ)) ∈
      Set.Icc (Real.pi / (2 * (N : ℝ))) (Real.pi / ((N : ℝ) + 1)) := by
    have h2 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * N)
    exact ⟨le_rfl, div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h2⟩
  have hphase : hopfKernelPhase N (Real.pi / (2 * (N : ℝ))) = (0 : ℝ) / a := by
    rw [hopfKernelPhase_left hN, zero_div]
  exact hopfKernelAngle_eq_of_eq hN le_rfl ha hle hmem hphase

/-- When $b = 0$, $N \ge 2$, and $a > 0$, `hopfKernelFreq N a 0` equals
$a \cos^N(\pi / (2 N))$. -/
theorem hopfKernelFreq_zero_right {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 < a) :
    hopfKernelFreq N a 0 = a * (Real.cos (Real.pi / (2 * (N : ℝ)))) ^ N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hopfKernelFreq_def, hopfKernelAngle_zero_right hN ha]
  have harg : (N : ℝ) * (Real.pi / (2 * (N : ℝ))) = Real.pi / 2 := by field_simp [hN0]
  rw [harg, Real.sin_pi_div_two, mul_one]

/-- When $b = 0$, $N \ge 2$, and $a > 0$, `hopfKernelDelay N a 0` equals
$N \tan(\pi / (2 N)) / (a \cos^N(\pi / (2 N)))$. -/
theorem hopfKernelDelay_zero_right {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 < a) :
    hopfKernelDelay N a 0 =
      (N : ℝ) * Real.tan (Real.pi / (2 * (N : ℝ))) /
        (a * (Real.cos (Real.pi / (2 * (N : ℝ)))) ^ N) := by
  rw [hopfKernelDelay_def, hopfKernelAngle_zero_right hN ha, hopfKernelFreq_zero_right hN ha]

/-- Exact finite-$N$ critical delay at $N = 2$, $a = 1$, $b = 0$:
$T_{\mathrm{Hopf}}^{(2)}(1, 0) = 4$. -/
theorem hopfKernelDelay_two_one_zero :
    hopfKernelDelay 2 1 0 = 4 := by
  rw [hopfKernelDelay_zero_right (by omega) one_pos]
  have hpi4 : Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by norm_num
  rw [hpi4, Real.tan_pi_div_four, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end Papers.arxiv_2303_14815
