module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Y. Mohamed, A. Ahmedou, M. S. B. Elemine Vall,
"Stability analysis of SIR and SIRS models with non monotone incidence function and various
mortality rates", arXiv:2304.12864 (v1), https://arxiv.org/abs/2304.12864v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2304_12864/README.md.
-/

public import Papers.arxiv_2304_12864.ModelReduction
public import Papers.arxiv_2304_12864.SimplexWellPosedness

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Local Stability and Instability of the Disease-Free Equilibrium (`arXiv:2304.12864v1`)

Local stability analysis of the disease-free equilibrium $x_{\mathrm{DFE}} = (1, 0)$ for the
normalized planar SIR system with non-monotone incidence rate
$g(I) S = \frac{\beta S I}{1 + \alpha I^2}$ and differential mortality rates $\mu_2, \mu_3$ from
Section 3 of Y. Mohamed, A. Ahmedou, and M. S. B. Elemine Vall, *Stability analysis of SIR and
SIRS models with non monotone incidence function and various mortality rates*, `arXiv:2304.12864v1`
(`Stability_Analysis_2023.tex`).

## Main declarations

* **Disease-free equilibrium and Jacobian spectrum**: `eq_sirDFE_iff`,
  `sirBasicReproductionNumber_eq_deriv`, `sirJacobian_sirDFE`, `trace_sirJacobian_sirDFE`,
  `det_sirJacobian_sirDFE`, `charpoly_sirJacobian_sirDFE_eval_eq_zero_iff`.
* **Local asymptotic stability and instability across all $R_0$**:
  `isLocallyAsymptoticallyStable_sirDFE_of_lt_one`, `not_isLyapunovStable_sirDFE_of_one_lt`,
  `exists_mem_sirPositiveDomain_exit_sirDFE_of_one_lt`, `not_isLyapunovStable_sirDFE_of_eq_one`,
  `not_isLyapunovStable_sirDFE_of_one_le`, `isLocallyAsymptoticallyStable_sirDFE_iff`,
  `isLyapunovStable_sirDFE_iff`.

## Source correspondence

* Source file: `Stability_Analysis_2023.tex` (`arXiv:2304.12864v1`).
* Section 3 (`\label{th1}`, lines 192–221): uniqueness of $x_{\mathrm{DFE}} = (1, 0)$ on
  $\{I = 0\}$, derivative formula $R_0 = \frac{1}{\mu_2 + \gamma} g'(0)$, Jacobian matrix and
  eigenvalues $-\mu_3$ and $(\mu_2 + \gamma)(R_0 - 1)$ at $(1, 0)$, local asymptotic stability iff
  $R_0 < 1$, positive-domain exit instability for $R_0 > 1$, and center-wedge instability at
  $R_0 = 1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_12864

open Filter Matrix Metric ODE Set Topology
open scoped NNReal

/-! ### Disease-Free Equilibrium Uniqueness, $R_0$, and Jacobian Spectrum -/

/-- When $\mu_3 > 0$, a point $p = (S, I) \in \mathbb{R}^2$ is an equilibrium of
`sirPlanarField` with $I = 0$ if and only if $p = x_{\mathrm{DFE}} = (1, 0)$. -/
theorem eq_sirDFE_iff {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ} (hμ₃ : 0 < μ₃) :
    (p.2 = 0 ∧ sirPlanarField μ₂ μ₃ γ β α p = 0) ↔ p = sirDFE := by
  constructor
  · rintro ⟨hp2, hfp⟩
    have hf1 : (sirPlanarField μ₂ μ₃ γ β α p).1 = 0 := congrArg Prod.fst hfp
    rw [sirPlanarField_fst, hp2] at hf1
    simp only [mul_zero, zero_div, add_zero, sub_zero] at hf1
    have hp1 : p.1 = 1 := by
      have hmul : μ₃ * (1 - p.1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h1
      · exact absurd h0 hμ₃.ne'
      · linarith
    ext
    · rw [sirDFE_fst]; exact hp1
    · rw [sirDFE_snd]; exact hp2
  · rintro rfl
    exact ⟨sirDFE_snd, sirPlanarField_sirDFE μ₂ μ₃ γ β α⟩

/-- When $\mu_2 + \gamma > 0$, the basic reproduction number satisfies
$R_0 = \frac{1}{\mu_2 + \gamma} g'(0)$ where $g(I) = \frac{\beta I}{1 + \alpha I^2}$. -/
theorem sirBasicReproductionNumber_eq_deriv {μ₂ γ β α : ℝ} (hμγ : 0 < μ₂ + γ) :
    sirBasicReproductionNumber μ₂ γ β = 1 / (μ₂ + γ) * deriv (nonmonotoneContact β α) 0 := by
  rw [sirBasicReproductionNumber_def, deriv_nonmonotoneContact_zero, div_eq_iff hμγ.ne']
  field_simp [hμγ.ne']

/-- Evaluation of the Jacobian matrix `sirJacobian` at the disease-free equilibrium
$x_{\mathrm{DFE}} = (1, 0)$, giving upper-triangular entries
$(-\mu_3, \mu_2 - \mu_3 - \beta; 0, \beta - (\mu_2 + \gamma))$. -/
theorem sirJacobian_sirDFE (μ₂ μ₃ γ β α : ℝ) :
    sirJacobian μ₂ μ₃ γ β α sirDFE =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then -μ₃ else μ₂ - μ₃ - β
        else
          if j = 0 then 0 else β - (μ₂ + γ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_assoc]

/-- Trace of `sirJacobian` at $x_{\mathrm{DFE}}$ when $\mu_2 + \gamma > 0$:
$\mathrm{tr}\, J(1, 0) = -\mu_3 + (\mu_2 + \gamma)(R_0 - 1)$. -/
theorem trace_sirJacobian_sirDFE {μ₂ μ₃ γ β α : ℝ} (hμγ : 0 < μ₂ + γ) :
    (sirJacobian μ₂ μ₃ γ β α sirDFE).trace =
      -μ₃ + (μ₂ + γ) * (sirBasicReproductionNumber μ₂ γ β - 1) := by
  rw [Matrix.trace_fin_two, sirJacobian_zero_zero, sirJacobian_one_one, sirDFE_fst, sirDFE_snd,
    sirBasicReproductionNumber_def]
  field_simp [hμγ.ne']
  ring

/-- Determinant of `sirJacobian` at $x_{\mathrm{DFE}}$ when $\mu_2 + \gamma > 0$:
$\det J(1, 0) = -\mu_3 (\mu_2 + \gamma)(R_0 - 1)$. -/
theorem det_sirJacobian_sirDFE {μ₂ μ₃ γ β α : ℝ} (hμγ : 0 < μ₂ + γ) :
    (sirJacobian μ₂ μ₃ γ β α sirDFE).det =
      -μ₃ * (μ₂ + γ) * (sirBasicReproductionNumber μ₂ γ β - 1) := by
  rw [Matrix.det_fin_two, sirJacobian_zero_zero, sirJacobian_zero_one, sirJacobian_one_zero,
    sirJacobian_one_one, sirDFE_fst, sirDFE_snd, sirBasicReproductionNumber_def]
  field_simp [hμγ.ne']
  ring

/-- Complex characteristic roots of `sirJacobian` at $x_{\mathrm{DFE}}$ when
$\mu_2 + \gamma > 0$: the eigenvalues of $J(1, 0)$ are $\lambda_1 = -\mu_3$ and
$\lambda_2 = (\mu_2 + \gamma)(R_0 - 1)$. -/
theorem charpoly_sirJacobian_sirDFE_eval_eq_zero_iff {μ₂ μ₃ γ β α : ℝ} (hμγ : 0 < μ₂ + γ)
    (z : ℂ) :
    ((sirJacobian μ₂ μ₃ γ β α sirDFE).map Complex.ofReal).charpoly.eval z = 0 ↔
      z = (-μ₃ : ℂ) ∨
        z = (((μ₂ + γ) * (sirBasicReproductionNumber μ₂ γ β - 1) : ℝ) : ℂ) := by
  rw [isPlanarCharRoot_iff_charpoly, isPlanarCharRoot_iff, ← Matrix.trace_fin_two,
    ← Matrix.det_fin_two, trace_sirJacobian_sirDFE hμγ, det_sirJacobian_sirDFE hμγ]
  have hfac :
      z ^ 2 -
          ((-μ₃ + (μ₂ + γ) * (sirBasicReproductionNumber μ₂ γ β - 1) : ℝ) : ℂ) * z +
          ((-μ₃ * (μ₂ + γ) * (sirBasicReproductionNumber μ₂ γ β - 1) : ℝ) : ℂ) =
        (z - (-μ₃ : ℂ)) *
          (z - (((μ₂ + γ) * (sirBasicReproductionNumber μ₂ γ β - 1) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### Local Asymptotic Stability iff $R_0 < 1$ and Instability for $R_0 \ge 1$ -/

/-- When $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\alpha > 0$, and $R_0 < 1$, the disease-free
equilibrium $x_{\mathrm{DFE}} = (1, 0)$ is locally asymptotically stable for
`sirPlanarField`. -/
theorem isLocallyAsymptoticallyStable_sirDFE_of_lt_one {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hα : 0 < α)
    (hR₀ : sirBasicReproductionNumber μ₂ γ β < 1) :
    IsLocallyAsymptoticallyStable (sirPlanarField μ₂ μ₃ γ β α) sirDFE := by
  refine isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (sirPlanarField_sirDFE μ₂ μ₃ γ β α) (hasFDerivAt_sirPlanarField hα) ?_ ?_
  · rw [trace_sirJacobian_sirDFE hμγ]
    nlinarith [mul_neg_of_pos_of_neg hμγ (sub_neg.mpr hR₀)]
  · rw [det_sirJacobian_sirDFE hμγ]
    nlinarith [mul_pos hμ₃ (mul_pos hμγ (sub_pos.mpr hR₀))]

/-- When $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\alpha > 0$, and $R_0 > 1$, the disease-free
equilibrium $x_{\mathrm{DFE}}$ has negative Jacobian determinant and is not Lyapunov stable for
`sirPlanarField`. -/
theorem not_isLyapunovStable_sirDFE_of_one_lt {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    ¬ IsLyapunovStable (sirPlanarField μ₂ μ₃ γ β α) sirDFE := by
  refine not_isLyapunovStable_of_contDiffAt_det_neg (sirPlanarField_sirDFE μ₂ μ₃ γ β α)
    ((contDiff_sirPlanarField hα).of_le le_top : ContDiff ℝ 1 _).contDiffAt
    (hasFDerivAt_sirPlanarField hα) ?_
  rw [det_sirJacobian_sirDFE hμγ]
  nlinarith [mul_pos hμ₃ (mul_pos hμγ (sub_pos.mpr hR₀))]

/-- Biological-domain instability when $R_0 > 1$: for $\mu_2 \ge 0$, $\mu_3 > 0$, $\gamma \ge 0$,
$\mu_2 + \gamma > 0$, and $\alpha > 0$, there exists a uniform radius $\varepsilon_0 > 0$ such
that every $\delta$-neighborhood of $x_{\mathrm{DFE}}$ contains an initial state $x_0 \in D_+$
admitting a global forward solution in $D_+$ and from which every global forward solution exits the
open $\varepsilon_0$-ball around $x_{\mathrm{DFE}}$. -/
theorem exists_mem_sirPositiveDomain_exit_sirDFE_of_one_lt {μ₂ μ₃ γ β α : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hμγ : 0 < μ₂ + γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    ∃ ε₀ > 0, ∀ δ > 0, ∃ x₀ ∈ sirPositiveDomain, ‖x₀ - sirDFE‖ < δ ∧
      (∃ x : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) sirPositiveDomain x₀ x) ∧
      ∀ x : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ x →
        ∃ t ≥ 0, ε₀ ≤ ‖x t - sirDFE‖ := by
  have hβ_gt : μ₂ + γ < β :=
    (one_lt_div hμγ).mp (by rwa [← sirBasicReproductionNumber_def])
  have hβ : 0 < β := hμγ.trans hβ_gt
  let κ : ℝ := β - (μ₂ + γ)
  have hκ : 0 < κ := sub_pos.mpr hβ_gt
  let M : ℝ := β + α * (μ₂ + γ + κ / 2) + 1
  have hM : 0 < M := by positivity
  let ε₀ : ℝ := min (1 / 2) (κ / (4 * M))
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (div_pos hκ (by positivity))
  have hε₀_half : ε₀ ≤ 1 / 2 := min_le_left _ _
  have hε₀_M : M * ε₀ ≤ κ / 4 := by
    have hle : ε₀ ≤ κ / (4 * M) := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_left hle hM.le
    have h2 : M * (κ / (4 * M)) = κ / 4 := by field_simp [hM.ne']
    linarith
  refine ⟨ε₀, hε₀, fun δ hδ ↦ ?_⟩
  let η : ℝ := min (δ / 2) (ε₀ / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos hε₀)
  have hη_le_half : η ≤ 1 / 4 := by linarith [(min_le_right (δ / 2) (ε₀ / 2))]
  let x₀ : ℝ × ℝ := (1 - η, η)
  have hx₀_mem : x₀ ∈ sirPositiveDomain := by
    rw [mem_sirPositiveDomain_iff, mem_sirBiologicalDomain_iff]
    exact ⟨⟨by dsimp [x₀]; linarith, hη.le, by dsimp [x₀]; linarith⟩, hη⟩
  have hx₀_norm : ‖x₀ - sirDFE‖ = η := by
    rw [sirDFE_def]
    change max |(1 - η) - 1| |η - 0| = η
    rw [show (1 - η) - 1 = -η by ring, sub_zero, abs_neg, abs_of_pos hη, max_self]
  have hx₀_lt : ‖x₀ - sirDFE‖ < δ := by
    rw [hx₀_norm]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨x_ex, hx_ex_sol, _⟩ := exists_globalForwardODESol_sirBiologicalDomain
    hμ₂ hμ₃.le hγ hβ.le hα (mem_sirPositiveDomain_iff.mp hx₀_mem).1
  have hx_ex_pos : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) sirPositiveDomain x₀ x_ex :=
    ⟨hx_ex_sol.apply_zero, fun t ht ↦ isPositivelyInvariant_sirPositiveDomain
      hμ₂ hμ₃.le hγ hβ.le hα x_ex (by rwa [hx_ex_sol.apply_zero])
      (by rwa [hx_ex_sol.apply_zero]) t ht, hx_ex_sol.2.2⟩
  refine ⟨x₀, hx₀_mem, hx₀_lt, ⟨x_ex, hx_ex_pos⟩, fun x hx ↦ ?_⟩
  by_contra hstay
  push Not at hstay
  have hI_pos : ∀ t ≥ 0, 0 < (x t).2 :=
    pos_snd_of_isGlobalForwardODESol_sirPlanarField hα hx hη
  let V : ℝ → ℝ := fun t ↦ -(x t).2
  have hV_cont : ContinuousOn V (Ici 0) :=
    (continuous_snd.comp_continuousOn hx.continuousOn).neg
  have hV_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt V (-(sirPlanarField μ₂ μ₃ γ β α (x s)).2) (Ici s) s := fun s hs ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs)).neg
  have hV_ineq : ∀ s ∈ Ici (0 : ℝ),
      -(sirPlanarField μ₂ μ₃ γ β α (x s)).2 ≤ -(-(κ / 2)) * V s := fun s hs ↦ by
    have hnorm : ‖x s - sirDFE‖ < ε₀ := hstay s hs
    have h1 : |(x s).1 - 1| ≤ ε₀ := by
      simpa only [Prod.fst_sub, sirDFE_fst, Real.norm_eq_abs] using
        (le_max_left _ _).trans hnorm.le
    have h2 : |(x s).2| ≤ ε₀ := by
      simpa only [Prod.snd_sub, sirDFE_snd, sub_zero, Real.norm_eq_abs] using
        (le_max_right _ _).trans hnorm.le
    have hS_ge : 1 - ε₀ ≤ (x s).1 := by linarith [(abs_le.mp h1).1]
    have hI_le : (x s).2 ≤ ε₀ := (le_abs_self _).trans h2
    have hI_nn : 0 ≤ (x s).2 := (hI_pos s hs).le
    have hsq_le : (x s).2 ^ 2 ≤ ε₀ := by
      have hle1 : (x s).2 ≤ 1 := by linarith
      nlinarith
    have hden_pos : 0 < 1 + α * (x s).2 ^ 2 := by positivity
    have hrate : κ / 2 ≤ β * (x s).1 / (1 + α * (x s).2 ^ 2) - (μ₂ + γ) := by
      rw [le_sub_iff_add_le, le_div_iff₀ hden_pos]
      have hden_le : (μ₂ + γ + κ / 2) * (1 + α * (x s).2 ^ 2) ≤
          (μ₂ + γ + κ / 2) * (1 + α * ε₀) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have hexp : β * (1 - ε₀) - (μ₂ + γ + κ / 2) * (1 + α * ε₀) =
          κ / 2 - (M - 1) * ε₀ := by dsimp [M, κ]; ring
      nlinarith [mul_le_mul_of_nonneg_left hS_ge hβ.le]
    rw [sirPlanarField_snd]
    have hmul := mul_le_mul_of_nonneg_right hrate hI_nn
    simp only [V]
    linarith [show (β * (x s).1 / (1 + α * (x s).2 ^ 2) - (μ₂ + γ)) * (x s).2 =
      β * (x s).1 * (x s).2 / (1 + α * (x s).2 ^ 2) - (μ₂ + γ) * (x s).2 by ring]
  let T : ℝ := (ε₀ / η) / (κ / 2)
  have hT : 0 ≤ T := by positivity
  have hgr := le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_ineq hT
  have hV0 : V 0 = -η := by simp only [V, hx.apply_zero, x₀]
  rw [hV0, sub_zero, neg_neg] at hgr
  have hexp_ge : 1 + ε₀ / η ≤ Real.exp (κ / 2 * T) := by
    have hKT : κ / 2 * T = ε₀ / η := by dsimp [T]; field_simp [hκ.ne']
    rw [hKT]
    linarith [Real.add_one_le_exp (ε₀ / η)]
  have hIT_ge : η + ε₀ ≤ (x T).2 := by
    have hmul := mul_le_mul_of_nonneg_left hexp_ge hη.le
    have h1 : η * (1 + ε₀ / η) = η + ε₀ := by field_simp [hη.ne']
    simp only [V] at hgr
    linarith
  have hIT_lt : (x T).2 < ε₀ := by
    have hnorm := hstay T hT
    have h2 : |(x T).2| < ε₀ := by
      simpa only [Prod.snd_sub, sirDFE_snd, sub_zero, Real.norm_eq_abs] using
        (le_max_right _ _).trans_lt hnorm
    exact (le_abs_self _).trans_lt h2
  linarith

/-- Scalar barrier helper: if $g$ is continuous on $[0, \infty)$ with $g(0) > 0$, and at every
positive zero $t_* > 0$ of $g$ the two-sided derivative $g'(t_*)$ exists and is strictly positive,
then $g(t) > 0$ for all $t \ge 0$. -/
private lemma pos_of_continuousOn_of_hasDerivAt_pos_at_zero {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hg0 : 0 < g 0)
    (hpos_deriv : ∀ t > 0, g t = 0 → HasDerivAt g (g' t) t ∧ 0 < g' t) :
    ∀ t ≥ 0, 0 < g t := fun T hT ↦ by
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 T | g s ≤ 0}
  have hS_closed : IsClosed S :=
    (hg.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S :=
    hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have htstar_pos : 0 < tstar :=
    lt_of_le_of_ne hmem.1.1 fun heq ↦ by
      have h0 : g 0 ≤ 0 := heq.symm ▸ hmem.2
      linarith
  have hlt_pos : ∀ s ∈ Ico 0 tstar, 0 < g s := fun s hs ↦ by
    by_contra hle
    push Not at hle
    exact not_le_of_gt hs.2
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hle⟩)
  have hge0 : 0 ≤ g tstar := by
    have hcont : ContinuousWithinAt g (Ico 0 tstar) tstar :=
      (hg tstar hmem.1.1).mono fun _ hs ↦ hs.1
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]
      infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_pos s hs).le)
  have hzero : g tstar = 0 := le_antisymm hmem.2 hge0
  obtain ⟨hd, hd_pos⟩ := hpos_deriv tstar htstar_pos hzero
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hd.isLittleO) (half_pos hd_pos))
  let s : ℝ := max 0 (tstar - r / 2)
  have hs_mem : s ∈ Ico 0 tstar := ⟨le_max_left _ _, max_lt htstar_pos (by linarith)⟩
  have hdist : dist s tstar < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_mem.2)]
    have hge : tstar - r / 2 ≤ s := le_max_right _ _
    linarith
  have hrem := hball hdist
  rw [hzero, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hs_mem.2)] at hrem
  have hgs_pos : 0 < g s := hlt_pos s hs_mem
  have hgs_le := (abs_le.mp hrem).2
  nlinarith [hs_mem.2]

private lemma wedge_pos_of_eq_one_trap {μ₂ μ₃ γ β α ε η : ℝ} {x : ℝ → ℝ × ℝ}
    (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α) (hβ_eq : β = μ₂ + γ)
    (hε_α : α * ε ≤ 1 / 4) (hη : 0 < η)
    (hx_sol : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ
      (1 + (3 / 4) * η, -η) x)
    (hI_neg : ∀ t ≥ 0, (x t).2 < 0) (hI_abs : ∀ t ≥ 0, -(x t).2 ≤ ε) :
    ∀ t ≥ 0, 0 < ((x t).1 - 1) + (1 / 2) * (x t).2 := by
  let Z : ℝ → ℝ := fun t ↦ ((x t).1 - 1) + (1 / 2) * (x t).2
  let Z' : ℝ → ℝ := fun t ↦
    (sirPlanarField μ₂ μ₃ γ β α (x t)).1 + (1 / 2) * (sirPlanarField μ₂ μ₃ γ β α (x t)).2
  have hZ_cont : ContinuousOn Z (Ici 0) :=
    ((continuous_fst.comp_continuousOn hx_sol.continuousOn).sub continuousOn_const).add
      (continuousOn_const.mul (continuous_snd.comp_continuousOn hx_sol.continuousOn))
  have hZ0 : 0 < Z 0 := by simp only [Z, hx_sol.apply_zero]; linarith
  refine pos_of_continuousOn_of_hasDerivAt_pos_at_zero (g' := Z') hZ_cont hZ0 fun t ht hZt ↦ ?_
  have hd := hx_sol.hasDerivAt ht
  have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hdZ : HasDerivAt Z (Z' t) t := (hd1.sub_const 1).add (hd2.const_mul (1 / 2))
  refine ⟨hdZ, ?_⟩
  have hIt : (x t).2 < 0 := hI_neg t ht.le
  have hS1 : (x t).1 - 1 = -(1 / 2) * (x t).2 := by linarith
  have hαI : α * (-(x t).2) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (hI_abs t ht.le) hα.le).trans hε_α
  have hsq_le : α * (x t).2 ^ 2 ≤ (1 / 4) * (-(x t).2) := by
    have hmul := mul_le_mul_of_nonneg_right hαI (neg_pos.mpr hIt).le
    linarith [show α * (-(x t).2) * (-(x t).2) = α * (x t).2 ^ 2 by ring]
  have hIdot_neg : (sirPlanarField μ₂ μ₃ γ β α (x t)).2 < 0 := by
    rw [sirPlanarField_snd, ← hβ_eq]
    have hden : 0 < 1 + α * (x t).2 ^ 2 := by positivity
    have hfac : β * (x t).1 * (x t).2 / (1 + α * (x t).2 ^ 2) - β * (x t).2 =
        β * (x t).2 * (((x t).1 - 1) - α * (x t).2 ^ 2) / (1 + α * (x t).2 ^ 2) := by
      field_simp [hden.ne']; ring
    rw [hfac]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ hIt) (by linarith)) hden
  have hZ'_eq : Z' t = -(μ₃ / 2 + γ) * (x t).2 -
      (1 / 2) * (sirPlanarField μ₂ μ₃ γ β α (x t)).2 := by
    have hsum := sirPlanarField_add_eq μ₂ μ₃ γ β α (x t)
    simp only [Z']
    linear_combination hsum - μ₃ * hS1
  rw [hZ'_eq]
  nlinarith

/-- At the critical threshold $R_0 = 1$ (with $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\gamma \ge 0$,
and $\alpha > 0$), the disease-free equilibrium $x_{\mathrm{DFE}} = (1, 0)$ is not Lyapunov stable
in $\mathbb{R} \times \mathbb{R}$: perturbations in the center-unstable wedge
$S - 1 > -\frac{1}{2} I > 0$ experience quadratic growth in $-I(t)$ and escape a fixed ball around
$x_{\mathrm{DFE}}$. -/
theorem not_isLyapunovStable_sirDFE_of_eq_one {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : sirBasicReproductionNumber μ₂ γ β = 1) :
    ¬ IsLyapunovStable (sirPlanarField μ₂ μ₃ γ β α) sirDFE := by
  intro hstab
  have hβ_eq : β = μ₂ + γ := by
    rw [sirBasicReproductionNumber_def, div_eq_one_iff_eq hμγ.ne'] at hR₀
    exact hR₀
  have hβ : 0 < β := hβ_eq ▸ hμγ
  let ε : ℝ := min (1 / (4 * α)) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have hε_α : α * ε ≤ 1 / 4 := by
    have hle : ε ≤ 1 / (4 * α) := min_le_left _ _
    have h1 := mul_le_mul_of_nonneg_left hle hα.le
    have h2 : α * (1 / (4 * α)) = 1 / 4 := by field_simp [hα.ne']
    linarith
  obtain ⟨δ, hδ, hδ_stab⟩ := (isLyapunovStable_iff.mp hstab).2 ε hε
  let η : ℝ := min (δ / 2) (ε / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos hε)
  let x₀ : ℝ × ℝ := (1 + (3 / 4) * η, -η)
  have hx₀_norm : ‖x₀ - sirDFE‖ = η := by
    rw [sirDFE_def]
    change max |(1 + (3 / 4) * η) - 1| |-η - 0| = η
    rw [show (1 + (3 / 4) * η) - 1 = (3 / 4) * η by ring, sub_zero, abs_neg,
      abs_of_pos (by positivity : 0 < (3 / 4) * η), abs_of_pos hη, max_eq_right (by linarith)]
  obtain ⟨x, hx_sol, hx_ball⟩ := exists_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_sirPlanarField hα)
    (isCompact_closedBall sirDFE ε) (subset_univ _)
    (by rw [mem_closedBall_iff_norm, hx₀_norm]
        exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT y hy t ht ↦ by
      have hlt := hδ_stab T hT y (by rwa [hy.apply_zero])
        (by rw [hy.apply_zero, hx₀_norm]
            exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      exact mem_closedBall_iff_norm.mpr hlt.le)
  have hI_neg : ∀ t ≥ 0, (x t).2 < 0 :=
    neg_snd_of_isGlobalForwardODESol_sirPlanarField hα hx_sol (by dsimp [x₀]; linarith)
  have hI_abs : ∀ t ≥ 0, -(x t).2 ≤ ε := fun t ht ↦ by
    have hnorm : ‖x t - sirDFE‖ ≤ ε := mem_closedBall_iff_norm.mp (hx_ball t ht)
    have habs : |(x t).2| ≤ ε := by
      simpa only [Prod.snd_sub, sirDFE_snd, sub_zero, Real.norm_eq_abs] using
        (le_max_right _ _).trans hnorm
    linarith [neg_le_abs (x t).2]
  let Z : ℝ → ℝ := fun t ↦ ((x t).1 - 1) + (1 / 2) * (x t).2
  have hZ_pos : ∀ t ≥ 0, 0 < Z t :=
    wedge_pos_of_eq_one_trap hμ₃ hγ hβ hα hβ_eq hε_α hη hx_sol hI_neg hI_abs
  let u : ℝ → ℝ := fun t ↦ -(x t).2
  let u' : ℝ → ℝ := fun t ↦ -(sirPlanarField μ₂ μ₃ γ β α (x t)).2
  let c : ℝ := β / (4 * (1 + α * ε ^ 2))
  have hc : 0 < c := by positivity
  have hu_cont : ContinuousOn u (Ici 0) :=
    (continuous_snd.comp_continuousOn hx_sol.continuousOn).neg
  have hu_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' s) (Ici s) s := fun s hs ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hx_sol.hasDerivWithinAt_Ici hs)).fun_neg
  have hu'_ge : ∀ s ∈ Ici (0 : ℝ), c * u s ^ 2 ≤ u' s := fun s hs ↦ by
    have hZs : 0 < Z s := hZ_pos s hs
    have hus_pos : 0 < u s := neg_pos.mpr (hI_neg s hs)
    have hus_le : u s ≤ ε := hI_abs s hs
    have hαu : α * u s ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hus_le hα.le).trans hε_α
    have hsq_le : α * (x s).2 ^ 2 ≤ (1 / 4) * u s := by
      have hmul := mul_le_mul_of_nonneg_right hαu hus_pos.le
      linarith [show α * u s * u s = α * (x s).2 ^ 2 by simp only [u]; ring]
    have hgap : (1 / 4) * u s ≤ ((x s).1 - 1) - α * (x s).2 ^ 2 := by
      simp only [Z, u] at hZs ⊢; linarith
    have hden_pos : 0 < 1 + α * (x s).2 ^ 2 := by positivity
    have hden_le : 1 + α * (x s).2 ^ 2 ≤ 1 + α * ε ^ 2 := by
      have hsq : (x s).2 ^ 2 ≤ ε ^ 2 := by
        have h1 : |(x s).2| ≤ ε := by
          simp only [u] at hus_le
          rw [abs_of_neg (hI_neg s hs)]
          exact hus_le
        nlinarith [abs_nonneg (x s).2, sq_abs (x s).2]
      nlinarith
    have hu'_eq : u' s =
        β * u s * (((x s).1 - 1) - α * (x s).2 ^ 2) / (1 + α * (x s).2 ^ 2) := by
      simp only [u', u, sirPlanarField_snd, ← hβ_eq]
      field_simp [hden_pos.ne']
      ring
    rw [hu'_eq]
    have hden_ε : 0 < 1 + α * ε ^ 2 := by positivity
    calc c * u s ^ 2 = (β * u s * ((1 / 4) * u s)) / (1 + α * ε ^ 2) := by
          dsimp [c]; field_simp [hden_ε.ne']
      _ ≤ (β * u s * ((1 / 4) * u s)) / (1 + α * (x s).2 ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ β * u s * (((x s).1 - 1) - α * (x s).2 ^ 2) / (1 + α * (x s).2 ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgap (by positivity)) hden_pos.le
  have hu0 : u 0 = η := by simp only [u, hx_sol.apply_zero, x₀]; ring
  have hu_ge_η : ∀ t ≥ 0, η ≤ u t := fun t ht ↦ by
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun s ↦ -u s)
      (V' := fun s ↦ -u' s) (lam := 0) hu_cont.neg (fun s hs ↦ (hu_deriv s hs).fun_neg)
      (fun s hs ↦ by
        have h0 : 0 ≤ u' s := (by positivity : 0 ≤ c * u s ^ 2).trans (hu'_ge s hs)
        simpa using neg_nonpos.mpr h0) ht
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, hu0] at hle
    linarith
  let T : ℝ := ε / (c * η ^ 2) + 1
  have hT : 0 ≤ T := by positivity
  have hw_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := fun s ↦ c * η ^ 2 * s - u s) (V' := fun s ↦ c * η ^ 2 - u' s) (lam := 0)
    ((continuousOn_const.mul continuousOn_id).sub hu_cont)
    (fun s hs ↦ ((((hasDerivAt_id' s).const_mul (c * η ^ 2)).congr_deriv
      (mul_one _)).hasDerivWithinAt).fun_sub (hu_deriv s hs))
    (fun s hs ↦ by
      have hsq : η ^ 2 ≤ u s ^ 2 := by
        have hge := hu_ge_η s hs
        nlinarith
      have hge := (mul_le_mul_of_nonneg_left hsq hc.le).trans (hu'_ge s hs)
      simp only [neg_zero, zero_mul]
      linarith) hT
  simp only [zero_mul, mul_zero, zero_sub, neg_zero, Real.exp_zero, mul_one, hu0] at hw_le
  have hlin : η + ε < c * η ^ 2 * T + η := by
    have hpos : 0 < c * η ^ 2 := by positivity
    have hexp : c * η ^ 2 * T = ε + c * η ^ 2 := by dsimp [T]; field_simp [hpos.ne']
    linarith
  have huT_le : u T ≤ ε := hI_abs T hT
  linarith

/-- Whenever $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 \ge 1$,
the disease-free equilibrium $x_{\mathrm{DFE}} = (1, 0)$ is not Lyapunov stable for
`sirPlanarField`. -/
theorem not_isLyapunovStable_sirDFE_of_one_le {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 ≤ sirBasicReproductionNumber μ₂ γ β) :
    ¬ IsLyapunovStable (sirPlanarField μ₂ μ₃ γ β α) sirDFE :=
  hR₀.eq_or_lt.elim
    (fun heq ↦ not_isLyapunovStable_sirDFE_of_eq_one hμγ hμ₃ hγ hα heq.symm)
    (not_isLyapunovStable_sirDFE_of_one_lt hμγ hμ₃ hα)

/-- Necessary and sufficient threshold characterization of local asymptotic stability of
$x_{\mathrm{DFE}} = (1, 0)$ for `sirPlanarField` when $\mu_2 + \gamma > 0$, $\mu_3 > 0$,
$\gamma \ge 0$, and $\alpha > 0$: $x_{\mathrm{DFE}}$ is locally asymptotically stable if and only
if $R_0 < 1$. -/
theorem isLocallyAsymptoticallyStable_sirDFE_iff {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α) :
    IsLocallyAsymptoticallyStable (sirPlanarField μ₂ μ₃ γ β α) sirDFE ↔
      sirBasicReproductionNumber μ₂ γ β < 1 :=
  ⟨fun h ↦ lt_of_not_ge fun hge ↦
    not_isLyapunovStable_sirDFE_of_one_le hμγ hμ₃ hγ hα hge h.isLyapunovStable,
   isLocallyAsymptoticallyStable_sirDFE_of_lt_one hμγ hμ₃ hα⟩

/-- Necessary and sufficient threshold characterization of Lyapunov stability of
$x_{\mathrm{DFE}} = (1, 0)$ for `sirPlanarField` when $\mu_2 + \gamma > 0$, $\mu_3 > 0$,
$\gamma \ge 0$, and $\alpha > 0$: $x_{\mathrm{DFE}}$ is Lyapunov stable if and only if
$R_0 < 1$. -/
theorem isLyapunovStable_sirDFE_iff {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α) :
    IsLyapunovStable (sirPlanarField μ₂ μ₃ γ β α) sirDFE ↔
      sirBasicReproductionNumber μ₂ γ β < 1 :=
  ⟨fun h ↦ lt_of_not_ge fun hge ↦
    not_isLyapunovStable_sirDFE_of_one_le hμγ hμ₃ hγ hα hge h,
   fun hlt ↦ (isLocallyAsymptoticallyStable_sirDFE_of_lt_one hμγ hμ₃ hα hlt).isLyapunovStable⟩

end Papers.arxiv_2304_12864

end
