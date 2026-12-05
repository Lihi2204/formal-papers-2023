module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Serry, Sean D. Peterson, Jun
   Liu, "Euler-Bernoulli beams with contact forces: existence, uniqueness, and numerical
   solutions", arXiv:2307.02597, https://arxiv.org/abs/2307.02597v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NavierBVP
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Continuous Fourth-Order Euler-Bernoulli Beam Boundary Value Problem

Formulation, Green's function integral representation, Schauder existence theory, and
integration-by-parts uniqueness theory for the fourth-order Euler-Bernoulli beam boundary value
problem $w^{(4)} = f(x, w)$ on $[a, b]$ with Navier-type displacement and bending-moment boundary
conditions $w(a) = \alpha_1$, $w(b) = \alpha_2$, $w''(a) = \beta_1$, $w''(b) = \beta_2$, together
with the piecewise linear unilateral contact force $f(x, y) = -K (y - g(x)) \mathbf{H}(y - g(x))$,
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_02597.heaviside`, `Papers.arxiv_2307_02597.pwlContactForce`,
  `Papers.arxiv_2307_02597.continuousOn_uncurry_pwlContactForce`,
  `Papers.arxiv_2307_02597.pwlContactForce_le_zero`,
  `Papers.arxiv_2307_02597.antitone_pwlContactForce`,
  `Papers.arxiv_2307_02597.exists_lipschitzOnWith_pwlContactForce_comp`.
* `Papers.arxiv_2307_02597.IsBeamBVPSol`, `Papers.arxiv_2307_02597.IsBeamBVPSolOn`,
  `Papers.arxiv_2307_02597.isBeamBVPSol_iff_iteratedDeriv`.
* `Papers.arxiv_2307_02597.shiftedForce`, `Papers.arxiv_2307_02597.boundaryPoly`,
  `Papers.arxiv_2307_02597.dirichletGreen`, `Papers.arxiv_2307_02597.beamGreen`,
  `Papers.arxiv_2307_02597.beamGreen_scale_navierGreen0`,
  `Papers.arxiv_2307_02597.integral_dirichletGreen_iterated`,
  `Papers.arxiv_2307_02597.beamGreenLipConst`, `Papers.arxiv_2307_02597.abs_beamGreen_sub_le`.
* `Papers.arxiv_2307_02597.beamIntegralOp`, `Papers.arxiv_2307_02597.beamContinuousOp`,
  `Papers.arxiv_2307_02597.contDiffOn_four_beamIntegralOp`,
  `Papers.arxiv_2307_02597.isBeamBVPSol_iff_eqOn_beamIntegralOp`,
  `Papers.arxiv_2307_02597.schauderLipConst`, `Papers.arxiv_2307_02597.schauderDomain`,
  `Papers.arxiv_2307_02597.mapsTo_beamContinuousOp_schauderDomain`.
* `Papers.arxiv_2307_02597.exists_isBeamBVPSol`, `Papers.arxiv_2307_02597.eqOn_of_isBeamBVPSol`,
  `Papers.arxiv_2307_02597.exists_isBeamBVPSol_uniqueOn`,
  `Papers.arxiv_2307_02597.existsUnique_isBeamBVPSolOn`,
  `Papers.arxiv_2307_02597.exists_isBeamBVPSol_pwlContactForce`,
  `Papers.arxiv_2307_02597.existsUnique_isBeamBVPSolOn_pwlContactForce`.

## Source correspondence

`Main.tex` (`arXiv:2307.02597v1`):
* Section 2: fourth-order BVP `\label{eq:GeneralBVP}`, contact-force assumptions
  `\label{eq:Assumptions}`, piecewise linear contact force `\label{eq:PWLCase}` and
  signum identity `(1 + \mathrm{sign}(x)) / 2`.
* Section 4: integral equivalence `\label{eq:BVPIntegral}`,
  shifted nonlinearity `\label{eq:Fm}`, fourth-order boundary polynomial `\label{eq:wbar}`,
  Dirichlet Green's function `\label{eq:TildeG}`, Fubini identity `\label{eq:IteratedIntegral}`,
  fourth-order Green's function `\label{eq:G}`, Lipschitz bound `\label{eq:LG}`, integral operator
  `\label{eq:OperatorL}`, order-interval invariance `\label{eq:InclusionProperty}`, Schauder
  self-map `\label{eq:SelfMap}`, Theorem 1, Theorem 2, and Theorem 3.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval NNReal Topology

namespace Papers.arxiv_2307_02597

/-! ### 1. Symmetric Heaviside Function and Piecewise Linear Contact Force -/

/-- Symmetric Heaviside step function $\mathbf{H}(u) = (1 + \mathrm{sign}(u)) / 2$ taking values
$0$ on $(-\infty, 0)$, $1 / 2$ at $0$, and $1$ on $(0, \infty)$. -/
noncomputable def heaviside (u : ℝ) : ℝ := (1 + Real.sign u) / 2
/-- Definitional formula for `heaviside`. -/
theorem heaviside_def : heaviside = fun u ↦ (1 + Real.sign u) / 2 := by rfl
/-- Pointwise formula for `heaviside`. -/
theorem heaviside_apply (u : ℝ) : heaviside u = (1 + Real.sign u) / 2 := by rfl
/-- Value of `heaviside` on positive arguments. -/
theorem heaviside_of_pos {u : ℝ} (hu : 0 < u) : heaviside u = 1 := by
  rw [heaviside_apply, Real.sign_of_pos hu]; norm_num
/-- Value of `heaviside` at zero. -/
@[simp, grind =] theorem heaviside_zero : heaviside 0 = 1 / 2 := by
  rw [heaviside_apply, Real.sign_zero]; norm_num
/-- Value of `heaviside` on negative arguments. -/
theorem heaviside_of_neg {u : ℝ} (hu : u < 0) : heaviside u = 0 := by
  rw [heaviside_apply, Real.sign_of_neg hu]; norm_num
/-- Nonnegativity of `heaviside`. -/
theorem heaviside_nonneg (u : ℝ) : 0 ≤ heaviside u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [heaviside_of_neg hu]
  · rw [heaviside_zero]; norm_num
  · rw [heaviside_of_pos hu]; norm_num
/-- Upper bound `heaviside u ≤ 1`. -/
theorem heaviside_le_one (u : ℝ) : heaviside u ≤ 1 := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [heaviside_of_neg hu]; norm_num
  · rw [heaviside_zero]; norm_num
  · rw [heaviside_of_pos hu]

/-- Product identity $u \cdot \mathrm{sign}(u) = |u|$ for real numbers. -/
theorem mul_sign_eq_abs (u : ℝ) : u * Real.sign u = |u| := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.sign_of_neg hu, abs_of_neg hu]; ring
  · simp
  · rw [Real.sign_of_pos hu, abs_of_pos hu]; ring
/-- Absolute-value representation $u \mathbf{H}(u) = (u + |u|) / 2$. -/
theorem mul_heaviside_eq_add_abs_div_two (u : ℝ) : u * heaviside u = (u + |u|) / 2 := by
  rw [heaviside_apply]; linarith [mul_sign_eq_abs u]
/-- Positive-part representation $u \mathbf{H}(u) = \max(u, 0)$. -/
theorem mul_heaviside_eq_max (u : ℝ) : u * heaviside u = max u 0 := by
  rw [mul_heaviside_eq_add_abs_div_two]
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]; ring
  · rw [abs_of_nonneg h, max_eq_left h]; ring

/-- Piecewise linear unilateral spring contact force
$f(x, y) = -K (y - g(x)) \mathbf{H}(y - g(x))$ with stiffness $K$ and contact surface $g$. -/
noncomputable def pwlContactForce (K : ℝ) (g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  -K * (y - g x) * heaviside (y - g x)
/-- Definitional formula for `pwlContactForce`. -/
theorem pwlContactForce_def (K : ℝ) (g : ℝ → ℝ) :
    pwlContactForce K g = fun x y ↦ -K * (y - g x) * heaviside (y - g x) := by rfl
/-- Pointwise formula for `pwlContactForce`. -/
@[simp, grind =] theorem pwlContactForce_apply (K : ℝ) (g : ℝ → ℝ) (x y : ℝ) :
    pwlContactForce K g x y = -K * (y - g x) * heaviside (y - g x) := by rfl
/-- Positive-part representation $f(x, y) = -K \max(y - g(x), 0)$. -/
theorem pwlContactForce_eq_neg_mul_max (K : ℝ) (g : ℝ → ℝ) (x y : ℝ) :
    pwlContactForce K g x y = -K * max (y - g x) 0 := by
  rw [pwlContactForce_apply, mul_assoc, mul_heaviside_eq_max]
/-- Absolute-value-equation representation $f(x, y) = -(K / 2) ((y - g(x)) + |y - g(x)|)$. -/
theorem pwlContactForce_eq_ave (K : ℝ) (g : ℝ → ℝ) (x y : ℝ) :
    pwlContactForce K g x y = -(K / 2) * ((y - g x) + |y - g x|) := by
  rw [pwlContactForce_apply, mul_assoc, mul_heaviside_eq_add_abs_div_two]; ring

/-- Joint continuity of `pwlContactForce K g` on $[a, b] \times \mathbb{R}$ when $g$ is continuous
on $[a, b]$. -/
theorem continuousOn_uncurry_pwlContactForce {a b K : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (Function.uncurry (pwlContactForce K g)) (Icc a b ×ˢ univ) := by
  rw [show Function.uncurry (pwlContactForce K g) =
    fun p : ℝ × ℝ ↦ -(K / 2) * ((p.2 - g p.1) + |p.2 - g p.1|) from
    funext fun ⟨x, y⟩ ↦ pwlContactForce_eq_ave K g x y]
  have hsub : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 - g p.1) (Icc a b ×ˢ univ) :=
    continuousOn_snd.sub (hg.comp continuousOn_fst fun _ hp ↦ hp.1)
  exact continuousOn_const.mul (hsub.add hsub.abs)
/-- Nonpositivity $f(x, y) \le 0$ of `pwlContactForce K g` for nonnegative stiffness $K \ge 0$. -/
theorem pwlContactForce_le_zero {K : ℝ} (hK : 0 ≤ K) (g : ℝ → ℝ) (x y : ℝ) :
    pwlContactForce K g x y ≤ 0 := by
  rw [pwlContactForce_eq_neg_mul_max]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (le_max_right _ _)
/-- Monotone decreasing property of `y ↦ pwlContactForce K g x y` for $K \ge 0$. -/
theorem antitone_pwlContactForce {K : ℝ} (hK : 0 ≤ K) (g : ℝ → ℝ) (x : ℝ) :
    Antitone (pwlContactForce K g x) := fun _ _ hy ↦ by
  rw [pwlContactForce_eq_neg_mul_max, pwlContactForce_eq_neg_mul_max]
  exact mul_le_mul_of_nonpos_left (max_le_max_right 0 (sub_le_sub_right hy _)) (neg_nonpos.mpr hK)
/-- Pointwise Lipschitz bound for `pwlContactForce K g`. -/
theorem abs_pwlContactForce_sub_le (K : ℝ) (g : ℝ → ℝ) (x₁ y₁ x₂ y₂ : ℝ) :
    |pwlContactForce K g x₁ y₁ - pwlContactForce K g x₂ y₂| ≤
      |K| * (|y₁ - y₂| + |g x₁ - g x₂|) := by
  let u₁ := y₁ - g x₁; let u₂ := y₂ - g x₂
  rw [pwlContactForce_eq_ave, pwlContactForce_eq_ave,
    show -(K / 2) * (u₁ + |u₁|) - -(K / 2) * (u₂ + |u₂|) =
      -(K / 2) * ((u₁ - u₂) + (|u₁| - |u₂|)) by ring,
    abs_mul, abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have h1 : |(u₁ - u₂) + (|u₁| - |u₂|)| ≤ 2 * |u₁ - u₂| := by
    linarith [abs_add_le (u₁ - u₂) (|u₁| - |u₂|), abs_abs_sub_abs_le_abs_sub u₁ u₂]
  have h2 : |u₁ - u₂| ≤ |y₁ - y₂| + |g x₁ - g x₂| := by
    dsimp only [u₁, u₂]; rw [show (y₁ - g x₁) - (y₂ - g x₂) = (y₁ - y₂) + (g x₂ - g x₁) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_sub_comm (g x₂)])
  exact ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg K))
private lemma exists_lipschitzOnWith_of_contDiffOn_one {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) : ∃ L : ℝ≥0, LipschitzOnWith L u (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨0, by simp [Icc_eq_empty hba.not_ge]⟩
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact ⟨0, fun x hx y hy ↦ by rw [Icc_self] at hx hy; subst hx; subst hy; simp⟩
  have hd := (hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab_lt) le_rfl).nnNorm
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hd).bddAbove
  exact ⟨C, (convex_Icc a b).lipschitzOnWith_of_nnNorm_derivWithin_le
    (hu.differentiableOn one_ne_zero) fun x hx ↦ hC (mem_image_of_mem _ hx)⟩
/-- Lipschitz regularity of the composite contact force $x \mapsto f(x, w(x))$ on $[a, b]$
whenever $w, g \in C^1[a, b]$. -/
theorem exists_lipschitzOnWith_pwlContactForce_comp {a b : ℝ} (K : ℝ) {w g : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc a b)) (hg : ContDiffOn ℝ 1 g (Icc a b)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ pwlContactForce K g x (w x)) (Icc a b) := by
  obtain ⟨Lw, hLw⟩ := exists_lipschitzOnWith_of_contDiffOn_one hw
  obtain ⟨Lg, hLg⟩ := exists_lipschitzOnWith_of_contDiffOn_one hg
  refine ⟨‖K‖₊ * (Lw + Lg), LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simp only [Real.dist_eq, NNReal.coe_mul, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs]
  have hw_xy : |w x - w y| ≤ (Lw : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hLw.dist_le_mul x hx y hy
  have hg_xy : |g x - g y| ≤ (Lg : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hLg.dist_le_mul x hx y hy
  exact (abs_pwlContactForce_sub_le K g x (w x) y (w y)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hw_xy hg_xy) (abs_nonneg K)).trans_eq (by ring))

/-! ### 2. Classical Fourth-Order Beam BVP Formulation -/

/-- Classical $C^4[a, b]$ solution predicate for the fourth-order Euler-Bernoulli beam BVP
$w^{(4)} = f(x, w)$ on $[a, b]$ with boundary values $w(a) = \alpha_1$, $w(b) = \alpha_2$,
$w''(a) = \beta_1$, $w''(b) = \beta_2$. -/
def IsBeamBVPSol (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 4 w (Icc a b) ∧ w a = α₁ ∧ w b = α₂ ∧
    iteratedDerivWithin 2 w (Icc a b) a = β₁ ∧ iteratedDerivWithin 2 w (Icc a b) b = β₂ ∧
    EqOn (iteratedDerivWithin 4 w (Icc a b)) (fun x ↦ f x (w x)) (Icc a b)
/-- Definitional formula for `IsBeamBVPSol`. -/
theorem isBeamBVPSol_def (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) (w : ℝ → ℝ) :
    IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w =
      (ContDiffOn ℝ 4 w (Icc a b) ∧ w a = α₁ ∧ w b = α₂ ∧
        iteratedDerivWithin 2 w (Icc a b) a = β₁ ∧ iteratedDerivWithin 2 w (Icc a b) b = β₂ ∧
        EqOn (iteratedDerivWithin 4 w (Icc a b)) (fun x ↦ f x (w x)) (Icc a b)) := by rfl
/-- Unfolding equivalence for `IsBeamBVPSol`. -/
@[simp, grind =] theorem isBeamBVPSol_iff (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) (w : ℝ → ℝ) :
    IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w ↔
      ContDiffOn ℝ 4 w (Icc a b) ∧ w a = α₁ ∧ w b = α₂ ∧
        iteratedDerivWithin 2 w (Icc a b) a = β₁ ∧ iteratedDerivWithin 2 w (Icc a b) b = β₂ ∧
        EqOn (iteratedDerivWithin 4 w (Icc a b)) (fun x ↦ f x (w x)) (Icc a b) := by
  exact Iff.rfl
/-- Congruence of `IsBeamBVPSol` under equality on $[a, b]$. -/
theorem IsBeamBVPSol.congr_eqOn {a b α₁ α₂ β₁ β₂ : ℝ} {f : ℝ → ℝ → ℝ} {w₁ w₂ : ℝ → ℝ}
    (hab : a ≤ b) (h : IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w₁) (hEq : EqOn w₁ w₂ (Icc a b)) :
    IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w₂ := by
  have ha := left_mem_Icc.mpr hab; have hb := right_mem_Icc.mpr hab
  rcases h with ⟨hcd, hwa, hwb, hw2a, hw2b, hw4⟩
  refine ⟨hcd.congr hEq.symm, (hEq ha).symm.trans hwa, (hEq hb).symm.trans hwb, ?_, ?_, ?_⟩
  · rw [iteratedDerivWithin_congr hEq.symm ha]; exact hw2a
  · rw [iteratedDerivWithin_congr hEq.symm hb]; exact hw2b
  · intro x hx; rw [iteratedDerivWithin_congr hEq.symm hx]; dsimp only; rw [← hEq hx]; exact hw4 hx
/-- Equivalence between `IsBeamBVPSol` and the interior ordinary-derivative equation
$w^{(4)}(x) = f(x, w(x))$ on $(a, b)$ when $a < b$ and $f$ is continuous on
$[a, b] \times \mathbb{R}$. -/
theorem isBeamBVPSol_iff_iteratedDeriv {a b α₁ α₂ β₁ β₂ : ℝ} {f : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w ↔
      ContDiffOn ℝ 4 w (Icc a b) ∧ w a = α₁ ∧ w b = α₂ ∧
        iteratedDerivWithin 2 w (Icc a b) a = β₁ ∧ iteratedDerivWithin 2 w (Icc a b) b = β₂ ∧
        ∀ x ∈ Ioo a b, iteratedDeriv 4 w x = f x (w x) := by
  have hud := uniqueDiffOn_Icc hab; rw [isBeamBVPSol_iff]
  refine ⟨fun ⟨hcd, ha, hb, h2a, h2b, h4⟩ ↦ ⟨hcd, ha, hb, h2a, h2b, fun x hx ↦ ?_⟩,
    fun ⟨hcd, ha, hb, h2a, h2b, h4⟩ ↦ ⟨hcd, ha, hb, h2a, h2b, ?_⟩⟩
  · rw [← iteratedDerivWithin_eq_iteratedDeriv hud (hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2))
      (Ioo_subset_Icc_self hx)]; exact h4 (Ioo_subset_Icc_self hx)
  · have hIoo : EqOn (iteratedDerivWithin 4 w (Icc a b)) (fun x ↦ f x (w x)) (Ioo a b) :=
      fun x hx ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv hud (hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2))
          (Ioo_subset_Icc_self hx)]; exact h4 x hx
    exact hIoo.of_subset_closure (hcd.continuousOn_iteratedDerivWithin le_rfl hud)
      (hf_cont.comp (continuousOn_id.prodMk hcd.continuousOn) fun _ hx ↦ ⟨hx, mem_univ _⟩)
      Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
/-- Solution predicate on the Banach space $C([a, b], \mathbb{R})$: $w \in C([a, b], \mathbb{R})$
is the restriction to $[a, b]$ of a classical $C^4[a, b]$ solution of the fourth-order beam BVP. -/
def IsBeamBVPSolOn (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) (w : C(Icc a b, ℝ)) : Prop :=
  ∃ W : ℝ → ℝ, (∀ x : Icc a b, W x = w x) ∧ IsBeamBVPSol a b α₁ α₂ β₁ β₂ f W
/-- Definitional formula for `IsBeamBVPSolOn`. -/
theorem isBeamBVPSolOn_def (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) (w : C(Icc a b, ℝ)) :
    IsBeamBVPSolOn a b α₁ α₂ β₁ β₂ f w =
      (∃ W : ℝ → ℝ, (∀ x : Icc a b, W x = w x) ∧ IsBeamBVPSol a b α₁ α₂ β₁ β₂ f W) := by rfl
/-- Unfolding equivalence for `IsBeamBVPSolOn`. -/
@[simp, grind =]
theorem isBeamBVPSolOn_iff (a b α₁ α₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ) (w : C(Icc a b, ℝ)) :
    IsBeamBVPSolOn a b α₁ α₂ β₁ β₂ f w ↔
      ∃ W : ℝ → ℝ, (∀ x : Icc a b, W x = w x) ∧ IsBeamBVPSol a b α₁ α₂ β₁ β₂ f W := by
  exact Iff.rfl

/-! ### 3. Shifted Force, Boundary Polynomial, and Green's Functions -/

/-- Shifted nonlinearity $f_M(x, y) = f(x, y) - M$. -/
def shiftedForce (M : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := f x y - M
/-- Definitional formula for `shiftedForce`. -/
theorem shiftedForce_def (M : ℝ) (f : ℝ → ℝ → ℝ) :
    shiftedForce M f = fun x y ↦ f x y - M := by rfl
/-- Pointwise formula for `shiftedForce`. -/
@[simp, grind =] theorem shiftedForce_apply (M : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    shiftedForce M f x y = f x y - M := by rfl
/-- Joint continuity of `shiftedForce M f` on $[a, b] \times \mathbb{R}$. -/
theorem continuousOn_uncurry_shiftedForce {a b : ℝ} (M : ℝ) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    ContinuousOn (Function.uncurry (shiftedForce M f)) (Icc a b ×ˢ univ) :=
  hf_cont.sub continuousOn_const
/-- Nonpositivity of `shiftedForce M f` when $f \le M$ on $[a, b] \times \mathbb{R}$. -/
theorem shiftedForce_nonpos {a b M : ℝ} {f : ℝ → ℝ → ℝ}
    (hf_bdd : ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M) {x : ℝ} (hx : x ∈ Icc a b) (y : ℝ) :
    shiftedForce M f x y ≤ 0 := sub_nonpos.mpr (hf_bdd x hx y)
/-- Monotone decreasing property of `y ↦ shiftedForce M f x y`. -/
theorem antitone_shiftedForce (M : ℝ) {f : ℝ → ℝ → ℝ} {x : ℝ} (hf_anti : Antitone (f x)) :
    Antitone (shiftedForce M f x) := fun _ _ hy ↦ sub_le_sub_right (hf_anti hy) M
/-- Fourth-degree boundary-value polynomial $\bar{w}_M(x)$ satisfying $\bar{w}_M^{(4)} = M$ and
$\bar{w}_M(a) = \alpha_1$, $\bar{w}_M(b) = \alpha_2$, $\bar{w}_M''(a) = \beta_1$,
$\bar{w}_M''(b) = \beta_2$ for $a < b$. -/
noncomputable def boundaryPoly (a b α₁ α₂ β₁ β₂ M x : ℝ) : ℝ :=
  α₁ + ((α₂ - α₁) / (b - a) - (β₂ + 2 * β₁) * ((b - a) / 6) + M * (b - a) ^ 3 / 24) * (x - a) +
    (β₁ / 2) * (x - a) ^ 2 +
    ((β₂ - β₁) / (6 * (b - a)) - M * (b - a) / 12) * (x - a) ^ 3 + (M / 24) * (x - a) ^ 4
/-- Definitional formula for `boundaryPoly`. -/
theorem boundaryPoly_def (a b α₁ α₂ β₁ β₂ M : ℝ) :
    boundaryPoly a b α₁ α₂ β₁ β₂ M = fun x ↦
      α₁ + ((α₂ - α₁) / (b - a) - (β₂ + 2 * β₁) * ((b - a) / 6) + M * (b - a) ^ 3 / 24) *
          (x - a) + (β₁ / 2) * (x - a) ^ 2 +
        ((β₂ - β₁) / (6 * (b - a)) - M * (b - a) / 12) * (x - a) ^ 3 +
        (M / 24) * (x - a) ^ 4 := by rfl
/-- Pointwise formula for `boundaryPoly`. -/
theorem boundaryPoly_apply (a b α₁ α₂ β₁ β₂ M x : ℝ) :
    boundaryPoly a b α₁ α₂ β₁ β₂ M x =
      α₁ + ((α₂ - α₁) / (b - a) - (β₂ + 2 * β₁) * ((b - a) / 6) + M * (b - a) ^ 3 / 24) *
          (x - a) + (β₁ / 2) * (x - a) ^ 2 +
        ((β₂ - β₁) / (6 * (b - a)) - M * (b - a) / 12) * (x - a) ^ 3 +
        (M / 24) * (x - a) ^ 4 := by rfl
private lemma hasDerivAt_poly4_shift {p : ℝ → ℝ} {p' : ℝ} (c₀ c₁ c₂ c₃ c₄ a x : ℝ)
    (hp : ∀ t, p t = c₀ + c₁ * (t - a) + c₂ * (t - a) ^ 2 + c₃ * (t - a) ^ 3 + c₄ * (t - a) ^ 4)
    (hp' : p' = c₁ + 2 * c₂ * (x - a) + 3 * c₃ * (x - a) ^ 2 + 4 * c₄ * (x - a) ^ 3) :
    HasDerivAt p p' x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
  convert ((((hasDerivAt_const x c₀).fun_add (hsub.const_mul c₁)).fun_add
    ((hsub.pow 2).const_mul c₂)).fun_add ((hsub.pow 3).const_mul c₃)).fun_add
    ((hsub.pow 4).const_mul c₄) using 1
  · exact funext hp
  · rw [hp']; ring
private noncomputable def boundaryPolyDeriv1 (a b α₁ α₂ β₁ β₂ M x : ℝ) : ℝ :=
  ((α₂ - α₁) / (b - a) - (β₂ + 2 * β₁) * ((b - a) / 6) + M * (b - a) ^ 3 / 24) +
    β₁ * (x - a) + 3 * ((β₂ - β₁) / (6 * (b - a)) - M * (b - a) / 12) * (x - a) ^ 2 +
    (M / 6) * (x - a) ^ 3
private noncomputable def boundaryPolyDeriv2 (a b β₁ β₂ M x : ℝ) : ℝ :=
  β₁ + 6 * ((β₂ - β₁) / (6 * (b - a)) - M * (b - a) / 12) * (x - a) + (M / 2) * (x - a) ^ 2
private noncomputable def boundaryPolyDeriv3 (a b β₁ β₂ M x : ℝ) : ℝ :=
  6 * ((β₂ - β₁) / (6 * (b - a)) - M * (b - a) / 12) + M * (x - a)
private lemma boundaryPoly_hasDerivAt_chain (a b α₁ α₂ β₁ β₂ M x : ℝ) :
    HasDerivAt (boundaryPoly a b α₁ α₂ β₁ β₂ M) (boundaryPolyDeriv1 a b α₁ α₂ β₁ β₂ M x) x ∧
      HasDerivAt (boundaryPolyDeriv1 a b α₁ α₂ β₁ β₂ M) (boundaryPolyDeriv2 a b β₁ β₂ M x) x ∧
      HasDerivAt (boundaryPolyDeriv2 a b β₁ β₂ M) (boundaryPolyDeriv3 a b β₁ β₂ M x) x ∧
      HasDerivAt (boundaryPolyDeriv3 a b β₁ β₂ M) M x := by
  let c₁ := (α₂ - α₁) / (b - a) - (β₂ + 2 * β₁) * ((b - a) / 6) + M * (b - a) ^ 3 / 24
  let c₃ := (β₂ - β₁) / (6 * (b - a)) - M * (b - a) / 12
  exact ⟨hasDerivAt_poly4_shift α₁ c₁ (β₁ / 2) c₃ (M / 24) a x (fun _ ↦ rfl)
      (by dsimp [boundaryPolyDeriv1, c₁, c₃]; ring),
    hasDerivAt_poly4_shift c₁ β₁ (3 * c₃) (M / 6) 0 a x
      (fun _ ↦ by dsimp [boundaryPolyDeriv1, c₁, c₃]; ring)
      (by dsimp [boundaryPolyDeriv2, c₃]; ring),
    hasDerivAt_poly4_shift β₁ (6 * c₃) (M / 2) 0 0 a x
      (fun _ ↦ by dsimp [boundaryPolyDeriv2, c₃]; ring)
      (by dsimp [boundaryPolyDeriv3, c₃]; ring),
    hasDerivAt_poly4_shift (6 * c₃) M 0 0 0 a x
      (fun _ ↦ by dsimp [boundaryPolyDeriv3, c₃]; ring) (by ring)⟩
/-- Continuity of `boundaryPoly` on $\mathbb{R}$. -/
theorem continuous_boundaryPoly (a b α₁ α₂ β₁ β₂ M : ℝ) :
    Continuous (boundaryPoly a b α₁ α₂ β₁ β₂ M) := by rw [boundaryPoly_def]; fun_prop
/-- Smoothness of `boundaryPoly` on $\mathbb{R}$. -/
theorem contDiff_boundaryPoly (n : WithTop ℕ∞) (a b α₁ α₂ β₁ β₂ M : ℝ) :
    ContDiff ℝ n (boundaryPoly a b α₁ α₂ β₁ β₂ M) := by rw [boundaryPoly_def]; fun_prop
/-- Fourth-order continuous differentiability of `boundaryPoly` on $[a, b]$. -/
theorem contDiffOn_four_boundaryPoly (a b α₁ α₂ β₁ β₂ M : ℝ) :
    ContDiffOn ℝ 4 (boundaryPoly a b α₁ α₂ β₁ β₂ M) (Icc a b) :=
  (contDiff_boundaryPoly 4 a b α₁ α₂ β₁ β₂ M).contDiffOn
/-- Left displacement boundary value $\bar{w}_M(a) = \alpha_1$. -/
@[simp, grind =] theorem boundaryPoly_left (a b α₁ α₂ β₁ β₂ M : ℝ) :
    boundaryPoly a b α₁ α₂ β₁ β₂ M a = α₁ := by rw [boundaryPoly_apply]; ring
/-- Right displacement boundary value $\bar{w}_M(b) = \alpha_2$ for $a < b$. -/
theorem boundaryPoly_right {a b : ℝ} (hab : a < b) (α₁ α₂ β₁ β₂ M : ℝ) :
    boundaryPoly a b α₁ α₂ β₁ β₂ M b = α₂ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'; rw [boundaryPoly_apply]; field_simp; ring
private lemma iteratedDerivWithin_boundaryPoly_eq {a b : ℝ} (hab : a < b) (α₁ α₂ β₁ β₂ M : ℝ) :
    EqOn (iteratedDerivWithin 2 (boundaryPoly a b α₁ α₂ β₁ β₂ M) (Icc a b))
        (boundaryPolyDeriv2 a b β₁ β₂ M) (Icc a b) ∧
      EqOn (iteratedDerivWithin 4 (boundaryPoly a b α₁ α₂ β₁ β₂ M) (Icc a b))
        (fun _ ↦ M) (Icc a b) := by
  have hud := uniqueDiffOn_Icc hab
  have hd1 : EqOn (derivWithin (boundaryPoly a b α₁ α₂ β₁ β₂ M) (Icc a b))
      (boundaryPolyDeriv1 a b α₁ α₂ β₁ β₂ M) (Icc a b) := fun x hx ↦
    (boundaryPoly_hasDerivAt_chain a b α₁ α₂ β₁ β₂ M x).1.hasDerivWithinAt.derivWithin (hud x hx)
  have hd2 : EqOn (iteratedDerivWithin 2 (boundaryPoly a b α₁ α₂ β₁ β₂ M) (Icc a b))
      (boundaryPolyDeriv2 a b β₁ β₂ M) (Icc a b) := fun x hx ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hd1 (hd1 hx)]
    exact (boundaryPoly_hasDerivAt_chain a b α₁ α₂ β₁ β₂ M x).2.1.hasDerivWithinAt.derivWithin
      (hud x hx)
  have hd3 : EqOn (iteratedDerivWithin 3 (boundaryPoly a b α₁ α₂ β₁ β₂ M) (Icc a b))
      (boundaryPolyDeriv3 a b β₁ β₂ M) (Icc a b) := fun x hx ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ, derivWithin_congr hd2 (hd2 hx)]
    exact (boundaryPoly_hasDerivAt_chain a b α₁ α₂ β₁ β₂ M x).2.2.1.hasDerivWithinAt.derivWithin
      (hud x hx)
  exact ⟨hd2, fun x hx ↦ by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDerivWithin_succ, derivWithin_congr hd3 (hd3 hx)]
    exact (boundaryPoly_hasDerivAt_chain a b α₁ α₂ β₁ β₂ M x).2.2.2.hasDerivWithinAt.derivWithin
      (hud x hx)⟩
/-- Left second-derivative boundary value $\bar{w}_M''(a) = \beta_1$ for $a < b$. -/
theorem iteratedDerivWithin_two_boundaryPoly_left {a b : ℝ} (hab : a < b) (α₁ α₂ β₁ β₂ M : ℝ) :
    iteratedDerivWithin 2 (boundaryPoly a b α₁ α₂ β₁ β₂ M) (Icc a b) a = β₁ := by
  rw [(iteratedDerivWithin_boundaryPoly_eq hab α₁ α₂ β₁ β₂ M).1 (left_mem_Icc.mpr hab.le)]
  dsimp [boundaryPolyDeriv2]; ring
/-- Right second-derivative boundary value $\bar{w}_M''(b) = \beta_2$ for $a < b$. -/
theorem iteratedDerivWithin_two_boundaryPoly_right {a b : ℝ} (hab : a < b) (α₁ α₂ β₁ β₂ M : ℝ) :
    iteratedDerivWithin 2 (boundaryPoly a b α₁ α₂ β₁ β₂ M) (Icc a b) b = β₂ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [(iteratedDerivWithin_boundaryPoly_eq hab α₁ α₂ β₁ β₂ M).1 (right_mem_Icc.mpr hab.le)]
  dsimp [boundaryPolyDeriv2]; field_simp; ring
/-- Fourth derivative $\bar{w}_M^{(4)}(x) = M$ on $[a, b]$ for $a < b$. -/
theorem iteratedDerivWithin_four_boundaryPoly {a b x : ℝ} (hab : a < b) (α₁ α₂ β₁ β₂ M : ℝ)
    (hx : x ∈ Icc a b) :
    iteratedDerivWithin 4 (boundaryPoly a b α₁ α₂ β₁ β₂ M) (Icc a b) x = M :=
  (iteratedDerivWithin_boundaryPoly_eq hab α₁ α₂ β₁ β₂ M).2 hx

/-- Second-order Dirichlet Green's function $\tilde{G}(x, s)$ on $[a, b] \times [a, b]$
associated with $y'' = h$, $y(a) = y(b) = 0$. -/
noncomputable def dirichletGreen (a b x s : ℝ) : ℝ :=
  (-1 / (b - a)) * if s ≤ x then (b - x) * (s - a) else (b - s) * (x - a)
/-- Definitional formula for `dirichletGreen`. -/
theorem dirichletGreen_def (a b x s : ℝ) :
    dirichletGreen a b x s =
      (-1 / (b - a)) * if s ≤ x then (b - x) * (s - a) else (b - s) * (x - a) := by rfl
/-- Evaluation of `dirichletGreen a b x s` for $s \le x$. -/
theorem dirichletGreen_of_le (a b : ℝ) {x s : ℝ} (h : s ≤ x) :
    dirichletGreen a b x s = (-1 / (b - a)) * ((b - x) * (s - a)) := by simp [dirichletGreen, h]
/-- Evaluation of `dirichletGreen a b x s` for $x \le s$. -/
theorem dirichletGreen_of_ge (a b : ℝ) {x s : ℝ} (h : x ≤ s) :
    dirichletGreen a b x s = (-1 / (b - a)) * ((b - s) * (x - a)) := by
  rcases eq_or_lt_of_le h with rfl | hlt <;> simp [dirichletGreen, *]
/-- Symmetry $\tilde{G}(x, s) = \tilde{G}(s, x)$. -/
theorem dirichletGreen_symm (a b x s : ℝ) :
    dirichletGreen a b x s = dirichletGreen a b s x := by
  rcases le_total s x with h | h
  · rw [dirichletGreen_of_le a b h, dirichletGreen_of_ge a b h]
  · rw [dirichletGreen_of_ge a b h, dirichletGreen_of_le a b h]
/-- Joint continuity of `dirichletGreen a b` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_dirichletGreen (a b : ℝ) :
    Continuous (Function.uncurry (dirichletGreen a b)) := by
  change Continuous fun p : ℝ × ℝ ↦ (-1 / (b - a)) *
    if p.2 ≤ p.1 then (b - p.1) * (p.2 - a) else (b - p.2) * (p.1 - a)
  exact continuous_const.mul (Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_snd continuous_fst fun p hp ↦ by simp only [hp])
/-- Nonpositivity $\tilde{G}(x, s) \le 0$ for $x, s \in [a, b]$. -/
theorem dirichletGreen_nonpos {a b x s : ℝ} (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) :
    dirichletGreen a b x s ≤ 0 := by
  have hc : -1 / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr (hx.1.trans hx.2))
  rcases le_total s x with h | h
  · rw [dirichletGreen_of_le a b h]
    exact mul_nonpos_of_nonpos_of_nonneg hc
      (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hs.1))
  · rw [dirichletGreen_of_ge a b h]
    exact mul_nonpos_of_nonpos_of_nonneg hc
      (mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hx.1))
/-- Uniform bound $|\tilde{G}(x, s)| \le b - a$ for $x, s \in [a, b]$. -/
theorem abs_dirichletGreen_le {a b x s : ℝ} (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) :
    |dirichletGreen a b x s| ≤ b - a := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hab_lt
  · simp [dirichletGreen]
  have hpos : 0 < b - a := sub_pos.mpr hab_lt
  rw [abs_of_nonpos (dirichletGreen_nonpos hx hs)]
  rcases le_total s x with h | h
  · rw [dirichletGreen_of_le a b h,
      show -((-1 / (b - a)) * ((b - x) * (s - a))) = ((b - x) * (s - a)) / (b - a) by ring,
      div_le_iff₀ hpos]
    exact mul_le_mul (by linarith [hx.1]) (by linarith [hs.2]) (sub_nonneg.mpr hs.1) hpos.le
  · rw [dirichletGreen_of_ge a b h,
      show -((-1 / (b - a)) * ((b - s) * (x - a))) = ((b - s) * (x - a)) / (b - a) by ring,
      div_le_iff₀ hpos]
    exact mul_le_mul (by linarith [hs.1]) (by linarith [hx.2]) (sub_nonneg.mpr hx.1) hpos.le
private lemma abs_dirichletGreen_sub_le_one {a b x y s : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hs : s ∈ Icc a b) :
    |dirichletGreen a b x s - dirichletGreen a b y s| ≤ |x - y| := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hab_lt
  · simp [dirichletGreen]
  have hpos : 0 < b - a := sub_pos.mpr hab_lt
  have hR : ∀ {p q : ℝ}, s ≤ p → p ≤ q →
      |dirichletGreen a b p s - dirichletGreen a b q s| ≤ q - p := fun {p q} hsp hpq ↦ by
    rw [dirichletGreen_of_le a b hsp, dirichletGreen_of_le a b (hsp.trans hpq),
      show (-1 / (b - a)) * ((b - p) * (s - a)) - (-1 / (b - a)) * ((b - q) * (s - a)) =
        -((s - a) / (b - a) * (q - p)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hs.1) hpos.le) (sub_nonneg.mpr hpq))]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hpq) ((div_le_one hpos).mpr (by linarith [hs.2]))
  have hL : ∀ {p q : ℝ}, p ≤ q → q ≤ s →
      |dirichletGreen a b p s - dirichletGreen a b q s| ≤ q - p := fun {p q} hpq hqs ↦ by
    rw [dirichletGreen_of_ge a b (hpq.trans hqs), dirichletGreen_of_ge a b hqs,
      show (-1 / (b - a)) * ((b - s) * (p - a)) - (-1 / (b - a)) * ((b - s) * (q - a)) =
        (b - s) / (b - a) * (q - p) by ring,
      abs_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hs.2) hpos.le) (sub_nonneg.mpr hpq))]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hpq) ((div_le_one hpos).mpr (by linarith [hs.1]))
  suffices hord : ∀ {u v : ℝ}, u ≤ v → |dirichletGreen a b u s - dirichletGreen a b v s| ≤ v - u by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hord hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm]; exact hord hyx
  intro u v huv; rcases le_total s u with hsu | hus
  · exact hR hsu huv
  · rcases le_total v s with hvs | hsv
    · exact hL huv hvs
    · linarith [abs_sub_le (dirichletGreen a b u s) (dirichletGreen a b s s)
        (dirichletGreen a b v s), hL hus le_rfl, hR le_rfl hsv]
/-- Lipschitz bound $|\tilde{G}(x, s) - \tilde{G}(y, s)| \le 3 |x - y|$ for $x, y, s \in [a, b]$. -/
theorem abs_dirichletGreen_sub_le {a b x y s : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hs : s ∈ Icc a b) :
    |dirichletGreen a b x s - dirichletGreen a b y s| ≤ 3 * |x - y| :=
  (abs_dirichletGreen_sub_le_one hx hy hs).trans (by linarith [abs_nonneg (x - y)])
private lemma dirichletGreen_scale {a b : ℝ} (hab : a < b) (u τ : ℝ) :
    dirichletGreen a b (a + (b - a) * u) (a + (b - a) * τ) =
      (b - a) * dirichletGreen 0 1 u τ := by
  have hpos : 0 < b - a := sub_pos.mpr hab; have hne : b - a ≠ 0 := hpos.ne'
  rcases le_total τ u with h | h
  · rw [dirichletGreen_of_le a b (add_le_add_right (mul_le_mul_of_nonneg_left h hpos.le) a),
      dirichletGreen_of_le 0 1 h]; field_simp; ring
  · rw [dirichletGreen_of_ge a b (add_le_add_right (mul_le_mul_of_nonneg_left h hpos.le) a),
      dirichletGreen_of_ge 0 1 h]; field_simp; ring

/-- Fourth-order Euler-Bernoulli Green's function
$G(x, s) = \int_a^b \tilde{G}(x, t) \tilde{G}(t, s)\,\mathrm{d}t$. -/
noncomputable def beamGreen (a b x s : ℝ) : ℝ :=
  ∫ t in a..b, dirichletGreen a b x t * dirichletGreen a b t s
/-- Definitional formula for `beamGreen`. -/
theorem beamGreen_def (a b : ℝ) :
    beamGreen a b = fun x s ↦ ∫ t in a..b, dirichletGreen a b x t * dirichletGreen a b t s := by rfl
/-- Pointwise formula for `beamGreen`. -/
theorem beamGreen_apply (a b x s : ℝ) :
    beamGreen a b x s = ∫ t in a..b, dirichletGreen a b x t * dirichletGreen a b t s := by rfl
/-- Symmetry $G(x, s) = G(s, x)$ of `beamGreen`. -/
theorem beamGreen_symm (a b x s : ℝ) : beamGreen a b x s = beamGreen a b s x :=
  intervalIntegral.integral_congr fun t _ ↦ by
    rw [dirichletGreen_symm a b x t, dirichletGreen_symm a b t s, mul_comm]
private lemma beamGreen_zero_one_eq_navierGreen0 {u τ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : beamGreen 0 1 u τ = ODE.navierGreen0 u τ := by
  suffices hord : ∀ {v σ : ℝ}, v ∈ Icc (0 : ℝ) 1 → σ ∈ Icc (0 : ℝ) 1 → σ ≤ v →
      beamGreen 0 1 v σ = ODE.navierGreen0 v σ by
    rcases le_total τ u with hle | hge
    · exact hord hu hτ hle
    · rw [beamGreen_symm, ODE.navierGreen0_symm]; exact hord hτ hu hge
  intro v σ hv hσ hσv
  let f : ℝ → ℝ := fun t ↦ dirichletGreen 0 1 v t * dirichletGreen 0 1 t σ
  have hint : ∀ c d : ℝ, IntervalIntegrable f volume c d := fun c d ↦
    (((continuous_dirichletGreen 0 1).comp (continuous_const.prodMk continuous_id)).mul
      ((continuous_dirichletGreen 0 1).comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable c d
  have hsplit : ∫ t in (0 : ℝ)..1, f t =
      ((∫ t in (0 : ℝ)..σ, f t) + ∫ t in σ..v, f t) + ∫ t in v..1, f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint 0 σ) (hint σ v),
      intervalIntegral.integral_add_adjacent_intervals (hint 0 v) (hint v 1)]
  have hI1 : ∫ t in (0 : ℝ)..σ, f t = (1 - v) * (1 - σ) * σ ^ 3 / 3 := by
    have hc : ∫ t in (0 : ℝ)..σ, f t = ∫ t in (0 : ℝ)..σ, ((1 - v) * (1 - σ)) * t ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        have ht' := uIcc_of_le hσ.1 ▸ ht
        dsimp [f]; rw [dirichletGreen_of_le 0 1 (ht'.2.trans hσv), dirichletGreen_of_ge 0 1 ht'.2]
        ring
    have hi : IntervalIntegrable (fun t : ℝ ↦ ((1 - v) * (1 - σ)) * t ^ 2) volume 0 σ :=
      (by fun_prop : Continuous fun t : ℝ ↦ ((1 - v) * (1 - σ)) * t ^ 2).intervalIntegrable 0 σ
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z : ℝ ↦ ((1 - v) * (1 - σ) / 3) * z ^ 3)
      (fun t _ ↦ ((hasDerivAt_pow 3 t).const_mul ((1 - v) * (1 - σ) / 3)).congr_deriv (by ring))
      hi]; ring
  have hI2 : ∫ t in σ..v, f t = (1 - v) * σ * ((v ^ 2 - σ ^ 2) / 2 - (v ^ 3 - σ ^ 3) / 3) := by
    have hc : ∫ t in σ..v, f t = ∫ t in σ..v, ((1 - v) * σ) * (t - t ^ 2) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        have ht' := uIcc_of_le hσv ▸ ht
        dsimp [f]; rw [dirichletGreen_of_le 0 1 ht'.2, dirichletGreen_of_le 0 1 ht'.1]; ring
    have hi : IntervalIntegrable (fun t : ℝ ↦ ((1 - v) * σ) * (t - t ^ 2)) volume σ v :=
      (by fun_prop : Continuous fun t : ℝ ↦ ((1 - v) * σ) * (t - t ^ 2)).intervalIntegrable σ v
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z : ℝ ↦ ((1 - v) * σ) * (z ^ 2 / 2 - z ^ 3 / 3))
      (fun t _ ↦ ((((hasDerivAt_pow 2 t).div_const 2).fun_sub
        ((hasDerivAt_pow 3 t).div_const 3)).const_mul ((1 - v) * σ)).congr_deriv (by ring))
      hi]; ring
  have hI3 : ∫ t in v..1, f t = v * σ * (1 - v) ^ 3 / 3 := by
    have hc : ∫ t in v..1, f t = ∫ t in v..1, v * σ * (1 - t) ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        have ht' := uIcc_of_le hv.2 ▸ ht
        dsimp [f]; rw [dirichletGreen_of_ge 0 1 ht'.1, dirichletGreen_of_le 0 1 (hσv.trans ht'.1)]
        ring
    have hi : IntervalIntegrable (fun t : ℝ ↦ v * σ * (1 - t) ^ 2) volume v 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ v * σ * (1 - t) ^ 2).intervalIntegrable v 1
    have hd : ∀ t ∈ [[v, (1 : ℝ)]], HasDerivAt
        (fun z : ℝ ↦ -(v * σ / 3) * (1 - z) ^ 3) (v * σ * (1 - t) ^ 2) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact ((h1.pow 3).const_mul (-(v * σ / 3))).congr_deriv (by ring)
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; ring
  change ∫ t in (0 : ℝ)..1, f t = ODE.navierGreen0 v σ
  rw [hsplit, hI1, hI2, hI3, ODE.navierGreen0_of_le hσv]; ring
/-- Affine scaling identity relating `beamGreen a b` on $[a, b]$ to `ODE.navierGreen0` on
$[0, 1]$: $G(a + (b - a) u, a + (b - a) \tau) = (b - a)^3 G_0(u, \tau)$. -/
theorem beamGreen_scale_navierGreen0 {a b u τ : ℝ} (hab : a < b)
    (hu : u ∈ Icc 0 1) (hτ : τ ∈ Icc 0 1) :
    beamGreen a b (a + (b - a) * u) (a + (b - a) * τ) = (b - a) ^ 3 * ODE.navierGreen0 u τ := by
  rw [beamGreen_apply]
  have hcomp := intervalIntegral.smul_integral_comp_add_mul
    (f := fun t ↦ dirichletGreen a b (a + (b - a) * u) t * dirichletGreen a b t (a + (b - a) * τ))
    (a := (0 : ℝ)) (b := 1) (b - a) a
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at hcomp
  rw [← hcomp, ← beamGreen_zero_one_eq_navierGreen0 hu hτ, beamGreen_apply]
  have hcongr : (∫ x in (0 : ℝ)..1,
        dirichletGreen a b (a + (b - a) * u) (a + (b - a) * x) *
          dirichletGreen a b (a + (b - a) * x) (a + (b - a) * τ)) =
      (b - a) ^ 2 * ∫ x in (0 : ℝ)..1, dirichletGreen 0 1 u x * dirichletGreen 0 1 x τ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [dirichletGreen_scale hab u x, dirichletGreen_scale hab x τ]; ring
  rw [hcongr]; ring
/-- Closed-form expression for `beamGreen a b x s` on $[a, b] \times [a, b]$ in terms of
`ODE.navierGreen0`. -/
theorem beamGreen_eq_navierGreen0 {a b x s : ℝ} (hab : a < b)
    (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) :
    beamGreen a b x s =
      (b - a) ^ 3 * ODE.navierGreen0 ((x - a) / (b - a)) ((s - a) / (b - a)) := by
  have hpos : 0 < b - a := sub_pos.mpr hab; have hne : b - a ≠ 0 := hpos.ne'
  have h := beamGreen_scale_navierGreen0 hab
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le, (div_le_one hpos).mpr (sub_le_sub_right hx.2 a)⟩
    ⟨div_nonneg (sub_nonneg.mpr hs.1) hpos.le, (div_le_one hpos).mpr (sub_le_sub_right hs.2 a)⟩
  rwa [mul_div_cancel₀ _ hne, add_sub_cancel, mul_div_cancel₀ _ hne, add_sub_cancel] at h
/-- Nonnegativity $G(x, s) \ge 0$ on $[a, b] \times [a, b]$. -/
theorem beamGreen_nonneg {a b x s : ℝ} (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) :
    0 ≤ beamGreen a b x s :=
  intervalIntegral.integral_nonneg (hx.1.trans hx.2) fun _ ht ↦
    mul_nonneg_of_nonpos_of_nonpos (dirichletGreen_nonpos hx ht) (dirichletGreen_nonpos ht hs)
/-- Joint continuity of `beamGreen a b` on $[a, b] \times [a, b]$. -/
theorem continuousOn_beamGreen (a b : ℝ) :
    ContinuousOn (Function.uncurry (beamGreen a b)) (Icc a b ×ˢ Icc a b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hc : Continuous fun p : ℝ × ℝ ↦ (b - a) ^ 3 *
        ODE.navierGreen0 ((p.1 - a) / (b - a)) ((p.2 - a) / (b - a)) :=
      continuous_const.mul (ODE.continuous_navierGreen0.comp
        (((continuous_fst.sub continuous_const).div_const (b - a)).prodMk
          ((continuous_snd.sub continuous_const).div_const (b - a))))
    exact hc.continuousOn.congr fun ⟨x, s⟩ hp ↦ beamGreen_eq_navierGreen0 hab hp.1 hp.2
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun ⟨x, s⟩ _ ↦ by simp [beamGreen]
  · simp [Icc_eq_empty hba.not_ge]
/-- Continuity of $s \mapsto G(x, s)$ on $[a, b]$ for $x \in [a, b]$. -/
theorem continuousOn_beamGreen_right {a b x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousOn (beamGreen a b x) (Icc a b) :=
  (continuousOn_beamGreen a b).comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨hx, hs⟩
private lemma intervalIntegrable_beamGreen_mul {a b x : ℝ} {φ : ℝ → ℝ}
    (hx : x ∈ Icc a b) (hφ : ContinuousOn φ (Icc a b)) :
    IntervalIntegrable (fun s ↦ beamGreen a b x s * φ s) volume a b :=
  ((continuousOn_beamGreen_right hx).mul hφ).intervalIntegrable_of_Icc (hx.1.trans hx.2)
/-- Fubini iterated-integral identity
$\int_a^b \tilde{G}(x, s) (\int_a^b \tilde{G}(s, t) \varphi(t)\,\mathrm{d}t)\,\mathrm{d}s =
\int_a^b G(x, s) \varphi(s)\,\mathrm{d}s$ for continuous $\varphi$ on $[a, b]$. -/
theorem integral_dirichletGreen_iterated {a b : ℝ} {φ : ℝ → ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (x : ℝ) :
    (∫ s in a..b, dirichletGreen a b x s * ∫ t in a..b, dirichletGreen a b s t * φ t) =
      ∫ s in a..b, beamGreen a b x s * φ s := by
  let F : ℝ → ℝ → ℝ := fun s t ↦ dirichletGreen a b x s * (dirichletGreen a b s t * φ t)
  have hF_cont : ContinuousOn F.uncurry (Icc a b ×ˢ Icc a b) :=
    ((continuous_dirichletGreen a b).comp (continuous_const.prodMk continuous_fst)).continuousOn.mul
      ((continuous_dirichletGreen a b).continuousOn.mul
        (hφ.comp continuousOn_snd fun _ hp ↦ hp.2))
  have hsub : uIoc a b ×ˢ uIoc a b ⊆ Icc a b ×ˢ Icc a b :=
    uIoc_of_le hab ▸ prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hF_int : IntegrableOn F.uncurry (uIoc a b ×ˢ uIoc a b) :=
    (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  rw [intervalIntegral.integral_congr (g := fun s ↦ ∫ t in a..b, F s t)
      (fun s _ ↦ (intervalIntegral.integral_const_mul _ _).symm),
    MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp [F, beamGreen]; simp_rw [← mul_assoc]; exact intervalIntegral.integral_mul_const _ _

/-- Lipschitz constant $L_G = 3 \sup_{s \in [a, b]} \int_a^b |\tilde{G}(t, s)|\,\mathrm{d}t$ for
the fourth-order Green's function `beamGreen a b`. -/
noncomputable def beamGreenLipConst (a b : ℝ) : ℝ :=
  3 * ⨆ s : Icc a b, ∫ t in a..b, |dirichletGreen a b t s|
/-- Definitional formula for `beamGreenLipConst`. -/
theorem beamGreenLipConst_def (a b : ℝ) :
    beamGreenLipConst a b = 3 * ⨆ s : Icc a b, ∫ t in a..b, |dirichletGreen a b t s| := by rfl
private lemma integral_abs_dirichletGreen_le {a b s : ℝ} (hs : s ∈ Icc a b) :
    ∫ t in a..b, |dirichletGreen a b t s| ≤ (b - a) ^ 2 := by
  have hint : IntervalIntegrable (fun t ↦ |dirichletGreen a b t s|) volume a b :=
    (((continuous_dirichletGreen a b).comp
      (continuous_id.prodMk continuous_const)).abs).intervalIntegrable a b
  exact (intervalIntegral.integral_mono_on (hs.1.trans hs.2) hint intervalIntegrable_const
    fun _ ht ↦ abs_dirichletGreen_le ht hs).trans_eq
    (by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring)
private lemma bddAbove_integral_abs_dirichletGreen (a b : ℝ) :
    BddAbove (range fun s : Icc a b ↦ ∫ t in a..b, |dirichletGreen a b t s|) :=
  ⟨(b - a) ^ 2, by rintro _ ⟨s, rfl⟩; exact integral_abs_dirichletGreen_le s.2⟩
/-- Nonnegativity $0 \le L_G$ for $a \le b$. -/
theorem beamGreenLipConst_nonneg {a b : ℝ} (hab : a ≤ b) : 0 ≤ beamGreenLipConst a b := by
  rw [beamGreenLipConst_def]
  exact mul_nonneg (by norm_num) ((intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _)
    |>.trans (le_ciSup (bddAbove_integral_abs_dirichletGreen a b) ⟨a, left_mem_Icc.mpr hab⟩))
/-- Upper bound $L_G \le 3 (b - a)^2$ for $a \le b$. -/
theorem beamGreenLipConst_le {a b : ℝ} (hab : a ≤ b) :
    beamGreenLipConst a b ≤ 3 * (b - a) ^ 2 := by
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  rw [beamGreenLipConst_def]
  exact mul_le_mul_of_nonneg_left
    (ciSup_le fun s ↦ integral_abs_dirichletGreen_le s.2) (by norm_num)
/-- Lipschitz bound $|G(x, s) - G(y, s)| \le L_G |x - y|$ for $x, y, s \in [a, b]$. -/
theorem abs_beamGreen_sub_le_lipConst {a b x y s : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hs : s ∈ Icc a b) :
    |beamGreen a b x s - beamGreen a b y s| ≤ beamGreenLipConst a b * |x - y| := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hcont_x : Continuous fun t ↦ dirichletGreen a b x t * dirichletGreen a b t s :=
    ((continuous_dirichletGreen a b).comp (continuous_const.prodMk continuous_id)).mul
      ((continuous_dirichletGreen a b).comp (continuous_id.prodMk continuous_const))
  have hcont_y : Continuous fun t ↦ dirichletGreen a b y t * dirichletGreen a b t s :=
    ((continuous_dirichletGreen a b).comp (continuous_const.prodMk continuous_id)).mul
      ((continuous_dirichletGreen a b).comp (continuous_id.prodMk continuous_const))
  have hcont_g : Continuous fun t ↦ |dirichletGreen a b t s| :=
    ((continuous_dirichletGreen a b).comp (continuous_id.prodMk continuous_const)).abs
  have hsub_eq : beamGreen a b x s - beamGreen a b y s =
      ∫ t in a..b, (dirichletGreen a b x t - dirichletGreen a b y t) * dirichletGreen a b t s := by
    rw [beamGreen_apply, beamGreen_apply, ← intervalIntegral.integral_sub
      (hcont_x.intervalIntegrable a b) (hcont_y.intervalIntegrable a b)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsub_eq]
  calc |∫ t in a..b, (dirichletGreen a b x t - dirichletGreen a b y t) * dirichletGreen a b t s|
      ≤ ∫ t in a..b, |(dirichletGreen a b x t - dirichletGreen a b y t) * dirichletGreen a b t s| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, (3 * |x - y|) * |dirichletGreen a b t s| :=
        intervalIntegral.integral_mono_on hab
          (((hcont_x.sub hcont_y).congr fun _ ↦ by dsimp only [Pi.sub_apply]; ring).abs
            |>.intervalIntegrable a b)
          ((hcont_g.intervalIntegrable a b).const_mul _) fun t ht ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right
              (abs_dirichletGreen_sub_le hx hy ht) (abs_nonneg _)
    _ = 3 * (∫ t in a..b, |dirichletGreen a b t s|) * |x - y| := by
        rw [intervalIntegral.integral_const_mul]; ring
    _ ≤ beamGreenLipConst a b * |x - y| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (le_ciSup (bddAbove_integral_abs_dirichletGreen a b) ⟨s, hs⟩) (by norm_num))
        (abs_nonneg _)
/-- Explicit Lipschitz bound $|G(x, s) - G(y, s)| \le 3 (b - a)^2 |x - y|$ for
$x, y, s \in [a, b]$. -/
theorem abs_beamGreen_sub_le {a b x y s : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hs : s ∈ Icc a b) :
    |beamGreen a b x s - beamGreen a b y s| ≤ 3 * (b - a) ^ 2 * |x - y| :=
  (abs_beamGreen_sub_le_lipConst hx hy hs).trans
    (mul_le_mul_of_nonneg_right (beamGreenLipConst_le (hx.1.trans hx.2)) (abs_nonneg _))

/-! ### 4. Integral Operator $\mathcal{L}$, Regularity, and BVP Equivalence -/

/-- Nonlinear Hammerstein integral operator
$\mathcal{L}[v](x) = \bar{w}_M(x) + \int_a^b G(x, s) f_M(s, v(s))\,\mathrm{d}s$. -/
noncomputable def beamIntegralOp (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  boundaryPoly a b α₁ α₂ β₁ β₂ M x + ∫ s in a..b, beamGreen a b x s * shiftedForce M f s (v s)
/-- Definitional formula for `beamIntegralOp`. -/
theorem beamIntegralOp_def (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (v : ℝ → ℝ) :
    beamIntegralOp a b α₁ α₂ β₁ β₂ M f v = fun x ↦
      boundaryPoly a b α₁ α₂ β₁ β₂ M x +
        ∫ s in a..b, beamGreen a b x s * shiftedForce M f s (v s) := by rfl
/-- Pointwise formula for `beamIntegralOp`. -/
theorem beamIntegralOp_apply (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (x : ℝ) :
    beamIntegralOp a b α₁ α₂ β₁ β₂ M f v x =
      boundaryPoly a b α₁ α₂ β₁ β₂ M x +
        ∫ s in a..b, beamGreen a b x s * shiftedForce M f s (v s) := by rfl

/-- Iterated second-order Green's function representation of `beamIntegralOp`:
$\mathcal{L}[v](x) = \bar{w}_M(x) +
\int_a^b \tilde{G}(x, s) (\int_a^b \tilde{G}(s, t) f_M(t, v(t))\,\mathrm{d}t)\,\mathrm{d}s$. -/
theorem beamIntegralOp_eq_iterated_dirichletGreen {a b α₁ α₂ β₁ β₂ : ℝ} (M : ℝ)
    {f : ℝ → ℝ → ℝ} {v : ℝ → ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hv : ContinuousOn v (Icc a b)) (x : ℝ) :
    beamIntegralOp a b α₁ α₂ β₁ β₂ M f v x =
      boundaryPoly a b α₁ α₂ β₁ β₂ M x +
        ∫ s in a..b, dirichletGreen a b x s *
          ∫ t in a..b, dirichletGreen a b s t * shiftedForce M f t (v t) := by
  have hφ : ContinuousOn (fun t ↦ shiftedForce M f t (v t)) (Icc a b) :=
    (continuousOn_uncurry_shiftedForce M hf_cont).comp
      (continuousOn_id.prodMk hv) fun _ ht ↦ ⟨ht, mem_univ _⟩
  rw [beamIntegralOp_apply, integral_dirichletGreen_iterated hab hφ x]
/-- Congruence of `beamIntegralOp` under equality of $v_1, v_2$ on $[a, b]$. -/
theorem beamIntegralOp_congr_eqOn {a b α₁ α₂ β₁ β₂ M : ℝ} {f : ℝ → ℝ → ℝ} {v₁ v₂ : ℝ → ℝ}
    (hab : a ≤ b) (hEq : EqOn v₁ v₂ (Icc a b)) (x : ℝ) :
    beamIntegralOp a b α₁ α₂ β₁ β₂ M f v₁ x = beamIntegralOp a b α₁ α₂ β₁ β₂ M f v₂ x := by
  simp only [beamIntegralOp_apply, add_right_inj]
  exact intervalIntegral.integral_congr fun s hs ↦ by rw [hEq (uIcc_of_le hab ▸ hs)]
private lemma iteratedDerivWithin_comp_affine {s₁ s₂ : Set ℝ} (hs₁ : UniqueDiffOn ℝ s₁)
    (hs₂ : UniqueDiffOn ℝ s₂) {c d : ℝ} (hmaps : MapsTo (fun t ↦ c + d * t) s₁ s₂)
    (n : ℕ) {w : ℝ → ℝ} (hw : ContDiffOn ℝ n w s₂) {t : ℝ} (ht : t ∈ s₁) :
    iteratedDerivWithin n (fun z ↦ w (c + d * z)) s₁ t =
      d ^ n * iteratedDerivWithin n w s₂ (c + d * t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hEq : EqOn (iteratedDerivWithin n (fun z ↦ w (c + d * z)) s₁)
        (fun z ↦ d ^ n * iteratedDerivWithin n w s₂ (c + d * z)) s₁ := fun _ hz ↦ ih hw.of_succ hz
    have hdiff_n := hw.differentiableOn_iteratedDerivWithin
      (Nat.cast_lt.mpr n.lt_succ_self) hs₂ _ (hmaps ht)
    have haff : HasDerivWithinAt (fun z : ℝ ↦ c + d * z) d s₁ t :=
      ((hasDerivWithinAt_const t s₁ c).fun_add
        ((hasDerivWithinAt_id t s₁).const_mul d)).congr_deriv (by ring)
    have hcomp : HasDerivWithinAt (fun z ↦ d ^ n * iteratedDerivWithin n w s₂ (c + d * z))
        (d ^ n * (d • derivWithin (iteratedDerivWithin n w s₂) s₂ (c + d * t))) s₁ t :=
      (hdiff_n.hasDerivWithinAt.scomp t haff hmaps).const_mul (d ^ n)
    rw [iteratedDerivWithin_succ, derivWithin_congr hEq (hEq ht), hcomp.derivWithin (hs₁ t ht),
      iteratedDerivWithin_succ, smul_eq_mul]; ring
private lemma integral_beamGreen_eq_navierGreenOp {a b : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    (∫ s in a..b, beamGreen a b x s * φ s) =
      ODE.navierGreenOp (fun τ ↦ (b - a) ^ 4 * φ (a + (b - a) * τ)) ((x - a) / (b - a)) := by
  have hpos : 0 < b - a := sub_pos.mpr hab; have hne : b - a ≠ 0 := hpos.ne'
  have hu : (x - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le, (div_le_one hpos).mpr (sub_le_sub_right hx.2 a)⟩
  have hcomp := intervalIntegral.smul_integral_comp_add_mul
    (f := fun s ↦ beamGreen a b x s * φ s) (a := (0 : ℝ)) (b := 1) (b - a) a
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at hcomp
  rw [← hcomp, ODE.navierGreenOp_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hx_eq : a + (b - a) * ((x - a) / (b - a)) = x := by
    rw [mul_div_cancel₀ _ hne, add_sub_cancel]
  rw [← hx_eq, beamGreen_scale_navierGreen0 hab hu (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hτ), hx_eq]
  ring
private lemma beamIntegralOp_props {a b α₁ α₂ β₁ β₂ : ℝ} (M : ℝ) {f : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hab : a < b) (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hv : ContinuousOn v (Icc a b)) :
    ContDiffOn ℝ 4 (beamIntegralOp a b α₁ α₂ β₁ β₂ M f v) (Icc a b) ∧
      beamIntegralOp a b α₁ α₂ β₁ β₂ M f v a = α₁ ∧
      beamIntegralOp a b α₁ α₂ β₁ β₂ M f v b = α₂ ∧
      iteratedDerivWithin 2 (beamIntegralOp a b α₁ α₂ β₁ β₂ M f v) (Icc a b) a = β₁ ∧
      iteratedDerivWithin 2 (beamIntegralOp a b α₁ α₂ β₁ β₂ M f v) (Icc a b) b = β₂ ∧
      EqOn (iteratedDerivWithin 4 (beamIntegralOp a b α₁ α₂ β₁ β₂ M f v) (Icc a b))
        (fun x ↦ f x (v x)) (Icc a b) := by
  have hpos : 0 < b - a := sub_pos.mpr hab; have hne : b - a ≠ 0 := hpos.ne'
  have hud := uniqueDiffOn_Icc hab; have hud01 := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  let φ : ℝ → ℝ := fun s ↦ shiftedForce M f s (v s)
  let ψ : ℝ → ℝ := fun τ ↦ (b - a) ^ 4 * φ (a + (b - a) * τ)
  have hmaps01 : MapsTo (fun τ ↦ a + (b - a) * τ) (Icc 0 1) (Icc a b) := fun τ hτ ↦
    ⟨by nlinarith [hτ.1, hpos], by nlinarith [hτ.2, hpos]⟩
  have hmaps_ab : MapsTo (fun x ↦ -a / (b - a) + (1 / (b - a)) * x) (Icc a b) (Icc 0 1) :=
    fun x hx ↦ by
      dsimp only; rw [show -a / (b - a) + (1 / (b - a)) * x = (x - a) / (b - a) by ring]
      exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right hx.2 a)⟩
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := continuousOn_const.mul
    (((continuousOn_uncurry_shiftedForce M hf_cont).comp
      (continuousOn_id.prodMk hv) fun _ hs ↦ ⟨hs, mem_univ _⟩).comp (by fun_prop) hmaps01)
  let V := ODE.navierGreenOp ψ
  let U : ℝ → ℝ := fun x ↦ V (-a / (b - a) + (1 / (b - a)) * x)
  have hV_cd := ODE.contDiffOn_four_navierGreenOp hψ_cont
  have hU_cd : ContDiffOn ℝ 4 U (Icc a b) := hV_cd.comp (by fun_prop) hmaps_ab
  let P := boundaryPoly a b α₁ α₂ β₁ β₂ M
  have hP_cd := contDiffOn_four_boundaryPoly a b α₁ α₂ β₁ β₂ M
  have hEq : EqOn (beamIntegralOp a b α₁ α₂ β₁ β₂ M f v) (fun x ↦ P x + U x) (Icc a b) :=
    fun x hx ↦ by
      rw [beamIntegralOp_apply, integral_beamGreen_eq_navierGreenOp hab hx]; dsimp [U, V, ψ, φ, P]
      rw [show -a / (b - a) + 1 / (b - a) * x = (x - a) / (b - a) by ring]
  have ha := left_mem_Icc.mpr hab.le; have hb := right_mem_Icc.mpr hab.le
  refine ⟨(hP_cd.add hU_cd).congr hEq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEq ha]; dsimp only [P, U, V]
    rw [show -a / (b - a) + 1 / (b - a) * a = 0 by field_simp; ring,
      ODE.navierGreenOp_zero_left, add_zero]; exact boundaryPoly_left a b α₁ α₂ β₁ β₂ M
  · rw [hEq hb]; dsimp only [P, U, V]
    rw [show -a / (b - a) + 1 / (b - a) * b = 1 by field_simp; ring,
      ODE.navierGreenOp_one_left, add_zero]; exact boundaryPoly_right hab α₁ α₂ β₁ β₂ M
  · rw [iteratedDerivWithin_congr hEq ha, iteratedDerivWithin_fun_add ha hud
      (hP_cd.contDiffWithinAt ha |>.of_le (by norm_num))
      (hU_cd.contDiffWithinAt ha |>.of_le (by norm_num)),
      iteratedDerivWithin_comp_affine hud hud01 hmaps_ab 2 (hV_cd.of_le (by norm_num)) ha,
      show -a / (b - a) + 1 / (b - a) * a = 0 by field_simp; ring,
      ODE.iteratedDerivWithin_two_navierGreenOp_zero hψ_cont, mul_zero, add_zero]
    exact iteratedDerivWithin_two_boundaryPoly_left hab α₁ α₂ β₁ β₂ M
  · rw [iteratedDerivWithin_congr hEq hb, iteratedDerivWithin_fun_add hb hud
      (hP_cd.contDiffWithinAt hb |>.of_le (by norm_num))
      (hU_cd.contDiffWithinAt hb |>.of_le (by norm_num)),
      iteratedDerivWithin_comp_affine hud hud01 hmaps_ab 2 (hV_cd.of_le (by norm_num)) hb,
      show -a / (b - a) + 1 / (b - a) * b = 1 by field_simp; ring,
      ODE.iteratedDerivWithin_two_navierGreenOp_one hψ_cont, mul_zero, add_zero]
    exact iteratedDerivWithin_two_boundaryPoly_right hab α₁ α₂ β₁ β₂ M
  · intro x hx
    rw [iteratedDerivWithin_congr hEq hx, iteratedDerivWithin_fun_add hx hud
      (hP_cd.contDiffWithinAt hx) (hU_cd.contDiffWithinAt hx),
      iteratedDerivWithin_four_boundaryPoly hab α₁ α₂ β₁ β₂ M hx,
      iteratedDerivWithin_comp_affine hud hud01 hmaps_ab 4 hV_cd hx,
      ODE.iteratedDerivWithin_four_navierGreenOp hψ_cont (hmaps_ab hx)]
    dsimp [ψ, φ]
    rw [show a + (b - a) * (-a / (b - a) + 1 / (b - a) * x) = x by field_simp; ring,
      shiftedForce_apply]; field_simp; ring
/-- Fourth-order $C^4[a, b]$ regularity of `beamIntegralOp` applied to any continuous $v$ on
$[a, b]$ when $a < b$. -/
theorem contDiffOn_four_beamIntegralOp {a b α₁ α₂ β₁ β₂ : ℝ} (M : ℝ) {f : ℝ → ℝ → ℝ}
    {v : ℝ → ℝ} (hab : a < b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hv : ContinuousOn v (Icc a b)) :
    ContDiffOn ℝ 4 (beamIntegralOp a b α₁ α₂ β₁ β₂ M f v) (Icc a b) :=
  (beamIntegralOp_props M hab hf_cont hv).1
/-- Equivalence between the fourth-order beam BVP and the fixed-point equation
$w = \mathcal{L}[w]$ on $[a, b]$. -/
theorem isBeamBVPSol_iff_eqOn_beamIntegralOp {a b α₁ α₂ β₁ β₂ : ℝ} (M : ℝ)
    {f : ℝ → ℝ → ℝ} {w : ℝ → ℝ} (hab : a < b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w ↔
      ContinuousOn w (Icc a b) ∧ EqOn w (beamIntegralOp a b α₁ α₂ β₁ β₂ M f w) (Icc a b) := by
  have hpos : 0 < b - a := sub_pos.mpr hab; have hne : b - a ≠ 0 := hpos.ne'
  have hud := uniqueDiffOn_Icc hab; have hud01 := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  constructor
  · rintro ⟨hw_cd, hwa, hwb, hw2a, hw2b, hw4⟩
    refine ⟨hw_cd.continuousOn, fun x hx ↦ ?_⟩
    let P := boundaryPoly a b α₁ α₂ β₁ β₂ M
    have hP_cd := contDiffOn_four_boundaryPoly a b α₁ α₂ β₁ β₂ M
    let z : ℝ → ℝ := w - P; have hz_cd : ContDiffOn ℝ 4 z (Icc a b) := hw_cd.sub hP_cd
    have hmaps01 : MapsTo (fun τ ↦ a + (b - a) * τ) (Icc 0 1) (Icc a b) := fun τ hτ ↦
      ⟨by nlinarith [hτ.1, hpos], by nlinarith [hτ.2, hpos]⟩
    let Z : ℝ → ℝ := fun τ ↦ z (a + (b - a) * τ)
    let ψ : ℝ → ℝ := fun τ ↦ (b - a) ^ 4 * shiftedForce M f (a + (b - a) * τ) (w (a + (b - a) * τ))
    have hψ_cont : ContinuousOn ψ (Icc 0 1) := continuousOn_const.mul
      (((continuousOn_uncurry_shiftedForce M hf_cont).comp
        (continuousOn_id.prodMk hw_cd.continuousOn) fun _ hs ↦ ⟨hs, mem_univ _⟩).comp
          (by fun_prop) hmaps01)
    have hZ_sol : ODE.IsNavierBVPSol ψ Z := by
      have ha := left_mem_Icc.mpr hab.le; have hb := right_mem_Icc.mpr hab.le
      refine ⟨hz_cd.comp (by fun_prop) hmaps01, ?_, ?_, ?_, ?_, fun τ hτ ↦ ?_⟩
      · dsimp [Z, z, P]; rw [mul_zero, add_zero, hwa, boundaryPoly_left, sub_self]
      · dsimp [Z, z, P]; rw [mul_one, add_sub_cancel, hwb, boundaryPoly_right hab, sub_self]
      · rw [iteratedDerivWithin_comp_affine hud01 hud hmaps01 2 (hz_cd.of_le (by norm_num))
          (left_mem_Icc.mpr (zero_le_one (α := ℝ))), mul_zero, add_zero]; dsimp only [z]
        rw [iteratedDerivWithin_sub ha hud (hw_cd.contDiffWithinAt ha |>.of_le (by norm_num))
          (hP_cd.contDiffWithinAt ha |>.of_le (by norm_num)),
          hw2a, iteratedDerivWithin_two_boundaryPoly_left hab, sub_self, mul_zero]
      · rw [iteratedDerivWithin_comp_affine hud01 hud hmaps01 2 (hz_cd.of_le (by norm_num))
          (right_mem_Icc.mpr (zero_le_one (α := ℝ))), mul_one, add_sub_cancel]; dsimp only [z]
        rw [iteratedDerivWithin_sub hb hud (hw_cd.contDiffWithinAt hb |>.of_le (by norm_num))
          (hP_cd.contDiffWithinAt hb |>.of_le (by norm_num)),
          hw2b, iteratedDerivWithin_two_boundaryPoly_right hab, sub_self, mul_zero]
      · have hpt := hmaps01 hτ
        rw [iteratedDerivWithin_comp_affine hud01 hud hmaps01 4 hz_cd hτ]; dsimp only [z]
        rw [iteratedDerivWithin_sub hpt hud (hw_cd.contDiffWithinAt hpt)
          (hP_cd.contDiffWithinAt hpt), hw4 hpt,
          iteratedDerivWithin_four_boundaryPoly hab _ _ _ _ _ hpt]; rfl
    have hZ_at := (ODE.isNavierBVPSol_iff_eqOn_navierGreenOp hψ_cont).mp hZ_sol
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le, (div_le_one hpos).mpr (sub_le_sub_right hx.2 a)⟩
    dsimp [Z, z, P] at hZ_at; rw [mul_div_cancel₀ _ hne, add_sub_cancel] at hZ_at
    rw [beamIntegralOp_apply, integral_beamGreen_eq_navierGreenOp hab hx, ← hZ_at]; ring
  · rintro ⟨hw_cont, hEq⟩
    obtain ⟨hcd, ha, hb, h2a, h2b, h4⟩ := beamIntegralOp_props M hab hf_cont hw_cont
    have hsol_L : IsBeamBVPSol a b α₁ α₂ β₁ β₂ f (beamIntegralOp a b α₁ α₂ β₁ β₂ M f w) :=
      ⟨hcd, ha, hb, h2a, h2b, fun x hx ↦ by rw [h4 hx]; dsimp only; rw [← hEq hx]⟩
    exact hsol_L.congr_eqOn hab.le hEq.symm

/-! ### 5. Order-Interval Invariance and Schauder Compact Convex Domain -/

private lemma continuousOn_shiftedForce_comp {a b : ℝ} (M : ℝ) {f : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hv : ContinuousOn v (Icc a b)) :
    ContinuousOn (fun s ↦ shiftedForce M f s (v s)) (Icc a b) :=
  (continuousOn_uncurry_shiftedForce M hf_cont).comp
    (continuousOn_id.prodMk hv) fun _ hs ↦ ⟨hs, mem_univ _⟩
/-- Antitone property of `beamIntegralOp`: $q \le p$ on $[a, b]$ implies
$\mathcal{L}[p] \le \mathcal{L}[q]$ on $[a, b]$. -/
theorem beamIntegralOp_le_of_le {a b α₁ α₂ β₁ β₂ : ℝ} (M : ℝ) {f : ℝ → ℝ → ℝ} {p q : ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_anti : ∀ x ∈ Icc a b, Antitone (f x))
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hqp : ∀ x ∈ Icc a b, q x ≤ p x) {x : ℝ} (hx : x ∈ Icc a b) :
    beamIntegralOp a b α₁ α₂ β₁ β₂ M f p x ≤ beamIntegralOp a b α₁ α₂ β₁ β₂ M f q x := by
  rw [beamIntegralOp_apply, beamIntegralOp_apply]
  refine add_le_add_right (intervalIntegral.integral_mono_on (hx.1.trans hx.2)
    (intervalIntegrable_beamGreen_mul hx (continuousOn_shiftedForce_comp M hf_cont hp))
    (intervalIntegrable_beamGreen_mul hx (continuousOn_shiftedForce_comp M hf_cont hq))
    fun s hs ↦ ?_) _
  exact mul_le_mul_of_nonneg_left
    (antitone_shiftedForce M (hf_anti s hs) (hqp s hs)) (beamGreen_nonneg hx hs)
/-- Upper bound $\mathcal{L}[p](x) \le \bar{w}_M(x)$ on $[a, b]$ when $f \le M$. -/
theorem beamIntegralOp_le_boundaryPoly {a b α₁ α₂ β₁ β₂ M : ℝ} {f : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_bdd : ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M)
    (hp : ContinuousOn p (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    beamIntegralOp a b α₁ α₂ β₁ β₂ M f p x ≤ boundaryPoly a b α₁ α₂ β₁ β₂ M x := by
  rw [beamIntegralOp_apply]
  have hint_le : ∫ s in a..b, beamGreen a b x s * shiftedForce M f s (p s) ≤ 0 :=
    (intervalIntegral.integral_mono_on (hx.1.trans hx.2)
      (intervalIntegrable_beamGreen_mul hx (continuousOn_shiftedForce_comp M hf_cont hp))
      intervalIntegrable_const fun s hs ↦
        mul_nonpos_of_nonneg_of_nonpos (beamGreen_nonneg hx hs)
          (shiftedForce_nonpos hf_bdd hs (p s))).trans_eq intervalIntegral.integral_zero
  linarith
/-- Order-interval invariance: if $\mathcal{L}[\bar{w}_M] \le q \le \bar{w}_M$ on $[a, b]$, then
$\mathcal{L}[\bar{w}_M] \le \mathcal{L}[q] \le \bar{w}_M$ on $[a, b]$. -/
theorem beamIntegralOp_mem_orderInterval {a b α₁ α₂ β₁ β₂ M : ℝ} {f : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_bdd : ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M)
    (hf_anti : ∀ x ∈ Icc a b, Antitone (f x)) (hq : ContinuousOn q (Icc a b))
    (hq_upper : ∀ x ∈ Icc a b, q x ≤ boundaryPoly a b α₁ α₂ β₁ β₂ M x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    beamIntegralOp a b α₁ α₂ β₁ β₂ M f (boundaryPoly a b α₁ α₂ β₁ β₂ M) x ≤
        beamIntegralOp a b α₁ α₂ β₁ β₂ M f q x ∧
      beamIntegralOp a b α₁ α₂ β₁ β₂ M f q x ≤ boundaryPoly a b α₁ α₂ β₁ β₂ M x :=
  ⟨beamIntegralOp_le_of_le M hf_cont hf_anti
      (continuous_boundaryPoly a b α₁ α₂ β₁ β₂ M).continuousOn hq hq_upper hx,
    beamIntegralOp_le_boundaryPoly hf_cont hf_bdd hq hx⟩
/-- Schauder Lipschitz constant
$\eta = \sup_{x \in [a, b]} |\bar{w}_M'(x)| +
L_G \sup_{x \in [a, b]} |f_M(x, \bar{w}_M(x))| (b - a)$. -/
noncomputable def schauderLipConst (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (⨆ x : Icc a b, |deriv (boundaryPoly a b α₁ α₂ β₁ β₂ M) x|) +
    beamGreenLipConst a b *
      (⨆ x : Icc a b, |shiftedForce M f x (boundaryPoly a b α₁ α₂ β₁ β₂ M x)|) * (b - a)
/-- Definitional formula for `schauderLipConst`. -/
theorem schauderLipConst_def (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) :
    schauderLipConst a b α₁ α₂ β₁ β₂ M f =
      (⨆ x : Icc a b, |deriv (boundaryPoly a b α₁ α₂ β₁ β₂ M) x|) +
        beamGreenLipConst a b *
          (⨆ x : Icc a b, |shiftedForce M f x (boundaryPoly a b α₁ α₂ β₁ β₂ M x)|) *
            (b - a) := by rfl
private lemma bddAbove_abs_deriv_boundaryPoly (a b α₁ α₂ β₁ β₂ M : ℝ) :
    BddAbove (range fun x : Icc a b ↦ |deriv (boundaryPoly a b α₁ α₂ β₁ β₂ M) x|) := by
  have hc : Continuous fun x : Icc a b ↦ |deriv (boundaryPoly a b α₁ α₂ β₁ β₂ M) x| := by
    rw [funext fun t ↦ (boundaryPoly_hasDerivAt_chain a b α₁ α₂ β₁ β₂ M t).1.deriv]
    dsimp [boundaryPolyDeriv1]; fun_prop
  exact (isCompact_range hc).bddAbove
private lemma bddAbove_abs_shiftedForce_boundaryPoly {a b : ℝ} (α₁ α₂ β₁ β₂ M : ℝ)
    {f : ℝ → ℝ → ℝ} (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    BddAbove (range fun x : Icc a b ↦
      |shiftedForce M f x (boundaryPoly a b α₁ α₂ β₁ β₂ M x)|) :=
  (isCompact_range (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_shiftedForce_comp M hf_cont
      (continuous_boundaryPoly a b α₁ α₂ β₁ β₂ M).continuousOn).abs)).bddAbove
private lemma schauderLipConst_second_term_nonneg {a b : ℝ} (hab : a ≤ b)
    (α₁ α₂ β₁ β₂ M : ℝ) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    0 ≤ beamGreenLipConst a b *
      (⨆ x : Icc a b, |shiftedForce M f x (boundaryPoly a b α₁ α₂ β₁ β₂ M x)|) * (b - a) :=
  mul_nonneg (mul_nonneg (beamGreenLipConst_nonneg hab) ((abs_nonneg _).trans
    (le_ciSup (bddAbove_abs_shiftedForce_boundaryPoly α₁ α₂ β₁ β₂ M hf_cont)
      ⟨a, left_mem_Icc.mpr hab⟩))) (sub_nonneg.mpr hab)
private lemma schauderLipConst_nonneg {a b : ℝ} (hab : a ≤ b)
    (α₁ α₂ β₁ β₂ M : ℝ) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    0 ≤ schauderLipConst a b α₁ α₂ β₁ β₂ M f :=
  add_nonneg ((abs_nonneg _).trans
    (le_ciSup (bddAbove_abs_deriv_boundaryPoly a b α₁ α₂ β₁ β₂ M) ⟨a, left_mem_Icc.mpr hab⟩))
    (schauderLipConst_second_term_nonneg hab α₁ α₂ β₁ β₂ M hf_cont)
private lemma abs_boundaryPoly_sub_le (a b α₁ α₂ β₁ β₂ M : ℝ) (x y : Icc a b) :
    |boundaryPoly a b α₁ α₂ β₁ β₂ M x - boundaryPoly a b α₁ α₂ β₁ β₂ M y| ≤
      (⨆ z : Icc a b, |deriv (boundaryPoly a b α₁ α₂ β₁ β₂ M) z|) * |(x : ℝ) - y| := by
  let P := boundaryPoly a b α₁ α₂ β₁ β₂ M
  simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (boundaryPoly_hasDerivAt_chain a b α₁ α₂ β₁ β₂ M z).1.differentiableAt)
    (fun z hz ↦ by
      rw [Real.norm_eq_abs]
      exact le_ciSup (bddAbove_abs_deriv_boundaryPoly a b α₁ α₂ β₁ β₂ M) ⟨z, hz⟩) y.2 x.2
/-- Invariant compact convex Schauder domain
$D_\eta = \{q \in C([a, b], \mathbb{R}) \mid \mathcal{L}[\bar{w}_M] \le q \le \bar{w}_M \text{ and }
q \in \mathrm{Lip}_\eta[a, b]\}$. -/
def schauderDomain (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) : Set C(Icc a b, ℝ) :=
  {q : C(Icc a b, ℝ) |
    (∀ x : Icc a b,
      beamIntegralOp a b α₁ α₂ β₁ β₂ M f (boundaryPoly a b α₁ α₂ β₁ β₂ M) x ≤ q x ∧
        q x ≤ boundaryPoly a b α₁ α₂ β₁ β₂ M x) ∧
      ∀ x y : Icc a b, |q x - q y| ≤ schauderLipConst a b α₁ α₂ β₁ β₂ M f * |(x : ℝ) - y|}
/-- Definitional formula for `schauderDomain`. -/
theorem schauderDomain_def (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) :
    schauderDomain a b α₁ α₂ β₁ β₂ M f =
      {q : C(Icc a b, ℝ) |
        (∀ x : Icc a b,
          beamIntegralOp a b α₁ α₂ β₁ β₂ M f (boundaryPoly a b α₁ α₂ β₁ β₂ M) x ≤ q x ∧
            q x ≤ boundaryPoly a b α₁ α₂ β₁ β₂ M x) ∧
          ∀ x y : Icc a b,
            |q x - q y| ≤ schauderLipConst a b α₁ α₂ β₁ β₂ M f * |(x : ℝ) - y|} := by rfl
/-- Membership characterization for `schauderDomain`. -/
@[simp, grind =]
theorem mem_schauderDomain_iff {a b α₁ α₂ β₁ β₂ M : ℝ} {f : ℝ → ℝ → ℝ} {q : C(Icc a b, ℝ)} :
    q ∈ schauderDomain a b α₁ α₂ β₁ β₂ M f ↔
      (∀ x : Icc a b,
        beamIntegralOp a b α₁ α₂ β₁ β₂ M f (boundaryPoly a b α₁ α₂ β₁ β₂ M) x ≤ q x ∧
          q x ≤ boundaryPoly a b α₁ α₂ β₁ β₂ M x) ∧
        ∀ x y : Icc a b,
          |q x - q y| ≤ schauderLipConst a b α₁ α₂ β₁ β₂ M f * |(x : ℝ) - y| := by
  exact Iff.rfl
/-- Nonemptiness of `schauderDomain`, witnessed by the restriction of $\bar{w}_M$ to $[a, b]$. -/
theorem schauderDomain_nonempty {a b α₁ α₂ β₁ β₂ M : ℝ} {f : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_bdd : ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M) :
    (schauderDomain a b α₁ α₂ β₁ β₂ M f).Nonempty := by
  refine ⟨⟨fun x : Icc a b ↦ boundaryPoly a b α₁ α₂ β₁ β₂ M x,
      (continuous_boundaryPoly a b α₁ α₂ β₁ β₂ M).comp continuous_subtype_val⟩,
    ⟨fun x ↦ ⟨beamIntegralOp_le_boundaryPoly hf_cont hf_bdd
      (continuous_boundaryPoly a b α₁ α₂ β₁ β₂ M).continuousOn x.2, le_rfl⟩, fun x y ↦ ?_⟩⟩
  refine (abs_boundaryPoly_sub_le a b α₁ α₂ β₁ β₂ M x y).trans (mul_le_mul_of_nonneg_right ?_
    (abs_nonneg _))
  exact le_add_of_nonneg_right (schauderLipConst_second_term_nonneg hab α₁ α₂ β₁ β₂ M hf_cont)
/-- Convexity of `schauderDomain` in $C([a, b], \mathbb{R})$. -/
theorem convex_schauderDomain (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) :
    Convex ℝ (schauderDomain a b α₁ α₂ β₁ β₂ M f) := by
  intro q₁ hq₁ q₂ hq₂ t₁ t₂ ht₁ ht₂ ht
  rw [mem_schauderDomain_iff] at hq₁ hq₂ ⊢
  refine ⟨fun x ↦ ⟨?_, ?_⟩, fun x y ↦ ?_⟩
  · change _ ≤ t₁ * q₁ x + t₂ * q₂ x
    linarith [mul_le_mul_of_nonneg_left (hq₁.1 x).1 ht₁,
      mul_le_mul_of_nonneg_left (hq₂.1 x).1 ht₂,
      show (t₁ + t₂) * beamIntegralOp a b α₁ α₂ β₁ β₂ M f (boundaryPoly a b α₁ α₂ β₁ β₂ M) x =
        beamIntegralOp a b α₁ α₂ β₁ β₂ M f (boundaryPoly a b α₁ α₂ β₁ β₂ M) x by rw [ht, one_mul],
      add_mul t₁ t₂ (beamIntegralOp a b α₁ α₂ β₁ β₂ M f (boundaryPoly a b α₁ α₂ β₁ β₂ M) x)]
  · change t₁ * q₁ x + t₂ * q₂ x ≤ _
    linarith [mul_le_mul_of_nonneg_left (hq₁.1 x).2 ht₁,
      mul_le_mul_of_nonneg_left (hq₂.1 x).2 ht₂,
      show (t₁ + t₂) * boundaryPoly a b α₁ α₂ β₁ β₂ M x =
        boundaryPoly a b α₁ α₂ β₁ β₂ M x by rw [ht, one_mul],
      add_mul t₁ t₂ (boundaryPoly a b α₁ α₂ β₁ β₂ M x)]
  · change |(t₁ * q₁ x + t₂ * q₂ x) - (t₁ * q₁ y + t₂ * q₂ y)| ≤ _
    have htri : |(t₁ * q₁ x + t₂ * q₂ x) - (t₁ * q₁ y + t₂ * q₂ y)| ≤
        t₁ * |q₁ x - q₁ y| + t₂ * |q₂ x - q₂ y| := by
      rw [show (t₁ * q₁ x + t₂ * q₂ x) - (t₁ * q₁ y + t₂ * q₂ y) =
        t₁ * (q₁ x - q₁ y) + t₂ * (q₂ x - q₂ y) by ring]
      exact (abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂])
    refine htri.trans ?_
    linarith [mul_le_mul_of_nonneg_left (hq₁.2 x y) ht₁,
      mul_le_mul_of_nonneg_left (hq₂.2 x y) ht₂,
      show (t₁ + t₂) * (schauderLipConst a b α₁ α₂ β₁ β₂ M f * |(x : ℝ) - y|) =
        schauderLipConst a b α₁ α₂ β₁ β₂ M f * |(x : ℝ) - y| by rw [ht, one_mul],
      add_mul t₁ t₂ (schauderLipConst a b α₁ α₂ β₁ β₂ M f * |(x : ℝ) - y|)]
/-- Closedness of `schauderDomain` in $C([a, b], \mathbb{R})$. -/
theorem isClosed_schauderDomain (a b α₁ α₂ β₁ β₂ M : ℝ) (f : ℝ → ℝ → ℝ) :
    IsClosed (schauderDomain a b α₁ α₂ β₁ β₂ M f) := by
  have heq : schauderDomain a b α₁ α₂ β₁ β₂ M f =
      (⋂ x : Icc a b,
        {q : C(Icc a b, ℝ) |
          beamIntegralOp a b α₁ α₂ β₁ β₂ M f (boundaryPoly a b α₁ α₂ β₁ β₂ M) x ≤ q x} ∩
          {q : C(Icc a b, ℝ) | q x ≤ boundaryPoly a b α₁ α₂ β₁ β₂ M x}) ∩
      ⋂ x : Icc a b, ⋂ y : Icc a b,
        {q : C(Icc a b, ℝ) |
          |q x - q y| ≤ schauderLipConst a b α₁ α₂ β₁ β₂ M f * |(x : ℝ) - y|} := by
    ext q; simp only [mem_schauderDomain_iff, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact (isClosed_iInter fun x ↦
    (isClosed_le continuous_const (continuous_eval_const x)).inter
      (isClosed_le (continuous_eval_const x) continuous_const)).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le (((continuous_eval_const x).sub (continuous_eval_const y)).abs) continuous_const)
/-- Compactness of `schauderDomain` in $C([a, b], \mathbb{R})$ by the Arzelà-Ascoli theorem. -/
theorem isCompact_schauderDomain {a b α₁ α₂ β₁ β₂ M : ℝ} {f : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    IsCompact (schauderDomain a b α₁ α₂ β₁ β₂ M f) := by
  let D := schauderDomain a b α₁ α₂ β₁ β₂ M f
  let η : ℝ≥0 := ⟨schauderLipConst a b α₁ α₂ β₁ β₂ M f,
    schauderLipConst_nonneg hab α₁ α₂ β₁ β₂ M hf_cont⟩
  have hlip : ∀ q : D, LipschitzWith η (q : C(Icc a b, ℝ)) := fun q ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by rw [Subtype.dist_eq, Real.dist_eq]; exact q.2.2 x y
  have hequi : Equicontinuous fun q : D ↦ ⇑(q : C(Icc a b, ℝ)) :=
    (LipschitzWith.uniformEquicontinuous (fun q : D ↦ ⇑(q : C(Icc a b, ℝ))) η hlip).equicontinuous
  have hpt : ∀ x : Icc a b, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ q : D, (q : C(Icc a b, ℝ)) x ∈ Q :=
    fun x ↦ ⟨Icc (beamIntegralOp a b α₁ α₂ β₁ β₂ M f (boundaryPoly a b α₁ α₂ β₁ β₂ M) x)
      (boundaryPoly a b α₁ α₂ β₁ β₂ M x), isCompact_Icc, fun q ↦ q.2.1 x⟩
  have hrange := ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt
  rw [Subtype.range_coe] at hrange
  exact hrange.of_isClosed_subset (isClosed_schauderDomain a b α₁ α₂ β₁ β₂ M f) subset_closure
/-- Bundled integral operator $\mathcal{L} : C([a, b], \mathbb{R}) \to C([a, b], \mathbb{R})$. -/
noncomputable def beamContinuousOp {a b : ℝ} (α₁ α₂ β₁ β₂ M : ℝ) {f : ℝ → ℝ → ℝ}
    (hab : a < b) (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (v : C(Icc a b, ℝ)) : C(Icc a b, ℝ) :=
  ⟨(Icc a b).domRestrict (beamIntegralOp a b α₁ α₂ β₁ β₂ M f (IccExtend hab.le v)),
    continuousOn_iff_continuous_domRestrict.mp
      (contDiffOn_four_beamIntegralOp M hab hf_cont
        (v.continuous.comp (continuous_projIcc (h := hab.le))).continuousOn).continuousOn⟩
/-- Definitional formula for `beamContinuousOp`. -/
theorem beamContinuousOp_def {a b : ℝ} (α₁ α₂ β₁ β₂ M : ℝ) {f : ℝ → ℝ → ℝ}
    (hab : a < b) (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (v : C(Icc a b, ℝ)) :
    beamContinuousOp α₁ α₂ β₁ β₂ M hab hf_cont v =
      ⟨(Icc a b).domRestrict (beamIntegralOp a b α₁ α₂ β₁ β₂ M f (IccExtend hab.le v)),
        continuousOn_iff_continuous_domRestrict.mp
          (contDiffOn_four_beamIntegralOp M hab hf_cont
            (v.continuous.comp (continuous_projIcc (h := hab.le))).continuousOn).continuousOn⟩ := by
  rfl
/-- Pointwise evaluation of `beamContinuousOp` on $x \in [a, b]$. -/
@[simp, grind =]
theorem beamContinuousOp_apply {a b : ℝ} (α₁ α₂ β₁ β₂ M : ℝ) {f : ℝ → ℝ → ℝ}
    (hab : a < b) (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (v : C(Icc a b, ℝ)) (x : Icc a b) :
    beamContinuousOp α₁ α₂ β₁ β₂ M hab hf_cont v x =
      beamIntegralOp a b α₁ α₂ β₁ β₂ M f (IccExtend hab.le v) x := by rfl
/-- Self-map property $\mathcal{L}(D_\eta) \subseteq D_\eta$ for `beamContinuousOp`. -/
theorem mapsTo_beamContinuousOp_schauderDomain {a b α₁ α₂ β₁ β₂ M : ℝ} {f : ℝ → ℝ → ℝ}
    (hab : a < b) (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_bdd : ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M)
    (hf_anti : ∀ x ∈ Icc a b, Antitone (f x)) :
    MapsTo (beamContinuousOp α₁ α₂ β₁ β₂ M hab hf_cont)
      (schauderDomain a b α₁ α₂ β₁ β₂ M f) (schauderDomain a b α₁ α₂ β₁ β₂ M f) := by
  intro q hq; rw [mem_schauderDomain_iff] at hq ⊢
  let Q : ℝ → ℝ := IccExtend hab.le q
  have hQ_cont : ContinuousOn Q (Icc a b) :=
    (q.continuous.comp (continuous_projIcc (h := hab.le))).continuousOn
  have hQ_upper : ∀ s ∈ Icc a b, Q s ≤ boundaryPoly a b α₁ α₂ β₁ β₂ M s := fun s hs ↦ by
    dsimp [Q]; rw [IccExtend_of_mem hab.le q hs]; exact (hq.1 ⟨s, hs⟩).2
  refine ⟨fun x ↦ beamIntegralOp_mem_orderInterval hf_cont hf_bdd hf_anti hQ_cont hQ_upper x.2,
    fun y x ↦ ?_⟩
  simp only [beamContinuousOp_apply, beamIntegralOp_apply]
  let φ : ℝ → ℝ := fun s ↦ shiftedForce M f s (Q s)
  have hφ_cont := continuousOn_shiftedForce_comp M hf_cont hQ_cont
  have hdiff_int : (∫ s in a..b, beamGreen a b y s * φ s) -
        (∫ s in a..b, beamGreen a b x s * φ s) =
      ∫ s in a..b, (beamGreen a b y s - beamGreen a b x s) * φ s := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_beamGreen_mul y.2 hφ_cont)
      (intervalIntegrable_beamGreen_mul x.2 hφ_cont)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  let supF : ℝ := ⨆ z : Icc a b, |shiftedForce M f z (boundaryPoly a b α₁ α₂ β₁ β₂ M z)|
  have hφ_abs_le : ∀ s ∈ Icc a b, |φ s| ≤ supF := fun s hs ↦ by
    have habs : |φ s| ≤ |shiftedForce M f s (boundaryPoly a b α₁ α₂ β₁ β₂ M s)| := by
      rw [abs_of_nonpos (shiftedForce_nonpos hf_bdd hs (Q s)),
        abs_of_nonpos (shiftedForce_nonpos hf_bdd hs _)]
      linarith [antitone_shiftedForce M (hf_anti s hs) (hQ_upper s hs)]
    exact habs.trans (le_ciSup (bddAbove_abs_shiftedForce_boundaryPoly α₁ α₂ β₁ β₂ M hf_cont)
      ⟨s, hs⟩)
  have h1_int : IntervalIntegrable (fun s ↦ |(beamGreen a b y s - beamGreen a b x s) * φ s|)
      volume a b :=
    (((continuousOn_beamGreen_right y.2).sub
      (continuousOn_beamGreen_right x.2)).mul hφ_cont).abs.intervalIntegrable_of_Icc hab.le
  have hint_bound : |∫ s in a..b, (beamGreen a b y s - beamGreen a b x s) * φ s| ≤
      beamGreenLipConst a b * supF * (b - a) * |(y : ℝ) - x| := by
    calc |∫ s in a..b, (beamGreen a b y s - beamGreen a b x s) * φ s|
        ≤ ∫ s in a..b, |(beamGreen a b y s - beamGreen a b x s) * φ s| :=
          intervalIntegral.abs_integral_le_integral_abs hab.le
      _ ≤ ∫ _s in a..b, beamGreenLipConst a b * |(y : ℝ) - x| * supF :=
          intervalIntegral.integral_mono_on hab.le h1_int intervalIntegrable_const fun s hs ↦ by
            rw [abs_mul]; exact mul_le_mul (abs_beamGreen_sub_le_lipConst y.2 x.2 hs)
              (hφ_abs_le s hs) (abs_nonneg _)
              (mul_nonneg (beamGreenLipConst_nonneg hab.le) (abs_nonneg _))
      _ = beamGreenLipConst a b * supF * (b - a) * |(y : ℝ) - x| := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [show (boundaryPoly a b α₁ α₂ β₁ β₂ M y + ∫ s in a..b, beamGreen a b y s * φ s) -
      (boundaryPoly a b α₁ α₂ β₁ β₂ M x + ∫ s in a..b, beamGreen a b x s * φ s) =
    (boundaryPoly a b α₁ α₂ β₁ β₂ M y - boundaryPoly a b α₁ α₂ β₁ β₂ M x) +
      ((∫ s in a..b, beamGreen a b y s * φ s) - ∫ s in a..b, beamGreen a b x s * φ s) by ring,
    hdiff_int]
  exact (abs_add_le _ _).trans ((add_le_add (abs_boundaryPoly_sub_le a b α₁ α₂ β₁ β₂ M y x)
    hint_bound).trans_eq (by rw [schauderLipConst_def]; dsimp [supF]; ring))
private lemma beamGreen_le_cube {a b x s : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (hs : s ∈ Icc a b) :
    beamGreen a b x s ≤ (b - a) ^ 3 := by
  have hpos : 0 < b - a := sub_pos.mpr hab; rw [beamGreen_eq_navierGreen0 hab hx hs]
  exact mul_le_of_le_one_right (pow_nonneg hpos.le 3) ((ODE.navierGreen0_le_inv24
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le, (div_le_one hpos).mpr (sub_le_sub_right hx.2 a)⟩
    ⟨div_nonneg (sub_nonneg.mpr hs.1) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right hs.2 a)⟩).trans (by norm_num))
/-- Continuity of `beamContinuousOp` on the Banach space $C([a, b], \mathbb{R})$. -/
theorem continuous_beamContinuousOp {a b : ℝ} (α₁ α₂ β₁ β₂ M : ℝ) {f : ℝ → ℝ → ℝ}
    (hab : a < b) (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ)) :
    Continuous (beamContinuousOp α₁ α₂ β₁ β₂ M hab hf_cont) := by
  rw [Metric.continuous_iff]; intro p ε hε
  have hpos4 : 0 < (b - a) ^ 4 := pow_pos (sub_pos.mpr hab) 4
  let R : ℝ := ‖p‖ + 1; let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-R) R
  have hunif : UniformContinuousOn (Function.uncurry (shiftedForce M f)) K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      ((continuousOn_uncurry_shiftedForce M hf_cont).mono (prod_mono Subset.rfl (subset_univ _)))
  let ε' : ℝ := ε / (2 * (b - a) ^ 4)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif ε' (div_pos hε (by positivity))
  refine ⟨min 1 δ, lt_min one_pos hδ_pos, fun q hqp ↦ ?_⟩
  have hpt_dist : ∀ s : Icc a b, |q s - p s| ≤ dist q p := fun s ↦ by
    rw [dist_eq_norm]
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using (q - p).norm_coe_le_norm s
  have hp_mem : ∀ s : Icc a b, ((s : ℝ), p s) ∈ K := fun s ↦ ⟨s.2, by
    have hn : |p s| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using p.norm_coe_le_norm s
    rw [mem_Icc]; constructor <;> linarith [abs_le.mp hn]⟩
  have hq_mem : ∀ s : Icc a b, ((s : ℝ), q s) ∈ K := fun s ↦ ⟨s.2, by
    have hn : |p s| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using p.norm_coe_le_norm s
    have hd : |q s - p s| < 1 := (hpt_dist s).trans_lt (hqp.trans_le (min_le_left _ _))
    have hqa : |q s| ≤ |p s| + |q s - p s| := by
      have htri := abs_sub_le (q s) (p s) 0; simp only [sub_zero] at htri; linarith
    rw [mem_Icc]; constructor <;> linarith [abs_le.mp hqa]⟩
  have hf_diff : ∀ s ∈ Icc a b,
      |shiftedForce M f s (IccExtend hab.le q s) - shiftedForce M f s (IccExtend hab.le p s)| ≤
        ε' := fun s hs ↦ by
    rw [IccExtend_of_mem hab.le q hs, IccExtend_of_mem hab.le p hs]
    have hd_prod : dist ((s : ℝ), q ⟨s, hs⟩) ((s : ℝ), p ⟨s, hs⟩) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact (hpt_dist ⟨s, hs⟩).trans_lt (hqp.trans_le (min_le_right _ _))
    exact (hδ (s, q ⟨s, hs⟩) (hq_mem ⟨s, hs⟩) (s, p ⟨s, hs⟩) (hp_mem ⟨s, hs⟩) hd_prod).le
  have hdist_le : dist (beamContinuousOp α₁ α₂ β₁ β₂ M hab hf_cont q)
      (beamContinuousOp α₁ α₂ β₁ β₂ M hab hf_cont p) ≤ ε / 2 := by
    refine (ContinuousMap.dist_le (by linarith)).mpr fun x ↦ ?_
    rw [Real.dist_eq, beamContinuousOp_apply, beamContinuousOp_apply,
      beamIntegralOp_apply, beamIntegralOp_apply, add_sub_add_left_eq_sub]
    have hq_c : ContinuousOn (fun s ↦ shiftedForce M f s (IccExtend hab.le q s)) (Icc a b) :=
      continuousOn_shiftedForce_comp M hf_cont
        (q.continuous.comp (continuous_projIcc (h := hab.le))).continuousOn
    have hp_c : ContinuousOn (fun s ↦ shiftedForce M f s (IccExtend hab.le p s)) (Icc a b) :=
      continuousOn_shiftedForce_comp M hf_cont
        (p.continuous.comp (continuous_projIcc (h := hab.le))).continuousOn
    have hsub : (∫ s in a..b, beamGreen a b x s * shiftedForce M f s (IccExtend hab.le q s)) -
          (∫ s in a..b, beamGreen a b x s * shiftedForce M f s (IccExtend hab.le p s)) =
        ∫ s in a..b, beamGreen a b x s *
          (shiftedForce M f s (IccExtend hab.le q s) -
            shiftedForce M f s (IccExtend hab.le p s)) := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_beamGreen_mul x.2 hq_c)
        (intervalIntegrable_beamGreen_mul x.2 hp_c)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have h1_int : IntervalIntegrable (fun s ↦ |beamGreen a b x s *
        (shiftedForce M f s (IccExtend hab.le q s) -
          shiftedForce M f s (IccExtend hab.le p s))|) volume a b :=
      (((continuousOn_beamGreen_right x.2).mul (hq_c.sub hp_c)).abs).intervalIntegrable_of_Icc
        hab.le
    rw [hsub]
    calc |∫ s in a..b, beamGreen a b x s * (shiftedForce M f s (IccExtend hab.le q s) -
            shiftedForce M f s (IccExtend hab.le p s))|
        ≤ ∫ s in a..b, |beamGreen a b x s * (shiftedForce M f s (IccExtend hab.le q s) -
            shiftedForce M f s (IccExtend hab.le p s))| :=
          intervalIntegral.abs_integral_le_integral_abs hab.le
      _ ≤ ∫ _s in a..b, (b - a) ^ 3 * ε' :=
          intervalIntegral.integral_mono_on hab.le h1_int intervalIntegrable_const fun s hs ↦ by
            rw [abs_mul, abs_of_nonneg (beamGreen_nonneg x.2 hs)]
            exact mul_le_mul (beamGreen_le_cube hab x.2 hs) (hf_diff s hs) (abs_nonneg _)
              (pow_nonneg (sub_pos.mpr hab).le 3)
      _ = ε / 2 := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, ε']
          have hne4 : (b - a) ^ 4 ≠ 0 := hpos4.ne'; field_simp
  linarith

/-! ### 6. Existence, Uniqueness, and Piecewise Linear Contact Specializations -/

/-- Existence of a classical $C^4[a, b]$ solution to the fourth-order Euler-Bernoulli beam BVP
when $f$ is continuous on $[a, b] \times \mathbb{R}$, bounded above, and antitone in its second
argument. -/
theorem exists_isBeamBVPSol {a b α₁ α₂ β₁ β₂ : ℝ} {f : ℝ → ℝ → ℝ} (hab : a < b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_bdd : ∃ M : ℝ, ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M)
    (hf_anti : ∀ x ∈ Icc a b, Antitone (f x)) :
    ∃ w : ℝ → ℝ, IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w := by
  obtain ⟨M, hM⟩ := hf_bdd
  let D := schauderDomain a b α₁ α₂ β₁ β₂ M f
  let L := beamContinuousOp α₁ α₂ β₁ β₂ M hab hf_cont
  have hmaps : MapsTo L D D := mapsTo_beamContinuousOp_schauderDomain hab hf_cont hM hf_anti
  let LD : C(D, D) :=
    ⟨hmaps.restrict L D D, (continuous_beamContinuousOp α₁ α₂ β₁ β₂ M hab hf_cont).restrict hmaps⟩
  obtain ⟨⟨q, _⟩, hfix⟩ := TauCeti.schauderFixedPoint_compactConvex
    (isCompact_schauderDomain hab.le hf_cont) (convex_schauderDomain a b α₁ α₂ β₁ β₂ M f)
    (schauderDomain_nonempty hab.le hf_cont hM) LD
  have hLq : L q = q := congrArg Subtype.val hfix
  let w : ℝ → ℝ := beamIntegralOp a b α₁ α₂ β₁ β₂ M f (IccExtend hab.le q)
  have hw_eq_ext : EqOn w (IccExtend hab.le q) (Icc a b) := fun x hx ↦ by
    have hval : L q ⟨x, hx⟩ = q ⟨x, hx⟩ := DFunLike.congr_fun hLq ⟨x, hx⟩
    rw [beamContinuousOp_apply] at hval; rw [IccExtend_of_mem hab.le q hx]; exact hval
  have hw_cont : ContinuousOn w (Icc a b) :=
    (contDiffOn_four_beamIntegralOp M hab hf_cont
      (q.continuous.comp (continuous_projIcc (h := hab.le))).continuousOn).continuousOn
  exact ⟨w, (isBeamBVPSol_iff_eqOn_beamIntegralOp M hab hf_cont).mpr
    ⟨hw_cont, fun x _ ↦ (beamIntegralOp_congr_eqOn hab.le hw_eq_ext x).symm⟩⟩
/-- Uniqueness on $[a, b]$ of classical $C^4[a, b]$ solutions to the fourth-order Euler-Bernoulli
beam BVP when $f(x, \cdot)$ is antitone for every $x \in [a, b]$. -/
theorem eqOn_of_isBeamBVPSol {a b α₁ α₂ β₁ β₂ : ℝ} {f : ℝ → ℝ → ℝ} {w₁ w₂ : ℝ → ℝ}
    (hab : a < b) (hf_anti : ∀ x ∈ Icc a b, Antitone (f x))
    (hw₁ : IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w₁)
    (hw₂ : IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w₂) :
    EqOn w₁ w₂ (Icc a b) := by
  have hud := uniqueDiffOn_Icc hab
  have ha := left_mem_Icc.mpr hab.le; have hb := right_mem_Icc.mpr hab.le
  let E : ℝ → ℝ := w₁ - w₂; have hE_cd : ContDiffOn ℝ 4 E (Icc a b) := hw₁.1.sub hw₂.1
  have hEa : E a = 0 := by simp [E, hw₁.2.1, hw₂.2.1]
  have hEb : E b = 0 := by simp [E, hw₁.2.2.1, hw₂.2.2.1]
  have hE2a : iteratedDerivWithin 2 E (Icc a b) a = 0 := by
    dsimp only [E]; rw [iteratedDerivWithin_sub ha hud
      (hw₁.1.contDiffWithinAt ha |>.of_le (by norm_num))
      (hw₂.1.contDiffWithinAt ha |>.of_le (by norm_num)), hw₁.2.2.2.1, hw₂.2.2.2.1, sub_self]
  have hE2b : iteratedDerivWithin 2 E (Icc a b) b = 0 := by
    dsimp only [E]; rw [iteratedDerivWithin_sub hb hud
      (hw₁.1.contDiffWithinAt hb |>.of_le (by norm_num))
      (hw₂.1.contDiffWithinAt hb |>.of_le (by norm_num)), hw₁.2.2.2.2.1, hw₂.2.2.2.2.1, sub_self]
  have hprod_nonpos : ∀ x ∈ Icc a b, E x * iteratedDerivWithin 4 E (Icc a b) x ≤ 0 := fun x hx ↦ by
    dsimp only [E]
    rw [iteratedDerivWithin_sub hx hud (hw₁.1.contDiffWithinAt hx) (hw₂.1.contDiffWithinAt hx),
      hw₁.2.2.2.2.2 hx, hw₂.2.2.2.2.2 hx, Pi.sub_apply]
    rcases le_total (w₁ x) (w₂ x) with hle | hge
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr (hf_anti x hx hle))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) (sub_nonpos.mpr (hf_anti x hx hge))
  let d : ℕ → ℝ → ℝ := fun k ↦ iteratedDerivWithin k E (Icc a b)
  have hd_cont : ∀ k ≤ 4, ContinuousOn (d k) (Icc a b) := fun k hk ↦
    hE_cd.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) hud
  have hd_int : ∀ k ≤ 4, IntervalIntegrable (d k) volume a b := fun k hk ↦
    (hd_cont k hk).intervalIntegrable_of_Icc hab.le
  have hd_deriv : ∀ k < 4, ∀ s ∈ [[a, b]],
      HasDerivWithinAt (d k) (d (k + 1) s) [[a, b]] s := fun k hk s hs ↦ by
    rw [uIcc_of_le hab.le] at hs ⊢; dsimp [d]; rw [iteratedDerivWithin_succ]
    exact (hE_cd.differentiableOn_iteratedDerivWithin
      (by exact_mod_cast hk) hud s hs).hasDerivWithinAt
  have hibp1 : ∫ s in a..b, d 0 s * d 4 s = -∫ s in a..b, d 1 s * d 3 s := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (hd_deriv 0 (by norm_num)) (hd_deriv 3 (by norm_num))
      (hd_int 1 (by norm_num)) (hd_int 4 (by norm_num))
    dsimp [d] at h ⊢
    simpa only [iteratedDerivWithin_zero, hEa, hEb, zero_mul, sub_zero, zero_sub] using h
  have hibp2 : ∫ s in a..b, d 1 s * d 3 s = -∫ s in a..b, d 2 s ^ 2 := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (hd_deriv 1 (by norm_num)) (hd_deriv 2 (by norm_num))
      (hd_int 2 (by norm_num)) (hd_int 3 (by norm_num))
    dsimp [d] at h ⊢; rw [hE2a, hE2b] at h
    simpa only [mul_zero, sub_self, zero_sub, sq] using h
  have hint_sq_le : ∫ s in a..b, d 2 s ^ 2 ≤ 0 := by
    have h0 : ∫ s in a..b, d 0 s * d 4 s = ∫ s in a..b, E s * d 4 s := rfl
    have heq : ∫ s in a..b, d 2 s ^ 2 = ∫ s in a..b, E s * d 4 s := by linarith [hibp1, hibp2, h0]
    exact heq ▸ (intervalIntegral.integral_mono_on hab.le
      ((hE_cd.continuousOn.mul (hd_cont 4 le_rfl)).intervalIntegrable_of_Icc hab.le)
      intervalIntegrable_const hprod_nonpos).trans_eq intervalIntegral.integral_zero
  have hd2_zero : ∀ x ∈ Icc a b, d 2 x = 0 := fun x hx ↦ by
    by_contra hne
    have hpos_int : (∫ _s in a..b, (0 : ℝ)) < ∫ s in a..b, d 2 s ^ 2 :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
        continuousOn_const ((hd_cont 2 (by norm_num)).pow 2)
        (fun s _ ↦ sq_nonneg (d 2 s)) ⟨x, hx, sq_pos_of_ne_zero hne⟩
    rw [intervalIntegral.integral_zero] at hpos_int; linarith
  have hd1_const : ∀ x ∈ Icc a b, d 1 x = d 1 a := fun x hx ↦ by
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
      (fun s hs ↦ by
        have h := hd_deriv 1 (by norm_num) s (uIcc_of_le hab.le ▸ hs)
        rw [uIcc_of_le hab.le, hd2_zero s hs] at h; exact h) (fun _ _ ↦ by simp) x hx
    rwa [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hmvt
  have hE_lin : ∀ x ∈ Icc a b, E x - d 1 a * (x - a) = 0 := fun x hx ↦ by
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s ↦ E s - d 1 a * (s - a)) (f' := fun _ ↦ 0) (C := 0)
      (fun s hs ↦ by
        have h0 : HasDerivWithinAt E (d 1 a) (Icc a b) s := by
          have h := hd_deriv 0 (by norm_num) s (uIcc_of_le hab.le ▸ hs)
          rw [uIcc_of_le hab.le, hd1_const s hs] at h; simpa [d] using h
        have h1 : HasDerivWithinAt (fun t ↦ d 1 a * (t - a)) (d 1 a) (Icc a b) s :=
          (((hasDerivWithinAt_id s (Icc a b)).sub_const a).const_mul (d 1 a)).congr_deriv (by ring)
        exact (h0.fun_sub h1).congr_deriv (sub_self _)) (fun _ _ ↦ by simp) x hx
    simpa only [hEa, sub_self, mul_zero, zero_mul, sub_zero, Real.norm_eq_abs,
      abs_nonpos_iff] using hmvt
  have hd1a_zero : d 1 a = 0 := by
    have h := hE_lin b hb; rw [hEb, zero_sub, neg_eq_zero, mul_eq_zero] at h
    exact h.resolve_right (sub_ne_zero.mpr hab.ne')
  intro x hx; have h := hE_lin x hx; rw [hd1a_zero, zero_mul, sub_zero] at h
  exact sub_eq_zero.mp h
/-- Existence and uniqueness on $[a, b]$ of classical $C^4[a, b]$ solutions to the fourth-order
Euler-Bernoulli beam BVP. -/
theorem exists_isBeamBVPSol_uniqueOn {a b α₁ α₂ β₁ β₂ : ℝ} {f : ℝ → ℝ → ℝ} (hab : a < b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_bdd : ∃ M : ℝ, ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M)
    (hf_anti : ∀ x ∈ Icc a b, Antitone (f x)) :
    ∃ w : ℝ → ℝ, IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w ∧
      ∀ w' : ℝ → ℝ, IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w' → EqOn w' w (Icc a b) := by
  obtain ⟨w, hw⟩ := exists_isBeamBVPSol hab hf_cont hf_bdd hf_anti
  exact ⟨w, hw, fun w' hw' ↦ eqOn_of_isBeamBVPSol hab hf_anti hw' hw⟩
/-- Existence and uniqueness in the Banach space $C([a, b], \mathbb{R})$ of the solution to the
fourth-order Euler-Bernoulli beam BVP. -/
theorem existsUnique_isBeamBVPSolOn {a b α₁ α₂ β₁ β₂ : ℝ} {f : ℝ → ℝ → ℝ} (hab : a < b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_bdd : ∃ M : ℝ, ∀ x ∈ Icc a b, ∀ y : ℝ, f x y ≤ M)
    (hf_anti : ∀ x ∈ Icc a b, Antitone (f x)) :
    ∃! w : C(Icc a b, ℝ), IsBeamBVPSolOn a b α₁ α₂ β₁ β₂ f w := by
  obtain ⟨W, hW, huniq⟩ := exists_isBeamBVPSol_uniqueOn hab hf_cont hf_bdd hf_anti
  refine ⟨⟨(Icc a b).domRestrict W, continuousOn_iff_continuous_domRestrict.mp hW.1.continuousOn⟩,
    ⟨W, fun _ ↦ rfl, hW⟩, ?_⟩
  rintro w' ⟨W', hW'_eq, hW'⟩; ext x; exact (hW'_eq x).symm.trans (huniq W' hW' x.2)
/-- Existence of a classical $C^4[a, b]$ solution to the beam BVP with piecewise linear unilateral
contact force `pwlContactForce K g`. -/
theorem exists_isBeamBVPSol_pwlContactForce {a b α₁ α₂ β₁ β₂ K : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hK : 0 ≤ K) (hg : ContinuousOn g (Icc a b)) :
    ∃ w : ℝ → ℝ, IsBeamBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) w :=
  exists_isBeamBVPSol hab (continuousOn_uncurry_pwlContactForce hg)
    ⟨0, fun x _ y ↦ pwlContactForce_le_zero hK g x y⟩
    (fun x _ ↦ antitone_pwlContactForce hK g x)
/-- Uniqueness on $[a, b]$ of classical $C^4[a, b]$ solutions to the beam BVP with piecewise linear
unilateral contact force `pwlContactForce K g`. -/
theorem eqOn_of_isBeamBVPSol_pwlContactForce {a b α₁ α₂ β₁ β₂ K : ℝ} {g w₁ w₂ : ℝ → ℝ}
    (hab : a < b) (hK : 0 ≤ K)
    (hw₁ : IsBeamBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) w₁)
    (hw₂ : IsBeamBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) w₂) :
    EqOn w₁ w₂ (Icc a b) :=
  eqOn_of_isBeamBVPSol hab (fun x _ ↦ antitone_pwlContactForce hK g x) hw₁ hw₂
/-- Existence and uniqueness in $C([a, b], \mathbb{R})$ of the solution to the beam BVP with
piecewise linear unilateral contact force `pwlContactForce K g`. -/
theorem existsUnique_isBeamBVPSolOn_pwlContactForce {a b α₁ α₂ β₁ β₂ K : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hK : 0 ≤ K) (hg : ContinuousOn g (Icc a b)) :
    ∃! w : C(Icc a b, ℝ), IsBeamBVPSolOn a b α₁ α₂ β₁ β₂ (pwlContactForce K g) w :=
  existsUnique_isBeamBVPSolOn hab (continuousOn_uncurry_pwlContactForce hg)
    ⟨0, fun x _ y ↦ pwlContactForce_le_zero hK g x y⟩
    (fun x _ ↦ antitone_pwlContactForce hK g x)

/-- Lipschitz regularity of the fourth derivative $w^{(4)}$ on $[a, b]$ for any solution $w$ of
the piecewise linear contact beam BVP when $g \in C^1[a, b]$. -/
theorem exists_lipschitzOnWith_iteratedDerivWithin_four_of_pwlContactForce
    {a b α₁ α₂ β₁ β₂ : ℝ} (K : ℝ) {g w : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hw : IsBeamBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) w) :
    ∃ L : ℝ≥0, LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_pwlContactForce_comp K (hw.1.of_le (by norm_num)) hg
  exact ⟨L, fun x hx y hy ↦ by rw [hw.2.2.2.2.2 hx, hw.2.2.2.2.2 hy]; exact hL hx hy⟩

end Papers.arxiv_2307_02597
