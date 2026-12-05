module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justino Sánchez, "Existence of solutions
   for a $k$-Hessian equation and its connection with self-similar solutions", arXiv:2305.19364,
   https://arxiv.org/abs/2305.19364v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Kummer Self-Similar Heat Blow-Up Solutions

This module formalizes, under standard Lean axioms, the Type II self-similar blow-up family
constructed via Kummer's confluent hypergeometric function for the heat ($1$-Hessian) evolution
equation on $\mathbb{R}^n$, together with the Gaussian blow-up case $\alpha = -n/2$:

1. **Heat profile radial ODE and Kummer reduction**: fixing $\beta = -1/2$ with $\alpha \in
   \mathbb{R}$ free when $k = 1$ and $\rho = -1$ in the self-similar exponent relation; exact
   equivalence on $(0, \infty)$ between the divergence-form radial profile equation and the
   expanded second-order profile equation; and the quadratic change-of-variables equivalence
   $z = r^2 / 4$, $v(r) = w(r^2 / 4)$ reducing the profile ODE with $\alpha = -\gamma$ to
   Kummer's confluent hypergeometric differential equation with parameters $a = \gamma$ and
   $b = n / 2$.
2. **Real Kummer power series and radial Kummer profiles**: rising-factorial identities, the
   convergent real power-series representation of `Real.kummerM`, the radial profile
   `heatKummerProfile n α r = Real.kummerM (-α) (n / 2) (r ^ 2 / 4)`, $C^\infty$ smoothness,
   even symmetry, origin initial conditions, radial and Euclidean PDE satisfaction (both for the
   Laplacian $\Delta$ and `TauCeti.PDE.kHessianOp 1` across all of $\mathbb{R}^n$, including the
   origin), strict positivity and strict radial monotonicity for $\alpha < 0$, exponential lower
   bounds and super-polynomial radial growth for $\alpha \le -n / 2$, and finite-polynomial
   closed-form specializations at $\alpha_m = -n / 2 - m$ ($m = 0, 1, 2$, and general $m \in
   \mathbb{N}$).
3. **Type II self-similar heat blow-up family**: `heatKummerBlowup n T α a`, equivalent power-law
   scaling and convergent infinite-series representations on $(-\infty, T)$, spatial smoothness,
   temporal differentiability, classical satisfaction of $\partial_t u = \Delta u = S_1(D^2 u)$
   on $(0, T) \times \mathbb{R}^n$, strict positivity, everywhere-pointwise and supremum blow-up
   as $t \to T^-$, non-integrability (infinite spatial mass) on $\mathbb{R}^n$, and explicit
   closed-form blow-up formulas at $\alpha_0 = -n / 2$, $\alpha_1 = -(n + 2) / 2$,
   $\alpha_2 = -(n + 4) / 2$, and $\alpha_m = -(n + 2 m) / 2$.

## Main declarations

* `typeII_heat_exponent_iff`, `heat_radial_div_ode_iff_soe`,
  `comp_sq_div_four_soe_iff_kummer_ode_at`, `comp_sq_div_four_soe_iff_kummer_ode`.
* `hasSum_real_kummerM`, `heatKummerProfile`, `hasSum_heatKummerProfile`,
  `contDiff_heatKummerProfile`, `heatKummerProfile_soe`, `heatKummerProfile_div_ode`,
  `one_le_heatKummerProfile`, `strictMonoOn_heatKummerProfile`, `exp_le_heatKummerProfile`,
  `tendsto_heatKummerProfile_div_pow_atTop`, `laplacian_mul_heatKummerProfile_norm`,
  `kHessianOp_one_mul_heatKummerProfile_norm`, `heatKummerProfile_closed_form_nat`,
  `heatKummerProfile_neg_half_dim`, `heatKummerProfile_alpha_one`, `heatKummerProfile_alpha_two`.
* `heatKummerBlowup`, `hasSum_heatKummerBlowup`, `deriv_time_heatKummerBlowup_eq_laplacian`,
  `deriv_time_heatKummerBlowup_eq_kHessianOp_one`, `heatKummerBlowup_pos`,
  `tendsto_heatKummerBlowup_atTop`, `tendsto_sSup_abs_heatKummerBlowup_compact`,
  `tendsto_iSup_ereal_abs_heatKummerBlowup`, `not_integrable_heatKummerBlowup`,
  `heatKummerBlowup_neg_half_dim`, `heatKummerBlowup_alpha_one`, `heatKummerBlowup_alpha_two`,
  `hasSum_heatKummerBlowup_alpha_nat`, `heatKummerBlowup_alpha_nat_closed_form`.

## Source correspondence

* `k-Hessian_similarity_solutions.tex`:
  - Section 4, lines 473–481 (,  at $k = 1$, $\rho = -1$):
    `typeII_heat_exponent_iff`, `heatKummerProfile_neg_half_dim`,
    `heatKummerBlowup_neg_half_dim`, `not_integrable_heatKummerBlowup`.
  - Section 5, lines 490–509:
    `heat_radial_div_ode_iff_soe`, `comp_sq_div_four_soe_iff_kummer_ode_at`,
    `comp_sq_div_four_soe_iff_kummer_ode`.
  - Section 5, lines 510–528:
    `ascPochhammer_eval_zero_real`, `ascPochhammer_eval_one_real`,
    `ascPochhammer_eval_succ_real`, `hasSum_real_kummerM`, `real_kummerM_zero`,
    `real_kummerM_self`, `heatKummerProfile`, `hasSum_heatKummerProfile`,
    `heatKummerProfile_soe`, `heatKummerProfile_div_ode`,
    `laplacian_mul_heatKummerProfile_norm`, `kHessianOp_one_mul_heatKummerProfile_norm`,
    `one_le_heatKummerProfile`, `exp_le_heatKummerProfile`,
    `tendsto_heatKummerProfile_div_pow_atTop`, `heatKummerProfile_closed_form_nat`,
    `heatKummerProfile_neg_half_dim`, `heatKummerProfile_alpha_one`,
    `heatKummerProfile_alpha_two`.
  - Section 5, lines 529–546:
    `heatKummerBlowup`, `heatKummerBlowup_eq_rpow_mul`, `heatKummerBlowup_eq_smul_norm`,
    `hasSum_heatKummerBlowup`, `deriv_time_heatKummerBlowup_eq_laplacian`,
    `deriv_time_heatKummerBlowup_eq_kHessianOp_one`, `heatKummerBlowup_pos`,
    `tendsto_heatKummerBlowup_atTop`, `tendsto_sSup_abs_heatKummerBlowup_compact`,
    `tendsto_iSup_ereal_abs_heatKummerBlowup`, `heatKummerBlowup_alpha_one`,
    `heatKummerBlowup_alpha_two`, `hasSum_heatKummerBlowup_alpha_nat`,
    `heatKummerBlowup_alpha_nat_closed_form`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Laplacian MeasureTheory Polynomial Set
open scoped ContDiff ENNReal Nat Topology

namespace Papers.arxiv_2305_19364

/-! ### 1. Heat Profile Radial ODE and Kummer Reduction -/

private lemma half_dim_add_nat_ne_zero {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (n : ℝ) / 2 + (s : ℝ) ≠ 0 := by
  linarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr hn, Nat.cast_nonneg (α := ℝ) s]

private lemma inv_pow_mul_deriv_pow_mul_deriv {n : ℕ} (hn : 1 ≤ n) {v : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hdd : DifferentiableAt ℝ (deriv v) r) :
    (r ^ (n - 1))⁻¹ * deriv (fun s : ℝ ↦ s ^ (n - 1) * deriv v s) r =
      deriv (deriv v) r + ((n : ℝ) - 1) / r * deriv v r := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (n - 1)) (((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) r := by
      simpa [show n - 1 - 1 = n - 2 by omega] using hasDerivAt_pow (n - 1) r
    have hmul : deriv (fun s : ℝ ↦ s ^ (n - 1) * deriv v s) r =
        ((n - 1 : ℕ) : ℝ) * r ^ (n - 2) * deriv v r + r ^ (n - 1) * deriv (deriv v) r :=
      (hpow.mul hdd.hasDerivAt).deriv
    have hrpow : r ^ (n - 1) = r * r ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    have hr_ne : r ≠ 0 := hr.ne'
    have hrn2_ne : r ^ (n - 2) ≠ 0 := pow_ne_zero _ hr_ne
    rw [hmul, Nat.cast_sub hn, Nat.cast_one, hrpow]; field_simp [hr_ne, hrn2_ne]; ring

/-- For $k = 1$ and $\rho = -1$, the Type II self-similar exponent relation
$\alpha (k - 1) + 2 k \beta = \rho$ uniquely fixes $\beta = -1/2$ while leaving $\alpha \in
\mathbb{R}$ arbitrary. -/
theorem typeII_heat_exponent_iff (α β : ℝ) :
    α * ((1 : ℝ) - 1) + 2 * 1 * β = -1 ↔ β = -(1 / 2 : ℝ) := by
  constructor <;> intro h <;> linarith

/-- Equivalence on $(0, \infty)$ ($1 \le n$) for a $C^2$ radial profile $v$ between the
divergence-form ODE $-\alpha v(r) + \frac{1}{2} r v'(r) = r^{1-n} (r^{n-1} v'(r))'$ and the
second-order ODE $r^2 v''(r) + r (n - 1 - r^2 / 2) v'(r) + \alpha r^2 v(r) = 0$. -/
theorem heat_radial_div_ode_iff_soe {n : ℕ} (hn : 1 ≤ n) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Ioi 0)) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    -α * v r + (1 / 2 : ℝ) * r * deriv v r =
        (r ^ (n - 1))⁻¹ * deriv (fun s : ℝ ↦ s ^ (n - 1) * deriv v s) r ↔
      r ^ 2 * deriv (deriv v) r + r * ((n : ℝ) - 1 - r ^ 2 / 2) * deriv v r +
        α * r ^ 2 * v r = 0 := by
  have hdd : DifferentiableAt ℝ (deriv v) r :=
    (((hv.contDiffAt (isOpen_Ioi.mem_nhds hr)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const (1 : ℝ))
  rw [inv_pow_mul_deriv_pow_mul_deriv hn hr hdd]
  have hr_ne : r ≠ 0 := hr.ne'
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hexp : r ^ 2 * (-α * v r + (1 / 2 : ℝ) * r * deriv v r -
      (deriv (deriv v) r + ((n : ℝ) - 1) / r * deriv v r)) =
      -(r ^ 2 * deriv (deriv v) r + r * ((n : ℝ) - 1 - r ^ 2 / 2) * deriv v r +
        α * r ^ 2 * v r) := by field_simp [hr_ne]; ring
  constructor <;> intro h
  · have hmul : r ^ 2 * (-α * v r + (1 / 2 : ℝ) * r * deriv v r -
        (deriv (deriv v) r + ((n : ℝ) - 1) / r * deriv v r)) = 0 := by
      rw [sub_eq_zero.mpr h, mul_zero]
    linarith
  · have hzero : -α * v r + (1 / 2 : ℝ) * r * deriv v r -
        (deriv (deriv v) r + ((n : ℝ) - 1) / r * deriv v r) = 0 := by nlinarith [hr2_pos, hexp, h]
    linarith

private lemma deriv_comp_sq_div_four {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (r : ℝ) :
    deriv (fun s : ℝ ↦ w (s ^ 2 / 4)) r = (r / 2) * deriv w (r ^ 2 / 4) := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (r / 2) r :=
    ((hasDerivAt_pow 2 r).div_const 4).congr_deriv (by ring)
  have hdw : HasDerivAt w (deriv w (r ^ 2 / 4)) (r ^ 2 / 4) :=
    (hw.differentiable (by norm_num) (r ^ 2 / 4)).hasDerivAt
  exact ((hdw.comp r hsq).congr_deriv (by ring)).deriv

private lemma deriv_deriv_comp_sq_div_four {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (r : ℝ) :
    deriv (deriv (fun s : ℝ ↦ w (s ^ 2 / 4))) r =
      (1 / 2 : ℝ) * deriv w (r ^ 2 / 4) + (r ^ 2 / 4) * deriv (deriv w) (r ^ 2 / 4) := by
  rw [funext (deriv_comp_sq_div_four hw)]
  have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) r := by
    simpa using (hasDerivAt_id r).div_const 2
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (r / 2) r :=
    ((hasDerivAt_pow 2 r).div_const 4).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ deriv w (s ^ 2 / 4))
      (deriv (deriv w) (r ^ 2 / 4) * (r / 2)) r := by
    change HasDerivAt ((deriv w) ∘ fun s : ℝ ↦ s ^ 2 / 4) _ r
    exact (hw.differentiable_deriv_two (r ^ 2 / 4)).hasDerivAt.comp r hsq
  exact ((h1.mul h2).congr_deriv (by ring)).deriv

/-- Algebraic identity relating the radial second-order operator on $v(r) = w(r^2 / 4)$ with
$\alpha = -\gamma$ to Kummer's confluent hypergeometric operator at $z = r^2 / 4$. -/
theorem comp_sq_div_four_soe_eq_mul_kummer_ode {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (n : ℕ) (γ r : ℝ) :
    let v : ℝ → ℝ := fun s ↦ w (s ^ 2 / 4);
    let z : ℝ := r ^ 2 / 4;
    r ^ 2 * deriv (deriv v) r + r * ((n : ℝ) - 1 - r ^ 2 / 2) * deriv v r +
        (-γ) * r ^ 2 * v r =
      r ^ 2 * (z * deriv (deriv w) z + ((n : ℝ) / 2 - z) * deriv w z - γ * w z) := by
  intro v z
  change r ^ 2 * deriv (deriv v) r + r * ((n : ℝ) - 1 - r ^ 2 / 2) * deriv v r +
      (-γ) * r ^ 2 * w z =
    r ^ 2 * (z * deriv (deriv w) z + ((n : ℝ) / 2 - z) * deriv w z - γ * w z)
  rw [deriv_comp_sq_div_four hw r, deriv_deriv_comp_sq_div_four hw r]; dsimp only [z]; ring

/-- Pointwise Kummer change-of-variables equivalence at $r \ne 0$: for a $C^2$ function
$w : \mathbb{R} \to \mathbb{R}$, $v(r) = w(r^2 / 4)$ satisfies the radial profile ODE with
$\alpha = -\gamma$ at $r$ if and only if $w$ satisfies Kummer's equation with $a = \gamma$ and
$b = n / 2$ at $z = r^2 / 4$. -/
theorem comp_sq_div_four_soe_iff_kummer_ode_at {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (n : ℕ) (γ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    let v : ℝ → ℝ := fun s ↦ w (s ^ 2 / 4);
    r ^ 2 * deriv (deriv v) r + r * ((n : ℝ) - 1 - r ^ 2 / 2) * deriv v r +
        (-γ) * r ^ 2 * v r = 0 ↔
      (r ^ 2 / 4) * deriv (deriv w) (r ^ 2 / 4) +
        ((n : ℝ) / 2 - r ^ 2 / 4) * deriv w (r ^ 2 / 4) - γ * w (r ^ 2 / 4) = 0 := by
  intro v
  change r ^ 2 * deriv (deriv (fun s ↦ w (s ^ 2 / 4))) r +
      r * ((n : ℝ) - 1 - r ^ 2 / 2) * deriv (fun s ↦ w (s ^ 2 / 4)) r +
      (-γ) * r ^ 2 * w (r ^ 2 / 4) = 0 ↔ _
  rw [comp_sq_div_four_soe_eq_mul_kummer_ode hw n γ r, mul_eq_zero]
  simp [pow_ne_zero 2 hr]

/-- Global Kummer change-of-variables equivalence: for any $C^2$ function $w : \mathbb{R} \to
\mathbb{R}$, $v(r) = w(r^2 / 4)$ satisfies the radial profile ODE on $(0, \infty)$ with
$\alpha = -\gamma$ if and only if $w$ satisfies Kummer's confluent hypergeometric equation
$z w''(z) + (n / 2 - z) w'(z) - \gamma w(z) = 0$ on $[0, \infty)$. -/
theorem comp_sq_div_four_soe_iff_kummer_ode {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (n : ℕ) (γ : ℝ) :
    let v : ℝ → ℝ := fun s ↦ w (s ^ 2 / 4);
    (∀ r > 0, r ^ 2 * deriv (deriv v) r + r * ((n : ℝ) - 1 - r ^ 2 / 2) * deriv v r +
        (-γ) * r ^ 2 * v r = 0) ↔
      ∀ z ≥ 0, z * deriv (deriv w) z + ((n : ℝ) / 2 - z) * deriv w z - γ * w z = 0 := by
  intro v
  constructor
  · intro hv
    have hpos : ∀ z > 0,
        z * deriv (deriv w) z + ((n : ℝ) / 2 - z) * deriv w z - γ * w z = 0 := by
      intro z hz
      let r : ℝ := 2 * Real.sqrt z
      have hr : 0 < r := mul_pos zero_lt_two (Real.sqrt_pos.mpr hz)
      have hrz : r ^ 2 / 4 = z := by
        dsimp only [r]; rw [mul_pow, Real.sq_sqrt hz.le]; ring
      have h := (comp_sq_div_four_soe_iff_kummer_ode_at hw n γ hr.ne').mp (hv r hr)
      rwa [hrz] at h
    intro z hz
    rcases eq_or_lt_of_le hz with rfl | hz_pos
    · let K : ℝ → ℝ := fun u ↦ u * deriv (deriv w) u + ((n : ℝ) / 2 - u) * deriv w u - γ * w u
      have hdd : Continuous (deriv (deriv w)) :=
        (show ContDiff ℝ (1 + 1) w from hw).deriv'.continuous_deriv_one
      have hd : Continuous (deriv w) := hw.continuous_deriv (by norm_num)
      have hK_cont : Continuous K :=
        ((continuous_id.mul hdd).add ((continuous_const.sub continuous_id).mul hd)).sub
          (continuous_const.mul hw.continuous)
      have hseq : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hval : Tendsto (fun m : ℕ ↦ K (((m : ℝ) + 1)⁻¹)) atTop (𝓝 (K 0)) :=
        hK_cont.continuousAt.tendsto.comp hseq
      have hzero : (fun m : ℕ ↦ K (((m : ℝ) + 1)⁻¹)) = fun _ ↦ 0 := by
        ext m; exact hpos _ (inv_pos.mpr (by positivity))
      rw [hzero] at hval
      exact tendsto_nhds_unique hval tendsto_const_nhds
    · exact hpos z hz_pos
  · intro hw_ode r hr
    exact (comp_sq_div_four_soe_iff_kummer_ode_at hw n γ hr.ne').mpr
      (hw_ode (r ^ 2 / 4) (by positivity))

/-! ### 2. Kummer's Function, Power Series, and Explicit Radial Profiles -/

/-- Rising-factorial base value $(a)_0 = 1$ on $\mathbb{R}$. -/
theorem ascPochhammer_eval_zero_real (a : ℝ) : (ascPochhammer ℝ 0).eval a = 1 := by simp

/-- Rising-factorial unit step $(a)_1 = a$ on $\mathbb{R}$. -/
theorem ascPochhammer_eval_one_real (a : ℝ) : (ascPochhammer ℝ 1).eval a = a := by simp

/-- Rising-factorial recurrence $(a)_{s + 1} = (a)_s (a + s)$ on $\mathbb{R}$. -/
theorem ascPochhammer_eval_succ_real (a : ℝ) (s : ℕ) :
    (ascPochhammer ℝ (s + 1)).eval a = (ascPochhammer ℝ s).eval a * (a + (s : ℝ)) := by
  simp [ascPochhammer_succ_eval]

private lemma ofReal_ascPochhammer_eval_real (a : ℝ) (s : ℕ) :
    (((ascPochhammer ℝ s).eval a : ℝ) : ℂ) = (ascPochhammer ℂ s).eval (a : ℂ) := by
  induction s with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

/-- Convergent real power-series representation of Kummer's confluent hypergeometric function
`Real.kummerM a b z` whenever $b + s \ne 0$ for all $s \in \mathbb{N}$. -/
theorem hasSum_real_kummerM (a : ℝ) {b : ℝ} (hb : ∀ s : ℕ, b + (s : ℝ) ≠ 0) (z : ℝ) :
    HasSum (fun s : ℕ ↦
      (ascPochhammer ℝ s).eval a / ((ascPochhammer ℝ s).eval b * (s ! : ℝ)) * z ^ s)
      (Real.kummerM a b z) := by
  have hbC : ∀ s : ℕ, (b : ℂ) + (s : ℂ) ≠ 0 := fun s ↦ by exact_mod_cast hb s
  have hC := Complex.reCLM.hasSum (Complex.hasSum_kummerM (a : ℂ) hbC (z : ℂ))
  rw [Complex.reCLM_apply, ← Real.kummerM_def] at hC
  refine hC.congr_fun fun s ↦ ?_
  rw [Complex.reCLM_apply, ← ofReal_ascPochhammer_eval_real, ← ofReal_ascPochhammer_eval_real]
  norm_cast

/-- Convergent real power-series representation of `Real.kummerM a (n / 2) z` for $1 \le n$. -/
theorem hasSum_real_kummerM_half_dim {n : ℕ} (hn : 1 ≤ n) (a z : ℝ) :
    HasSum (fun s : ℕ ↦
      (ascPochhammer ℝ s).eval a / ((ascPochhammer ℝ s).eval ((n : ℝ) / 2) * (s ! : ℝ)) * z ^ s)
      (Real.kummerM a ((n : ℝ) / 2) z) :=
  hasSum_real_kummerM a (half_dim_add_nat_ne_zero hn) z

/-- Origin normalization `Real.kummerM a b 0 = 1`. -/
theorem real_kummerM_zero (a b : ℝ) : Real.kummerM a b 0 = 1 :=
  Real.kummerM_zero_right a b

/-- Diagonal exponential specialization `Real.kummerM a a z = Real.exp z` when
$a + s \ne 0$ for all $s \in \mathbb{N}$. -/
theorem real_kummerM_self {a : ℝ} (ha : ∀ s : ℕ, a + (s : ℝ) ≠ 0) (z : ℝ) :
    Real.kummerM a a z = Real.exp z :=
  Real.kummerM_self ha z

/-- Radial Kummer profile $v_\alpha(r) = M(-\alpha, n / 2; r^2 / 4)$ solving the self-similar
profile equation of the $n$-dimensional heat equation. -/
def heatKummerProfile (n : ℕ) (α r : ℝ) : ℝ :=
  Real.kummerM (-α) ((n : ℝ) / 2) (r ^ 2 / 4)

/-- Definitional formula for `heatKummerProfile`. -/
theorem heatKummerProfile_def (n : ℕ) (α r : ℝ) :
    heatKummerProfile n α r = Real.kummerM (-α) ((n : ℝ) / 2) (r ^ 2 / 4) := (rfl)

/-- Convergent radial power-series representation of `heatKummerProfile n α r` for $1 \le n$. -/
theorem hasSum_heatKummerProfile {n : ℕ} (hn : 1 ≤ n) (α r : ℝ) :
    HasSum (fun s : ℕ ↦
      (ascPochhammer ℝ s).eval (-α) / ((ascPochhammer ℝ s).eval ((n : ℝ) / 2) * (s ! : ℝ)) *
        (r ^ 2 / 4) ^ s)
      (heatKummerProfile n α r) :=
  hasSum_real_kummerM_half_dim hn (-α) (r ^ 2 / 4)

/-- Infinite series formula for `heatKummerProfile n α r` ($1 \le n$). -/
theorem heatKummerProfile_eq_tsum {n : ℕ} (hn : 1 ≤ n) (α r : ℝ) :
    heatKummerProfile n α r = ∑' s : ℕ,
      (ascPochhammer ℝ s).eval (-α) / ((ascPochhammer ℝ s).eval ((n : ℝ) / 2) * (s ! : ℝ)) *
        (r ^ 2 / 4) ^ s :=
  (hasSum_heatKummerProfile hn α r).tsum_eq.symm

/-- Even symmetry `heatKummerProfile n α (-r) = heatKummerProfile n α r`. -/
@[simp, grind =]
theorem heatKummerProfile_neg (n : ℕ) (α r : ℝ) :
    heatKummerProfile n α (-r) = heatKummerProfile n α r := by
  simp [heatKummerProfile_def]

/-- Origin normalization `heatKummerProfile n α 0 = 1`. -/
@[simp, grind =]
theorem heatKummerProfile_zero (n : ℕ) (α : ℝ) : heatKummerProfile n α 0 = 1 := by
  simp [heatKummerProfile_def]

/-- `heatKummerProfile n α` is $C^\infty$-smooth on all of $\mathbb{R}$ for $1 \le n$. -/
theorem contDiff_heatKummerProfile {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    ContDiff ℝ ∞ (heatKummerProfile n α) :=
  (Real.contDiff_kummerM (-α) (half_dim_add_nat_ne_zero hn)).comp
    ((contDiff_id.pow 2).div_const 4)

/-- First derivative of `heatKummerProfile n α` in `HasDerivAt` form ($1 \le n$). -/
theorem hasDerivAt_heatKummerProfile {n : ℕ} (hn : 1 ≤ n) (α r : ℝ) :
    HasDerivAt (heatKummerProfile n α)
      ((-α / (n : ℝ)) * r * Real.kummerM (-α + 1) ((n : ℝ) / 2 + 1) (r ^ 2 / 4)) r := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (r / 2) r :=
    ((hasDerivAt_pow 2 r).div_const 4).congr_deriv (by ring)
  have hM := (Real.hasDerivAt_kummerM (-α) (half_dim_add_nat_ne_zero hn) (r ^ 2 / 4)).comp r hsq
  refine hM.congr_deriv ?_
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- First derivative formula for `heatKummerProfile n α` ($1 \le n$). -/
theorem deriv_heatKummerProfile {n : ℕ} (hn : 1 ≤ n) (α r : ℝ) :
    deriv (heatKummerProfile n α) r =
      (-α / (n : ℝ)) * r * Real.kummerM (-α + 1) ((n : ℝ) / 2 + 1) (r ^ 2 / 4) :=
  (hasDerivAt_heatKummerProfile hn α r).deriv

/-- Radial symmetry boundary condition `deriv (heatKummerProfile n α) 0 = 0`. -/
@[simp, grind =]
theorem deriv_heatKummerProfile_zero (n : ℕ) (α : ℝ) :
    deriv (heatKummerProfile n α) 0 = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst : heatKummerProfile 0 α = fun _ ↦ 1 := by
      ext r
      rw [heatKummerProfile_def, Real.kummerM_def, Nat.cast_zero, zero_div, Complex.ofReal_zero,
        Complex.kummerM_def, tsum_eq_single 0]
      · simp
      · intro s hs; simp [ascPochhammer_ne_zero_eval_zero ℂ hs]
    rw [hconst, deriv_const]
  · rw [deriv_heatKummerProfile hn α 0]; ring

/-- `heatKummerProfile n α` satisfies the expanded second-order radial profile ODE for all
$\alpha \in \mathbb{R}$ and all $r \in \mathbb{R}$ ($1 \le n$). -/
theorem heatKummerProfile_soe {n : ℕ} (hn : 1 ≤ n) (α r : ℝ) :
    r ^ 2 * deriv (deriv (heatKummerProfile n α)) r +
      r * ((n : ℝ) - 1 - r ^ 2 / 2) * deriv (heatKummerProfile n α) r +
      α * r ^ 2 * heatKummerProfile n α r = 0 := by
  have hw : ContDiff ℝ 2 (Real.kummerM (-α) ((n : ℝ) / 2)) :=
    (Real.contDiff_kummerM (-α) (half_dim_add_nat_ne_zero hn)).of_le (by simp)
  have h := comp_sq_div_four_soe_eq_mul_kummer_ode hw n (-α) r
  dsimp only at h
  have hode := Real.kummerM_ode (-α) (half_dim_add_nat_ne_zero hn) (r ^ 2 / 4)
  change r ^ 2 * deriv (deriv (fun s : ℝ ↦ Real.kummerM (-α) ((n : ℝ) / 2) (s ^ 2 / 4))) r +
      r * ((n : ℝ) - 1 - r ^ 2 / 2) *
        deriv (fun s : ℝ ↦ Real.kummerM (-α) ((n : ℝ) / 2) (s ^ 2 / 4)) r +
      α * r ^ 2 * Real.kummerM (-α) ((n : ℝ) / 2) (r ^ 2 / 4) = 0
  rw [show α * r ^ 2 = -(-α) * r ^ 2 by ring, h, hode, mul_zero]

/-- On $(0, \infty)$ ($1 \le n$), `a * heatKummerProfile n α r` satisfies the divergence-form
radial profile ODE $-\alpha v(r) + \frac{1}{2} r v'(r) = r^{1-n} (r^{n-1} v'(r))'$. -/
theorem heatKummerProfile_div_ode {n : ℕ} (hn : 1 ≤ n) (α a : ℝ) {r : ℝ} (hr : 0 < r) :
    let v : ℝ → ℝ := fun s ↦ a * heatKummerProfile n α s;
    -α * v r + (1 / 2 : ℝ) * r * deriv v r =
      (r ^ (n - 1))⁻¹ * deriv (fun s : ℝ ↦ s ^ (n - 1) * deriv v s) r := by
  intro v
  have hv_c2 : ContDiff ℝ 2 v :=
    (contDiff_const.mul (contDiff_heatKummerProfile hn α)).of_le (by simp)
  rw [heat_radial_div_ode_iff_soe hn hv_c2.contDiffOn α hr]
  have hp_c2 : ContDiff ℝ 2 (heatKummerProfile n α) :=
    (contDiff_heatKummerProfile hn α).of_le (by simp)
  have hd1 : ∀ s : ℝ, deriv v s = a * deriv (heatKummerProfile n α) s := fun s ↦
    deriv_const_mul a (hp_c2.differentiable (by norm_num) s)
  have hd2 : deriv (deriv v) r = a * deriv (deriv (heatKummerProfile n α)) r := by
    rw [funext hd1]; exact deriv_const_mul a (hp_c2.differentiable_deriv_two r)
  rw [hd1 r, hd2]
  change r ^ 2 * (a * deriv (deriv (heatKummerProfile n α)) r) +
      r * ((n : ℝ) - 1 - r ^ 2 / 2) * (a * deriv (heatKummerProfile n α) r) +
      α * r ^ 2 * (a * heatKummerProfile n α r) = 0
  linear_combination a * heatKummerProfile_soe hn α r

/-! #### Positivity, Monotonicity, and Exponential Lower Growth -/

private lemma ascPochhammer_eval_pos_of_pos {c : ℝ} (hc : 0 < c) (s : ℕ) :
    0 < (ascPochhammer ℝ s).eval c := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) s])

private lemma ascPochhammer_eval_mono_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (s : ℕ) :
    (ascPochhammer ℝ s).eval b ≤ (ascPochhammer ℝ s).eval a := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hbs : 0 ≤ (ascPochhammer ℝ s).eval b := by
      clear hab ih
      induction s with
      | zero => simp
      | succ k ihk =>
        rw [ascPochhammer_succ_eval]
        exact mul_nonneg ihk (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact mul_le_mul ih (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) s]) (hbs.trans ih)

private lemma one_le_real_kummerM_of_nonneg {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz : 0 ≤ z) :
    1 ≤ Real.kummerM a b z := by
  have hb_ne : ∀ s : ℕ, b + (s : ℝ) ≠ 0 := fun s ↦ by linarith [Nat.cast_nonneg (α := ℝ) s]
  refine hasSum_le (fun s ↦ ?_) (hasSum_ite_eq (0 : ℕ) (1 : ℝ)) (hasSum_real_kummerM a hb_ne z)
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · simp only [hs, ↓reduceIte]
    have ha_nn : 0 ≤ (ascPochhammer ℝ s).eval a :=
      (by simp [ascPochhammer_ne_zero_eval_zero ℝ hs] :
        (0 : ℝ) ≤ (ascPochhammer ℝ s).eval 0).trans
        (ascPochhammer_eval_mono_of_nonneg le_rfl ha s)
    have hb_pos : 0 < (ascPochhammer ℝ s).eval b := ascPochhammer_eval_pos_of_pos hb s
    positivity

/-- For $1 \le n$ and $\alpha \le 0$ (in particular $\alpha < 0$), every term of the Kummer radial
series is nonnegative, yielding the global lower bound `1 ≤ heatKummerProfile n α r`. -/
theorem one_le_heatKummerProfile {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ≤ 0) (r : ℝ) :
    1 ≤ heatKummerProfile n α r :=
  one_le_real_kummerM_of_nonneg (neg_nonneg.mpr hα)
    (div_pos (Nat.cast_pos.mpr hn) zero_lt_two) (by positivity)

/-- Global strict positivity `0 < heatKummerProfile n α r` for $1 \le n$ and $\alpha \le 0$. -/
theorem heatKummerProfile_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ≤ 0) (r : ℝ) :
    0 < heatKummerProfile n α r :=
  lt_of_lt_of_le zero_lt_one (one_le_heatKummerProfile hn hα r)

/-- For $1 \le n$, $\alpha < 0$, and $r > 0$, `deriv (heatKummerProfile n α) r > 0`. -/
theorem deriv_heatKummerProfile_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α < 0) {r : ℝ}
    (hr : 0 < r) : 0 < deriv (heatKummerProfile n α) r := by
  rw [deriv_heatKummerProfile hn α r]
  have hM : 1 ≤ Real.kummerM (-α + 1) ((n : ℝ) / 2 + 1) (r ^ 2 / 4) :=
    one_le_real_kummerM_of_nonneg (by linarith) (by positivity) (by positivity)
  exact mul_pos (mul_pos (div_pos (neg_pos.mpr hα) (Nat.cast_pos.mpr hn)) hr)
    (lt_of_lt_of_le zero_lt_one hM)

/-- For $1 \le n$ and $\alpha < 0$, `heatKummerProfile n α` is strictly increasing on $[0, \infty)$.
-/
theorem strictMonoOn_heatKummerProfile {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α < 0) :
    StrictMonoOn (heatKummerProfile n α) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (contDiff_heatKummerProfile hn α).continuous.continuousOn ?_
  rw [interior_Ici]; exact fun _ hr ↦ deriv_heatKummerProfile_pos hn hα hr

/-- Exponential lower growth for $\alpha \le -n / 2$ ($1 \le n$): since $(-\alpha)_s \ge (n / 2)_s$
term-by-term, `Real.exp (r ^ 2 / 4) ≤ heatKummerProfile n α r` for all $r \in \mathbb{R}$. -/
theorem exp_le_heatKummerProfile {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ≤ -(n : ℝ) / 2) (r : ℝ) :
    Real.exp (r ^ 2 / 4) ≤ heatKummerProfile n α r := by
  let z : ℝ := r ^ 2 / 4
  have hz : 0 ≤ z := by positivity
  have hexp : HasSum (fun s : ℕ ↦ z ^ s / (s ! : ℝ)) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp z
  refine hasSum_le (fun s ↦ ?_) hexp (hasSum_heatKummerProfile hn α r)
  have hb_pos : 0 < (ascPochhammer ℝ s).eval ((n : ℝ) / 2) :=
    ascPochhammer_eval_pos_of_pos (div_pos (Nat.cast_pos.mpr hn) zero_lt_two) s
  have hpoch : (ascPochhammer ℝ s).eval ((n : ℝ) / 2) ≤ (ascPochhammer ℝ s).eval (-α) :=
    ascPochhammer_eval_mono_of_nonneg (by positivity) (by linarith) s
  have hfac_pos : (0 : ℝ) < (s ! : ℝ) := Nat.cast_pos.mpr s.factorial_pos
  have hratio : 1 ≤ (ascPochhammer ℝ s).eval (-α) / (ascPochhammer ℝ s).eval ((n : ℝ) / 2) :=
    (one_le_div hb_pos).mpr hpoch
  calc z ^ s / (s ! : ℝ)
      = 1 * (z ^ s / (s ! : ℝ)) := (one_mul _).symm
    _ ≤ ((ascPochhammer ℝ s).eval (-α) / (ascPochhammer ℝ s).eval ((n : ℝ) / 2)) *
          (z ^ s / (s ! : ℝ)) :=
        mul_le_mul_of_nonneg_right hratio (div_nonneg (pow_nonneg hz s) hfac_pos.le)
    _ = (ascPochhammer ℝ s).eval (-α) /
          ((ascPochhammer ℝ s).eval ((n : ℝ) / 2) * (s ! : ℝ)) * z ^ s := by
        field_simp [hb_pos.ne', hfac_pos.ne']

/-- Super-polynomial radial growth as $r \to \infty$ for $1 \le n$ and $\alpha \le -n / 2$:
for every degree $d \in \mathbb{N}$, `heatKummerProfile n α r / r ^ d → +∞` as $r \to \infty$. -/
theorem tendsto_heatKummerProfile_div_pow_atTop {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ≤ -(n : ℝ) / 2) (d : ℕ) :
    Tendsto (fun r : ℝ ↦ heatKummerProfile n α r / r ^ d) atTop atTop := by
  have hzero : Tendsto (fun u : ℝ ↦ u ^ d * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
  have hpos_ev : ∀ᶠ u : ℝ in atTop, 0 < u ^ d * Real.exp (-u) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact mul_pos (pow_pos hu d) (Real.exp_pos _)
  have hinv : Tendsto (fun u : ℝ ↦ (u ^ d * Real.exp (-u))⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos_ev⟩)
  have hquad : Tendsto (fun r : ℝ ↦ r ^ 2 / 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hcomp : Tendsto (fun r : ℝ ↦ Real.exp (r ^ 2 / 4) / (r ^ 2 / 4) ^ d) atTop atTop := by
    refine (hinv.comp hquad).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
    simp only [Function.comp_def, Real.exp_neg, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  refine tendsto_atTop_mono' atTop ?_ hcomp
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with r hr
  have hr_pos : 0 < r := by linarith
  have hpow_le : r ^ d ≤ (r ^ 2 / 4) ^ d := pow_le_pow_left₀ hr_pos.le (by nlinarith) d
  exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos hr_pos d) hpow_le).trans
    (div_le_div_of_nonneg_right (exp_le_heatKummerProfile hn hα r) (pow_pos hr_pos d).le)

/-! #### Euclidean Radial Calculus and PDE Satisfaction on $\mathbb{R}^n$ -/

private lemma kHessianOp_one_eq_laplacian {n : ℕ} (hn : 1 ≤ n)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hV : ContDiffAt ℝ 2 V x) :
    TauCeti.PDE.kHessianOp 1 V x = Δ V x := by
  rw [TauCeti.PDE.kHessianOp_def, TauCeti.PDE.elemSymmMatrix_one hn, Matrix.trace,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis V
      (EuclideanSpace.basisFun (Fin n) ℝ)) x]
  have hdf : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, TauCeti.PDE.euclidHessian_apply, iteratedFDeriv_two_apply,
    EuclideanSpace.basisFun_apply]
  have hclm := (hdf.hasFDerivAt.clm_apply
    (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) x)).fderiv
  simpa using congrArg (fun L ↦ L (EuclideanSpace.single i (1 : ℝ))) hclm

private lemma hasFDerivAt_mul_norm_sq {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ c * ‖y‖ ^ 2) ((2 * c) • innerSL ℝ x) x := by
  have h := ((hasFDerivAt_id x).norm_sq).const_mul c
  have hL : c • ((2 : ℕ) • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ _)) =
      (2 * c) • innerSL ℝ x := by ext v; simp [two_smul]; ring
  exact hL ▸ h

private lemma hasFDerivAt_comp_mul_norm_sq {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ g (c * ‖y‖ ^ 2))
      ((2 * c * deriv g (c * ‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have hdg : HasDerivAt g (deriv g (c * ‖x‖ ^ 2)) (c * ‖x‖ ^ 2) :=
    (hg.differentiable (by norm_num) (c * ‖x‖ ^ 2)).hasDerivAt
  refine (hdg.comp_hasFDerivAt x (hasFDerivAt_mul_norm_sq c x)).congr_fderiv ?_
  ext v; simp; ring

private lemma gradient_comp_mul_norm_sq {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ g (c * ‖y‖ ^ 2)) x =
      (2 * c * deriv g (c * ‖x‖ ^ 2)) • x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 * c * deriv g (c * ‖x‖ ^ 2)) • x) =
      (2 * c * deriv g (c * ‖x‖ ^ 2)) • innerSL ℝ x := by ext v; simp [toDual_apply_apply]
  rw [hdual]; exact hasFDerivAt_comp_mul_norm_sq hg c x

private lemma laplacian_comp_mul_norm_sq {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ g (c * ‖y‖ ^ 2)) x =
      4 * c ^ 2 * ‖x‖ ^ 2 * deriv (deriv g) (c * ‖x‖ ^ 2) +
        2 * c * (n : ℝ) * deriv g (c * ‖x‖ ^ 2) := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ g (c * ‖y‖ ^ 2)
  have hF_c2 : ContDiff ℝ 2 F := hg.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
  rw [← kHessianOp_one_eq_laplacian hn hF_c2.contDiffAt, TauCeti.PDE.kHessianOp_def,
    TauCeti.PDE.elemSymmMatrix_one hn, Matrix.trace]
  have hdiag : ∀ i : Fin n, Matrix.diag (TauCeti.PDE.euclidHessian F x) i =
      4 * c ^ 2 * (x.ofLp i) ^ 2 * deriv (deriv g) (c * ‖x‖ ^ 2) +
        2 * c * deriv g (c * ‖x‖ ^ 2) := by
    intro i
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
    rw [Matrix.diag_apply, TauCeti.PDE.euclidHessian_apply]
    have hfd : (fun y ↦ fderiv ℝ F y ei) =
        fun y ↦ (2 * c * deriv g (c * ‖y‖ ^ 2)) * inner ℝ ei y := by
      ext y; rw [(hasFDerivAt_comp_mul_norm_sq hg c y).fderiv]; simp [real_inner_comm]
    rw [hfd]
    have hddg : HasDerivAt (deriv g) (deriv (deriv g) (c * ‖x‖ ^ 2)) (c * ‖x‖ ^ 2) :=
      (hg.differentiable_deriv_two (c * ‖x‖ ^ 2)).hasDerivAt
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * c * deriv g (c * ‖y‖ ^ 2))
        ((2 * c) • (deriv (deriv g) (c * ‖x‖ ^ 2) • ((2 * c) • innerSL ℝ x))) x := by
      refine ((hddg.comp_hasFDerivAt x (hasFDerivAt_mul_norm_sq c x)).const_mul
        (2 * c)).congr_fderiv ?_
      ext v; simp
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ ei y) (innerSL ℝ ei) x :=
      (innerSL ℝ ei).hasFDerivAt
    have hprod : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * c * deriv g (c * ‖y‖ ^ 2)) * inner ℝ ei y) x = _ := (h1.mul h2).fderiv
    rw [hprod]
    have hxei : inner ℝ x (EuclideanSpace.single i (1 : ℝ)) = x.ofLp i := by
      simp [EuclideanSpace.inner_single_right]
    have heix : inner ℝ ei x = x.ofLp i := by rw [real_inner_comm]; exact hxei
    have heiei : inner ℝ ei (EuclideanSpace.single i (1 : ℝ)) = 1 := by simp [ei]
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hxei, heix, heiei]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hdiag i, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  have hsum_sq : ∑ i : Fin n, 4 * c ^ 2 * (x.ofLp i) ^ 2 * deriv (deriv g) (c * ‖x‖ ^ 2) =
      4 * c ^ 2 * (∑ i : Fin n, (x.ofLp i) ^ 2) * deriv (deriv g) (c * ‖x‖ ^ 2) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hnorm_sq : ∑ i : Fin n, (x.ofLp i) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
  rw [hsum_sq, hnorm_sq]; ring

/-- For $1 \le n$, the Euclidean radial lift `x ↦ a * heatKummerProfile n α ‖x‖` is $C^\infty$
on all of `EuclideanSpace ℝ (Fin n)` (including the origin). -/
theorem contDiff_mul_heatKummerProfile_norm {n : ℕ} (hn : 1 ≤ n) (α a : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ a * heatKummerProfile n α ‖x‖) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ a * heatKummerProfile n α ‖x‖) =
      fun x ↦ a * Real.kummerM (-α) ((n : ℝ) / 2) ((1 / 4 : ℝ) * ‖x‖ ^ 2) := by
    ext x; simp [heatKummerProfile_def, div_eq_inv_mul]
  rw [heq]
  exact contDiff_const.mul ((Real.contDiff_kummerM (-α) (half_dim_add_nat_ne_zero hn)).comp
    (contDiff_const.mul (contDiff_norm_sq ℝ)))

/-- At every $x \in \mathbb{R}^n$ ($1 \le n$), the Euclidean radial lift
$V(x) = a \, v_\alpha(\|x\|)$ satisfies the linear profile PDE
$\Delta V(x) + \alpha V(x) - \frac{1}{2} \langle x, \nabla V(x) \rangle = 0$. -/
theorem laplacian_mul_heatKummerProfile_norm {n : ℕ} (hn : 1 ≤ n) (α a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ a * heatKummerProfile n α ‖y‖;
    Δ V x + α * V x - (1 / 2 : ℝ) * inner ℝ x (gradient V x) = 0 := by
  intro V
  let w : ℝ → ℝ := Real.kummerM (-α) ((n : ℝ) / 2)
  have hw_c2 : ContDiff ℝ 2 w :=
    (Real.contDiff_kummerM (-α) (half_dim_add_nat_ne_zero hn)).of_le (by simp)
  let g : ℝ → ℝ := fun z ↦ a * w z
  have hg_c2 : ContDiff ℝ 2 g := contDiff_const.mul hw_c2
  have hV_eq : V = fun y ↦ g ((1 / 4 : ℝ) * ‖y‖ ^ 2) := by
    ext y; dsimp only [V, g, w]; rw [heatKummerProfile_def]; congr 2; ring
  let z : ℝ := (1 / 4 : ℝ) * ‖x‖ ^ 2
  have hdg : ∀ u : ℝ, deriv g u = a * deriv w u := fun u ↦
    deriv_const_mul a (hw_c2.differentiable (by norm_num) u)
  have hddg : deriv (deriv g) z = a * deriv (deriv w) z := by
    rw [funext hdg]; exact deriv_const_mul a (hw_c2.differentiable_deriv_two z)
  rw [hV_eq, laplacian_comp_mul_norm_sq hn hg_c2 (1 / 4 : ℝ) x,
    gradient_comp_mul_norm_sq hg_c2 (1 / 4 : ℝ) x, inner_smul_right, real_inner_self_eq_norm_sq]
  change 4 * (1 / 4 : ℝ) ^ 2 * ‖x‖ ^ 2 * deriv (deriv g) z +
      2 * (1 / 4 : ℝ) * (n : ℝ) * deriv g z + α * g z -
      (1 / 2 : ℝ) * (2 * (1 / 4 : ℝ) * deriv g z * ‖x‖ ^ 2) = 0
  rw [hddg, hdg z]
  have h4z : ‖x‖ ^ 2 = 4 * z := by dsimp only [z]; ring
  have hode := Real.kummerM_ode (-α) (half_dim_add_nat_ne_zero hn) z
  dsimp only [g, w] at hode ⊢
  rw [h4z]
  linear_combination a * hode

/-- At every $x \in \mathbb{R}^n$ ($1 \le n$), the Euclidean radial lift
$V(x) = a \, v_\alpha(\|x\|)$ satisfies the $1$-Hessian profile PDE
`TauCeti.PDE.kHessianOp 1 V x + α * V x - (1 / 2) * inner ℝ x (gradient V x) = 0`. -/
theorem kHessianOp_one_mul_heatKummerProfile_norm {n : ℕ} (hn : 1 ≤ n) (α a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ a * heatKummerProfile n α ‖y‖;
    TauCeti.PDE.kHessianOp 1 V x + α * V x - (1 / 2 : ℝ) * inner ℝ x (gradient V x) = 0 := by
  intro V
  have hV_c2 : ContDiffAt ℝ 2 V x :=
    ((contDiff_mul_heatKummerProfile_norm hn α a).of_le (by simp)).contDiffAt
  rw [kHessianOp_one_eq_laplacian hn hV_c2]
  exact laplacian_mul_heatKummerProfile_norm hn α a x

/-! #### Closed-Form Specializations at $\alpha_m = -n / 2 - m$ -/

private lemma ascPochhammer_eval_neg_natCast_eq_zero {m k : ℕ} (hmk : m < k) :
    (ascPochhammer ℝ k).eval (-(m : ℝ)) = 0 := by
  induction k with
  | zero => omega
  | succ j ih =>
    rw [ascPochhammer_succ_eval]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmk) with rfl | hlt
    · simp
    · rw [ih hlt, zero_mul]

/-- For every $m \in \mathbb{N}$ and $1 \le n$, Kummer's first transformation reduces
`heatKummerProfile n (-(n / 2) - m) r` to a degree-$m$ polynomial in $r^2 / 4$ multiplied by
`Real.exp (r ^ 2 / 4)`. -/
theorem heatKummerProfile_closed_form_nat {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (r : ℝ) :
    heatKummerProfile n (-(n : ℝ) / 2 - (m : ℝ)) r =
      (∑ k ∈ range (m + 1),
        (ascPochhammer ℝ k).eval (-(m : ℝ)) /
          ((ascPochhammer ℝ k).eval ((n : ℝ) / 2) * (k ! : ℝ)) * (-r ^ 2 / 4) ^ k) *
        Real.exp (r ^ 2 / 4) := by
  rw [heatKummerProfile_def,
    Real.kummerM_kummer_transform (-(-(n : ℝ) / 2 - (m : ℝ)))
      (half_dim_add_nat_ne_zero hn) (r ^ 2 / 4)]
  have harg1 : (n : ℝ) / 2 - -(-(n : ℝ) / 2 - (m : ℝ)) = -(m : ℝ) := by ring
  have harg2 : -(r ^ 2 / 4) = -r ^ 2 / 4 := by ring
  rw [harg1, harg2, ← (hasSum_real_kummerM_half_dim hn (-(m : ℝ)) (-r ^ 2 / 4)).tsum_eq,
    tsum_eq_sum (s := range (m + 1)), mul_comm]
  intro k hk
  have hmk : m < k := Nat.lt_of_not_ge (fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle)))
  simp [ascPochhammer_eval_neg_natCast_eq_zero hmk]

/-- Closed-form specialization at $m = 0$ ($\alpha_0 = -n / 2$, $1 \le n$):
`heatKummerProfile n (-n / 2) r = Real.exp (r ^ 2 / 4)`. -/
theorem heatKummerProfile_neg_half_dim {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    heatKummerProfile n (-(n : ℝ) / 2) r = Real.exp (r ^ 2 / 4) := by
  simpa using heatKummerProfile_closed_form_nat hn 0 r

/-- Closed-form specialization at $m = 1$ ($\alpha_1 = -n / 2 - 1$, $1 \le n$):
`heatKummerProfile n (-n / 2 - 1) r = (1 + r ^ 2 / (2 * n)) * Real.exp (r ^ 2 / 4)`. -/
theorem heatKummerProfile_alpha_one {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    heatKummerProfile n (-(n : ℝ) / 2 - 1) r =
      (1 + r ^ 2 / (2 * (n : ℝ))) * Real.exp (r ^ 2 / 4) := by
  have h := heatKummerProfile_closed_form_nat hn 1 r
  rw [Nat.cast_one] at h; rw [h]; congr 1
  rw [sum_range_succ, sum_range_one]
  simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_self one_ne_zero, pow_zero, ascPochhammer_one, eval_X, Nat.factorial_one, pow_one]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]; ring

/-- Closed-form specialization at $m = 2$ ($\alpha_2 = -n / 2 - 2$, $1 \le n$):
`heatKummerProfile n (-n / 2 - 2) r =`
`(1 + r ^ 2 / n + r ^ 4 / (4 * n * (n + 2))) * Real.exp (r ^ 2 / 4)`. -/
theorem heatKummerProfile_alpha_two {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    heatKummerProfile n (-(n : ℝ) / 2 - 2) r =
      (1 + r ^ 2 / (n : ℝ) + r ^ 4 / (4 * (n : ℝ) * ((n : ℝ) + 2))) * Real.exp (r ^ 2 / 4) := by
  have h := heatKummerProfile_closed_form_nat hn 2 r
  rw [Nat.cast_ofNat] at h; rw [h]; congr 1
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_self one_ne_zero, pow_zero, ascPochhammer_one, eval_X, Nat.factorial_one, pow_one,
    ascPochhammer_succ_eval, Nat.factorial_two, Nat.cast_ofNat]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn_ne, hn2_ne]; ring

/-! ### 3. Type II Self-Similar Heat Blow-Up Family -/

/-- Type II self-similar blow-up family for the $n$-dimensional heat equation with blow-up time
$T$, scaling exponent $\alpha$, and amplitude $a$:
$u_\alpha(t, x) = a (T - t)^\alpha v_\alpha(\|x\| / \sqrt{T - t})$. -/
def heatKummerBlowup (n : ℕ) (T α a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  a * (T - t) ^ α * heatKummerProfile n α (‖x‖ / Real.sqrt (T - t))

/-- Definitional formula for `heatKummerBlowup`. -/
theorem heatKummerBlowup_def (n : ℕ) (T α a t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    heatKummerBlowup n T α a t x =
      a * (T - t) ^ α * heatKummerProfile n α (‖x‖ / Real.sqrt (T - t)) := (rfl)

/-- For $t < T$, `heatKummerBlowup` agrees with the negative-half-power radial scaling
`a * (T - t) ^ α * heatKummerProfile n α (‖x‖ * (T - t) ^ (-(1 / 2)))`. -/
theorem heatKummerBlowup_eq_rpow_mul (n : ℕ) {T t : ℝ} (ht : t < T) (α a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatKummerBlowup n T α a t x =
      a * (T - t) ^ α * heatKummerProfile n α (‖x‖ * (T - t) ^ (-(1 / 2 : ℝ))) := by
  rw [heatKummerBlowup_def, Real.sqrt_eq_rpow, Real.rpow_neg (sub_pos.mpr ht).le, div_eq_mul_inv]

/-- For $t < T$, `heatKummerBlowup` agrees with the Type II self-similar ansatz
`(T - t) ^ α * V ((T - t) ^ (-(1 / 2)) • x)` where $V(\xi) = a \, v_\alpha(\|\xi\|)$. -/
theorem heatKummerBlowup_eq_smul_norm (n : ℕ) {T t : ℝ} (ht : t < T) (α a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatKummerBlowup n T α a t x =
      (T - t) ^ α * (a * heatKummerProfile n α ‖(T - t) ^ (-(1 / 2 : ℝ)) • x‖) := by
  have hrpow_pos : 0 < (T - t) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (sub_pos.mpr ht) _
  rw [heatKummerBlowup_eq_rpow_mul n ht, norm_smul, Real.norm_of_nonneg hrpow_pos.le,
    mul_comm ((T - t) ^ (-(1 / 2 : ℝ))) ‖x‖]; ring

/-- For $t < T$, `heatKummerBlowup n T α a t x` evaluates directly via `Real.kummerM` at
`‖x‖ ^ 2 / (4 * (T - t))`. -/
theorem heatKummerBlowup_eq_kummerM (n : ℕ) {T t : ℝ} (ht : t < T) (α a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatKummerBlowup n T α a t x =
      a * (T - t) ^ α * Real.kummerM (-α) ((n : ℝ) / 2) (‖x‖ ^ 2 / (4 * (T - t))) := by
  rw [heatKummerBlowup_def, heatKummerProfile_def, div_pow, Real.sq_sqrt (sub_pos.mpr ht).le,
    div_div, mul_comm (T - t) 4]

/-- Convergent infinite-series representation of `heatKummerBlowup n T α a t x` for $1 \le n$ and
$t < T$. -/
theorem hasSum_heatKummerBlowup {n : ℕ} (hn : 1 ≤ n) {T t : ℝ} (ht : t < T) (α a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasSum (fun s : ℕ ↦
      a * (T - t) ^ α *
        ((ascPochhammer ℝ s).eval (-α) /
          ((ascPochhammer ℝ s).eval ((n : ℝ) / 2) * (s ! : ℝ)) *
          (‖x‖ ^ 2 / (4 * (T - t))) ^ s))
      (heatKummerBlowup n T α a t x) := by
  rw [heatKummerBlowup_eq_kummerM n ht α a x]
  exact (hasSum_real_kummerM_half_dim hn (-α) (‖x‖ ^ 2 / (4 * (T - t)))).mul_left
    (a * (T - t) ^ α)

/-- Infinite-series formula for `heatKummerBlowup n T α a t x` ($1 \le n$, $t < T$). -/
theorem heatKummerBlowup_eq_tsum {n : ℕ} (hn : 1 ≤ n) {T t : ℝ} (ht : t < T) (α a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatKummerBlowup n T α a t x = a * (T - t) ^ α * ∑' s : ℕ,
      (ascPochhammer ℝ s).eval (-α) /
        ((ascPochhammer ℝ s).eval ((n : ℝ) / 2) * (s ! : ℝ)) *
        (‖x‖ ^ 2 / (4 * (T - t))) ^ s := by
  rw [heatKummerBlowup_eq_kummerM n ht α a x,
    (hasSum_real_kummerM_half_dim hn (-α) (‖x‖ ^ 2 / (4 * (T - t)))).tsum_eq]

/-- Spatial $C^\infty$ smoothness of `heatKummerBlowup n T α a t` on `EuclideanSpace ℝ (Fin n)`
for $1 \le n$. -/
theorem contDiff_space_heatKummerBlowup {n : ℕ} (hn : 1 ≤ n) (T α a t : ℝ) :
    ContDiff ℝ ∞ (heatKummerBlowup n T α a t) := by
  have heq : heatKummerBlowup n T α a t = fun x : EuclideanSpace ℝ (Fin n) ↦
      a * (T - t) ^ α *
        Real.kummerM (-α) ((n : ℝ) / 2) ((1 / (4 * (Real.sqrt (T - t)) ^ 2)) * ‖x‖ ^ 2) := by
    ext x; rw [heatKummerBlowup_def, heatKummerProfile_def, div_pow]; congr 2; ring
  rw [heq]
  exact contDiff_const.mul ((Real.contDiff_kummerM (-α) (half_dim_add_nat_ne_zero hn)).comp
    (contDiff_const.mul (contDiff_norm_sq ℝ)))

private lemma hasDerivAt_time_heatKummerBlowup_aux {n : ℕ} (hn : 1 ≤ n) {T t : ℝ} (ht : t < T)
    (α a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let s : ℝ := T - t;
    let z : ℝ := ‖x‖ ^ 2 / (4 * s);
    let w : ℝ → ℝ := Real.kummerM (-α) ((n : ℝ) / 2);
    HasDerivAt (fun τ : ℝ ↦ heatKummerBlowup n T α a τ x)
      (a * s ^ (α - 1) * (-α * w z + z * deriv w z)) t := by
  intro s z w
  have hs_pos : 0 < s := sub_pos.mpr ht
  have hsub : HasDerivAt (fun τ : ℝ ↦ T - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub T
  have hrpow : HasDerivAt (fun τ : ℝ ↦ (T - τ) ^ α) (-α * s ^ (α - 1)) t := by
    change HasDerivAt ((fun u : ℝ ↦ u ^ α) ∘ fun τ : ℝ ↦ T - τ) _ t
    exact ((Real.hasDerivAt_rpow_const (x := s) (p := α) (Or.inl hs_pos.ne')).comp t
      hsub).congr_deriv (by ring)
  have harg : HasDerivAt (fun τ : ℝ ↦ ‖x‖ ^ 2 / (4 * (T - τ))) (z / s) t := by
    have hinv : HasDerivAt (fun τ : ℝ ↦ (T - τ)⁻¹) ((s ^ 2)⁻¹) t := by
      change HasDerivAt (Inv.inv ∘ fun τ : ℝ ↦ T - τ) _ t
      exact ((hasDerivAt_inv hs_pos.ne').comp t hsub).congr_deriv (by ring)
    have hmul : HasDerivAt (fun τ : ℝ ↦ ‖x‖ ^ 2 / (4 * (T - τ)))
        (‖x‖ ^ 2 / 4 * (s ^ 2)⁻¹) t := by
      have hfun : (fun τ : ℝ ↦ ‖x‖ ^ 2 / (4 * (T - τ))) =
          fun τ : ℝ ↦ ‖x‖ ^ 2 / 4 * (T - τ)⁻¹ := by
        ext τ; simp only [div_eq_mul_inv, mul_inv]; ring
      rw [hfun]; exact hinv.const_mul (‖x‖ ^ 2 / 4)
    exact hmul.congr_deriv (by dsimp only [z]; field_simp [hs_pos.ne'])
  have hw_deriv : HasDerivAt w (deriv w z) z :=
    (Real.hasDerivAt_kummerM (-α) (half_dim_add_nat_ne_zero hn) z).differentiableAt.hasDerivAt
  have hM : HasDerivAt (fun τ : ℝ ↦ w (‖x‖ ^ 2 / (4 * (T - τ)))) (deriv w z * (z / s)) t := by
    change HasDerivAt (w ∘ fun τ : ℝ ↦ ‖x‖ ^ 2 / (4 * (T - τ))) _ t
    exact hw_deriv.comp t harg
  have hprod : HasDerivAt (fun τ : ℝ ↦ a * ((T - τ) ^ α * w (‖x‖ ^ 2 / (4 * (T - τ)))))
      (a * (-α * s ^ (α - 1) * w z + s ^ α * (deriv w z * (z / s)))) t :=
    (hrpow.mul hM).const_mul a
  have hev : (fun τ : ℝ ↦ a * ((T - τ) ^ α * w (‖x‖ ^ 2 / (4 * (T - τ))))) =ᶠ[𝓝 t]
      fun τ : ℝ ↦ heatKummerBlowup n T α a τ x := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with τ hτ
    rw [heatKummerBlowup_eq_kummerM n hτ α a x, mul_assoc]
  refine (hprod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hspow : s ^ α = s ^ (α - 1) * s := by
    rw [← Real.rpow_add_one hs_pos.ne', sub_add_cancel]
  rw [hspow]; field_simp [hs_pos.ne']

/-- Temporal differentiability of `heatKummerBlowup` at every $t < T$ ($1 \le n$). -/
theorem differentiableAt_time_heatKummerBlowup {n : ℕ} (hn : 1 ≤ n) {T t : ℝ} (ht : t < T)
    (α a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ heatKummerBlowup n T α a τ x) t :=
  (hasDerivAt_time_heatKummerBlowup_aux hn ht α a x).differentiableAt

/-- Temporal differentiability of `heatKummerBlowup` on $(-\infty, T)$ ($1 \le n$). -/
theorem differentiableOn_time_heatKummerBlowup {n : ℕ} (hn : 1 ≤ n) (T α a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableOn ℝ (fun τ : ℝ ↦ heatKummerBlowup n T α a τ x) (Iio T) :=
  fun _ ht ↦ (differentiableAt_time_heatKummerBlowup hn ht α a x).differentiableWithinAt

/-- Classical heat equation satisfaction for all $t < T$ and $x \in \mathbb{R}^n$ ($1 \le n$):
`deriv (fun τ ↦ heatKummerBlowup n T α a τ x) t = Δ (heatKummerBlowup n T α a t) x`. -/
theorem deriv_time_heatKummerBlowup_eq_laplacian_of_lt {n : ℕ} (hn : 1 ≤ n) {T t : ℝ}
    (ht : t < T) (α a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun τ : ℝ ↦ heatKummerBlowup n T α a τ x) t =
      Δ (heatKummerBlowup n T α a t) x := by
  let s : ℝ := T - t
  have hs_pos : 0 < s := sub_pos.mpr ht
  let w : ℝ → ℝ := Real.kummerM (-α) ((n : ℝ) / 2)
  have hw_c2 : ContDiff ℝ 2 w :=
    (Real.contDiff_kummerM (-α) (half_dim_add_nat_ne_zero hn)).of_le (by simp)
  let g : ℝ → ℝ := fun u ↦ a * s ^ α * w u
  have hg_c2 : ContDiff ℝ 2 g := contDiff_const.mul hw_c2
  have hfun : heatKummerBlowup n T α a t = fun y ↦ g ((1 / (4 * s)) * ‖y‖ ^ 2) := by
    ext y; rw [heatKummerBlowup_eq_kummerM n ht α a y]; dsimp only [g, w, s]; congr 2; ring
  let z : ℝ := (1 / (4 * s)) * ‖x‖ ^ 2
  have hz_eq : ‖x‖ ^ 2 / (4 * s) = z := by dsimp only [z]; ring
  have hdg : ∀ u : ℝ, deriv g u = a * s ^ α * deriv w u := fun u ↦
    deriv_const_mul (a * s ^ α) (hw_c2.differentiable (by norm_num) u)
  have hddg : deriv (deriv g) z = a * s ^ α * deriv (deriv w) z := by
    rw [funext hdg]; exact deriv_const_mul (a * s ^ α) (hw_c2.differentiable_deriv_two z)
  rw [(hasDerivAt_time_heatKummerBlowup_aux hn ht α a x).deriv, hfun,
    laplacian_comp_mul_norm_sq hn hg_c2 (1 / (4 * s)) x]
  change a * s ^ (α - 1) * (-α * w (‖x‖ ^ 2 / (4 * s)) +
      (‖x‖ ^ 2 / (4 * s)) * deriv w (‖x‖ ^ 2 / (4 * s))) =
    4 * (1 / (4 * s)) ^ 2 * ‖x‖ ^ 2 * deriv (deriv g) z +
      2 * (1 / (4 * s)) * (n : ℝ) * deriv g z
  rw [hz_eq, hddg, hdg z]
  have hspow : s ^ α = s ^ (α - 1) * s := by
    rw [← Real.rpow_add_one hs_pos.ne', sub_add_cancel]
  have h4z : ‖x‖ ^ 2 = 4 * s * z := by dsimp only [z]; field_simp [hs_pos.ne']
  have hode := Real.kummerM_ode (-α) (half_dim_add_nat_ne_zero hn) z
  dsimp only [w] at hode ⊢
  rw [hspow, h4z]
  have hsimp :
      4 * (1 / (4 * s)) ^ 2 * (4 * s * z) * (a * (s ^ (α - 1) * s) * deriv (deriv w) z) +
        2 * (1 / (4 * s)) * (n : ℝ) * (a * (s ^ (α - 1) * s) * deriv w z) =
      a * s ^ (α - 1) * (z * deriv (deriv w) z + ((n : ℝ) / 2) * deriv w z) := by
    dsimp only [w]; field_simp [hs_pos.ne']; ring
  rw [hsimp]
  linear_combination -(a * s ^ (α - 1)) * hode

/-- Classical heat equation $\partial_t u(t, x) = \Delta (u t)(x)$ on $(0, T) \times \mathbb{R}^n$
($1 \le n$). -/
theorem deriv_time_heatKummerBlowup_eq_laplacian {n : ℕ} (hn : 1 ≤ n) {T t : ℝ}
    (ht : t ∈ Ioo 0 T) (α a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun τ : ℝ ↦ heatKummerBlowup n T α a τ x) t =
      Δ (heatKummerBlowup n T α a t) x :=
  deriv_time_heatKummerBlowup_eq_laplacian_of_lt hn ht.2 α a x

/-- Classical $1$-Hessian evolution equation
$\partial_t u(t, x) = \mathrm{kHessianOp}\,1\,(u t)\,x$ on $(0, T) \times \mathbb{R}^n$ ($1 \le n$).
-/
theorem deriv_time_heatKummerBlowup_eq_kHessianOp_one {n : ℕ} (hn : 1 ≤ n) {T t : ℝ}
    (ht : t ∈ Ioo 0 T) (α a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun τ : ℝ ↦ heatKummerBlowup n T α a τ x) t =
      TauCeti.PDE.kHessianOp 1 (heatKummerBlowup n T α a t) x := by
  rw [kHessianOp_one_eq_laplacian hn
    ((contDiff_space_heatKummerBlowup hn T α a t).of_le (by simp)).contDiffAt]
  exact deriv_time_heatKummerBlowup_eq_laplacian hn ht α a x

/-! #### Positivity, Finite-Time Blow-Up, and Infinite Spatial Mass -/

/-- Spatial lower bound `a * (T - t) ^ α ≤ heatKummerBlowup n T α a t x` for $1 \le n$,
$a > 0$, $\alpha \le 0$, and $t < T$. -/
theorem rpow_le_heatKummerBlowup {n : ℕ} (hn : 1 ≤ n) {T t : ℝ} (ht : t < T) {α : ℝ}
    (hα : α ≤ 0) {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin n)) :
    a * (T - t) ^ α ≤ heatKummerBlowup n T α a t x := by
  rw [heatKummerBlowup_def]
  exact le_mul_of_one_le_right (mul_pos ha (Real.rpow_pos_of_pos (sub_pos.mpr ht) α)).le
    (one_le_heatKummerProfile hn hα _)

/-- Strict positivity `0 < heatKummerBlowup n T α a t x` on $(-\infty, T) \times \mathbb{R}^n$
(and in particular on $(0, T) \times \mathbb{R}^n$) for $1 \le n$, $a > 0$, and $\alpha < 0$. -/
theorem heatKummerBlowup_pos {n : ℕ} (hn : 1 ≤ n) {T t : ℝ} (ht : t < T) {α : ℝ}
    (hα : α < 0) {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin n)) :
    0 < heatKummerBlowup n T α a t x :=
  lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos (sub_pos.mpr ht) α))
    (rpow_le_heatKummerBlowup hn ht hα.le ha x)

/-- Pointwise finite-time blow-up at every spatial point $x \in \mathbb{R}^n$ as $t \to T^-$ for
$1 \le n$, $a > 0$, and $\alpha < 0$. -/
theorem tendsto_heatKummerBlowup_atTop {n : ℕ} (hn : 1 ≤ n) (T : ℝ) {α : ℝ} (hα : α < 0)
    {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ ↦ heatKummerBlowup n T α a t x) (𝓝[<] T) atTop := by
  have hcont : Continuous (fun t : ℝ ↦ T - t) := continuous_const.sub continuous_id
  have hlim : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝 (T - T)) :=
    (hcont.continuousAt (x := T)).tendsto.mono_left nhdsWithin_le_nhds
  rw [sub_self] at hlim
  have hsub : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, eventually_mem_nhdsWithin.mono fun _ ht ↦ sub_pos.mpr ht⟩
  have hbase : Tendsto (fun t : ℝ ↦ a * (T - t) ^ α) (𝓝[<] T) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero hα).comp hsub).const_mul_atTop ha
  refine tendsto_atTop_mono' (𝓝[<] T) ?_ hbase
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact rpow_le_heatKummerBlowup hn ht hα.le ha x

/-- Finite-time blow-up in the uniform supremum norm over any nonempty compact domain
$K \subseteq \mathbb{R}^n$ as $t \to T^-$ ($1 \le n$, $a > 0$, $\alpha < 0$). -/
theorem tendsto_sSup_abs_heatKummerBlowup_compact {n : ℕ} (hn : 1 ≤ n) (T : ℝ) {α : ℝ}
    (hα : α < 0) {a : ℝ} (ha : 0 < a) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKne : K.Nonempty) :
    Tendsto (fun t : ℝ ↦ sSup ((fun x ↦ |heatKummerBlowup n T α a t x|) '' K))
      (𝓝[<] T) atTop := by
  obtain ⟨x₀, hx₀⟩ := hKne
  refine tendsto_atTop_mono' (𝓝[<] T) ?_ (tendsto_heatKummerBlowup_atTop hn T hα ha x₀)
  filter_upwards [eventually_mem_nhdsWithin] with t _
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ |heatKummerBlowup n T α a t x| :=
    continuous_abs.comp (contDiff_space_heatKummerBlowup hn T α a t).continuous
  exact (le_abs_self _).trans (le_csSup (hK.image hcont).bddAbove (mem_image_of_mem _ hx₀))

/-- Finite-time supremum blow-up in `EReal` over every nonempty subset $S \subseteq \mathbb{R}^n$
(including $S = \mathbb{R}^n$) as $t \to T^-$ ($1 \le n$, $a > 0$, $\alpha < 0$). -/
theorem tendsto_iSup_ereal_abs_heatKummerBlowup {n : ℕ} (hn : 1 ≤ n) (T : ℝ) {α : ℝ}
    (hα : α < 0) {a : ℝ} (ha : 0 < a) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S.Nonempty) :
    Tendsto (fun t : ℝ ↦ ⨆ x ∈ S, ((|heatKummerBlowup n T α a t x| : ℝ) : EReal))
      (𝓝[<] T) (𝓝 ⊤) := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hpt : Tendsto (fun t : ℝ ↦ (heatKummerBlowup n T α a t x₀ : EReal)) (𝓝[<] T) (𝓝 ⊤) :=
    EReal.tendsto_coe_atTop.comp (tendsto_heatKummerBlowup_atTop hn T hα ha x₀)
  rw [EReal.tendsto_nhds_top_iff_real] at hpt ⊢
  intro M
  filter_upwards [hpt M] with t ht
  exact ht.trans_le (le_iSup₂_of_le x₀ hx₀ (EReal.coe_le_coe_iff.mpr (le_abs_self _)))

/-- Whole-space supremum blow-up in `EReal` as $t \to T^-$ ($1 \le n$, $a > 0$, $\alpha < 0$). -/
theorem tendsto_iSup_univ_ereal_abs_heatKummerBlowup {n : ℕ} (hn : 1 ≤ n) (T : ℝ) {α : ℝ}
    (hα : α < 0) {a : ℝ} (ha : 0 < a) :
    Tendsto
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n), ((|heatKummerBlowup n T α a t x| : ℝ) : EReal))
      (𝓝[<] T) (𝓝 ⊤) := by
  simpa using tendsto_iSup_ereal_abs_heatKummerBlowup hn T hα ha
    (univ_nonempty (α := EuclideanSpace ℝ (Fin n)))

private lemma not_isFiniteMeasure_volume_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [not_isFiniteMeasure_iff]
  have hpres : (volume : Measure (EuclideanSpace ℝ (Fin n))) univ =
      (volume : Measure (Fin n → ℝ)) univ := by
    simpa only [preimage_univ] using
      (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage MeasurableSet.univ.nullMeasurableSet
  have huniv : (univ : Set (Fin n → ℝ)) = univ.pi (fun _ : Fin n ↦ (univ : Set ℝ)) := by simp
  rw [hpres, huniv, MeasureTheory.volume_pi_pi]
  simp [ENNReal.top_pow (by omega : n ≠ 0)]

/-- Infinite spatial mass (`¬ Integrable (heatKummerBlowup n T α a t) volume`) for $1 \le n$,
$a > 0$, $\alpha \le 0$ (in particular $\alpha \le -n / 2$), and $t < T$. -/
theorem not_integrable_heatKummerBlowup {n : ℕ} (hn : 1 ≤ n) {T t : ℝ} (ht : t < T) {α : ℝ}
    (hα : α ≤ 0) {a : ℝ} (ha : 0 < a) :
    ¬ Integrable (heatKummerBlowup n T α a t) volume := by
  intro hint
  let c : ℝ := a * (T - t) ^ α
  have hc_pos : 0 < c := mul_pos ha (Real.rpow_pos_of_pos (sub_pos.mpr ht) α)
  have hconst : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) volume := by
    refine hint.mono' aestronglyMeasurable_const (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg hc_pos.le]
    exact rpow_le_heatKummerBlowup hn ht hα ha x
  exact not_isFiniteMeasure_volume_euclideanSpace hn
    ((integrable_const_iff_isFiniteMeasure hc_pos.ne').mp hconst)

/-! #### Explicit Closed-Form Blow-Up Specializations -/

/-- Gaussian blow-up closed form at $m = 0$ ($\alpha_0 = -n / 2$, $1 \le n$, $t < T$):
$u_{-n/2}(t, x) = a (T - t)^{-n/2} \exp(\|x\|^2 / (4 (T - t)))$. -/
theorem heatKummerBlowup_neg_half_dim {n : ℕ} (hn : 1 ≤ n) {T t : ℝ} (ht : t < T) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatKummerBlowup n T (-(n : ℝ) / 2) a t x =
      a * (T - t) ^ (-(n : ℝ) / 2) * Real.exp (‖x‖ ^ 2 / (4 * (T - t))) := by
  rw [heatKummerBlowup_def, heatKummerProfile_neg_half_dim hn, div_pow,
    Real.sq_sqrt (sub_pos.mpr ht).le, div_div, mul_comm (T - t) 4]

/-- Closed-form blow-up solution at $m = 1$ ($\alpha_1 = -(n + 2) / 2$, $1 \le n$, $t < T$):
$u_{\alpha_1}(t, x) = a (T - t)^{-(n + 2) / 2} (1 + \|x\|^2 / (2 n (T - t)))
\exp(\|x\|^2 / (4 (T - t)))$. -/
theorem heatKummerBlowup_alpha_one {n : ℕ} (hn : 1 ≤ n) {T t : ℝ} (ht : t < T) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatKummerBlowup n T (-(((n : ℝ) + 2) / 2)) a t x =
      a * (T - t) ^ (-(((n : ℝ) + 2) / 2)) *
        (1 + ‖x‖ ^ 2 / (2 * (n : ℝ) * (T - t))) * Real.exp (‖x‖ ^ 2 / (4 * (T - t))) := by
  have hs : 0 < T - t := sub_pos.mpr ht
  have hexp_eq : -(((n : ℝ) + 2) / 2) = -(n : ℝ) / 2 - 1 := by ring
  rw [hexp_eq, heatKummerBlowup_def, heatKummerProfile_alpha_one hn, div_pow, Real.sq_sqrt hs.le]
  have h1 : ‖x‖ ^ 2 / (T - t) / (2 * (n : ℝ)) = ‖x‖ ^ 2 / (2 * (n : ℝ) * (T - t)) := by
    rw [div_div, mul_comm (T - t)]
  have h2 : ‖x‖ ^ 2 / (T - t) / 4 = ‖x‖ ^ 2 / (4 * (T - t)) := by rw [div_div, mul_comm (T - t)]
  rw [h1, h2]; ring

/-- Closed-form blow-up solution at $m = 2$ ($\alpha_2 = -(n + 4) / 2$, $1 \le n$, $t < T$):
$u_{\alpha_2}(t, x) = a (T - t)^{-(n + 4) / 2}
(1 + \|x\|^2 / (n (T - t)) + \|x\|^4 / (4 n (n + 2) (T - t)^2)) \exp(\|x\|^2 / (4 (T - t)))$. -/
theorem heatKummerBlowup_alpha_two {n : ℕ} (hn : 1 ≤ n) {T t : ℝ} (ht : t < T) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    heatKummerBlowup n T (-(((n : ℝ) + 4) / 2)) a t x =
      a * (T - t) ^ (-(((n : ℝ) + 4) / 2)) *
        (1 + ‖x‖ ^ 2 / ((n : ℝ) * (T - t)) +
          ‖x‖ ^ 4 / (4 * (n : ℝ) * ((n : ℝ) + 2) * (T - t) ^ 2)) *
        Real.exp (‖x‖ ^ 2 / (4 * (T - t))) := by
  have hs : 0 < T - t := sub_pos.mpr ht
  have hexp_eq : -(((n : ℝ) + 4) / 2) = -(n : ℝ) / 2 - 2 := by ring
  rw [hexp_eq, heatKummerBlowup_def, heatKummerProfile_alpha_two hn]
  have hr2 : (‖x‖ / Real.sqrt (T - t)) ^ 2 = ‖x‖ ^ 2 / (T - t) := by
    rw [div_pow, Real.sq_sqrt hs.le]
  have hr4 : (‖x‖ / Real.sqrt (T - t)) ^ 4 = ‖x‖ ^ 4 / (T - t) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hr2, div_pow, ← pow_mul]
  rw [hr2, hr4]
  have h1 : ‖x‖ ^ 2 / (T - t) / (n : ℝ) = ‖x‖ ^ 2 / ((n : ℝ) * (T - t)) := by
    rw [div_div, mul_comm (T - t)]
  have h2 : ‖x‖ ^ 4 / (T - t) ^ 2 / (4 * (n : ℝ) * ((n : ℝ) + 2)) =
      ‖x‖ ^ 4 / (4 * (n : ℝ) * ((n : ℝ) + 2) * (T - t) ^ 2) := by
    rw [div_div, mul_comm ((T - t) ^ 2)]
  have h3 : ‖x‖ ^ 2 / (T - t) / 4 = ‖x‖ ^ 2 / (4 * (T - t)) := by rw [div_div, mul_comm (T - t)]
  rw [h1, h2, h3]; ring

/-- Convergent power-series representation of the discrete blow-up sequence $u_{\alpha_m}$ at
$\alpha_m = -(n + 2 m) / 2$ ($1 \le n$, $m \in \mathbb{N}$, $t < T$). -/
theorem hasSum_heatKummerBlowup_alpha_nat {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {T t : ℝ} (ht : t < T)
    (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasSum (fun s : ℕ ↦
      a * (T - t) ^ (-(((n : ℝ) + 2 * (m : ℝ)) / 2)) *
        ((ascPochhammer ℝ s).eval ((n : ℝ) / 2 + (m : ℝ)) /
          ((ascPochhammer ℝ s).eval ((n : ℝ) / 2) * (s ! : ℝ)) *
          (‖x‖ ^ 2 / (4 * (T - t))) ^ s))
      (heatKummerBlowup n T (-(((n : ℝ) + 2 * (m : ℝ)) / 2)) a t x) := by
  have hneg : -(-(((n : ℝ) + 2 * (m : ℝ)) / 2)) = (n : ℝ) / 2 + (m : ℝ) := by ring
  simpa only [hneg] using
    hasSum_heatKummerBlowup hn ht (-(((n : ℝ) + 2 * (m : ℝ)) / 2)) a x

/-- Finite-polynomial-times-exponential closed form for the discrete blow-up sequence $u_{\alpha_m}$
at $\alpha_m = -(n + 2 m) / 2$ ($1 \le n$, $m \in \mathbb{N}$, $t < T$). -/
theorem heatKummerBlowup_alpha_nat_closed_form {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {T t : ℝ}
    (ht : t < T) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    heatKummerBlowup n T (-(((n : ℝ) + 2 * (m : ℝ)) / 2)) a t x =
      a * (T - t) ^ (-(((n : ℝ) + 2 * (m : ℝ)) / 2)) *
        (∑ k ∈ range (m + 1),
          (ascPochhammer ℝ k).eval (-(m : ℝ)) /
            ((ascPochhammer ℝ k).eval ((n : ℝ) / 2) * (k ! : ℝ)) *
            (-(‖x‖ ^ 2 / (4 * (T - t)))) ^ k) *
        Real.exp (‖x‖ ^ 2 / (4 * (T - t))) := by
  have hs : 0 < T - t := sub_pos.mpr ht
  have hexp_eq : -(((n : ℝ) + 2 * (m : ℝ)) / 2) = -(n : ℝ) / 2 - (m : ℝ) := by ring
  have harg2 : (‖x‖ / Real.sqrt (T - t)) ^ 2 / 4 = ‖x‖ ^ 2 / (4 * (T - t)) := by
    rw [div_pow, Real.sq_sqrt hs.le, div_div, mul_comm (T - t) 4]
  have harg1 : -(‖x‖ / Real.sqrt (T - t)) ^ 2 / 4 = -(‖x‖ ^ 2 / (4 * (T - t))) := by
    rw [neg_div, harg2]
  rw [hexp_eq, heatKummerBlowup_def, heatKummerProfile_closed_form_nat hn m, harg1, harg2]; ring

end Papers.arxiv_2305_19364

end
