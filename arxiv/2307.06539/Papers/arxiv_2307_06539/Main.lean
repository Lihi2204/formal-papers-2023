module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Cao, Xiao Chen, "Domain Wall Solution
   Arising in Abelian Higgs Model Subject to Born-Infeld Theory of Electrodynamics",
   arXiv:2307.06539 (v1), https://arxiv.org/abs/2307.06539v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2307_06539.AsymptoticsMinus
public import Papers.arxiv_2307_06539.AsymptoticsPlus
public import Papers.arxiv_2307_06539.ErrataWitnesses
public import Papers.arxiv_2307_06539.Section1Variational
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Theorems for Born-Infeld Abelian Higgs Domain Walls

Synthesis of the main results for the self-dual Born-Infeld domain-wall equation (2.1) with
Higgs-to-magnetic (2.2) and magnetic-to-magnetic (2.3) boundary conditions, proved under standard
Lean axioms:

- Proposition 2.2 (`prop_2_2_higgsToMagnetic_asymptotics`, `prop_2_2_ivp_asymptotics`): sharp
  asymptotic expansions at $+\infty$ and $-\infty$ for Higgs-to-magnetic domain walls and the
  unique IVP (2.4) solution.
- Magnetic-to-magnetic walls (`neg_of_isMagneticToMagneticWall`,
  `exists_globalMax_of_isMagneticToMagneticWall`,
  `symmetric_and_deriv_sign_of_isMagneticToMagneticWall`,
  `existsUnique_isMagneticToMagneticWall_of_peak`, `magneticToMagneticWall_first_order_eq`,
  `magneticToMagneticWall_lhs_integral_bound`, `errata_ineq_2_20_rhs_fails_near_peak`,
  `magneticToMagneticWall_asymptotics`): strict negativity, existence of global maximum,
  reflection symmetry and monotonicity, existence and uniqueness for a prescribed peak
  $(x_0, u_0)$ with $u_0 < 0$, first-integral energy identity (2.19), one-sided integral bound
  (2.20), counterexample for the RHS of (2.20) near $x = x_0$, and sharp $x \to \pm\infty$
  asymptotics with positive linear drift $c_1 > 0$.
- Parameter necessity and Theorem 2.1 (`lt_four_necessary_for_domainWalls`, `theorem_2_1`).
- Regularity and two-dimensional gauge-field reconstruction
  (`contDiff_three_of_isDomainWallODE`, `exists_twoDim_higgsToMagnetic_bogomolnyi_eulerLagrange`).

## Source correspondence

- `main.tex` (`arXiv:2307.06539v1`), Section 2:
  Theorem 2.1, Proposition 2.2, equations (2.19)-(2.20), and
  Section 1 two-dimensional reconstruction via (1.3)-(1.4) and (1.11)-(1.15).

## Formalization Notes

- Theorem 2.1(i)-(ii) and Proposition 2.2 print $u(x) = -x^2 / 2 + O(1)$ instead of the sharp
  expansion $u(x) = -x^2 / \sqrt{4 - \beta} + c_1 x + c_0 + o(1)$.
- Theorem 2.1(ii) writes $u(x_0) \le 0$ instead of strict negativity $u(x_0) < 0$.
- Equation (2.20) writes $\int_{u_0}^{u(x)} (e^s - s - 1)^{-1/2}\,ds < -\sqrt{2} x$ for all
  $x > 0$, which fails near the peak $x = 0$ because the integral is $O(x^2)$ as $x \to 0^+$.
-/

public section

namespace Papers.arxiv_2307_06539

open Set Filter Topology MeasureTheory intervalIntegral Asymptotics

/-! ### 0. Internal Helpers -/

private lemma hasDerivAt_shift_add_zero {u : ℝ → ℝ} {x₀ : ℝ}
    (hu : HasDerivAt u (deriv u x₀) x₀) :
    HasDerivAt (fun y ↦ u (x₀ + y)) (deriv u x₀) 0 := by
  have hd0 : HasDerivAt u (deriv u x₀) (x₀ + 0) := by rwa [add_zero]
  exact (hd0.comp 0 ((hasDerivAt_id' 0).const_add x₀)).congr_deriv (mul_one _)

private lemma isDomainWallODE_shift_add {β : ℝ} {u : ℝ → ℝ}
    (hu : IsDomainWallODE β u) (x₀ : ℝ) :
    IsDomainWallODE β (fun y ↦ u (x₀ + y)) := by
  rw [isDomainWallODE_def] at hu ⊢
  have hd1 : ∀ y : ℝ, HasDerivAt (fun t ↦ u (x₀ + t)) (deriv u (x₀ + y)) y := fun y ↦ by
    simpa [Function.comp_def] using ((hu (x₀ + y)).2.1).comp y ((hasDerivAt_id' y).const_add x₀)
  have hdu : deriv (fun t ↦ u (x₀ + t)) = fun y ↦ deriv u (x₀ + y) :=
    funext fun y ↦ (hd1 y).deriv
  refine fun y ↦ ⟨(hu (x₀ + y)).1, by rw [hdu]; exact hd1 y, ?_⟩
  rw [hdu]
  simpa [Function.comp_def] using ((hu (x₀ + y)).2.2).comp y ((hasDerivAt_id' y).const_add x₀)

private lemma isDomainWallODE_shift_sub {β : ℝ} {u : ℝ → ℝ}
    (hu : IsDomainWallODE β u) (x₀ : ℝ) :
    IsDomainWallODE β (fun y ↦ u (x₀ - y)) := by
  rw [isDomainWallODE_def] at hu ⊢
  have hd1 : ∀ y : ℝ, HasDerivAt (fun t ↦ u (x₀ - t)) (-deriv u (x₀ - y)) y := fun y ↦
    (((hu (x₀ - y)).2.1).comp y ((hasDerivAt_id' y).const_sub x₀)).congr_deriv (by ring)
  have hdu : deriv (fun t ↦ u (x₀ - t)) = fun y ↦ -deriv u (x₀ - y) :=
    funext fun y ↦ (hd1 y).deriv
  refine fun y ↦ ⟨(hu (x₀ - y)).1, by rw [hdu]; exact hd1 y, ?_⟩
  rw [hdu]
  exact ((((hu (x₀ - y)).2.2).comp y ((hasDerivAt_id' y).const_sub x₀)).neg).congr_deriv
    (by ring)

private lemma isDomainWallODE_translate {β : ℝ} {u : ℝ → ℝ}
    (hu : IsDomainWallODE β u) (x₀ : ℝ) :
    IsDomainWallODE β (fun x ↦ u (x - x₀)) := by
  rw [isDomainWallODE_def] at hu ⊢
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t ↦ u (t - x₀)) (deriv u (x - x₀)) x := fun x ↦
    (((hu (x - x₀)).2.1).comp x ((hasDerivAt_id' x).sub_const x₀)).congr_deriv (mul_one _)
  have hdu : deriv (fun t ↦ u (t - x₀)) = fun x ↦ deriv u (x - x₀) :=
    funext fun x ↦ (hd1 x).deriv
  refine fun x ↦ ⟨(hu (x - x₀)).1, by rw [hdu]; exact hd1 x, ?_⟩
  rw [hdu]
  exact (((hu (x - x₀)).2.2).comp x ((hasDerivAt_id' x).sub_const x₀)).congr_deriv (mul_one _)

private lemma continuousOn_domainWallRHS_Iic {β : ℝ} (hβ : β < 4) :
    ContinuousOn (domainWallRHS β) (Iic 0) :=
  fun _ hs ↦ (hasDerivAt_domainWallRHS (bornInfeldRadical_pos_of_nonpos hβ hs)).continuousAt
    |>.continuousWithinAt

private lemma exp_sub_sub_one_pos {s : ℝ} (hs : s < 0) :
    0 < Real.exp s - s - 1 := by
  linarith [Real.add_one_lt_exp hs.ne]

private lemma continuousOn_inv_sqrt_exp_sub :
    ContinuousOn (fun s ↦ (Real.sqrt (Real.exp s - s - 1))⁻¹) (Iio 0) :=
  ContinuousOn.inv₀ (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
    fun _ hs ↦ (Real.sqrt_pos.mpr (exp_sub_sub_one_pos hs)).ne'

private lemma hasDerivAt_integral_inv_sqrt_exp_sub {β : ℝ} {u : ℝ → ℝ}
    (hu : IsMagneticToMagneticWall β u) (hneg : ∀ x : ℝ, u x < 0)
    {a : ℝ} (ha : a < 0) (t : ℝ) :
    HasDerivAt (fun r ↦ ∫ s in a..(u r), (Real.sqrt (Real.exp s - s - 1))⁻¹)
      ((Real.sqrt (Real.exp (u t) - u t - 1))⁻¹ * deriv u t) t := by
  let g : ℝ → ℝ := fun s ↦ (Real.sqrt (Real.exp s - s - 1))⁻¹
  let G : ℝ → ℝ := fun y ↦ ∫ s in a..y, g s
  have hG : ∀ y < (0 : ℝ), HasDerivAt G (g y) y := fun y hy ↦ by
    have hcont_uIcc : ContinuousOn g (uIcc a y) := by
      refine continuousOn_inv_sqrt_exp_sub.mono fun s hs ↦ ?_
      rcases mem_uIcc.mp hs with ⟨_, hsy⟩ | ⟨_, hsa⟩
      · exact hsy.trans_lt hy
      · exact hsa.trans_lt ha
    exact intervalIntegral.integral_hasDerivAt_right hcont_uIcc.intervalIntegrable
      (continuousOn_inv_sqrt_exp_sub.stronglyMeasurableAtFilter isOpen_Iio y hy)
      (continuousOn_inv_sqrt_exp_sub.continuousAt (Iio_mem_nhds hy))
  have hode := ((isMagneticToMagneticWall_def β u).mp hu).1
  rw [isDomainWallODE_def] at hode
  exact (hG (u t) (hneg t)).comp t (hode t).2.1

private lemma domainWallRHS_add_limit_pos {β s : ℝ} (hβ : β < 4) (hs : s ≤ 0) :
    0 < domainWallRHS β s + 2 / Real.sqrt (4 - β) := by
  have h4 : 0 < 4 - β := by linarith
  have hsqrt4_pos : 0 < Real.sqrt (4 - β) := Real.sqrt_pos.mpr h4
  rcases eq_or_lt_of_le hs with rfl | hs_lt
  · rw [domainWallRHS_zero, zero_add]; exact div_pos zero_lt_two hsqrt4_pos
  · let r : ℝ := 1 - Real.exp s
    have hr_pos : 0 < r := by dsimp [r]; linarith [Real.exp_lt_one_iff.mpr hs_lt]
    have hr_lt : r < 1 := by dsimp [r]; linarith [Real.exp_pos s]
    have hr_sq_lt : r ^ 2 < 1 := by nlinarith
    let a : ℝ := 1 - β / 4
    let R : ℝ := bornInfeldRadical β s
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have hR_pos : 0 < R := bornInfeldRadical_pos_of_nonpos hβ hs
    have ha_sqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
    have hR_sqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
    have hR_eq : R = 1 - (β / 4) * r ^ 2 := by
      dsimp [R, r]; rw [bornInfeldRadical_apply]; ring
    have hsq_lt : (r * Real.sqrt a) ^ 2 < (Real.sqrt R) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha_pos.le, Real.sq_sqrt hR_pos.le, hR_eq]; dsimp [a]; nlinarith
    have hdiv_lt : r / Real.sqrt R < 1 / Real.sqrt a := by
      rw [div_lt_div_iff₀ hR_sqrt_pos ha_sqrt_pos]
      simpa [one_mul] using lt_of_pow_lt_pow_left₀ 2 hR_sqrt_pos.le hsq_lt
    have hlim_eq : 2 / Real.sqrt (4 - β) = 1 / Real.sqrt a := by
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [show a = (4 - β) / 4 by dsimp [a]; ring, Real.sqrt_div h4.le, hsqrt4]
      field_simp [hsqrt4_pos.ne']
    have hrhs_eq : domainWallRHS β s = -r / Real.sqrt R := by
      rw [domainWallRHS_apply]; dsimp [R, r]; ring
    rw [hrhs_eq, hlim_eq]
    linarith [show -r / Real.sqrt R = -(r / Real.sqrt R) by ring]

/-! ### 1. Proposition 2.2: Sharp Asymptotics for Higgs-to-Magnetic Domain Walls -/

/-- **Proposition 2.2 (Higgs-to-magnetic asymptotics)**: for $\beta < 4$, every
Higgs-to-magnetic domain wall $u$ satisfies both
$u(x) = -\frac{x^2}{\sqrt{4 - \beta}} + c_1 x + c_0 + o(1)$ as $x \to +\infty$ and
$u(x) / e^x \to -c_{\mathrm{neg}}$ ($c_{\mathrm{neg}} > 0$), $u(x) = O(e^{-|x|})$ as
$x \to -\infty$. -/
theorem prop_2_2_higgsToMagnetic_asymptotics {β : ℝ} {u : ℝ → ℝ}
    (hβ : β < 4) (hu : IsHiggsToMagneticWall β u) :
    (∃ c₁ c₀ : ℝ,
      Tendsto (fun x ↦ u x - (-(1 / Real.sqrt (4 - β)) * x ^ 2 + c₁ * x)) atTop (𝓝 c₀) ∧
      (fun x ↦ u x - (-(1 / Real.sqrt (4 - β)) * x ^ 2 + c₁ * x)) =O[atTop]
        (fun _ : ℝ ↦ (1 : ℝ))) ∧
    (∃ c_neg : ℝ, 0 < c_neg ∧
      Tendsto (fun x ↦ u x / Real.exp x) atBot (𝓝 (-c_neg)) ∧
      u =O[atBot] (fun x : ℝ ↦ Real.exp (-|x|))) := by
  have hu_def := (isHiggsToMagneticWall_def β u).mp hu
  obtain ⟨c₁, c₀, hw_lim, _⟩ :=
    tendsto_asymptotic_atTop_of_isDomainWallODE hβ hu_def.1 hu_def.2.2
  obtain ⟨c_neg, hc_neg, hdiv_exp, _⟩ := tendsto_div_exp_atBot_of_isHiggsToMagneticWall hu
  obtain ⟨hu_O, _⟩ := isBigO_exp_neg_abs_atBot_of_isHiggsToMagneticWall hu
  exact ⟨⟨c₁, c₀, hw_lim, hw_lim.isBigO_one (F := ℝ)⟩, ⟨c_neg, hc_neg, hdiv_exp, hu_O⟩⟩

/-- **Proposition 2.2 (IVP formulation)**: for $\beta < 4$ and $a > 0$, the unique shooting slope
$b > 0$ for (2.4) yields a global Higgs-to-magnetic domain wall enjoying the sharp asymptotic
estimates at both $+\infty$ and $-\infty$. -/
theorem prop_2_2_ivp_asymptotics {β a : ℝ} (hβ : β < 4) (ha : 0 < a) :
    ∃! b : ℝ, 0 < b ∧ ∃ u : ℝ → ℝ,
      IsHiggsToMagneticWall β u ∧ u 0 = -a ∧ deriv u 0 = -b ∧
      (∃ c₁ c₀ : ℝ,
        Tendsto (fun x ↦ u x - (-(1 / Real.sqrt (4 - β)) * x ^ 2 + c₁ * x)) atTop (𝓝 c₀) ∧
        (fun x ↦ u x - (-(1 / Real.sqrt (4 - β)) * x ^ 2 + c₁ * x)) =O[atTop]
          (fun _ : ℝ ↦ (1 : ℝ))) ∧
      (∃ c_neg : ℝ, 0 < c_neg ∧
        Tendsto (fun x ↦ u x / Real.exp x) atBot (𝓝 (-c_neg)) ∧
        u =O[atBot] (fun x : ℝ ↦ Real.exp (-|x|))) := by
  obtain ⟨b, ⟨hb_pos, u, hu, hu0, hdu0⟩, huniq⟩ := existsUnique_shooting_slope_ivp hβ ha
  obtain ⟨hplus, hminus⟩ := prop_2_2_higgsToMagnetic_asymptotics hβ hu
  refine ⟨b, ⟨hb_pos, u, hu, hu0, hdu0, hplus, hminus⟩, ?_⟩
  rintro b' ⟨hb'_pos, u', hu', hu'0, hdu'0, _, _⟩
  exact huniq b' ⟨hb'_pos, u', hu', hu'0, hdu'0⟩

/-! ### 2. Magnetic-to-Magnetic Domain Walls -/

/-- Every magnetic-to-magnetic domain wall satisfies $u(x) < 0$ for all $x \in \mathbb{R}$. -/
theorem neg_of_isMagneticToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsMagneticToMagneticWall β u) (x : ℝ) : u x < 0 := by
  refine lt_of_le_of_ne (nonpos_of_isMagneticToMagneticWall hu x) ?_
  intro hux0
  have hu_def := (isMagneticToMagneticWall_def β u).mp hu
  have hmax : ∀ y : ℝ, u y ≤ u x := fun y ↦ by
    rw [hux0]; exact nonpos_of_isMagneticToMagneticWall hu y
  exact (errata_magneticToMagnetic_zero_max_impossible β x hu_def.1 hmax hux0).2 hu

/-- Every magnetic-to-magnetic domain wall attains a global maximum at some $x_0 \in \mathbb{R}$
with $u'(x_0) = 0$ and $u(x_0) < 0$. -/
theorem exists_globalMax_of_isMagneticToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsMagneticToMagneticWall β u) :
    ∃ x₀ : ℝ, (∀ x : ℝ, u x ≤ u x₀) ∧ deriv u x₀ = 0 ∧ u x₀ < 0 := by
  have hu_def := (isMagneticToMagneticWall_def β u).mp hu
  have hode := hu_def.1
  rw [isDomainWallODE_def] at hode
  have hcont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hode x).2.1.continuousAt
  obtain ⟨A₀, hA₀⟩ := eventually_atBot.mp (hu_def.2.1.eventually (eventually_lt_atBot (u 0)))
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hu_def.2.2.eventually (eventually_lt_atBot (u 0)))
  let A : ℝ := min A₀ 0
  let B : ℝ := max B₀ 0
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, min_le_right A₀ 0, le_max_right B₀ 0⟩ hcont.continuousOn
  have hu0_le : u 0 ≤ u x₀ := hx₀_max ⟨min_le_right A₀ 0, le_max_right B₀ 0⟩
  have hmax : ∀ x : ℝ, u x ≤ u x₀ := fun x ↦ by
    by_cases hxA : x < A
    · exact (hA₀ x (hxA.le.trans (min_le_left A₀ 0))).le.trans hu0_le
    · by_cases hxB : B < x
      · exact (hB₀ x ((le_max_left B₀ 0).trans hxB.le)).le.trans hu0_le
      · push Not at hxA hxB; exact hx₀_max ⟨hxA, hxB⟩
  have hloc : IsLocalMax u x₀ := Filter.Eventually.of_forall hmax
  exact ⟨x₀, hmax, hloc.hasDerivAt_eq_zero (hode x₀).2.1, neg_of_isMagneticToMagneticWall hu x₀⟩

/-- Any magnetic-to-magnetic domain wall with critical point $u'(x_0) = 0$ is symmetric about
$x_0$, strictly increasing on $(-\infty, x_0)$, strictly decreasing on $(x_0, +\infty)$, and
attains its strict global maximum at $x_0$. -/
theorem symmetric_and_deriv_sign_of_isMagneticToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsMagneticToMagneticWall β u) {x₀ : ℝ} (hx₀ : deriv u x₀ = 0) :
    (∀ y : ℝ, u (x₀ - y) = u (x₀ + y)) ∧
    (∀ x < x₀, 0 < deriv u x) ∧
    (∀ x > x₀, deriv u x < 0) ∧
    (∀ x : ℝ, x ≠ x₀ → u x < u x₀) := by
  have hβ : β < 4 := lt_four_of_isMagneticToMagneticWall hu
  have hode := ((isMagneticToMagneticWall_def β u).mp hu).1
  let v₁ : ℝ → ℝ := fun y ↦ u (x₀ + y)
  let v₂ : ℝ → ℝ := fun y ↦ u (x₀ - y)
  have hv₁_sol := (isDomainWallODE_iff_isGlobalODESol β v₁).mp (isDomainWallODE_shift_add hode x₀)
  have hv₂_sol := (isDomainWallODE_iff_isGlobalODESol β v₂).mp (isDomainWallODE_shift_sub hode x₀)
  have hode' := hode
  rw [isDomainWallODE_def] at hode'
  have hv₁_0 : (v₁ 0, deriv v₁ 0) = (u x₀, 0) := by
    rw [(hasDerivAt_shift_add_zero (hode' x₀).2.1).deriv, hx₀]; simp [v₁]
  have hv₂_0 : (v₂ 0, deriv v₂ 0) = (u x₀, 0) := by
    have hd0 : HasDerivAt u (deriv u x₀) (x₀ - 0) := by rw [sub_zero]; exact (hode' x₀).2.1
    have hd2 : HasDerivAt v₂ (-deriv u x₀) 0 :=
      (hd0.comp 0 ((hasDerivAt_id' 0).const_sub x₀)).congr_deriv (by ring)
    rw [hd2.deriv, hx₀]; simp [v₂]
  rw [hv₁_0] at hv₁_sol
  rw [hv₂_0] at hv₂_sol
  have heq_sol := ODE.eqOn_univ_of_locallyLipschitzOn (locallyLipschitzOn_domainWallField β)
    hv₂_sol hv₁_sol
  have hsymm : ∀ y : ℝ, u (x₀ - y) = u (x₀ + y) := fun y ↦
    congrArg Prod.fst (heq_sol (mem_univ y))
  have hdu_anti : StrictAnti (deriv u) := strictAnti_of_deriv_neg fun x ↦ by
    rw [(hode' x).2.2.deriv]
    exact domainWallRHS_neg hβ (neg_of_isMagneticToMagneticWall hu x)
  have hdu_pos : ∀ x < x₀, 0 < deriv u x := fun x hx ↦ by simpa [hx₀] using hdu_anti hx
  have hdu_neg : ∀ x > x₀, deriv u x < 0 := fun x hx ↦ by simpa [hx₀] using hdu_anti hx
  have hmono_left : StrictMonoOn u (Iic x₀) :=
    strictMonoOn_of_deriv_pos (convex_Iic x₀)
      (continuous_iff_continuousAt.mpr fun x ↦ (hode' x).2.1.continuousAt).continuousOn
      fun x hx ↦ hdu_pos x (interior_Iic.subset hx)
  have hanti_right : StrictAntiOn u (Ici x₀) :=
    strictAntiOn_of_deriv_neg (convex_Ici x₀)
      (continuous_iff_continuousAt.mpr fun x ↦ (hode' x).2.1.continuousAt).continuousOn
      fun x hx ↦ hdu_neg x (interior_Ici.subset hx)
  refine ⟨hsymm, hdu_pos, hdu_neg, fun x hxne ↦ ?_⟩
  rcases lt_or_gt_of_ne hxne with hlt | hgt
  · exact hmono_left hlt.le le_rfl hlt
  · exact hanti_right le_rfl hgt.le hgt

/-- For every $\beta < 4$, $x_0 \in \mathbb{R}$, and $u_0 < 0$, there exists a unique
magnetic-to-magnetic domain wall attaining its global maximum $u_0$ at $x_0$. -/
theorem existsUnique_isMagneticToMagneticWall_of_peak {β : ℝ} (hβ : β < 4)
    (x₀ u₀ : ℝ) (hu₀ : u₀ < 0) :
    ∃! u : ℝ → ℝ, IsMagneticToMagneticWall β u ∧ u x₀ = u₀ ∧ ∀ x : ℝ, u x ≤ u₀ := by
  have hβ_adm : IsAdmissibleBornParam β := (isAdmissibleBornParam_iff).mpr hβ
  obtain ⟨v, hv_wall, hv0, _, _, hv_le⟩ := exists_even_magneticToMagneticWall hβ_adm hu₀
  have hv_def := (isMagneticToMagneticWall_def β v).mp hv_wall
  let u : ℝ → ℝ := fun x ↦ v (x - x₀)
  have hu_wall : IsMagneticToMagneticWall β u := by
    rw [isMagneticToMagneticWall_def]
    refine ⟨isDomainWallODE_translate hv_def.1 x₀, ?_, ?_⟩
    · exact hv_def.2.1.comp ((tendsto_id.atBot_add (tendsto_const_nhds (x := -x₀))).congr
        fun x ↦ (sub_eq_add_neg x x₀).symm)
    · exact hv_def.2.2.comp ((tendsto_id.atTop_add (tendsto_const_nhds (x := -x₀))).congr
        fun x ↦ (sub_eq_add_neg x x₀).symm)
  refine ⟨u, ⟨hu_wall, by simp [u, hv0], fun x ↦ hv_le (x - x₀)⟩, ?_⟩
  rintro w ⟨hw_wall, hw0, hw_le⟩
  have hw_def := (isMagneticToMagneticWall_def β w).mp hw_wall
  have hw_ode := hw_def.1
  rw [isDomainWallODE_def] at hw_ode
  have hdw0 : deriv w x₀ = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun x ↦ by rw [hw0]; exact hw_le x)
      (hw_ode x₀).2.1
  have hu_ode' := ((isMagneticToMagneticWall_def β u).mp hu_wall).1
  rw [isDomainWallODE_def] at hu_ode'
  have hdu0 : deriv u x₀ = 0 :=
    IsLocalMax.hasDerivAt_eq_zero
      (Filter.Eventually.of_forall fun x ↦ by
        change u x ≤ u x₀; simpa [u, hv0] using hv_le (x - x₀))
      (hu_ode' x₀).2.1
  have hw_shift_sol := (isDomainWallODE_iff_isGlobalODESol β (fun y ↦ w (x₀ + y))).mp
    (isDomainWallODE_shift_add hw_def.1 x₀)
  have hu_shift_sol := (isDomainWallODE_iff_isGlobalODESol β (fun y ↦ u (x₀ + y))).mp
    (isDomainWallODE_shift_add ((isMagneticToMagneticWall_def β u).mp hu_wall).1 x₀)
  have hdw_pair : (w (x₀ + 0), deriv (fun y ↦ w (x₀ + y)) 0) = (u₀, 0) := by
    rw [(hasDerivAt_shift_add_zero (hw_ode x₀).2.1).deriv, hdw0, add_zero, hw0]
  have hdu_pair : (u (x₀ + 0), deriv (fun y ↦ u (x₀ + y)) 0) = (u₀, 0) := by
    rw [(hasDerivAt_shift_add_zero (hu_ode' x₀).2.1).deriv, hdu0, add_zero]; simp [u, hv0]
  rw [hdw_pair] at hw_shift_sol
  rw [hdu_pair] at hu_shift_sol
  have heq := ODE.eqOn_univ_of_locallyLipschitzOn (locallyLipschitzOn_domainWallField β)
    hw_shift_sol hu_shift_sol
  ext x
  simpa [add_sub_cancel] using congrArg Prod.fst (heq (mem_univ (x - x₀)))

/-- **Equation (2.19)**: for any magnetic-to-magnetic domain wall $u$ with $u'(x_0) = 0$,
$(u'(x))^2 = \int_{u(x_0)}^{u(x)} 2 F_\beta(s)\,ds$ for all $x \in \mathbb{R}$, and
$(u'(x))^2 > 0$ for all $x \ne x_0$. -/
theorem magneticToMagneticWall_first_order_eq {β : ℝ} {u : ℝ → ℝ}
    (hu : IsMagneticToMagneticWall β u) {x₀ : ℝ} (hx₀ : deriv u x₀ = 0) :
    (∀ x : ℝ, (deriv u x) ^ 2 = ∫ s in (u x₀)..(u x), 2 * domainWallRHS β s) ∧
    (∀ x : ℝ, x ≠ x₀ → 0 < (deriv u x) ^ 2) := by
  have hβ : β < 4 := lt_four_of_isMagneticToMagneticWall hu
  have hode := ((isMagneticToMagneticWall_def β u).mp hu).1
  have hnp : ∀ y : ℝ, u y ≤ 0 := nonpos_of_isMagneticToMagneticWall hu
  have hcont : ContinuousOn (fun s ↦ 2 * domainWallRHS β s) (Iic 0) :=
    (continuousOn_domainWallRHS_Iic hβ).const_mul 2
  obtain ⟨_, hdu_pos, hdu_neg, _⟩ := symmetric_and_deriv_sign_of_isMagneticToMagneticWall hu hx₀
  refine ⟨fun x ↦ ?_, fun x hxne ↦ ?_⟩
  · have hE := domainWallEnergy_const_of_isDomainWallODE hβ hode hnp x x₀
    rw [hx₀, zero_pow two_ne_zero, zero_sub] at hE
    have hpot : (deriv u x) ^ 2 = domainWallPotential β (u x) - domainWallPotential β (u x₀) := by
      linarith
    rw [hpot, domainWallPotential_def, domainWallPotential_def]
    have hi1 : IntervalIntegrable (fun s ↦ 2 * domainWallRHS β s) volume 0 (u x₀) :=
      (hcont.mono fun s hs ↦ by
        rw [uIcc_of_ge (hnp x₀)] at hs; exact hs.2).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ 2 * domainWallRHS β s) volume (u x₀) (u x) :=
      (hcont.mono fun s hs ↦ by
        rcases mem_uIcc.mp hs with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;>
          exact hs2.trans (hnp _)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith
  · rcases lt_or_gt_of_ne hxne with hlt | hgt
    · exact sq_pos_of_pos (hdu_pos x hlt)
    · exact sq_pos_of_neg (hdu_neg x hgt)

/-- **Left-hand side of equation (2.20)**: for $0 < \beta < 4$ and a magnetic-to-magnetic domain
wall $u$ with $u'(x_0) = 0$, every $x > x_0$ satisfies
$-\frac{2(x - x_0)}{(4 - \beta)^{1/4}} < \int_{u(x_0)}^{u(x)} \frac{ds}{\sqrt{e^s - s - 1}}$. -/
theorem magneticToMagneticWall_lhs_integral_bound {β : ℝ} {u : ℝ → ℝ}
    (hβ₀ : 0 < β) (hβ₄ : β < 4) (hu : IsMagneticToMagneticWall β u)
    {x₀ x : ℝ} (hx₀ : deriv u x₀ = 0) (hx : x₀ < x) :
    -(2 * (x - x₀) / (4 - β) ^ (1 / 4 : ℝ)) <
      ∫ s in (u x₀)..(u x), (Real.sqrt (Real.exp s - s - 1))⁻¹ := by
  have hneg := neg_of_isMagneticToMagneticWall hu
  let g : ℝ → ℝ := fun s ↦ (Real.sqrt (Real.exp s - s - 1))⁻¹
  let F : ℝ → ℝ := fun t ↦ ∫ s in (u x₀)..(u t), g s
  have hF : ∀ t : ℝ, HasDerivAt F (g (u t) * deriv u t) t :=
    hasDerivAt_integral_inv_sqrt_exp_sub hu hneg (hneg x₀)
  obtain ⟨c, hc, hc_slope⟩ := exists_hasDerivAt_eq_slope F (fun t ↦ g (u t) * deriv u t) hx
    (fun t _ ↦ (hF t).continuousAt.continuousWithinAt) fun t _ ↦ hF t
  have hFx_eq : F x = g (u c) * deriv u c * (x - x₀) := by
    have hFx₀ : F x₀ = 0 := intervalIntegral.integral_same
    rw [hFx₀, sub_zero] at hc_slope
    rw [hc_slope]; field_simp [(sub_pos.mpr hx).ne']
  obtain ⟨_, _, hdu_neg, _⟩ := symmetric_and_deriv_sign_of_isMagneticToMagneticWall hu hx₀
  have hduc_neg : deriv u c < 0 := hdu_neg c hc.1
  have hE : (deriv u c) ^ 2 = domainWallPotential β (u c) - domainWallPotential β (u x₀) := by
    have h1 := domainWallEnergy_const_of_isDomainWallODE hβ₄
      ((isMagneticToMagneticWall_def β u).mp hu).1 (nonpos_of_isMagneticToMagneticWall hu) c x₀
    rw [hx₀, zero_pow two_ne_zero, zero_sub] at h1; linarith
  have hpot_x₀ : 0 < domainWallPotential β (u x₀) := domainWallPotential_pos_of_neg hβ₄ (hneg x₀)
  have hpot_hi : domainWallPotential β (u c) <
      4 * (Real.exp (u c) - u c - 1) / Real.sqrt (4 - β) :=
    (domainWallPotential_bounds_of_pos_lt_four hβ₀ hβ₄ (hneg c)).2
  have hsqrt_lt := Real.sqrt_lt_sqrt (sq_nonneg (deriv u c)) (by linarith :
    (deriv u c) ^ 2 < 4 * (Real.exp (u c) - u c - 1) / Real.sqrt (4 - β))
  rw [Real.sqrt_sq_eq_abs, abs_of_neg hduc_neg] at hsqrt_lt
  have h_rpow : Real.sqrt (Real.sqrt (4 - β)) = (4 - β) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : 0 ≤ 4 - β)]; norm_num
  have hsqrt_4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hR_pos : 0 < Real.exp (u c) - u c - 1 := exp_sub_sub_one_pos (hneg c)
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), hsqrt_4, h_rpow] at hsqrt_lt
  have hdu_lo : -(2 * Real.sqrt (Real.exp (u c) - u c - 1) / (4 - β) ^ (1 / 4 : ℝ)) <
      deriv u c := by linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.exp (u c) - u c - 1) := Real.sqrt_pos.mpr hR_pos
  have hmul_lo := mul_lt_mul_of_pos_left hdu_lo (inv_pos.mpr hsqrt_pos)
  rw [show g (u c) * -(2 * Real.sqrt (Real.exp (u c) - u c - 1) / (4 - β) ^ (1 / 4 : ℝ)) =
      -(2 / (4 - β) ^ (1 / 4 : ℝ)) by dsimp [g]; field_simp [hsqrt_pos.ne']] at hmul_lo
  have hmul_x := mul_lt_mul_of_pos_right hmul_lo (sub_pos.mpr hx)
  rw [show -(2 / (4 - β) ^ (1 / 4 : ℝ)) * (x - x₀) =
      -(2 * (x - x₀) / (4 - β) ^ (1 / 4 : ℝ)) by ring, ← hFx_eq] at hmul_x
  exact hmul_x

/-- **Counterexample to the RHS of equation (2.20) near $x = x_0$**: at $\beta = 1 \in (0, 4)$,
the unique magnetic-to-magnetic domain wall $u$ with global maximum $-1$ at $x_0 = 0$ fails
$\int_{-1}^{u(x)} (e^s - s - 1)^{-1/2}\,ds < -\sqrt{2}\,x$ for sufficiently small $x > 0$
(since the integral is $O(x^2)$ while $-\sqrt{2}\,x$ is linear in $x$). -/
theorem errata_ineq_2_20_rhs_fails_near_peak :
    (∃! u : ℝ → ℝ, IsMagneticToMagneticWall 1 u ∧ u 0 = -1 ∧ ∀ x : ℝ, u x ≤ -1) ∧
    ∀ u : ℝ → ℝ, IsMagneticToMagneticWall 1 u → u 0 = -1 → (∀ x : ℝ, u x ≤ -1) →
      ∃ x > (0 : ℝ),
        ¬ (∫ s in (-1 : ℝ)..(u x), (Real.sqrt (Real.exp s - s - 1))⁻¹ < -Real.sqrt 2 * x) := by
  refine ⟨existsUnique_isMagneticToMagneticWall_of_peak (by norm_num) 0 (-1) (by norm_num), ?_⟩
  intro u hu hu0 hle
  have hneg := neg_of_isMagneticToMagneticWall hu
  have hode := ((isMagneticToMagneticWall_def 1 u).mp hu).1
  rw [isDomainWallODE_def] at hode
  have hdu0 : deriv u 0 = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun x ↦ by rw [hu0]; exact hle x)
      (hode 0).2.1
  let F : ℝ → ℝ := fun t ↦ ∫ s in (-1 : ℝ)..(u t), (Real.sqrt (Real.exp s - s - 1))⁻¹
  have hF0_deriv : HasDerivAt F 0 0 := by
    simpa [hdu0] using hasDerivAt_integral_inv_sqrt_exp_sub hu hneg (by norm_num : (-1 : ℝ) < 0) 0
  have hsl : Tendsto (slope F 0) (𝓝[>] 0) (𝓝 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hF0_deriv).mono_left
      (nhdsWithin_mono 0 fun _ (hy : 0 < _) ↦ hy.ne')
  obtain ⟨x, hsl_gt, hx_pos⟩ := ((hsl.eventually (Ioi_mem_nhds
    (neg_lt_zero.mpr (Real.sqrt_pos.mpr zero_lt_two)))).and self_mem_nhdsWithin).exists
  have hF0 : F 0 = 0 := by dsimp [F]; rw [hu0, intervalIntegral.integral_same]
  rw [slope_def_field, hF0, sub_zero, sub_zero] at hsl_gt
  have hFx_gt : -Real.sqrt 2 * x < F x := (lt_div_iff₀ hx_pos).mp hsl_gt
  exact ⟨x, hx_pos, by dsimp [F] at hFx_gt; linarith⟩

/-- **Sharp asymptotics for magnetic-to-magnetic domain walls**: for any magnetic-to-magnetic
domain wall $u$ with $u'(x_0) = 0$, there exist $c_1 > 0$ and $c_0 \in \mathbb{R}$ such that
$u(x_0 \pm y) = -\frac{y^2}{\sqrt{4 - \beta}} + c_1 y + c_0 + o(1)$ as $y \to +\infty$. -/
theorem magneticToMagneticWall_asymptotics {β : ℝ} {u : ℝ → ℝ}
    (hu : IsMagneticToMagneticWall β u) {x₀ : ℝ} (hx₀ : deriv u x₀ = 0) :
    ∃ c₁ c₀ : ℝ, 0 < c₁ ∧
      Tendsto (fun y ↦ u (x₀ + y) - (-(1 / Real.sqrt (4 - β)) * y ^ 2 + c₁ * y))
        atTop (𝓝 c₀) ∧
      Tendsto (fun y ↦ u (x₀ - y) - (-(1 / Real.sqrt (4 - β)) * y ^ 2 + c₁ * y))
        atTop (𝓝 c₀) := by
  have hβ : β < 4 := lt_four_of_isMagneticToMagneticWall hu
  have hu_def := (isMagneticToMagneticWall_def β u).mp hu
  let v : ℝ → ℝ := fun y ↦ u (x₀ + y)
  have hv_ode : IsDomainWallODE β v := isDomainWallODE_shift_add hu_def.1 x₀
  have hv_top : Tendsto v atTop atBot :=
    hu_def.2.2.comp ((tendsto_id.atTop_add (tendsto_const_nhds (x := x₀))).congr
      fun y ↦ add_comm y x₀)
  obtain ⟨c₁, c₀, hv_lim, hdv_lim⟩ :=
    tendsto_asymptotic_atTop_of_isDomainWallODE hβ hv_ode hv_top
  obtain ⟨hsymm, _, _, _⟩ := symmetric_and_deriv_sign_of_isMagneticToMagneticWall hu hx₀
  let α : ℝ := 2 / Real.sqrt (4 - β)
  let f : ℝ → ℝ := fun y ↦ deriv v y + α * y
  have hv_ode' := hv_ode
  rw [isDomainWallODE_def] at hv_ode'
  have hf_deriv : ∀ y : ℝ, HasDerivAt f (domainWallRHS β (v y) + α) y := fun y ↦
    ((hv_ode' y).2.2.add
      (((hasDerivAt_id' y).const_mul α).congr_deriv (mul_one α))).congr_deriv rfl
  have hf_strictMono : StrictMono f := strictMono_of_deriv_pos fun y ↦ by
    rw [(hf_deriv y).deriv]
    exact domainWallRHS_add_limit_pos hβ (nonpos_of_isMagneticToMagneticWall hu (x₀ + y))
  have hf0 : f 0 = 0 := by
    have hode' := hu_def.1
    rw [isDomainWallODE_def] at hode'
    rw [show f 0 = deriv v 0 + α * 0 by rfl,
      (hasDerivAt_shift_add_zero (hode' x₀).2.1).deriv, hx₀]
    ring
  have hf1_pos : 0 < f 1 := by simpa [hf0] using hf_strictMono zero_lt_one
  have hf_lim : Tendsto f atTop (𝓝 c₁) := by
    have heq : f = fun y ↦ (deriv v y - (-α * y + c₁)) + c₁ := by
      ext y; dsimp [f, α]; ring
    rw [heq]
    simpa using hdv_lim.add (tendsto_const_nhds (x := c₁))
  have hc₁_ge : f 1 ≤ c₁ := ge_of_tendsto hf_lim (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy; exact hf_strictMono.monotone hy)
  refine ⟨c₁, c₀, hf1_pos.trans_le hc₁_ge, hv_lim, hv_lim.congr fun y ↦ ?_⟩
  rw [hsymm y]

/-! ### 3. Parameter Necessity and Theorem 2.1 -/

/-- Existence of either a Higgs-to-magnetic or a magnetic-to-magnetic domain wall necessitates
$\beta < 4$. -/
theorem lt_four_necessary_for_domainWalls {β : ℝ} :
    (∃ u : ℝ → ℝ, IsHiggsToMagneticWall β u) ∨ (∃ u : ℝ → ℝ, IsMagneticToMagneticWall β u) →
      β < 4 := by
  rintro (⟨u, hu⟩ | ⟨u, hu⟩)
  · exact lt_four_of_isHiggsToMagneticWall hu
  · exact lt_four_of_isMagneticToMagneticWall hu

/-- **Theorem 2.1**: for every $\beta < 4$:
1. The Higgs-to-magnetic boundary-value problem (2.1)-(2.2) admits a solution, unique up to
   spatial translation, satisfying $u(x) < 0$, $u'(x) < 0$, and sharp asymptotics at $\pm\infty$.
2. The magnetic-to-magnetic boundary-value problem (2.1)-(2.3) admits a unique solution attaining
   a prescribed global maximum $u_0 < 0$ at a prescribed point $x_0$, and every solution has a
   unique strict global maximum $x_0$, is even about $x_0$, satisfies the first-order equation
   (2.19), and has sharp $x \to \pm\infty$ asymptotics with positive linear drift $c_1 > 0$. -/
theorem theorem_2_1 {β : ℝ} (hβ : β < 4) :
    ((∃ u : ℝ → ℝ, IsHiggsToMagneticWall β u) ∧
     (∀ u₁ u₂ : ℝ → ℝ, IsHiggsToMagneticWall β u₁ → IsHiggsToMagneticWall β u₂ →
       ∃! τ : ℝ, ∀ x : ℝ, u₂ x = u₁ (x + τ)) ∧
     (∀ u : ℝ → ℝ, IsHiggsToMagneticWall β u →
       (∀ x : ℝ, u x < 0 ∧ deriv u x < 0) ∧
       (∃ c₁ c₀ : ℝ,
         Tendsto (fun x ↦ u x - (-(1 / Real.sqrt (4 - β)) * x ^ 2 + c₁ * x)) atTop (𝓝 c₀) ∧
         (fun x ↦ u x - (-(1 / Real.sqrt (4 - β)) * x ^ 2 + c₁ * x)) =O[atTop]
           (fun _ : ℝ ↦ (1 : ℝ))) ∧
       (∃ c_neg : ℝ, 0 < c_neg ∧
         Tendsto (fun x ↦ u x / Real.exp x) atBot (𝓝 (-c_neg)) ∧
         u =O[atBot] (fun x : ℝ ↦ Real.exp (-|x|))))) ∧
    ((∀ x₀ u₀ : ℝ, u₀ < 0 →
       ∃! u : ℝ → ℝ, IsMagneticToMagneticWall β u ∧ u x₀ = u₀ ∧ ∀ x : ℝ, u x ≤ u₀) ∧
     (∀ u : ℝ → ℝ, IsMagneticToMagneticWall β u →
       ∃ x₀ : ℝ, u x₀ < 0 ∧ deriv u x₀ = 0 ∧
         (∀ x : ℝ, x ≠ x₀ → u x < u x₀) ∧
         (∀ y : ℝ, u (x₀ - y) = u (x₀ + y)) ∧
         (∀ x : ℝ, (deriv u x) ^ 2 = ∫ s in (u x₀)..(u x), 2 * domainWallRHS β s) ∧
         (∃ c₁ c₀ : ℝ, 0 < c₁ ∧
           Tendsto (fun y ↦ u (x₀ + y) - (-(1 / Real.sqrt (4 - β)) * y ^ 2 + c₁ * y))
             atTop (𝓝 c₀) ∧
           Tendsto (fun y ↦ u (x₀ - y) - (-(1 / Real.sqrt (4 - β)) * y ^ 2 + c₁ * y))
             atTop (𝓝 c₀)))) := by
  refine ⟨⟨exists_isHiggsToMagneticWall hβ,
    fun u₁ u₂ hu₁ hu₂ ↦ existsUnique_shift_of_isHiggsToMagneticWall hu₁ hu₂,
    fun u hu ↦ ?_⟩,
    ⟨fun x₀ u₀ hu₀ ↦ existsUnique_isMagneticToMagneticWall_of_peak hβ x₀ u₀ hu₀,
    fun u hu ↦ ?_⟩⟩
  · obtain ⟨hplus, hminus⟩ := prop_2_2_higgsToMagnetic_asymptotics hβ hu
    exact ⟨fun x ↦ ⟨neg_of_isHiggsToMagneticWall hu x, deriv_neg_of_isHiggsToMagneticWall hu x⟩,
      hplus, hminus⟩
  · obtain ⟨x₀, _, hx₀, hu₀⟩ := exists_globalMax_of_isMagneticToMagneticWall hu
    obtain ⟨hsymm, _, _, hstrict⟩ :=
      symmetric_and_deriv_sign_of_isMagneticToMagneticWall hu hx₀
    obtain ⟨hfirst, _⟩ := magneticToMagneticWall_first_order_eq hu hx₀
    obtain ⟨c₁, c₀, hc₁, hlim_pos, hlim_neg⟩ := magneticToMagneticWall_asymptotics hu hx₀
    exact ⟨x₀, hu₀, hx₀, hstrict, hsymm, hfirst, ⟨c₁, c₀, hc₁, hlim_pos, hlim_neg⟩⟩

/-! ### 4. Regularity and Two-Dimensional Reconstruction Witness -/

/-- Every global solution $u$ of the domain-wall ODE `IsDomainWallODE β u` is $C^3$ on
$\mathbb{R}$ (so the reconstructed ansatz fields $f = e^{u/2}$ and
$a = -\frac{\mathrm{sgn}}{2} u'$ are $C^2$). -/
theorem contDiff_three_of_isDomainWallODE {β : ℝ} {u : ℝ → ℝ}
    (hu : IsDomainWallODE β u) : ContDiff ℝ 3 u := by
  rw [isDomainWallODE_def] at hu
  have hu_diff : Differentiable ℝ u := fun x ↦ (hu x).2.1.differentiableAt
  have hdu_diff : Differentiable ℝ (deriv u) := fun x ↦ (hu x).2.2.differentiableAt
  have hu_c1 : ContDiff ℝ 1 u := contDiff_succ_iff_deriv.mpr
    ⟨hu_diff, fun h ↦ absurd h (by simp), contDiff_zero.mpr hdu_diff.continuous⟩
  have hrhs_c1 : ContDiff ℝ 1 (fun x ↦ domainWallRHS β (u x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hrad_c1 : ContDiffAt ℝ 1 (fun t ↦ bornInfeldRadical β (u t)) x := by
      have hfn : (fun t ↦ bornInfeldRadical β (u t)) =
          fun t ↦ 1 - (β / 4) * (Real.exp (u t) - 1) ^ 2 :=
        funext fun t ↦ bornInfeldRadical_apply β (u t)
      rw [hfn]
      exact contDiffAt_const.sub
        (contDiffAt_const.mul (((hu_c1.contDiffAt.exp).sub contDiffAt_const).pow 2))
    have hfn_rhs : (fun t ↦ domainWallRHS β (u t)) =
        fun t ↦ (Real.exp (u t) - 1) / Real.sqrt (bornInfeldRadical β (u t)) :=
      funext fun t ↦ domainWallRHS_apply β (u t)
    rw [hfn_rhs]
    exact ((hu_c1.contDiffAt.exp).sub contDiffAt_const).div
      (hrad_c1.sqrt (hu x).1.ne') (Real.sqrt_pos.mpr (hu x).1).ne'
  have hd2_eq : deriv (deriv u) = fun x ↦ domainWallRHS β (u x) :=
    funext fun x ↦ (hu x).2.2.deriv
  have hdu_c2 : ContDiff ℝ 2 (deriv u) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hdu_diff, fun h ↦ absurd h (by simp), hd2_eq ▸ hrhs_c1⟩
  rw [show (3 : WithTop ℕ∞) = (2 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨hu_diff, fun h ↦ absurd h (by simp), hdu_c2⟩

/-- **Non-vacuity two-dimensional reconstruction witness**: at $\beta = 3 < 4$ and
$\mathrm{sgn} = 1$, there exist a Higgs-to-magnetic domain wall $u$ and $C^2$ two-dimensional
fields $(\phi, A_1, A_2)$ given by the ansatz (1.15) that simultaneously solve the full
Bogomol'nyi equations (1.11)-(1.13), the compressed Bogomol'nyi system (1.13)-(1.14), and the
second-order Born-Infeld Abelian Higgs Euler-Lagrange equations (1.3)-(1.4). -/
theorem exists_twoDim_higgsToMagnetic_bogomolnyi_eulerLagrange :
    ∃ (u : ℝ → ℝ) (φ : ℝ × ℝ → ℂ) (A₁ A₂ : ℝ × ℝ → ℝ),
      IsHiggsToMagneticWall 3 u ∧
      (∀ x : ℝ × ℝ,
        φ x = Complex.ofReal (Real.exp (u x.1 / 2)) ∧
        A₁ x = 0 ∧
        A₂ x = -(1 / 2 : ℝ) * deriv u x.1) ∧
      ContDiff ℝ 2 φ ∧ ContDiff ℝ 2 A₁ ∧ ContDiff ℝ 2 A₂ ∧
      IsBogomolnyiSystem 3 1 φ A₁ A₂ ∧
      IsCompressedBogomolnyi 3 1 φ A₁ A₂ ∧
      IsBornInfeldEulerLagrange 3 (bornInfeldPotentialDeriv 3) φ A₁ A₂ := by
  obtain ⟨u, hu⟩ := exists_isHiggsToMagneticWall (β := 3) (by norm_num : (3 : ℝ) < 4)
  have hu_ode : IsDomainWallODE 3 u := ((isHiggsToMagneticWall_def 3 u).mp hu).1
  have hu_c3 : ContDiff ℝ 3 u := contDiff_three_of_isDomainWallODE hu_ode
  have hdu_c2 : ContDiff ℝ 2 (deriv u) := by
    rw [show (3 : WithTop ℕ∞) = (2 : WithTop ℕ∞) + 1 by norm_num,
      contDiff_succ_iff_deriv] at hu_c3
    exact hu_c3.2.2
  let f : ℝ → ℝ := fun t ↦ Real.exp (u t / 2)
  let a : ℝ → ℝ := fun t ↦ -((1 : ℝ) / 2) * deriv u t
  let φ : ℝ × ℝ → ℂ := domainWallScalar f
  let A₁ : ℝ × ℝ → ℝ := domainWallGauge1
  let A₂ : ℝ × ℝ → ℝ := domainWallGauge2 a
  have hf_c2 : ContDiff ℝ 2 f := ((hu_c3.of_le (by norm_num)).div_const 2).exp
  have ha_c2 : ContDiff ℝ 2 a := contDiff_const.mul hdu_c2
  have hφ_c2 : ContDiff ℝ 2 φ := by
    rw [show φ = fun x : ℝ × ℝ ↦ Complex.ofRealCLM (f (ContinuousLinearMap.fst ℝ ℝ ℝ x)) from
      funext fun x ↦ domainWallScalar_apply f x]
    exact Complex.ofRealCLM.contDiff.comp (hf_c2.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff)
  have hA₁_c2 : ContDiff ℝ 2 A₁ := by
    rw [show A₁ = fun _ : ℝ × ℝ ↦ (0 : ℝ) from funext domainWallGauge1_apply]
    exact contDiff_const
  have hA₂_c2 : ContDiff ℝ 2 A₂ := by
    rw [show A₂ = fun x : ℝ × ℝ ↦ a (ContinuousLinearMap.fst ℝ ℝ ℝ x) from
      funext fun x ↦ domainWallGauge2_apply a x]
    exact ha_c2.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
  obtain ⟨_, hcomp, hbog⟩ :=
    isBogomolnyiSystem_of_isDomainWallODE (β := 3) (by norm_num : (1 : ℝ) ^ 2 = 1) hu_ode
  have hel : IsBornInfeldEulerLagrange 3 (bornInfeldPotentialDeriv 3) φ A₁ A₂ :=
    isBornInfeldEulerLagrange_of_isBogomolnyiSystem (by norm_num : (1 : ℝ) ^ 2 = 1)
      hφ_c2 hA₁_c2 hA₂_c2 hbog
  refine ⟨u, φ, A₁, A₂, hu, fun x ↦ ⟨?_, ?_, ?_⟩, hφ_c2, hA₁_c2, hA₂_c2, hbog, hcomp, hel⟩
  · simp [φ, f]
  · simp [A₁]
  · simp [A₂, a]

end Papers.arxiv_2307_06539
