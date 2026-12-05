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
public import Papers.arxiv_2307_06539.Shooting
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive-Half Asymptotics and Comparison Bounds for Born-Infeld Domain Walls

First-integral energy identity, right-hand-side and potential comparison bounds across
$\beta < 4$, integral estimates, and sharp $x \to +\infty$ asymptotic expansions for global
solutions of the self-dual Born-Infeld domain-wall ODE, proved under standard Lean axioms.

## Main declarations

- First-integral energy identity:
  `deriv_sq_eq_domainWallPotential_of_isHiggsToMagneticWall`.
- Comparison bounds on `domainWallRHS` and `domainWallPotential`:
  `domainWallRHS_bounds_of_pos_lt_four`, `domainWallRHS_bounds_of_neg`,
  `domainWallRHS_eq_of_beta_zero`, `domainWallRHS_bounds_of_nonpos`,
  `domainWallPotential_bounds_of_pos_lt_four`, `domainWallPotential_eq_of_beta_zero`,
  `domainWallPotential_bounds_of_neg`, `domainWallPotential_bounds_of_nonpos`,
  `deriv_bounds_of_isHiggsToMagneticWall`.
- Integral estimates for $0 < \beta < 4$:
  `integral_inv_sqrt_exp_sub_bounds_of_isHiggsToMagneticWall`,
  `sqrt_neg_bounds_of_isHiggsToMagneticWall`.
- Sharp $x \to +\infty$ asymptotics and centered shift uniqueness:
  `abs_domainWallRHS_add_limit_le`, `tendsto_asymptotic_atTop_of_isDomainWallODE`,
  `isBigO_atTop_of_isDomainWallODE`, `existsUnique_centered_shift_of_isHiggsToMagneticWall`,
  `existsUnique_centered_shift_zero_of_isHiggsToMagneticWall`.

## Source correspondence

- `main.tex` (`arXiv:2307.06539v1`), Section 2:
  equations (2.9)–(2.14) and repaired equation (2.15) of Theorem 2.1 / Proposition 2.2.

## Formalization Notes

- Equation (2.10) states strict inequalities only valid for $0 < \beta < 4$; equality holds at
  $\beta = 0$ and both inequalities reverse for $\beta < 0$.
- Theorem 2.1(i)–(ii), equation (2.15), and Proposition 2.2 write $u(x) = -x^2 / 2 + O(1)$,
  whereas the sharp asymptotic expansion for general $\beta < 4$ is
  $u(x) = -x^2 / \sqrt{4 - \beta} + c_1 x + c_0 + o(1)$.
-/

public section

namespace Papers.arxiv_2307_06539

open Set Filter Topology MeasureTheory intervalIntegral Asymptotics

/-! ### 0. Internal Helpers -/

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private lemma exp_sub_sub_one_pos {s : ℝ} (hs : s < 0) : 0 < Real.exp s - s - 1 := by
  linarith [Real.add_one_lt_exp hs.ne]

private lemma radical_between_of_neg {β u : ℝ} (hβ : β < 4) (hu : u < 0) :
    0 < (Real.exp u - 1) ^ 2 ∧ (Real.exp u - 1) ^ 2 < 1 ∧
      0 < bornInfeldRadical β u := by
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hexp_lt : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu
  have hsub_neg : Real.exp u - 1 < 0 := by linarith
  exact ⟨sq_pos_of_neg hsub_neg, by nlinarith, bornInfeldRadical_pos_of_nonpos hβ hu.le⟩

private lemma two_div_sqrt_four_sub_eq_inv_sqrt {β : ℝ} (hβ : β < 4) :
    2 / Real.sqrt (4 - β) = 1 / Real.sqrt (1 - β / 4) := by
  have h4 : 0 < 4 - β := by linarith
  rw [show (1 : ℝ) - β / 4 = (4 - β) / 4 by ring, Real.sqrt_div h4.le, sqrt_four_eq_two]
  field_simp [(Real.sqrt_pos.mpr h4).ne']

private lemma hasDerivAt_mul_exp_sub {c : ℝ} :
    ∀ s : ℝ, HasDerivAt (fun t ↦ c * (Real.exp t - t - 1)) (c * (Real.exp s - 1)) s :=
  fun s ↦ (((Real.hasDerivAt_exp s).sub (hasDerivAt_id' s)).sub_const 1).const_mul c

private lemma integral_exp_sub_one {c u : ℝ} :
    ∫ s in u..0, -(c * (Real.exp s - 1)) = c * (Real.exp u - u - 1) := by
  have hderiv : ∀ s ∈ uIcc u 0,
      HasDerivAt (fun t ↦ -(c * (Real.exp t - t - 1))) (-(c * (Real.exp s - 1))) s :=
    fun s _ ↦ (hasDerivAt_mul_exp_sub s).neg
  have hcont : Continuous (fun s : ℝ ↦ -(c * (Real.exp s - 1))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u 0)]
  simp

private lemma continuousOn_domainWallRHS_Iic {β : ℝ} (hβ : β < 4) :
    ContinuousOn (domainWallRHS β) (Iic 0) :=
  fun _ hs ↦ (hasDerivAt_domainWallRHS (bornInfeldRadical_pos_of_nonpos hβ hs)).continuousAt
    |>.continuousWithinAt

private lemma continuousOn_inv_sqrt_exp_sub :
    ContinuousOn (fun s ↦ (Real.sqrt (Real.exp s - s - 1))⁻¹) (Iio 0) :=
  ContinuousOn.inv₀ (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
    fun _ hs ↦ (Real.sqrt_pos.mpr (exp_sub_sub_one_pos hs)).ne'

private lemma domainWallPotential_gt_mul_exp_sub {β c u : ℝ} (hβ : β < 4) (hu : u < 0)
    (hlt : ∀ s < (0 : ℝ), domainWallRHS β s < (c / 2) * (Real.exp s - 1)) :
    c * (Real.exp u - u - 1) < domainWallPotential β u := by
  have hpot_eq : domainWallPotential β u = ∫ s in u..0, -(2 * domainWallRHS β s) := by
    rw [domainWallPotential_def, intervalIntegral.integral_symm, intervalIntegral.integral_neg]
  have hmid : ContinuousOn (fun s ↦ -(2 * domainWallRHS β s)) (Icc u 0) :=
    ((continuousOn_domainWallRHS_Iic hβ).const_mul 2).neg.mono fun _ hs ↦ hs.2
  have hlo : ContinuousOn (fun s : ℝ ↦ -(c * (Real.exp s - 1))) (Icc u 0) :=
    Continuous.continuousOn (by fun_prop)
  have hdiff : 0 < ∫ s in u..0, (-(2 * domainWallRHS β s) - -(c * (Real.exp s - 1))) := by
    refine intervalIntegral.integral_pos hu (hmid.sub hlo) (fun s hs ↦ ?_)
      ⟨u / 2, ⟨by linarith, by linarith⟩, by linarith [hlt (u / 2) (by linarith)]⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · simp [domainWallRHS_zero]
    · linarith [hlt s hs_lt]
  rw [intervalIntegral.integral_sub (hmid.mono (by rw [uIcc_of_le hu.le])).intervalIntegrable
    (hlo.mono (by rw [uIcc_of_le hu.le])).intervalIntegrable, integral_exp_sub_one, ← hpot_eq]
    at hdiff
  linarith

private lemma domainWallPotential_lt_mul_exp_sub {β c u : ℝ} (hβ : β < 4) (hu : u < 0)
    (hlt : ∀ s < (0 : ℝ), (c / 2) * (Real.exp s - 1) < domainWallRHS β s) :
    domainWallPotential β u < c * (Real.exp u - u - 1) := by
  have hpot_eq : domainWallPotential β u = ∫ s in u..0, -(2 * domainWallRHS β s) := by
    rw [domainWallPotential_def, intervalIntegral.integral_symm, intervalIntegral.integral_neg]
  have hmid : ContinuousOn (fun s ↦ -(2 * domainWallRHS β s)) (Icc u 0) :=
    ((continuousOn_domainWallRHS_Iic hβ).const_mul 2).neg.mono fun _ hs ↦ hs.2
  have hhi : ContinuousOn (fun s : ℝ ↦ -(c * (Real.exp s - 1))) (Icc u 0) :=
    Continuous.continuousOn (by fun_prop)
  have hdiff : 0 < ∫ s in u..0, (-(c * (Real.exp s - 1)) - -(2 * domainWallRHS β s)) := by
    refine intervalIntegral.integral_pos hu (hhi.sub hmid) (fun s hs ↦ ?_)
      ⟨u / 2, ⟨by linarith, by linarith⟩, by linarith [hlt (u / 2) (by linarith)]⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · simp [domainWallRHS_zero]
    · linarith [hlt s hs_lt]
  rw [intervalIntegral.integral_sub (hhi.mono (by rw [uIcc_of_le hu.le])).intervalIntegrable
    (hmid.mono (by rw [uIcc_of_le hu.le])).intervalIntegrable, integral_exp_sub_one, ← hpot_eq]
    at hdiff
  linarith

private lemma linear_upper_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hle : ∀ t ∈ Ioo a b, f' t ≤ c) :
    f b ≤ f a + c * (b - a) := by
  have hmono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt.sub
      (continuous_id.const_mul c).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf t).hasDerivWithinAt.sub
      (by simpa using ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt))
    (fun t ht ↦ by rw [interior_Icc] at ht; linarith [hle t ht])
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [Pi.sub_apply, id_eq] at hmono
  linarith

/-! ### 1. First-Integral Energy Identity -/

/-- First-integral energy identity along any Higgs-to-magnetic domain wall:
$(u'(x))^2 = W_\beta(u(x))$ for all $x \in \mathbb{R}$. -/
theorem deriv_sq_eq_domainWallPotential_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) (x : ℝ) :
    (deriv u x) ^ 2 = domainWallPotential β (u x) := by
  have hβ : β < 4 := lt_four_of_isHiggsToMagneticWall hu
  have hnonpos : ∀ y : ℝ, u y ≤ 0 := nonpos_of_isHiggsToMagneticWall hu
  have hu_def := hu
  rw [isHiggsToMagneticWall_def] at hu_def
  have hconst : ∀ y : ℝ, (deriv u x) ^ 2 - domainWallPotential β (u x) =
      (deriv u y) ^ 2 - domainWallPotential β (u y) :=
    fun y ↦ domainWallEnergy_const_of_isDomainWallODE hβ hu_def.1 hnonpos x y
  have hlim_du2 : Tendsto (fun y ↦ (deriv u y) ^ 2) atBot (𝓝 0) := by
    simpa using (tendsto_deriv_atBot_of_isHiggsToMagneticWall hu).pow 2
  have hlim_pot : Tendsto (fun y ↦ domainWallPotential β (u y)) atBot (𝓝 0) := by
    have h1 := (hasDerivAt_domainWallPotential hβ le_rfl).continuousAt.tendsto.comp hu_def.2.1
    rwa [domainWallPotential_zero] at h1
  have hlim_rhs :
      Tendsto (fun y ↦ (deriv u y) ^ 2 - domainWallPotential β (u y)) atBot (𝓝 0) := by
    simpa using hlim_du2.sub hlim_pot
  have hlim_lhs : Tendsto (fun _ : ℝ ↦ (deriv u x) ^ 2 - domainWallPotential β (u x))
      atBot (𝓝 0) :=
    hlim_rhs.congr fun y ↦ (hconst y).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim_lhs)

/-! ### 2. Comparison Bounds on the RHS and Potential -/

/-- Strict comparison bounds on `domainWallRHS` for $0 < \beta < 4$ and $u < 0$:
$\frac{2(e^u - 1)}{\sqrt{4 - \beta}} < F_\beta(u) < e^u - 1$. -/
theorem domainWallRHS_bounds_of_pos_lt_four {β u : ℝ}
    (hβ₀ : 0 < β) (hβ₄ : β < 4) (hu : u < 0) :
    2 * (Real.exp u - 1) / Real.sqrt (4 - β) < domainWallRHS β u ∧
      domainWallRHS β u < Real.exp u - 1 := by
  obtain ⟨hsq_pos, hsq_lt, hrad_pos⟩ := radical_between_of_neg hβ₄ hu
  have hsub_neg : Real.exp u - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr hu)
  have hrad_gt : (4 - β) / 4 < bornInfeldRadical β u := by rw [bornInfeldRadical_apply]; nlinarith
  have hrad_lt : bornInfeldRadical β u < 1 := by rw [bornInfeldRadical_apply]; nlinarith
  have hsqrt_pos : 0 < Real.sqrt (bornInfeldRadical β u) := Real.sqrt_pos.mpr hrad_pos
  have hsqrt_gt : Real.sqrt (4 - β) / 2 < Real.sqrt (bornInfeldRadical β u) := by
    have h := Real.sqrt_lt_sqrt (by linarith) hrad_gt
    rwa [Real.sqrt_div (by linarith), sqrt_four_eq_two] at h
  have hsqrt_lt : Real.sqrt (bornInfeldRadical β u) < 1 := by
    simpa using Real.sqrt_lt_sqrt hrad_pos.le hrad_lt
  have hinv_gt : 1 < 1 / Real.sqrt (bornInfeldRadical β u) := by
    simpa using one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt
  have hinv_lt : 1 / Real.sqrt (bornInfeldRadical β u) < 2 / Real.sqrt (4 - β) := by
    have h4 : 0 < Real.sqrt (4 - β) := Real.sqrt_pos.mpr (by linarith)
    have h := one_div_lt_one_div_of_lt (by positivity : 0 < Real.sqrt (4 - β) / 2) hsqrt_gt
    rwa [show 1 / (Real.sqrt (4 - β) / 2) = 2 / Real.sqrt (4 - β) by
      field_simp [h4.ne']] at h
  rw [domainWallRHS_apply]
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_one_div (Real.exp u - 1),
      show 2 * (Real.exp u - 1) / Real.sqrt (4 - β) =
        (Real.exp u - 1) * (2 / Real.sqrt (4 - β)) by ring]
    exact mul_lt_mul_of_neg_left hinv_lt hsub_neg
  · rw [div_eq_mul_one_div]
    simpa using mul_lt_mul_of_neg_left hinv_gt hsub_neg

/-- Reversed strict comparison bounds on `domainWallRHS` for $\beta < 0$ and $u < 0$:
$e^u - 1 < F_\beta(u) < \frac{2(e^u - 1)}{\sqrt{4 - \beta}}$. -/
theorem domainWallRHS_bounds_of_neg {β u : ℝ} (hβ : β < 0) (hu : u < 0) :
    Real.exp u - 1 < domainWallRHS β u ∧
      domainWallRHS β u < 2 * (Real.exp u - 1) / Real.sqrt (4 - β) := by
  obtain ⟨hsq_pos, hsq_lt, hrad_pos⟩ := radical_between_of_neg (by linarith : β < 4) hu
  have hsub_neg : Real.exp u - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr hu)
  have hrad_gt : 1 < bornInfeldRadical β u := by rw [bornInfeldRadical_apply]; nlinarith
  have hrad_lt : bornInfeldRadical β u < (4 - β) / 4 := by rw [bornInfeldRadical_apply]; nlinarith
  have hsqrt_pos : 0 < Real.sqrt (bornInfeldRadical β u) := Real.sqrt_pos.mpr hrad_pos
  have hsqrt_gt : 1 < Real.sqrt (bornInfeldRadical β u) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hrad_gt
  have hsqrt_lt : Real.sqrt (bornInfeldRadical β u) < Real.sqrt (4 - β) / 2 := by
    have h := Real.sqrt_lt_sqrt hrad_pos.le hrad_lt
    rwa [Real.sqrt_div (by linarith), sqrt_four_eq_two] at h
  have hinv_lt : 1 / Real.sqrt (bornInfeldRadical β u) < 1 := by
    simpa using one_div_lt_one_div_of_lt zero_lt_one hsqrt_gt
  have hinv_gt : 2 / Real.sqrt (4 - β) < 1 / Real.sqrt (bornInfeldRadical β u) := by
    have h4 : 0 < Real.sqrt (4 - β) := Real.sqrt_pos.mpr (by linarith)
    have h := one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt
    rwa [show 1 / (Real.sqrt (4 - β) / 2) = 2 / Real.sqrt (4 - β) by
      field_simp [h4.ne']] at h
  rw [domainWallRHS_apply]
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_one_div]
    simpa using mul_lt_mul_of_neg_left hinv_lt hsub_neg
  · rw [div_eq_mul_one_div (Real.exp u - 1),
      show 2 * (Real.exp u - 1) / Real.sqrt (4 - β) =
        (Real.exp u - 1) * (2 / Real.sqrt (4 - β)) by ring]
    exact mul_lt_mul_of_neg_left hinv_gt hsub_neg

/-- At $\beta = 0$, the domain-wall right-hand side reduces to $F_0(u) = e^u - 1$. -/
theorem domainWallRHS_eq_of_beta_zero (u : ℝ) :
    domainWallRHS 0 u = Real.exp u - 1 := by
  rw [domainWallRHS_apply, bornInfeldRadical_apply]
  norm_num

/-- Unified comparison bounds on `domainWallRHS` for all $\beta < 4$ and $u \le 0$. -/
theorem domainWallRHS_bounds_of_nonpos {β u : ℝ} (hβ : β < 4) (hu : u ≤ 0) :
    max 1 (2 / Real.sqrt (4 - β)) * (Real.exp u - 1) ≤ domainWallRHS β u ∧
      domainWallRHS β u ≤ min 1 (2 / Real.sqrt (4 - β)) * (Real.exp u - 1) := by
  rcases eq_or_lt_of_le hu with rfl | hu_neg
  · simp [domainWallRHS_zero]
  · have h4 : 0 < Real.sqrt (4 - β) := Real.sqrt_pos.mpr (by linarith)
    rcases lt_trichotomy β 0 with hβ_neg | rfl | hβ_pos
    · have hlt : Real.sqrt 4 < Real.sqrt (4 - β) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      rw [sqrt_four_eq_two] at hlt
      have hr : 2 / Real.sqrt (4 - β) < 1 := (div_lt_one h4).mpr hlt
      rw [max_eq_left hr.le, min_eq_right hr.le, one_mul, show (2 / Real.sqrt (4 - β)) *
        (Real.exp u - 1) = 2 * (Real.exp u - 1) / Real.sqrt (4 - β) by ring]
      exact ⟨(domainWallRHS_bounds_of_neg hβ_neg hu_neg).1.le,
        (domainWallRHS_bounds_of_neg hβ_neg hu_neg).2.le⟩
    · rw [sub_zero, sqrt_four_eq_two, div_self two_ne_zero, max_self, min_self, one_mul,
        domainWallRHS_eq_of_beta_zero]
      exact ⟨le_rfl, le_rfl⟩
    · have hlt : Real.sqrt (4 - β) < Real.sqrt 4 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      rw [sqrt_four_eq_two] at hlt
      have hr : 1 < 2 / Real.sqrt (4 - β) := (one_lt_div h4).mpr hlt
      rw [max_eq_right hr.le, min_eq_left hr.le, one_mul, show (2 / Real.sqrt (4 - β)) *
        (Real.exp u - 1) = 2 * (Real.exp u - 1) / Real.sqrt (4 - β) by ring]
      exact ⟨(domainWallRHS_bounds_of_pos_lt_four hβ_pos hβ hu_neg).1.le,
        (domainWallRHS_bounds_of_pos_lt_four hβ_pos hβ hu_neg).2.le⟩

/-- Strict potential bounds for $0 < \beta < 4$ and $u < 0$:
$2(e^u - u - 1) < W_\beta(u) < \frac{4(e^u - u - 1)}{\sqrt{4 - \beta}}$. -/
theorem domainWallPotential_bounds_of_pos_lt_four {β u : ℝ}
    (hβ₀ : 0 < β) (hβ₄ : β < 4) (hu : u < 0) :
    2 * (Real.exp u - u - 1) < domainWallPotential β u ∧
      domainWallPotential β u < 4 * (Real.exp u - u - 1) / Real.sqrt (4 - β) := by
  refine ⟨domainWallPotential_gt_mul_exp_sub hβ₄ hu fun s hs ↦ ?_, ?_⟩
  · simpa using (domainWallRHS_bounds_of_pos_lt_four hβ₀ hβ₄ hs).2
  · rw [show 4 * (Real.exp u - u - 1) / Real.sqrt (4 - β) =
      (4 / Real.sqrt (4 - β)) * (Real.exp u - u - 1) by ring]
    refine domainWallPotential_lt_mul_exp_sub hβ₄ hu fun s hs ↦ ?_
    rw [show (4 / Real.sqrt (4 - β) / 2) * (Real.exp s - 1) =
      2 * (Real.exp s - 1) / Real.sqrt (4 - β) by ring]
    exact (domainWallRHS_bounds_of_pos_lt_four hβ₀ hβ₄ hs).1

/-- At $\beta = 0$, the first-integral potential evaluates explicitly to
$W_0(u) = 2(e^u - u - 1)$. -/
theorem domainWallPotential_eq_of_beta_zero (u : ℝ) :
    domainWallPotential 0 u = 2 * (Real.exp u - u - 1) := by
  rw [domainWallPotential_def]
  have heq : (fun s ↦ 2 * domainWallRHS 0 s) = fun s ↦ 2 * (Real.exp s - 1) := by
    ext s; rw [domainWallRHS_eq_of_beta_zero]
  rw [heq]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun t ↦ 2 * (Real.exp t - t - 1)) (2 * (Real.exp s - 1)) s :=
    fun s _ ↦ hasDerivAt_mul_exp_sub s
  have hcont : Continuous (fun s : ℝ ↦ 2 * (Real.exp s - 1)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 u)]
  simp

/-- Reversed strict potential bounds for $\beta < 0$ and $u < 0$:
$\frac{4(e^u - u - 1)}{\sqrt{4 - \beta}} < W_\beta(u) < 2(e^u - u - 1)$. -/
theorem domainWallPotential_bounds_of_neg {β u : ℝ} (hβ : β < 0) (hu : u < 0) :
    4 * (Real.exp u - u - 1) / Real.sqrt (4 - β) < domainWallPotential β u ∧
      domainWallPotential β u < 2 * (Real.exp u - u - 1) := by
  have hβ₄ : β < 4 := by linarith
  refine ⟨?_, domainWallPotential_lt_mul_exp_sub hβ₄ hu fun s hs ↦ ?_⟩
  · rw [show 4 * (Real.exp u - u - 1) / Real.sqrt (4 - β) =
      (4 / Real.sqrt (4 - β)) * (Real.exp u - u - 1) by ring]
    refine domainWallPotential_gt_mul_exp_sub hβ₄ hu fun s hs ↦ ?_
    rw [show (4 / Real.sqrt (4 - β) / 2) * (Real.exp s - 1) =
      2 * (Real.exp s - 1) / Real.sqrt (4 - β) by ring]
    exact (domainWallRHS_bounds_of_neg hβ hs).2
  · simpa using (domainWallRHS_bounds_of_neg hβ hs).1

/-- Unified comparison bounds on `domainWallPotential` for all $\beta < 4$ and $u \le 0$. -/
theorem domainWallPotential_bounds_of_nonpos {β u : ℝ} (hβ : β < 4) (hu : u ≤ 0) :
    min 2 (4 / Real.sqrt (4 - β)) * (Real.exp u - u - 1) ≤ domainWallPotential β u ∧
      domainWallPotential β u ≤ max 2 (4 / Real.sqrt (4 - β)) * (Real.exp u - u - 1) := by
  rcases eq_or_lt_of_le hu with rfl | hu_neg
  · simp
  · have h4 : 0 < Real.sqrt (4 - β) := Real.sqrt_pos.mpr (by linarith)
    rcases lt_trichotomy β 0 with hβ_neg | rfl | hβ_pos
    · have hlt : Real.sqrt 4 < Real.sqrt (4 - β) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      rw [sqrt_four_eq_two] at hlt
      have hr : 4 / Real.sqrt (4 - β) < 2 := (div_lt_iff₀ h4).mpr (by linarith)
      rw [min_eq_right hr.le, max_eq_left hr.le, show (4 / Real.sqrt (4 - β)) *
        (Real.exp u - u - 1) = 4 * (Real.exp u - u - 1) / Real.sqrt (4 - β) by ring]
      exact ⟨(domainWallPotential_bounds_of_neg hβ_neg hu_neg).1.le,
        (domainWallPotential_bounds_of_neg hβ_neg hu_neg).2.le⟩
    · rw [sub_zero, sqrt_four_eq_two, show (4 : ℝ) / 2 = 2 by norm_num, min_self, max_self,
        domainWallPotential_eq_of_beta_zero]
      exact ⟨le_rfl, le_rfl⟩
    · have hlt : Real.sqrt (4 - β) < Real.sqrt 4 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      rw [sqrt_four_eq_two] at hlt
      have hr : 2 < 4 / Real.sqrt (4 - β) := (lt_div_iff₀ h4).mpr (by linarith)
      rw [min_eq_left hr.le, max_eq_right hr.le, show (4 / Real.sqrt (4 - β)) *
        (Real.exp u - u - 1) = 4 * (Real.exp u - u - 1) / Real.sqrt (4 - β) by ring]
      exact ⟨(domainWallPotential_bounds_of_pos_lt_four hβ_pos hβ hu_neg).1.le,
        (domainWallPotential_bounds_of_pos_lt_four hβ_pos hβ hu_neg).2.le⟩

/-- Pointwise derivative bounds for a Higgs-to-magnetic domain wall when $0 < \beta < 4$:
$-\frac{2\sqrt{e^u - u - 1}}{(4 - \beta)^{1/4}} < u'(x) < -\sqrt{2(e^u - u - 1)}$. -/
theorem deriv_bounds_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hβ₀ : 0 < β) (hβ₄ : β < 4) (hu : IsHiggsToMagneticWall β u) (x : ℝ) :
    -(2 * Real.sqrt (Real.exp (u x) - u x - 1) / (4 - β) ^ (1 / 4 : ℝ)) < deriv u x ∧
      deriv u x < -Real.sqrt (2 * (Real.exp (u x) - u x - 1)) := by
  have huneg : u x < 0 := neg_of_isHiggsToMagneticWall hu x
  have hdu_neg : deriv u x < 0 := deriv_neg_of_isHiggsToMagneticWall hu x
  obtain ⟨hlo, hhi⟩ := domainWallPotential_bounds_of_pos_lt_four hβ₀ hβ₄ huneg
  rw [← deriv_sq_eq_domainWallPotential_of_isHiggsToMagneticWall hu x] at hlo hhi
  have hR_pos : 0 < Real.exp (u x) - u x - 1 := exp_sub_sub_one_pos huneg
  have hD_pos : 0 < 4 - β := by linarith
  have hsqrt_du : Real.sqrt ((deriv u x) ^ 2) = -deriv u x := by
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hdu_neg]
  have hlo_sqrt := Real.sqrt_lt_sqrt (by positivity) hlo
  have hhi_sqrt := Real.sqrt_lt_sqrt (sq_nonneg (deriv u x)) hhi
  rw [hsqrt_du] at hlo_sqrt hhi_sqrt
  have h_rpow : Real.sqrt (Real.sqrt (4 - β)) = (4 - β) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hD_pos.le]; norm_num
  have hhi_eq : Real.sqrt (4 * (Real.exp (u x) - u x - 1) / Real.sqrt (4 - β)) =
      2 * Real.sqrt (Real.exp (u x) - u x - 1) / (4 - β) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), sqrt_four_eq_two, h_rpow]
  rw [hhi_eq] at hhi_sqrt
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Integral Bounds on the Positive Half for $0 < \beta < 4$ -/

/-- Integral bounds on $\int_{u(x_0)}^{u(x)} \frac{ds}{\sqrt{e^s - s - 1}}$ for $0 < \beta < 4$
and $x_0 < x$. -/
theorem integral_inv_sqrt_exp_sub_bounds_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hβ₀ : 0 < β) (hβ₄ : β < 4) (hu : IsHiggsToMagneticWall β u) {x₀ x : ℝ} (hx : x₀ < x) :
    -(2 * (x - x₀) / (4 - β) ^ (1 / 4 : ℝ)) <
        ∫ s in (u x₀)..(u x), (Real.sqrt (Real.exp s - s - 1))⁻¹ ∧
      ∫ s in (u x₀)..(u x), (Real.sqrt (Real.exp s - s - 1))⁻¹ < -Real.sqrt 2 * (x - x₀) := by
  let g : ℝ → ℝ := fun s ↦ (Real.sqrt (Real.exp s - s - 1))⁻¹
  let G : ℝ → ℝ := fun y ↦ ∫ s in (u x₀)..y, g s
  let F : ℝ → ℝ := fun t ↦ G (u t)
  have hG : ∀ y < (0 : ℝ), HasDerivAt G (g y) y := fun y hy ↦ by
    have hcont_uIcc : ContinuousOn g (uIcc (u x₀) y) := by
      refine continuousOn_inv_sqrt_exp_sub.mono fun s hs ↦ ?_
      rcases mem_uIcc.mp hs with ⟨_, hsy⟩ | ⟨_, hsx₀⟩
      · exact hsy.trans_lt hy
      · exact hsx₀.trans_lt (neg_of_isHiggsToMagneticWall hu x₀)
    exact intervalIntegral.integral_hasDerivAt_right hcont_uIcc.intervalIntegrable
      (continuousOn_inv_sqrt_exp_sub.stronglyMeasurableAtFilter isOpen_Iio y hy)
      (continuousOn_inv_sqrt_exp_sub.continuousAt (Iio_mem_nhds hy))
  have hu_ode : IsDomainWallODE β u := ((isHiggsToMagneticWall_def β u).mp hu).1
  rw [isDomainWallODE_def] at hu_ode
  have hF : ∀ t : ℝ, HasDerivAt F (g (u t) * deriv u t) t := fun t ↦
    (hG (u t) (neg_of_isHiggsToMagneticWall hu t)).comp t (hu_ode t).2.1
  obtain ⟨c, _, hc_slope⟩ := exists_hasDerivAt_eq_slope F (fun t ↦ g (u t) * deriv u t) hx
    (fun t _ ↦ (hF t).continuousAt.continuousWithinAt) fun t _ ↦ hF t
  have hFx_eq : F x = g (u c) * deriv u c * (x - x₀) := by
    have hFx₀ : F x₀ = 0 := intervalIntegral.integral_same
    rw [hFx₀, sub_zero] at hc_slope
    rw [hc_slope]
    field_simp [sub_ne_zero.mpr hx.ne']
  have hsqrt_pos : 0 < Real.sqrt (Real.exp (u c) - u c - 1) :=
    Real.sqrt_pos.mpr (exp_sub_sub_one_pos (neg_of_isHiggsToMagneticWall hu c))
  have hg_pos : 0 < g (u c) := inv_pos.mpr hsqrt_pos
  obtain ⟨hdu_lo, hdu_hi⟩ := deriv_bounds_of_isHiggsToMagneticWall hβ₀ hβ₄ hu c
  have hmul_lo := mul_lt_mul_of_pos_left hdu_lo hg_pos
  have hmul_hi := mul_lt_mul_of_pos_left hdu_hi hg_pos
  rw [show g (u c) * -(2 * Real.sqrt (Real.exp (u c) - u c - 1) / (4 - β) ^ (1 / 4 : ℝ)) =
      -(2 / (4 - β) ^ (1 / 4 : ℝ)) by dsimp [g]; field_simp [hsqrt_pos.ne']] at hmul_lo
  rw [show g (u c) * -Real.sqrt (2 * (Real.exp (u c) - u c - 1)) = -Real.sqrt 2 by
      dsimp [g]; rw [Real.sqrt_mul zero_le_two]; field_simp [hsqrt_pos.ne']] at hmul_hi
  have hx_pos : 0 < x - x₀ := sub_pos.mpr hx
  have h1 := mul_lt_mul_of_pos_right hmul_lo hx_pos
  have h2 := mul_lt_mul_of_pos_right hmul_hi hx_pos
  rw [show -(2 / (4 - β) ^ (1 / 4 : ℝ)) * (x - x₀) =
      -(2 * (x - x₀) / (4 - β) ^ (1 / 4 : ℝ)) by ring] at h1
  rw [← hFx_eq] at h1 h2
  exact ⟨h1, h2⟩

/-- Explicit square-root bounds for $0 < \beta < 4$, $x_0 < x$, and $u(x_0) < -1$:
$\sqrt{-u(x)} - \sqrt{-u(x_0)} < \frac{x - x_0}{(4 - \beta)^{1/4}}$ and
$\sqrt{2}(x - x_0) < 2(\sqrt{-u(x) - 1} - \sqrt{-u(x_0) - 1})$. -/
theorem sqrt_neg_bounds_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hβ₀ : 0 < β) (hβ₄ : β < 4) (hu : IsHiggsToMagneticWall β u) {x₀ x : ℝ}
    (hx : x₀ < x) (hu₀ : u x₀ < -1) :
    Real.sqrt (-u x) - Real.sqrt (-u x₀) < (x - x₀) / (4 - β) ^ (1 / 4 : ℝ) ∧
      Real.sqrt 2 * (x - x₀) < 2 * (Real.sqrt (-u x - 1) - Real.sqrt (-u x₀ - 1)) := by
  have hux_lt : u x < u x₀ :=
    strictAnti_of_deriv_neg (deriv_neg_of_isHiggsToMagneticWall hu) hx
  obtain ⟨hI_lo, hI_hi⟩ :=
    integral_inv_sqrt_exp_sub_bounds_of_isHiggsToMagneticWall hβ₀ hβ₄ hu hx
  rw [intervalIntegral.integral_symm] at hI_lo hI_hi
  let g : ℝ → ℝ := fun s ↦ (Real.sqrt (Real.exp s - s - 1))⁻¹
  let f₁ : ℝ → ℝ := fun s ↦ (Real.sqrt (-s))⁻¹
  let f₂ : ℝ → ℝ := fun s ↦ (Real.sqrt (-s - 1))⁻¹
  have hg_cont : ContinuousOn g (uIcc (u x) (u x₀)) :=
    continuousOn_inv_sqrt_exp_sub.mono fun s hs ↦ by
      rw [uIcc_of_le hux_lt.le] at hs; exact hs.2.trans_lt (hu₀.trans (by norm_num))
  have hf₁_cont : ContinuousOn f₁ (uIcc (u x) (u x₀)) :=
    ContinuousOn.inv₀ (Real.continuous_sqrt.comp_continuousOn (by fun_prop)) fun s hs ↦ by
      rw [uIcc_of_le hux_lt.le] at hs; exact (Real.sqrt_pos.mpr (by linarith [hs.2])).ne'
  have hf₂_cont : ContinuousOn f₂ (uIcc (u x) (u x₀)) :=
    ContinuousOn.inv₀ (Real.continuous_sqrt.comp_continuousOn (by fun_prop)) fun s hs ↦ by
      rw [uIcc_of_le hux_lt.le] at hs; exact (Real.sqrt_pos.mpr (by linarith [hs.2])).ne'
  have hle₁ : ∀ s ∈ Icc (u x) (u x₀), f₁ s ≤ g s := fun s hs ↦ by
    have hs_lt : s < -1 := hs.2.trans_lt hu₀
    have hexp_lt : Real.exp s < 1 := Real.exp_lt_one_iff.mpr (hs_lt.trans (by norm_num))
    exact inv_anti₀ (Real.sqrt_pos.mpr (exp_sub_sub_one_pos (hs_lt.trans (by norm_num))))
      (Real.sqrt_le_sqrt (by linarith))
  have hle₂ : ∀ s ∈ Icc (u x) (u x₀), g s ≤ f₂ s := fun s hs ↦ by
    have hs_lt : s < -1 := hs.2.trans_lt hu₀
    exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith : 0 < -s - 1))
      (Real.sqrt_le_sqrt (by linarith [Real.exp_pos s]))
  have hint_mono₁ : ∫ s in (u x)..(u x₀), f₁ s ≤ ∫ s in (u x)..(u x₀), g s :=
    intervalIntegral.integral_mono_on hux_lt.le
      hf₁_cont.intervalIntegrable hg_cont.intervalIntegrable hle₁
  have hint_mono₂ : ∫ s in (u x)..(u x₀), g s ≤ ∫ s in (u x)..(u x₀), f₂ s :=
    intervalIntegral.integral_mono_on hux_lt.le
      hg_cont.intervalIntegrable hf₂_cont.intervalIntegrable hle₂
  have hf₁_val : ∫ s in (u x)..(u x₀), f₁ s = 2 * (Real.sqrt (-u x) - Real.sqrt (-u x₀)) := by
    have hd : ∀ s ∈ uIcc (u x) (u x₀), HasDerivAt (fun t ↦ -2 * Real.sqrt (-t)) (f₁ s) s :=
      fun s hs ↦ by
        rw [uIcc_of_le hux_lt.le] at hs
        refine (((hasDerivAt_neg s).sqrt (by linarith [hs.2])).const_mul (-2)).congr_deriv ?_
        dsimp [f₁]; field_simp [(Real.sqrt_pos.mpr (by linarith [hs.2] : 0 < -s)).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hf₁_cont.intervalIntegrable]; ring
  have hf₂_val :
      ∫ s in (u x)..(u x₀), f₂ s = 2 * (Real.sqrt (-u x - 1) - Real.sqrt (-u x₀ - 1)) := by
    have hd : ∀ s ∈ uIcc (u x) (u x₀), HasDerivAt (fun t ↦ -2 * Real.sqrt (-t - 1)) (f₂ s) s :=
      fun s hs ↦ by
        rw [uIcc_of_le hux_lt.le] at hs
        refine ((((hasDerivAt_neg s).sub_const 1).sqrt
          (by linarith [hs.2])).const_mul (-2)).congr_deriv ?_
        dsimp [f₂]; field_simp [(Real.sqrt_pos.mpr (by linarith [hs.2] : 0 < -s - 1)).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hf₂_cont.intervalIntegrable]; ring
  rw [hf₁_val] at hint_mono₁
  rw [hf₂_val] at hint_mono₂
  rw [show 2 * (x - x₀) / (4 - β) ^ (1 / 4 : ℝ) =
      2 * ((x - x₀) / (4 - β) ^ (1 / 4 : ℝ)) by ring] at hI_lo
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Sharp $x \to +\infty$ Asymptotics and Centered Shift Uniqueness -/

/-- Exponential error bound for $F_\beta(s) + \frac{2}{\sqrt{4 - \beta}}$ on $(-\infty, 0]$:
for every $\beta < 4$, there exists $C \ge 0$ such that
$\left|F_\beta(s) + \frac{2}{\sqrt{4 - \beta}}\right| \le C e^s$ for all $s \le 0$. -/
theorem abs_domainWallRHS_add_limit_le {β : ℝ} (hβ : β < 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ (0 : ℝ),
      |domainWallRHS β s + 2 / Real.sqrt (4 - β)| ≤ C * Real.exp s := by
  let m : ℝ := min 1 (1 - β / 4)
  let a : ℝ := 1 - β / 4
  have hm_pos : 0 < m := lt_min zero_lt_one (by linarith)
  have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hsqrt_m_le_a : Real.sqrt m ≤ Real.sqrt a := Real.sqrt_le_sqrt (min_le_right _ _)
  refine ⟨1 / Real.sqrt m + |β| / (4 * m * Real.sqrt m), by positivity, fun s hs ↦ ?_⟩
  have hrad_ge : m ≤ bornInfeldRadical β s := bornInfeldRadical_ge_min hs
  have hrad_pos : 0 < bornInfeldRadical β s := hm_pos.trans_le hrad_ge
  have hsqrt_m_le_R : Real.sqrt m ≤ Real.sqrt (bornInfeldRadical β s) := Real.sqrt_le_sqrt hrad_ge
  have hsqrt_R_pos : 0 < Real.sqrt (bornInfeldRadical β s) := hsqrt_m_pos.trans_le hsqrt_m_le_R
  have hsqrt_a_pos : 0 < Real.sqrt a := hsqrt_m_pos.trans_le hsqrt_m_le_a
  have hsum_pos : 0 < Real.sqrt (bornInfeldRadical β s) + Real.sqrt a :=
    add_pos hsqrt_R_pos hsqrt_a_pos
  have hdiff_sq :
      (Real.sqrt (bornInfeldRadical β s) - Real.sqrt a) *
          (Real.sqrt (bornInfeldRadical β s) + Real.sqrt a) = bornInfeldRadical β s - a := by
    ring_nf; rw [Real.sq_sqrt hrad_pos.le, Real.sq_sqrt ha_pos.le]
  have hdiff_rad : bornInfeldRadical β s - a = (β / 4) * Real.exp s * (2 - Real.exp s) := by
    rw [bornInfeldRadical_apply]; dsimp [a]; ring
  have hdecomp :
      domainWallRHS β s + 2 / Real.sqrt (4 - β) =
        Real.exp s / Real.sqrt (bornInfeldRadical β s) +
          (bornInfeldRadical β s - a) / (Real.sqrt a * Real.sqrt (bornInfeldRadical β s) *
            (Real.sqrt (bornInfeldRadical β s) + Real.sqrt a)) := by
    rw [domainWallRHS_apply, two_div_sqrt_four_sub_eq_inv_sqrt hβ]
    change (Real.exp s - 1) / Real.sqrt (bornInfeldRadical β s) + 1 / Real.sqrt a = _
    rw [← hdiff_sq]; field_simp [hsqrt_R_pos.ne', hsqrt_a_pos.ne', hsum_pos.ne']; ring
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hexp_le : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr hs
  have hterm1 :
      |Real.exp s / Real.sqrt (bornInfeldRadical β s)| ≤ (1 / Real.sqrt m) * Real.exp s := by
    rw [abs_div, abs_of_pos hexp_pos, abs_of_pos hsqrt_R_pos,
      show (1 / Real.sqrt m) * Real.exp s = Real.exp s / Real.sqrt m by ring]
    exact div_le_div_of_nonneg_left hexp_pos.le hsqrt_m_pos hsqrt_m_le_R
  have hden_ge : 2 * m * Real.sqrt m ≤ Real.sqrt a * Real.sqrt (bornInfeldRadical β s) *
      (Real.sqrt (bornInfeldRadical β s) + Real.sqrt a) := by
    have h1 : m ≤ Real.sqrt a * Real.sqrt (bornInfeldRadical β s) := by
      calc m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm_pos.le).symm
        _ ≤ Real.sqrt a * Real.sqrt (bornInfeldRadical β s) :=
            mul_le_mul hsqrt_m_le_a hsqrt_m_le_R hsqrt_m_pos.le hsqrt_a_pos.le
    calc 2 * m * Real.sqrt m = m * (2 * Real.sqrt m) := by ring
      _ ≤ (Real.sqrt a * Real.sqrt (bornInfeldRadical β s)) *
            (Real.sqrt (bornInfeldRadical β s) + Real.sqrt a) :=
          mul_le_mul h1 (by linarith) (by positivity) (mul_nonneg hsqrt_a_pos.le hsqrt_R_pos.le)
  have hnum_le : |bornInfeldRadical β s - a| ≤ (|β| / 2) * Real.exp s := by
    rw [hdiff_rad, abs_mul, abs_mul, abs_div, show |(4 : ℝ)| = 4 by norm_num,
      abs_of_pos hexp_pos, abs_of_nonneg (by linarith : 0 ≤ 2 - Real.exp s)]
    calc (|β| / 4) * Real.exp s * (2 - Real.exp s) ≤ (|β| / 4) * Real.exp s * 2 := by
          gcongr; linarith
      _ = (|β| / 2) * Real.exp s := by ring
  have hterm2 : |(bornInfeldRadical β s - a) / (Real.sqrt a * Real.sqrt (bornInfeldRadical β s) *
      (Real.sqrt (bornInfeldRadical β s) + Real.sqrt a))| ≤
      (|β| / (4 * m * Real.sqrt m)) * Real.exp s := by
    rw [abs_div, abs_of_pos (mul_pos (mul_pos hsqrt_a_pos hsqrt_R_pos) hsum_pos)]
    calc |bornInfeldRadical β s - a| / (Real.sqrt a * Real.sqrt (bornInfeldRadical β s) *
            (Real.sqrt (bornInfeldRadical β s) + Real.sqrt a))
      _ ≤ ((|β| / 2) * Real.exp s) / (2 * m * Real.sqrt m) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (|β| / (4 * m * Real.sqrt m)) * Real.exp s := by ring
  rw [hdecomp]
  calc |Real.exp s / Real.sqrt (bornInfeldRadical β s) +
          (bornInfeldRadical β s - a) / (Real.sqrt a * Real.sqrt (bornInfeldRadical β s) *
            (Real.sqrt (bornInfeldRadical β s) + Real.sqrt a))|
    _ ≤ |Real.exp s / Real.sqrt (bornInfeldRadical β s)| +
          |(bornInfeldRadical β s - a) / (Real.sqrt a * Real.sqrt (bornInfeldRadical β s) *
            (Real.sqrt (bornInfeldRadical β s) + Real.sqrt a))| := abs_add_le _ _
    _ ≤ (1 / Real.sqrt m + |β| / (4 * m * Real.sqrt m)) * Real.exp s := by
        linarith [hterm1, hterm2]

/-- Sharp quadratic and linear asymptotics as $x \to +\infty$ for any global domain-wall
solution with $\beta < 4$ and $u(+\infty) = -\infty$: there exist $c_1, c_0 \in \mathbb{R}$
such that $u(x) = -\frac{x^2}{\sqrt{4 - \beta}} + c_1 x + c_0 + o(1)$ and
$u'(x) = -\frac{2x}{\sqrt{4 - \beta}} + c_1 + o(1)$ as $x \to +\infty$. -/
theorem tendsto_asymptotic_atTop_of_isDomainWallODE {β : ℝ} {u : ℝ → ℝ}
    (hβ : β < 4) (hode : IsDomainWallODE β u) (htop : Tendsto u atTop atBot) :
    ∃ c₁ c₀ : ℝ,
      Tendsto (fun x ↦ u x - (-(1 / Real.sqrt (4 - β)) * x ^ 2 + c₁ * x)) atTop (𝓝 c₀) ∧
      Tendsto (fun x ↦ deriv u x - (-(2 / Real.sqrt (4 - β)) * x + c₁)) atTop (𝓝 0) := by
  have hode_def := hode
  rw [isDomainWallODE_def] at hode_def
  obtain ⟨C, hC_nn, hC⟩ := abs_domainWallRHS_add_limit_le hβ
  let α : ℝ := 2 / Real.sqrt (4 - β)
  have hα_pos : 0 < α := div_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith))
  have hrhs_lim : Tendsto (domainWallRHS β) atBot (𝓝 (-α)) := by
    have hsub_zero : Tendsto (fun s : ℝ ↦ domainWallRHS β s + α) atBot (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using Real.tendsto_exp_atBot.const_mul C)
      filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
      simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC_nn (Real.exp_pos s).le)] using
        hC s hs
    simpa [α] using hsub_zero.sub_const α
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((htop.eventually (eventually_le_atBot (0 : ℝ))).and
    ((hrhs_lim.comp htop).eventually (Iio_mem_nhds (by linarith : -α < -α / 2))))
  let X₁ : ℝ := X₀ + (max (deriv u X₀ + 1) 0) / (α / 2)
  have hX₀X₁ : X₀ ≤ X₁ := by
    dsimp [X₁]; linarith [div_nonneg (le_max_right (deriv u X₀ + 1) 0) (by linarith : 0 ≤ α / 2)]
  have hdu_step : ∀ a b : ℝ, X₀ ≤ a → a ≤ b → deriv u b ≤ deriv u a + (-α / 2) * (b - a) :=
    fun a b ha hab ↦ linear_upper_of_hasDerivAt_le hab (fun t ↦ (hode_def t).2.2)
      fun t ht ↦ (hX₀ t (ha.trans ht.1.le)).2.le
  have hdu_X₁ : deriv u X₁ ≤ -1 := by
    have h1 := hdu_step X₀ X₁ le_rfl hX₀X₁
    have hmul : (-α / 2) * (X₁ - X₀) = -max (deriv u X₀ + 1) 0 := by
      dsimp [X₁]; field_simp [hα_pos.ne']; ring
    rw [hmul] at h1; linarith [le_max_left (deriv u X₀ + 1) 0]
  have hdu_le : ∀ t ≥ X₁, deriv u t ≤ -1 := fun t ht ↦ by
    have h1 := hdu_step X₁ t hX₀X₁ ht
    nlinarith [sub_nonneg.mpr ht]
  have hu_le : ∀ t ≥ X₁, u t ≤ u X₁ - (t - X₁) := fun t ht ↦ by
    have := linear_upper_of_hasDerivAt_le ht (fun s ↦ (hode_def s).2.1)
      fun s hs ↦ hdu_le s hs.1.le
    linarith
  let g : ℝ → ℝ := fun t ↦ domainWallRHS β (u t) + α
  let K₁ : ℝ := C * Real.exp (u X₁ + X₁)
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦
    ((hasDerivAt_domainWallRHS (hode_def t).1).continuousAt.comp
      (hode_def t).2.1.continuousAt).add continuousAt_const
  have hg_bound : ∀ t ≥ X₁, |g t| ≤ K₁ * Real.exp (-t) := fun t ht ↦ by
    have hexp_le : Real.exp (u t) ≤ Real.exp (u X₁ + X₁) * Real.exp (-t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hu_le t ht])
    calc |g t| ≤ C * Real.exp (u t) := hC (u t) (hX₀ t (hX₀X₁.trans ht)).1
      _ ≤ K₁ * Real.exp (-t) := by
          dsimp [K₁]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_le hC_nn
  have hg_int : IntegrableOn g (Ioi X₁) := by
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi X₁).const_mul K₁)
      hg_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]; exact hg_bound t ht.le
  let v : ℝ → ℝ := fun x ↦ deriv u x + α * x
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (g t) t := fun t ↦
    ((hode_def t).2.2.add (((hasDerivAt_id' t).const_mul α).congr_deriv (mul_one α))).congr_deriv
      rfl
  let c₁ : ℝ := v X₁ + ∫ t in Ioi X₁, g t
  have hv_lim : Tendsto v atTop (𝓝 c₁) := by
    have hftc : ∀ x : ℝ, v x = v X₁ + ∫ t in X₁..x, g t := fun x ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hv_deriv t)
        (hg_cont.intervalIntegrable X₁ x)]; ring
    exact (tendsto_const_nhds.add (MeasureTheory.intervalIntegral_tendsto_integral_Ioi X₁ hg_int
      tendsto_id)).congr fun x ↦ (hftc x).symm
  have hexp_int : ∀ x : ℝ, ∫ t in Ioi x, Real.exp (-t) = Real.exp (-x) := fun x ↦ by
    have hd : ∀ t ∈ Ici x, HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t :=
      fun t _ ↦ ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg.congr_deriv (by ring)
    have hlim_neg : Tendsto (fun s : ℝ ↦ -Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    linarith [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd
      (integrableOn_exp_neg_Ioi x) hlim_neg]
  have hv_tail_bound : ∀ x ≥ X₁, |v x - c₁| ≤ K₁ * Real.exp (-x) := fun x hx ↦ by
    have htail := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hv_deriv t)
      (hg_int.mono_set (Ioi_subset_Ioi hx)) hv_lim
    rw [show v x - c₁ = -∫ t in Ioi x, g t by linarith, abs_neg, ← Real.norm_eq_abs]
    calc ‖∫ t in Ioi x, g t‖
      _ ≤ ∫ t in Ioi x, ‖g t‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi x, K₁ * Real.exp (-t) :=
          MeasureTheory.setIntegral_mono_of_nonneg (fun _ _ ↦ norm_nonneg _)
            (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hg_bound t (hx.trans ht.le))
            ((integrableOn_exp_neg_Ioi x).const_mul K₁)
      _ = K₁ * Real.exp (-x) := by rw [MeasureTheory.integral_const_mul, hexp_int x]
  have hv_sub_cont : Continuous (fun x ↦ v x - c₁) := continuous_iff_continuousAt.mpr fun x ↦
    ((hode_def x).2.2.continuousAt.add (continuous_id.const_mul α).continuousAt).sub
      continuousAt_const
  have hv_sub_int : IntegrableOn (fun x ↦ v x - c₁) (Ioi X₁) := by
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi X₁).const_mul K₁)
      hv_sub_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]; exact hv_tail_bound t ht.le
  let w : ℝ → ℝ := fun x ↦ u x - (-(1 / Real.sqrt (4 - β)) * x ^ 2 + c₁ * x)
  have hw_deriv : ∀ x : ℝ, HasDerivAt w (v x - c₁) x := fun x ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ -(1 / Real.sqrt (4 - β)) * t ^ 2)
        (-(2 / Real.sqrt (4 - β)) * x) x := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 x).const_mul
        (-(1 / Real.sqrt (4 - β)))).congr_deriv (by ring)
    have hq := hsq.add (((hasDerivAt_id' x).const_mul c₁).congr_deriv (mul_one c₁))
    exact ((hode_def x).2.1.sub hq).congr_deriv (by dsimp [v, α]; ring)
  let c₀ : ℝ := w X₁ + ∫ t in Ioi X₁, (v t - c₁)
  have hw_lim : Tendsto w atTop (𝓝 c₀) := by
    have hftc : ∀ x : ℝ, w x = w X₁ + ∫ t in X₁..x, (v t - c₁) := fun x ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hw_deriv t)
        (hv_sub_cont.intervalIntegrable X₁ x)]; ring
    exact (tendsto_const_nhds.add (MeasureTheory.intervalIntegral_tendsto_integral_Ioi X₁
      hv_sub_int tendsto_id)).congr fun x ↦ (hftc x).symm
  have hdv_lim :
      Tendsto (fun x ↦ deriv u x - (-(2 / Real.sqrt (4 - β)) * x + c₁)) atTop (𝓝 0) := by
    have heq : (fun x ↦ deriv u x - (-(2 / Real.sqrt (4 - β)) * x + c₁)) = fun x ↦ v x - c₁ := by
      ext x; dsimp [v, α]; ring
    rw [heq]; simpa using hv_lim.sub_const c₁
  exact ⟨c₁, c₀, hw_lim, hdv_lim⟩

/-- Big-$O$ remainder estimate as $x \to +\infty$ for any global domain-wall solution with
$\beta < 4$ and $u(+\infty) = -\infty$:
$u(x) - \left(-\frac{x^2}{\sqrt{4 - \beta}} + c_1 x\right) = O(1)$ as $x \to +\infty$. -/
theorem isBigO_atTop_of_isDomainWallODE {β : ℝ} {u : ℝ → ℝ}
    (hβ : β < 4) (hode : IsDomainWallODE β u) (htop : Tendsto u atTop atBot) :
    ∃ c₁ : ℝ,
      (fun x ↦ u x - (-(1 / Real.sqrt (4 - β)) * x ^ 2 + c₁ * x)) =O[atTop]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨c₁, _, hw_lim, _⟩ := tendsto_asymptotic_atTop_of_isDomainWallODE hβ hode htop
  exact ⟨c₁, hw_lim.isBigO_one (F := ℝ)⟩

/-- Uniqueness of the centered spatial translate $\tau \in \mathbb{R}$ killing the linear drift
term $c_1 x$ in the $x \to +\infty$ asymptotic expansion of a Higgs-to-magnetic domain wall:
there exists a unique $\tau \in \mathbb{R}$ such that
$u(x + \tau) + \frac{x^2}{\sqrt{4 - \beta}}$ converges to a finite limit as $x \to +\infty$. -/
theorem existsUnique_centered_shift_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) :
    ∃! τ : ℝ, ∃ c₀ : ℝ,
      Tendsto (fun x ↦ u (x + τ) + (1 / Real.sqrt (4 - β)) * x ^ 2) atTop (𝓝 c₀) := by
  have hβ : β < 4 := lt_four_of_isHiggsToMagneticWall hu
  have hu_def := hu
  rw [isHiggsToMagneticWall_def] at hu_def
  obtain ⟨c₁, c₀, hw_lim, _⟩ :=
    tendsto_asymptotic_atTop_of_isDomainWallODE hβ hu_def.1 hu_def.2.2
  let a : ℝ := 1 / Real.sqrt (4 - β)
  have ha_pos : 0 < a := div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))
  let r : ℝ → ℝ := fun x ↦ u x - (-a * x ^ 2 + c₁ * x)
  have hshift_eq : ∀ τ x : ℝ,
      u (x + τ) + a * x ^ 2 = r (x + τ) + (c₁ - 2 * a * τ) * x + (c₁ * τ - a * τ ^ 2) :=
    fun τ x ↦ by dsimp [r]; ring
  let τ₀ : ℝ := c₁ / (2 * a)
  have hτ₀_tend : ∃ c₀' : ℝ, Tendsto (fun x ↦ u (x + τ₀) + a * x ^ 2) atTop (𝓝 c₀') := by
    refine ⟨c₀ + (c₁ * τ₀ - a * τ₀ ^ 2), ?_⟩
    have hlim := (hw_lim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := τ₀)))).add_const
      (c₁ * τ₀ - a * τ₀ ^ 2)
    refine hlim.congr fun x ↦ ?_
    rw [hshift_eq τ₀ x, show c₁ - 2 * a * τ₀ = 0 by dsimp [τ₀]; field_simp [ha_pos.ne']; ring,
      zero_mul, add_zero]
    dsimp [r, a]
  refine ⟨τ₀, hτ₀_tend, fun τ ⟨c₀', hτ_tend⟩ ↦ ?_⟩
  have hlin_tend :
      Tendsto (fun x ↦ (c₁ - 2 * a * τ) * x) atTop (𝓝 (c₀' - c₀ - (c₁ * τ - a * τ ^ 2))) := by
    have hr_shift := hw_lim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := τ)))
    exact ((hτ_tend.sub hr_shift).sub_const (c₁ * τ - a * τ ^ 2)).congr fun x ↦ by
      rw [hshift_eq τ x]; dsimp [r, a]; ring
  have hcoeff_zero : c₁ - 2 * a * τ = 0 := by
    by_contra hne
    set L := c₀' - c₀ - (c₁ * τ - a * τ ^ 2)
    have hid_lim : Tendsto (fun x : ℝ ↦ x) atTop (𝓝 ((c₁ - 2 * a * τ)⁻¹ * L)) :=
      (hlin_tend.const_mul (c₁ - 2 * a * τ)⁻¹).congr fun x ↦ by field_simp [hne]
    obtain ⟨x, hx1, hx2⟩ := ((eventually_gt_atTop ((c₁ - 2 * a * τ)⁻¹ * L + 1)).and
      (hid_lim.eventually (Iio_mem_nhds (by linarith :
        (c₁ - 2 * a * τ)⁻¹ * L < (c₁ - 2 * a * τ)⁻¹ * L + 1)))).exists
    linarith
  dsimp [τ₀]; field_simp [ha_pos.ne']; linarith

/-- At $\beta = 0$, the unique centered spatial translate $\tau \in \mathbb{R}$ satisfies
$u(x + \tau) - \left(-\frac{x^2}{2}\right) \to c_0$ as $x \to +\infty$. -/
theorem existsUnique_centered_shift_zero_of_isHiggsToMagneticWall {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall 0 u) :
    ∃! τ : ℝ, ∃ c₀ : ℝ,
      Tendsto (fun x ↦ u (x + τ) - (-x ^ 2 / 2)) atTop (𝓝 c₀) := by
  have h4 : (1 / Real.sqrt (4 - (0 : ℝ))) = 1 / 2 := by rw [sub_zero, sqrt_four_eq_two]
  have heq : ∀ τ : ℝ, (fun x ↦ u (x + τ) + (1 / Real.sqrt (4 - (0 : ℝ))) * x ^ 2) =
      fun x ↦ u (x + τ) - (-x ^ 2 / 2) := fun τ ↦ by ext x; rw [h4]; ring
  simpa only [heq] using existsUnique_centered_shift_of_isHiggsToMagneticWall hu

end Papers.arxiv_2307_06539
