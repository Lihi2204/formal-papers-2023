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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Left-Tail Asymptotics at $-\infty$ for Higgs-to-Magnetic Domain Walls

Sharp asymptotic estimates as $x \to -\infty$ for Higgs-to-magnetic domain-wall solutions $u$ of
the self-dual Born-Infeld domain-wall equation, proved under standard Lean axioms.

## Main declarations

- `exp_sub_sub_one_bounds_of_isHiggsToMagneticWall`: quadratic two-sided estimate
  $(1 - \varepsilon) u(x)^2 < 2(e^{u(x)} - u(x) - 1) < u(x)^2$ as $x \to -\infty$.
- `log_ratio_bounds_of_pos_lt_four`: corrected logarithmic ratio comparison
  $\frac{1}{\sqrt{1 - \varepsilon}} \ln |u(x) / u(x_0)| < x - x_0
  < \frac{(4 - \beta)^{1/4}}{\sqrt{2}} \ln |u(x) / u(x_0)|$ for $0 < \beta < 4$ and $x < x_0$.
- `tendsto_div_exp_atBot_of_isHiggsToMagneticWall`: exact exponential tail limit
  $u(x) / e^x \to -c$ and $u'(x) / e^x \to -c$ as $x \to -\infty$ for some $c > 0$ and all
  $\beta < 4$.
- `isBigO_exp_neg_abs_atBot_of_isHiggsToMagneticWall`: sharp decay estimates
  $u(x) = O(e^{-|x|})$ and $u'(x) = O(e^{-|x|})$ as $x \to -\infty$.
- `errata_ineq_2_16_literal_fails`, `errata_ineq_2_17_fails_for_three`: counterexamples
  refuting the literal printed inequalities (2.16) and (2.17) on genuine domain walls.

## Source correspondence

- `main.tex` (`arXiv:2307.06539v1`), Section 2:
  equations (2.9)-(2.11), (2.16)-(2.18), and Proposition 2.2 ($x \to -\infty$ part).

## Formalization Notes

- Equation (2.16) prints $\mathrm{e}^{u(x)-u(x)-1}$ instead of $2(\mathrm{e}^{u(x)} - u(x) - 1)$.
- Equation (2.17) omits the factor $\sqrt{1 - \varepsilon}$ on the upper bound and reverses the
  location of $(4 - \beta)^{1/4} / \sqrt{2(1 - \varepsilon)}$; `log_ratio_bounds_of_pos_lt_four`
  states the corrected sharp logarithmic bounds.
-/

public section

namespace Papers.arxiv_2307_06539

open Set Filter Topology MeasureTheory intervalIntegral Asymptotics

/-! ### 1. Elementary Exponential Bounds and Left-Tail Quadratic Comparison -/

private lemma two_mul_exp_sub_sub_one_lt_sq {s : ℝ} (hs : s < 0) :
    2 * (Real.exp s - s - 1) < s ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp t - t - 1)
  have hd : ∀ t : ℝ, HasDerivAt h (t + 1 - Real.exp t) t := fun t ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp x - x - 1) (Real.exp t - 1) t :=
      ((Real.hasDerivAt_exp t).sub (hasDerivAt_id' t)).sub_const 1
    exact (hsq.sub hexp).congr_deriv (by ring)
  have hanti : StrictAntiOn h (Iic 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).hasDerivWithinAt)
      (fun t ht ↦ sub_neg.mpr (Real.add_one_lt_exp (interior_Iic.subset ht).ne))
  have h0 : h 0 < h s := hanti hs.le le_rfl hs
  simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero,
    sub_zero, sub_self] at h0
  linarith

private lemma exp_sub_one_sub_le_half_sq {s : ℝ} (hs : s ≤ 0) :
    Real.exp s - 1 - s ≤ s ^ 2 / 2 := by
  rcases hs.eq_or_lt with rfl | hlt
  · simp
  · linarith [two_mul_exp_sub_sub_one_lt_sq hlt]

private lemma exp_mul_sq_lt_two_mul_exp_sub_sub_one {s : ℝ} (hs : s < 0) :
    Real.exp s * s ^ 2 < 2 * (Real.exp s - s - 1) := by
  let p : ℝ → ℝ := fun r ↦ Real.exp r - 1 - r - r ^ 2 / 2
  have hp_d : ∀ r : ℝ, HasDerivAt p (Real.exp r - 1 - r) r := fun r ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r :=
      ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)
    exact ((((Real.hasDerivAt_exp r).sub_const 1).sub (hasDerivAt_id' r)).sub hsq).congr_deriv
      (by ring)
  have hp_mono : StrictMonoOn p (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun r _ ↦ (hp_d r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hp_d r).hasDerivWithinAt)
      (fun r hr ↦ by linarith [Real.add_one_lt_exp (interior_Ici.subset hr).ne'])
  let k : ℝ → ℝ := fun t ↦ Real.exp t - t - 1 - Real.exp t * t ^ 2 / 2
  have hk_d : ∀ t : ℝ, HasDerivAt k (Real.exp t * (1 - t - t ^ 2 / 2) - 1) t := fun t ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    have hmul : HasDerivAt (fun x : ℝ ↦ Real.exp x * x ^ 2 / 2)
        ((Real.exp t * t ^ 2 + Real.exp t * (2 * t)) / 2) t :=
      ((Real.hasDerivAt_exp t).mul hsq).div_const 2
    exact ((((Real.hasDerivAt_exp t).sub (hasDerivAt_id' t)).sub_const 1).sub hmul).congr_deriv
      (by ring)
  have hk_anti : StrictAntiOn k (Iic 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic 0)
      (fun t _ ↦ (hk_d t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hk_d t).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht_neg : t < 0 := interior_Iic.subset ht
        have hp_pos : 0 < p (-t) := by
          simpa [p] using hp_mono le_rfl (neg_pos.mpr ht_neg).le (neg_pos.mpr ht_neg)
        have hlt_exp : 1 - t - t ^ 2 / 2 < Real.exp (-t) := by
          dsimp [p] at hp_pos
          linarith [sq_pos_of_neg ht_neg]
        have hmul := mul_lt_mul_of_pos_left hlt_exp (Real.exp_pos t)
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        linarith)
  have h0 : k 0 < k s := hk_anti hs.le le_rfl hs
  simp only [k, Real.exp_zero, sub_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div] at h0
  linarith

/-- Near $-\infty$, any Higgs-to-magnetic domain wall satisfies the two-sided quadratic comparison
$(1 - \varepsilon) u(x)^2 < 2(e^{u(x)} - u(x) - 1) < u(x)^2$ for every $\varepsilon \in (0, 1)$.
-/
theorem exp_sub_sub_one_bounds_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ x₀ : ℝ, ∀ x < x₀,
      (1 - ε) * (u x) ^ 2 < 2 * (Real.exp (u x) - u x - 1) ∧
      2 * (Real.exp (u x) - u x - 1) < (u x) ^ 2 := by
  have hbot : Tendsto u atBot (𝓝 0) := ((isHiggsToMagneticWall_def β u).mp hu).2.1
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hlog_neg : Real.log (1 - ε) < 0 := Real.log_neg h1mε_pos (by linarith)
  obtain ⟨x₀, hx₀⟩ := eventually_atBot.mp (hbot.eventually (Ioi_mem_nhds hlog_neg))
  refine ⟨x₀, fun x hx ↦ ?_⟩
  have hux_neg : u x < 0 := neg_of_isHiggsToMagneticWall hu x
  have hux_gt : Real.log (1 - ε) < u x := hx₀ x hx.le
  have hexp_gt : 1 - ε < Real.exp (u x) := by
    have h1 := Real.exp_lt_exp.mpr hux_gt
    rwa [Real.exp_log h1mε_pos] at h1
  have hsq_pos : 0 < (u x) ^ 2 := sq_pos_of_neg hux_neg
  exact ⟨(mul_lt_mul_of_pos_right hexp_gt hsq_pos).trans
      (exp_mul_sq_lt_two_mul_exp_sub_sub_one hux_neg),
    two_mul_exp_sub_sub_one_lt_sq hux_neg⟩

/-! ### 2. First-Integral Energy Identity and Logarithmic Ratio Bounds -/

private lemma deriv_sq_eq_domainWallPotential_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) (x : ℝ) :
    (deriv u x) ^ 2 = domainWallPotential β (u x) := by
  have hβ : β < 4 := lt_four_of_isHiggsToMagneticWall hu
  have hnp : ∀ y : ℝ, u y ≤ 0 := nonpos_of_isHiggsToMagneticWall hu
  have hu' := (isHiggsToMagneticWall_def β u).mp hu
  have hE : ∀ y : ℝ,
      (deriv u y) ^ 2 - domainWallPotential β (u y) =
        (deriv u x) ^ 2 - domainWallPotential β (u x) := fun y ↦
    domainWallEnergy_const_of_isDomainWallODE hβ hu'.1 hnp y x
  have hlim_du2 : Tendsto (fun y ↦ (deriv u y) ^ 2) atBot (𝓝 0) := by
    simpa using (tendsto_deriv_atBot_of_isHiggsToMagneticWall hu).pow 2
  have hlim_pot : Tendsto (fun y ↦ domainWallPotential β (u y)) atBot (𝓝 0) := by
    have h1 := (hasDerivAt_domainWallPotential hβ le_rfl).continuousAt.tendsto.comp hu'.2.1
    rwa [domainWallPotential_zero] at h1
  have hlim_sub :
      Tendsto (fun y ↦ (deriv u y) ^ 2 - domainWallPotential β (u y)) atBot (𝓝 0) := by
    simpa using hlim_du2.sub hlim_pot
  have hlim_const : Tendsto (fun y ↦ (deriv u y) ^ 2 - domainWallPotential β (u y)) atBot
      (𝓝 ((deriv u x) ^ 2 - domainWallPotential β (u x))) :=
    tendsto_const_nhds.congr fun y ↦ (hE y).symm
  have h0 := tendsto_nhds_unique hlim_const hlim_sub
  linarith

private lemma continuousOn_domainWallRHS_Iic {β : ℝ} (hβ : β < 4) :
    ContinuousOn (domainWallRHS β) (Iic 0) := fun _ hs ↦
  (hasDerivAt_domainWallRHS (bornInfeldRadical_pos_of_nonpos hβ hs)).continuousAt
    |>.continuousWithinAt

private lemma domainWallRHS_bounds_of_pos_lt_four {β s : ℝ}
    (hβ0 : 0 < β) (hβ4 : β < 4) (hs : s < 0) :
    2 * (Real.exp s - 1) / Real.sqrt (4 - β) < domainWallRHS β s ∧
    domainWallRHS β s < Real.exp s - 1 := by
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hexp_lt : Real.exp s < 1 := Real.exp_lt_one_iff.mpr hs
  have hsub_neg : Real.exp s - 1 < 0 := by linarith
  have hsq_pos : 0 < (Real.exp s - 1) ^ 2 := sq_pos_of_neg hsub_neg
  have hsq_lt : (Real.exp s - 1) ^ 2 < 1 := by nlinarith
  have hrad_gt : (4 - β) / 4 < bornInfeldRadical β s := by
    rw [bornInfeldRadical_apply]
    nlinarith
  have hrad_lt : bornInfeldRadical β s < 1 := by
    rw [bornInfeldRadical_apply]
    nlinarith
  have hsqrt_4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt_gt : Real.sqrt (4 - β) / 2 < Real.sqrt (bornInfeldRadical β s) := by
    have h1 := Real.sqrt_lt_sqrt (by positivity) hrad_gt
    rwa [Real.sqrt_div (by linarith), hsqrt_4] at h1
  have hsqrt_lt : Real.sqrt (bornInfeldRadical β s) < 1 := by
    simpa using Real.sqrt_lt_sqrt (bornInfeldRadical_pos_of_nonpos hβ4 hs.le).le hrad_lt
  have hsqrt_4b_pos : 0 < Real.sqrt (4 - β) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_rad_pos : 0 < Real.sqrt (bornInfeldRadical β s) :=
    Real.sqrt_pos.mpr (bornInfeldRadical_pos_of_nonpos hβ4 hs.le)
  have hinv_gt : 1 < 1 / Real.sqrt (bornInfeldRadical β s) := by
    simpa using one_div_lt_one_div_of_lt hsqrt_rad_pos hsqrt_lt
  have hinv_lt : 1 / Real.sqrt (bornInfeldRadical β s) < 2 / Real.sqrt (4 - β) := by
    have h1 := one_div_lt_one_div_of_lt (by positivity : 0 < Real.sqrt (4 - β) / 2) hsqrt_gt
    rwa [show 1 / (Real.sqrt (4 - β) / 2) = 2 / Real.sqrt (4 - β) by ring] at h1
  rw [domainWallRHS_apply]
  refine ⟨?_, ?_⟩
  · have h1 := mul_lt_mul_of_neg_left hinv_lt hsub_neg
    rw [← div_eq_mul_one_div] at h1
    rwa [show (Real.exp s - 1) * (2 / Real.sqrt (4 - β)) =
      2 * (Real.exp s - 1) / Real.sqrt (4 - β) by ring] at h1
  · have h2 := mul_lt_mul_of_neg_left hinv_gt hsub_neg
    rw [← div_eq_mul_one_div] at h2
    simpa using h2

private lemma domainWallPotential_bounds_of_pos_lt_four {β v : ℝ}
    (hβ0 : 0 < β) (hβ4 : β < 4) (hv : v < 0) :
    2 * (Real.exp v - v - 1) < domainWallPotential β v ∧
    domainWallPotential β v < 4 * (Real.exp v - v - 1) / Real.sqrt (4 - β) := by
  have hpot_eq : domainWallPotential β v = ∫ s in v..0, (-2 * domainWallRHS β s) := by
    rw [domainWallPotential_def, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    congr 1; ext s; ring
  have hbase_eq : ∫ s in v..0, (-2 * (Real.exp s - 1)) = 2 * (Real.exp v - v - 1) := by
    have hd : ∀ s ∈ uIcc v 0,
        HasDerivAt (fun t : ℝ ↦ -2 * (Real.exp t - t)) (-2 * (Real.exp s - 1)) s := fun s _ ↦
      ((Real.hasDerivAt_exp s).sub (hasDerivAt_id' s)).const_mul (-2)
    have hint : IntervalIntegrable (fun s ↦ -2 * (Real.exp s - 1)) volume v 0 :=
      (Continuous.intervalIntegrable (by fun_prop) v 0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [Real.exp_zero, sub_zero]
    ring
  have hup_eq : ∫ s in v..0, (-4 * (Real.exp s - 1) / Real.sqrt (4 - β)) =
      4 * (Real.exp v - v - 1) / Real.sqrt (4 - β) := by
    have hfn : (fun s : ℝ ↦ -4 * (Real.exp s - 1) / Real.sqrt (4 - β)) =
        fun s ↦ (2 / Real.sqrt (4 - β)) * (-2 * (Real.exp s - 1)) := by
      ext s; ring
    rw [hfn, intervalIntegral.integral_const_mul, hbase_eq]
    ring
  have hcont_rhs : ContinuousOn (fun s ↦ -2 * domainWallRHS β s) (Icc v 0) :=
    ((continuousOn_domainWallRHS_Iic hβ4).const_mul (-2)).mono fun _ hs ↦ hs.2
  have hcont_base : ContinuousOn (fun s ↦ -2 * (Real.exp s - 1)) (Icc v 0) :=
    Continuous.continuousOn (by fun_prop)
  have hcont_up : ContinuousOn (fun s ↦ -4 * (Real.exp s - 1) / Real.sqrt (4 - β)) (Icc v 0) :=
    Continuous.continuousOn (by fun_prop)
  have hlo : 0 < ∫ s in v..0, (-2 * domainWallRHS β s - (-2 * (Real.exp s - 1))) := by
    refine intervalIntegral.integral_pos hv (hcont_rhs.sub hcont_base) (fun s hs ↦ ?_)
      ⟨v / 2, ⟨by linarith, by linarith⟩, ?_⟩
    · rcases hs.2.eq_or_lt with rfl | hlt
      · simp
      · linarith [(domainWallRHS_bounds_of_pos_lt_four hβ0 hβ4 hlt).2]
    · linarith [(domainWallRHS_bounds_of_pos_lt_four hβ0 hβ4 (by linarith : v / 2 < 0)).2]
  have hhi : 0 < ∫ s in v..0, (-4 * (Real.exp s - 1) / Real.sqrt (4 - β) -
      (-2 * domainWallRHS β s)) := by
    refine intervalIntegral.integral_pos hv (hcont_up.sub hcont_rhs) (fun s hs ↦ ?_)
      ⟨v / 2, ⟨by linarith, by linarith⟩, ?_⟩
    · rcases hs.2.eq_or_lt with rfl | hlt
      · simp
      · have h_eq : -4 * (Real.exp s - 1) / Real.sqrt (4 - β) =
            -2 * (2 * (Real.exp s - 1) / Real.sqrt (4 - β)) := by ring
        linarith [h_eq, (domainWallRHS_bounds_of_pos_lt_four hβ0 hβ4 hlt).1]
    · have h_eq : -4 * (Real.exp (v / 2) - 1) / Real.sqrt (4 - β) =
          -2 * (2 * (Real.exp (v / 2) - 1) / Real.sqrt (4 - β)) := by ring
      linarith [h_eq, (domainWallRHS_bounds_of_pos_lt_four hβ0 hβ4 (by linarith : v / 2 < 0)).1]
  have hint_rhs : IntervalIntegrable (fun s ↦ -2 * domainWallRHS β s) volume v 0 :=
    hcont_rhs.intervalIntegrable_of_Icc hv.le
  have hint_base : IntervalIntegrable (fun s ↦ -2 * (Real.exp s - 1)) volume v 0 :=
    hcont_base.intervalIntegrable_of_Icc hv.le
  have hint_up : IntervalIntegrable (fun s ↦ -4 * (Real.exp s - 1) / Real.sqrt (4 - β))
      volume v 0 :=
    hcont_up.intervalIntegrable_of_Icc hv.le
  rw [intervalIntegral.integral_sub hint_rhs hint_base, hbase_eq, ← hpot_eq] at hlo
  rw [intervalIntegral.integral_sub hint_up hint_rhs, hup_eq, ← hpot_eq] at hhi
  exact ⟨by linarith, by linarith⟩

/-- Corrected left-tail logarithmic ratio comparison for $0 < \beta < 4$: for every
$\varepsilon \in (0, 1)$, there exists $x_0 \in \mathbb{R}$ such that for all $x < x_0$,
$\frac{1}{\sqrt{1 - \varepsilon}} \ln |u(x) / u(x_0)| < x - x_0
< \frac{(4 - \beta)^{1/4}}{\sqrt{2}} \ln |u(x) / u(x_0)|$. -/
theorem log_ratio_bounds_of_pos_lt_four {β : ℝ} {u : ℝ → ℝ}
    (hβ0 : 0 < β) (hβ4 : β < 4) (hu : IsHiggsToMagneticWall β u)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ x₀ : ℝ, ∀ x < x₀,
      (1 / Real.sqrt (1 - ε)) * Real.log |u x / u x₀| < x - x₀ ∧
      x - x₀ < ((4 - β) ^ (1 / 4 : ℝ) / Real.sqrt 2) * Real.log |u x / u x₀| := by
  obtain ⟨x₁, hx₁⟩ := exp_sub_sub_one_bounds_of_isHiggsToMagneticWall hu hε0 hε1
  let x₀ : ℝ := x₁ - 1
  refine ⟨x₀, fun x hx ↦ ?_⟩
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hsqrt_1mε_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr h1mε_pos
  have hsqrt_2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let q : ℝ := (4 - β) ^ (1 / 4 : ℝ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have hq_sq : q ^ 2 = Real.sqrt (4 - β) := by
    dsimp [q]
    rw [← Real.rpow_natCast ((4 - β) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by linarith),
      Real.sqrt_eq_rpow]
    norm_num
  have hode := ((isHiggsToMagneticWall_def β u).mp hu).1
  rw [isDomainWallODE_def] at hode
  have hratio_bds : ∀ t ≤ x₀,
      Real.sqrt (1 - ε) < deriv u t / u t ∧ deriv u t / u t < Real.sqrt 2 / q := by
    intro t ht
    have htx₁ : t < x₁ := by dsimp [x₀] at ht; linarith
    obtain ⟨hq_lo, hq_hi⟩ := hx₁ t htx₁
    have hut_neg : u t < 0 := neg_of_isHiggsToMagneticWall hu t
    have hdut_neg : deriv u t < 0 := deriv_neg_of_isHiggsToMagneticWall hu t
    obtain ⟨hp_lo, hp_hi⟩ := domainWallPotential_bounds_of_pos_lt_four hβ0 hβ4 hut_neg
    rw [← deriv_sq_eq_domainWallPotential_of_isHiggsToMagneticWall hu t] at hp_lo hp_hi
    have hsqrt_4b_pos : 0 < Real.sqrt (4 - β) := Real.sqrt_pos.mpr (by linarith)
    have hsq_lo : (Real.sqrt (1 - ε) * (-u t)) ^ 2 < (-deriv u t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1mε_pos.le]
      nlinarith
    have hu_pos : 0 < -u t := neg_pos.mpr hut_neg
    have hsq_hi : (-deriv u t) ^ 2 < ((Real.sqrt 2 / q) * (-u t)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, hq_sq]
      have hmul : 4 * (Real.exp (u t) - u t - 1) < 2 * (u t) ^ 2 := by linarith
      have hdiv := div_lt_div_of_pos_right hmul hsqrt_4b_pos
      have h_eq : 2 / Real.sqrt (4 - β) * (-u t) ^ 2 =
          2 * (u t) ^ 2 / Real.sqrt (4 - β) := by ring
      linarith
    have hlo_neg : Real.sqrt (1 - ε) * (-u t) < -deriv u t :=
      lt_of_pow_lt_pow_left₀ 2 (neg_pos.mpr hdut_neg).le hsq_lo
    have hhi_neg : -deriv u t < (Real.sqrt 2 / q) * (-u t) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_hi
    have hdiv_eq : (-deriv u t) / (-u t) = deriv u t / u t := neg_div_neg_eq _ _
    rw [← hdiv_eq]
    exact ⟨(lt_div_iff₀ hu_pos).mpr hlo_neg, (div_lt_iff₀ hu_pos).mpr hhi_neg⟩
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hode t).2.1.continuousAt
  have hcont_du : Continuous (deriv u) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hode t).2.2.continuousAt
  have hcont_ratio : Continuous (fun t ↦ deriv u t / u t) :=
    hcont_du.div hcont_u fun t ↦ (neg_of_isHiggsToMagneticWall hu t).ne
  have hint_ratio : IntervalIntegrable (fun t ↦ deriv u t / u t) volume x x₀ :=
    hcont_ratio.intervalIntegrable x x₀
  have hlog_deriv : ∀ t ∈ uIcc x x₀,
      HasDerivAt (fun s ↦ Real.log (-u s)) (deriv u t / u t) t := fun t _ ↦ by
    have h1 := ((hode t).2.1.neg).log (neg_ne_zero.mpr (neg_of_isHiggsToMagneticWall hu t).ne)
    exact h1.congr_deriv (neg_div_neg_eq _ _)
  have hint_eq : ∫ t in x..x₀, deriv u t / u t = Real.log (-u x₀) - Real.log (-u x) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hint_ratio
  have hlo_int : Real.sqrt (1 - ε) * (x₀ - x) < ∫ t in x..x₀, deriv u t / u t := by
    have hpos := intervalIntegral.integral_pos hx
      ((hcont_ratio.continuousOn).sub continuousOn_const)
      (fun t ht ↦ sub_nonneg.mpr (hratio_bds t ht.2).1.le)
      ⟨x, ⟨le_rfl, hx.le⟩, sub_pos.mpr (hratio_bds x hx.le).1⟩
    simp only [Pi.sub_apply] at hpos
    rw [intervalIntegral.integral_sub hint_ratio (continuous_const.intervalIntegrable x x₀),
      intervalIntegral.integral_const, smul_eq_mul] at hpos
    linarith
  have hhi_int : ∫ t in x..x₀, deriv u t / u t < (Real.sqrt 2 / q) * (x₀ - x) := by
    have hpos := intervalIntegral.integral_pos hx
      (continuousOn_const.sub hcont_ratio.continuousOn)
      (fun t ht ↦ sub_nonneg.mpr (hratio_bds t ht.2).2.le)
      ⟨x, ⟨le_rfl, hx.le⟩, sub_pos.mpr (hratio_bds x hx.le).2⟩
    simp only [Pi.sub_apply] at hpos
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable x x₀) hint_ratio,
      intervalIntegral.integral_const, smul_eq_mul] at hpos
    linarith
  have hlog_ratio : Real.log |u x / u x₀| = -(Real.log (-u x₀) - Real.log (-u x)) := by
    rw [abs_div, abs_of_neg (neg_of_isHiggsToMagneticWall hu x),
      abs_of_neg (neg_of_isHiggsToMagneticWall hu x₀),
      Real.log_div (neg_pos.mpr (neg_of_isHiggsToMagneticWall hu x)).ne'
        (neg_pos.mpr (neg_of_isHiggsToMagneticWall hu x₀)).ne']
    ring
  rw [hint_eq] at hlo_int hhi_int
  have hlog_lt : Real.log |u x / u x₀| < Real.sqrt (1 - ε) * (x - x₀) := by linarith
  have hlog_gt : (Real.sqrt 2 / q) * (x - x₀) < Real.log |u x / u x₀| := by linarith
  refine ⟨?_, ?_⟩
  · have hmul := mul_lt_mul_of_pos_left hlog_lt (one_div_pos.mpr hsqrt_1mε_pos)
    rwa [← mul_assoc, one_div_mul_cancel hsqrt_1mε_pos.ne', one_mul] at hmul
  · have hmul := mul_lt_mul_of_pos_left hlog_gt (div_pos hq_pos hsqrt_2_pos)
    rwa [← mul_assoc, show (q / Real.sqrt 2) * (Real.sqrt 2 / q) = 1 by
      field_simp [hq_pos.ne', hsqrt_2_pos.ne'], one_mul] at hmul

/-! ### 3. Sharp $x \to -\infty$ Exponential Asymptotics -/

private lemma abs_domainWallRHS_sub_le_of_mem_Icc {β : ℝ} (hβ : β < 4) :
    ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-1 : ℝ) 0, |domainWallRHS β s - s| ≤ C * s ^ 2 := by
  let m : ℝ := Real.sqrt (min 1 (1 - β / 4))
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (lt_min zero_lt_one (by linarith))
  refine ⟨1 / (2 * m) + |β| / (4 * m), by positivity, fun s hs ↦ ?_⟩
  set R : ℝ := bornInfeldRadical β s
  have hR_pos : 0 < R := bornInfeldRadical_pos_of_nonpos hβ hs.2
  have hm_le : m ≤ Real.sqrt R := Real.sqrt_le_sqrt (bornInfeldRadical_ge_min hs.2)
  have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hdecomp : domainWallRHS β s - s =
      (Real.exp s - 1 - s) / Real.sqrt R + s * (1 / Real.sqrt R - 1) := by
    rw [domainWallRHS_apply]
    change (Real.exp s - 1) / Real.sqrt R - s = _
    field_simp [hsqrt_pos.ne']
    ring
  have hnum1_nn : 0 ≤ Real.exp s - 1 - s := by linarith [Real.add_one_le_exp s]
  have hnum1_le : Real.exp s - 1 - s ≤ s ^ 2 / 2 := exp_sub_one_sub_le_half_sq hs.2
  have hterm1 : |(Real.exp s - 1 - s) / Real.sqrt R| ≤ (1 / (2 * m)) * s ^ 2 := by
    rw [abs_div, abs_of_nonneg hnum1_nn, abs_of_pos hsqrt_pos]
    calc (Real.exp s - 1 - s) / Real.sqrt R
      _ ≤ (s ^ 2 / 2) / Real.sqrt R := div_le_div_of_nonneg_right hnum1_le hsqrt_pos.le
      _ ≤ (s ^ 2 / 2) / m := div_le_div_of_nonneg_left (by positivity) hm_pos hm_le
      _ = (1 / (2 * m)) * s ^ 2 := by ring
  have hinv_id : 1 / Real.sqrt R - 1 = (1 - R) / (Real.sqrt R * (1 + Real.sqrt R)) := by
    have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
    field_simp [hsqrt_pos.ne', (by linarith : 1 + Real.sqrt R ≠ 0)]
    linarith [hsq]
  have h1mR : 1 - R = (β / 4) * (Real.exp s - 1) ^ 2 := by
    dsimp [R]
    rw [bornInfeldRadical_apply]
    ring
  have hexp_sq_le : (Real.exp s - 1) ^ 2 ≤ s ^ 2 := by
    have hlo : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
    have hhi : Real.exp s - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.mpr hs.2]
    nlinarith
  have hdenom_ge : m ≤ Real.sqrt R * (1 + Real.sqrt R) := by
    have h1 : m * 1 ≤ Real.sqrt R * (1 + Real.sqrt R) :=
      mul_le_mul hm_le (by linarith) zero_le_one hsqrt_pos.le
    simpa using h1
  have hinv_le : |1 / Real.sqrt R - 1| ≤ (|β| / (4 * m)) * s ^ 2 := by
    rw [hinv_id, abs_div, h1mR, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (sq_nonneg (Real.exp s - 1)),
      abs_of_pos (by positivity : 0 < Real.sqrt R * (1 + Real.sqrt R))]
    calc (|β| / 4 * (Real.exp s - 1) ^ 2) / (Real.sqrt R * (1 + Real.sqrt R))
      _ ≤ (|β| / 4 * s ^ 2) / (Real.sqrt R * (1 + Real.sqrt R)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_sq_le (by positivity)) (by positivity)
      _ ≤ (|β| / 4 * s ^ 2) / m := div_le_div_of_nonneg_left (by positivity) hm_pos hdenom_ge
      _ = (|β| / (4 * m)) * s ^ 2 := by ring
  have habs_s_le : |s| ≤ 1 := abs_le.mpr ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hterm2 : |s * (1 / Real.sqrt R - 1)| ≤ (|β| / (4 * m)) * s ^ 2 := by
    rw [abs_mul]
    calc |s| * |1 / Real.sqrt R - 1|
      _ ≤ 1 * ((|β| / (4 * m)) * s ^ 2) :=
          mul_le_mul habs_s_le hinv_le (abs_nonneg _) zero_le_one
      _ = (|β| / (4 * m)) * s ^ 2 := one_mul _
  rw [hdecomp]
  calc |(Real.exp s - 1 - s) / Real.sqrt R + s * (1 / Real.sqrt R - 1)|
    _ ≤ |(Real.exp s - 1 - s) / Real.sqrt R| + |s * (1 / Real.sqrt R - 1)| := abs_add_le _ _
    _ ≤ (1 / (2 * m)) * s ^ 2 + (|β| / (4 * m)) * s ^ 2 := add_le_add hterm1 hterm2
    _ = (1 / (2 * m) + |β| / (4 * m)) * s ^ 2 := by ring

private lemma abs_domainWallPotential_sub_sq_le_of_mem_Icc {β : ℝ} (hβ : β < 4) :
    ∃ C₁ ≥ (0 : ℝ), ∀ v ∈ Icc (-1 : ℝ) 0,
      |domainWallPotential β v - v ^ 2| ≤ C₁ * |v| ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := abs_domainWallRHS_sub_le_of_mem_Icc hβ
  refine ⟨2 * C / 3, by positivity, fun v hv ↦ ?_⟩
  have hv_sq : ∫ s in (0 : ℝ)..v, 2 * s = v ^ 2 := by
    have hd : ∀ s ∈ uIcc 0 v, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := fun s _ ↦
      (hasDerivAt_pow 2 s).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 v)]
    simp
  have hcont_rhs : ContinuousOn (fun s ↦ 2 * domainWallRHS β s) (Icc v 0) :=
    ((continuousOn_domainWallRHS_Iic hβ).const_mul 2).mono fun _ hs ↦ hs.2
  have hint_rhs : IntervalIntegrable (fun s ↦ 2 * domainWallRHS β s) volume 0 v :=
    (hcont_rhs.intervalIntegrable_of_Icc hv.2).symm
  have hint_lin : IntervalIntegrable (fun s : ℝ ↦ 2 * s) volume 0 v :=
    Continuous.intervalIntegrable (by fun_prop) 0 v
  have hdiff_eq : domainWallPotential β v - v ^ 2 =
      - ∫ s in v..0, 2 * (domainWallRHS β s - s) := by
    rw [domainWallPotential_def, ← hv_sq, ← intervalIntegral.integral_sub hint_rhs hint_lin,
      intervalIntegral.integral_symm]
    exact neg_inj.mpr (intervalIntegral.integral_congr fun s _ ↦ by ring)
  have hnorm_le : |domainWallPotential β v - v ^ 2| ≤
      ∫ s in v..0, ‖2 * (domainWallRHS β s - s)‖ := by
    rw [hdiff_eq, abs_neg, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_integral_norm hv.2
  have hcont_sub : ContinuousOn (fun s ↦ 2 * (domainWallRHS β s - s)) (Icc v 0) :=
    continuousOn_const.mul
      (((continuousOn_domainWallRHS_Iic hβ).mono fun (_ : ℝ) (hs : _ ∈ Icc v 0) ↦ hs.2).sub
        continuousOn_id)
  have hint_norm : IntervalIntegrable (fun s ↦ ‖2 * (domainWallRHS β s - s)‖) volume v 0 :=
    hcont_sub.norm.intervalIntegrable_of_Icc hv.2
  have hint_maj : IntervalIntegrable (fun s : ℝ ↦ 2 * C * s ^ 2) volume v 0 :=
    Continuous.intervalIntegrable (by fun_prop) v 0
  have hmono : ∫ s in v..0, ‖2 * (domainWallRHS β s - s)‖ ≤ ∫ s in v..0, 2 * C * s ^ 2 := by
    refine intervalIntegral.integral_mono_on hv.2 hint_norm hint_maj fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    have hCs := hC s ⟨hv.1.trans hs.1, hs.2⟩
    linarith
  have hcube : ∫ s in v..0, 2 * C * s ^ 2 = (2 * C / 3) * |v| ^ 3 := by
    have hd : ∀ s ∈ uIcc v 0, HasDerivAt (fun t : ℝ ↦ (2 * C / 3) * t ^ 3) (2 * C * s ^ 2) s :=
      fun s _ ↦ ((hasDerivAt_pow 3 s).const_mul (2 * C / 3)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_maj, abs_of_nonpos hv.2]
    ring
  exact hnorm_le.trans (hmono.trans_eq hcube)

private lemma exists_log_sub_id_and_ratio_tendsto_atBot {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) :
    (∃ L : ℝ, Tendsto (fun x ↦ Real.log (-u x) - x) atBot (𝓝 L)) ∧
    Tendsto (fun x ↦ deriv u x / u x) atBot (𝓝 1) := by
  have hβ : β < 4 := lt_four_of_isHiggsToMagneticWall hu
  have huneg := neg_of_isHiggsToMagneticWall hu
  have hdu_neg := deriv_neg_of_isHiggsToMagneticWall hu
  have hu' := (isHiggsToMagneticWall_def β u).mp hu
  have hode := hu'.1
  rw [isDomainWallODE_def] at hode
  obtain ⟨C₁, hC₁0, hC₁⟩ := abs_domainWallPotential_sub_sq_le_of_mem_Icc hβ
  let δ₀ : ℝ := min 1 (1 / (2 * (C₁ + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
  have hC₁δ : C₁ * δ₀ ≤ 1 / 2 := by
    have h1 : C₁ * δ₀ ≤ C₁ * (1 / (2 * (C₁ + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁0
    have h2 : C₁ * (1 / (2 * (C₁ + 1))) ≤ (C₁ + 1) * (1 / (2 * (C₁ + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (C₁ + 1) * (1 / (2 * (C₁ + 1))) = 1 / 2 := by
      field_simp [(by linarith : C₁ + 1 ≠ 0)]
    linarith
  obtain ⟨x₀, hx₀⟩ :=
    eventually_atBot.mp (hu'.2.1.eventually (Ioi_mem_nhds (neg_neg_of_pos hδ₀_pos)))
  have h_err : ∀ x ≤ x₀,
      1 / 2 ≤ deriv u x / u x ∧ |deriv u x / u x - 1| ≤ C₁ * (-u x) := by
    intro x hx
    have hux_neg : u x < 0 := huneg x
    have hdux_neg : deriv u x < 0 := hdu_neg x
    have hux_mem : u x ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hx₀ x hx], hux_neg.le⟩
    have hux_abs : -u x ≤ δ₀ := by linarith [hx₀ x hx]
    have hpot := hC₁ (u x) hux_mem
    rw [← deriv_sq_eq_domainWallPotential_of_isHiggsToMagneticWall hu x,
      abs_of_neg hux_neg] at hpot
    have hC₁u : C₁ * (-u x) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hux_abs hC₁0).trans hC₁δ
    have hsq_ge : (-u x / 2) ^ 2 ≤ (-deriv u x) ^ 2 := by
      have h1 : (1 - C₁ * (-u x)) * (u x) ^ 2 ≤ (deriv u x) ^ 2 := by
        linarith [(abs_le.mp hpot).1, show C₁ * (-u x) ^ 3 = (C₁ * (-u x)) * (u x) ^ 2 by ring]
      have h2 : (1 / 4 : ℝ) * (u x) ^ 2 ≤ (1 - C₁ * (-u x)) * (u x) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      nlinarith
    have hneg_ge : -u x / 2 ≤ -deriv u x := by
      have h1 := sq_le_sq.mp hsq_ge
      rwa [abs_of_pos (by linarith : 0 < -u x / 2), abs_of_pos (neg_pos.mpr hdux_neg)] at h1
    have hratio_ge : 1 / 2 ≤ deriv u x / u x := by
      rw [← neg_div_neg_eq (deriv u x) (u x), le_div_iff₀ (neg_pos.mpr hux_neg)]
      linarith
    have hsq_ratio : |(deriv u x / u x) ^ 2 - 1| ≤ C₁ * (-u x) := by
      have heq : (deriv u x / u x) ^ 2 - 1 =
          ((deriv u x) ^ 2 - (u x) ^ 2) / (u x) ^ 2 := by
        field_simp [hux_neg.ne]
      rw [heq, abs_div, abs_of_pos (sq_pos_of_neg hux_neg)]
      calc |(deriv u x) ^ 2 - (u x) ^ 2| / (u x) ^ 2
        _ ≤ (C₁ * (-u x) ^ 3) / (u x) ^ 2 :=
            div_le_div_of_nonneg_right hpot (sq_nonneg _)
        _ = C₁ * (-u x) := by field_simp [hux_neg.ne]
    have hratio_le : |deriv u x / u x - 1| ≤ C₁ * (-u x) := by
      have hsum_pos : 1 ≤ deriv u x / u x + 1 := by linarith
      have hid : deriv u x / u x - 1 =
          ((deriv u x / u x) ^ 2 - 1) / (deriv u x / u x + 1) := by
        field_simp [(by linarith : deriv u x / u x + 1 ≠ 0)]
        ring
      rw [hid, abs_div, abs_of_pos (by linarith : 0 < deriv u x / u x + 1)]
      exact (div_le_self (abs_nonneg _) hsum_pos).trans hsq_ratio
    exact ⟨hratio_ge, hratio_le⟩
  have hratio_tend : Tendsto (fun x ↦ deriv u x / u x) atBot (𝓝 1) := by
    have hsub0 : Tendsto (fun x ↦ deriv u x / u x - 1) atBot (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hu'.2.1.neg.const_mul C₁)
      filter_upwards [eventually_le_atBot x₀] with x hx
      rw [Real.norm_eq_abs]
      linarith [(h_err x hx).2]
    simpa using hsub0.add (tendsto_const_nhds (x := (1 : ℝ)))
  let f : ℝ → ℝ := fun x ↦ Real.log (-u x) - x
  let f' : ℝ → ℝ := fun x ↦ deriv u x / u x - 1
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have hlog := ((hode x).2.1.neg).log (neg_ne_zero.mpr (huneg x).ne)
    exact (hlog.congr_deriv (neg_div_neg_eq _ _)).sub (hasDerivAt_id' x)
  let ψ : ℝ → ℝ := fun x ↦ Real.log (-u x) - (1 / 2 : ℝ) * x
  have hψ_mono : MonotoneOn ψ (Iic x₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic x₀)
      (fun x _ ↦ (((((hode x).2.1.neg).log (neg_ne_zero.mpr (huneg x).ne)).sub
        ((hasDerivAt_id' x).const_mul (1 / 2 : ℝ))).continuousAt.continuousWithinAt))
      (fun x _ ↦ (((((hode x).2.1.neg).log (neg_ne_zero.mpr (huneg x).ne)).congr_deriv
        (neg_div_neg_eq _ _)).sub (((hasDerivAt_id' x).const_mul (1 / 2 : ℝ)).congr_deriv
        (mul_one _))).hasDerivWithinAt)
      (fun x hx ↦ by linarith [(h_err x (interior_Iic.subset hx).le).1])
  let M : ℝ := (-u x₀) * Real.exp (-x₀ / 2)
  have hu_exp_le : ∀ x ∈ Iic x₀, -u x ≤ M * Real.exp ((1 / 2 : ℝ) * x) := fun x hx ↦ by
    have hψ_le : ψ x ≤ ψ x₀ := hψ_mono hx le_rfl hx
    have hlog_le : Real.log (-u x) ≤ Real.log (-u x₀) + (1 / 2 : ℝ) * (x - x₀) := by
      dsimp [ψ] at hψ_le; linarith
    have hexp_le := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (neg_pos.mpr (huneg x)), Real.exp_add,
      Real.exp_log (neg_pos.mpr (huneg x₀))] at hexp_le
    calc -u x
      _ ≤ (-u x₀) * Real.exp ((1 / 2 : ℝ) * (x - x₀)) := hexp_le
      _ = M * Real.exp ((1 / 2 : ℝ) * x) := by
          dsimp [M]
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hode x).2.1.continuousAt
  have hcont_du : Continuous (deriv u) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hode x).2.2.continuousAt
  have hcont_f' : Continuous f' :=
    (hcont_du.div hcont_u fun x ↦ (huneg x).ne).sub continuous_const
  have hf'_int : IntegrableOn f' (Iic x₀) := by
    refine Integrable.mono'
      ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) x₀).const_mul (C₁ * M))
      hcont_f'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Real.norm_eq_abs]
    calc |f' x|
      _ ≤ C₁ * (-u x) := (h_err x hx).2
      _ ≤ C₁ * (M * Real.exp ((1 / 2 : ℝ) * x)) := mul_le_mul_of_nonneg_left (hu_exp_le x hx) hC₁0
      _ = (C₁ * M) * Real.exp ((1 / 2 : ℝ) * x) := by ring
  exact ⟨⟨limUnder atBot f,
    MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic
      (fun x _ ↦ hf_deriv x) hf'_int⟩, hratio_tend⟩

/-- Exact exponential tail limit at $-\infty$: for every Higgs-to-magnetic domain wall $u$,
there exists $c > 0$ such that $u(x) / e^x \to -c$ and $u'(x) / e^x \to -c$ as $x \to -\infty$. -/
theorem tendsto_div_exp_atBot_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun x ↦ u x / Real.exp x) atBot (𝓝 (-c)) ∧
      Tendsto (fun x ↦ deriv u x / Real.exp x) atBot (𝓝 (-c)) := by
  have huneg := neg_of_isHiggsToMagneticWall hu
  obtain ⟨⟨L, hL⟩, hratio⟩ := exists_log_sub_id_and_ratio_tendsto_atBot hu
  have hu_lim : Tendsto (fun x ↦ u x / Real.exp x) atBot (𝓝 (-Real.exp L)) := by
    have hexp_lim : Tendsto (fun x ↦ Real.exp (Real.log (-u x) - x)) atBot (𝓝 (Real.exp L)) :=
      (Real.continuous_exp.tendsto L).comp hL
    have hu_neg_lim : Tendsto (fun x ↦ -(u x / Real.exp x)) atBot (𝓝 (Real.exp L)) := by
      refine hexp_lim.congr fun x ↦ ?_
      rw [Real.exp_sub, Real.exp_log (neg_pos.mpr (huneg x)), neg_div]
    simpa using hu_neg_lim.neg
  refine ⟨Real.exp L, Real.exp_pos L, hu_lim, ?_⟩
  have hprod := hratio.mul hu_lim
  rw [one_mul] at hprod
  refine hprod.congr fun x ↦ ?_
  field_simp [(huneg x).ne]

/-- Sharp exponential decay as $x \to -\infty$: for every Higgs-to-magnetic domain wall $u$,
both $u$ and $u'$ satisfy $O(e^{-|x|})$ as $x \to -\infty$. -/
theorem isBigO_exp_neg_abs_atBot_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) :
    u =O[atBot] (fun x : ℝ ↦ Real.exp (-|x|)) ∧
    deriv u =O[atBot] (fun x : ℝ ↦ Real.exp (-|x|)) := by
  obtain ⟨c, _, hu_exp, hdu_exp⟩ := tendsto_div_exp_atBot_of_isHiggsToMagneticWall hu
  have hexp_eq : ∀ᶠ x : ℝ in atBot, Real.exp (-|x|) = Real.exp x := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    rw [abs_of_nonpos hx, neg_neg]
  have hu_O : u =O[atBot] (fun x : ℝ ↦ Real.exp (-|x|)) := by
    refine Asymptotics.isBigO_of_div_tendsto_nhds
      (Filter.Eventually.of_forall fun x h ↦ absurd h (Real.exp_pos _).ne') (-c) ?_
    refine hu_exp.congr' ?_
    filter_upwards [hexp_eq] with x hx
    simp [hx]
  have hdu_O : deriv u =O[atBot] (fun x : ℝ ↦ Real.exp (-|x|)) := by
    refine Asymptotics.isBigO_of_div_tendsto_nhds
      (Filter.Eventually.of_forall fun x h ↦ absurd h (Real.exp_pos _).ne') (-c) ?_
    refine hdu_exp.congr' ?_
    filter_upwards [hexp_eq] with x hx
    simp [hx]
  exact ⟨hu_O, hdu_O⟩

private lemma domainWallPotential_lt_sq_of_three {v : ℝ} (hv0 : -1 / 4 < v) (hv1 : v < 0) :
    domainWallPotential 3 v < v ^ 2 := by
  let p : ℝ → ℝ := fun s ↦ Real.exp s - 1 - s - s ^ 2 / 2
  have hp_d : ∀ s : ℝ, HasDerivAt p (Real.exp s - 1 - s) s := fun s ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s :=
      ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
    exact ((((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id' s)).sub hsq).congr_deriv
      (by ring)
  have hp_mono : StrictMonoOn p (Iic 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic 0)
      (fun s _ ↦ (hp_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hp_d s).hasDerivWithinAt)
      (fun s hs ↦ by linarith [Real.add_one_lt_exp (interior_Iic.subset hs).ne])
  let q : ℝ → ℝ := fun s ↦ Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6)
  have hq_d : ∀ s : ℝ, HasDerivAt q (p s) s := fun s ↦ by
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s :=
      ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (s ^ 2 / 2) s :=
      ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by ring)
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 2 + x ^ 3 / 6)
        (1 + s + s ^ 2 / 2) s := by
      have h03 := (((hasDerivAt_id' s).const_add (1 : ℝ)).add h2).add h3
      refine h03.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)
      simp only [Pi.add_apply]
    exact ((Real.hasDerivAt_exp s).sub hpoly).congr_deriv (by dsimp [p]; ring)
  have hq_anti : StrictAntiOn q (Iic 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic 0)
      (fun s _ ↦ (hq_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hq_d s).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs0 : s < 0 := interior_Iic.subset hs
        simpa [p] using hp_mono hs0.le le_rfl hs0)
  have hrhs_gt : ∀ s ∈ Ioo (-1 / 4 : ℝ) 0, s < domainWallRHS 3 s := fun s hs ↦ by
    have hqs : 0 < q s := by simpa [q] using hq_anti hs.2.le le_rfl hs.2
    have hexp_gt : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 < Real.exp s := by dsimp [q] at hqs; linarith
    have hexp_lt : Real.exp s < 1 := Real.exp_lt_one_iff.mpr hs.2
    have hsub_le : 1 - Real.exp s ≤ -s := by linarith [Real.add_one_le_exp s]
    have hsq_le : (Real.exp s - 1) ^ 2 ≤ s ^ 2 := by nlinarith
    have hrad_pos : 0 < bornInfeldRadical 3 s :=
      bornInfeldRadical_pos_of_nonpos (by norm_num) hs.2.le
    have hrad_le1 : bornInfeldRadical 3 s ≤ 1 := by
      rw [bornInfeldRadical_apply]; nlinarith [sq_nonneg (Real.exp s - 1)]
    have hrad_le_sqrt : bornInfeldRadical 3 s ≤ Real.sqrt (bornInfeldRadical 3 s) :=
      Real.le_sqrt_of_sq_le (by nlinarith [hrad_pos.le])
    have hssq : s ^ 2 < (-1 / 4 : ℝ) * s := by nlinarith [hs.1, hs.2]
    have hrad_gt_lin : 1 + (3 / 16 : ℝ) * s < bornInfeldRadical 3 s := by
      rw [bornInfeldRadical_apply]; linarith
    have hlin_cmp : 1 + s / 2 + s ^ 2 / 6 < 1 + (3 / 16 : ℝ) * s := by linarith [hs.2]
    have hnum_lt : 1 - Real.exp s < (-s) * Real.sqrt (bornInfeldRadical 3 s) := by
      calc 1 - Real.exp s
        _ < -s * (1 + s / 2 + s ^ 2 / 6) := by linarith
        _ < -s * (1 + (3 / 16 : ℝ) * s) := mul_lt_mul_of_pos_left hlin_cmp (by linarith [hs.2])
        _ < -s * Real.sqrt (bornInfeldRadical 3 s) :=
            mul_lt_mul_of_pos_left (hrad_gt_lin.trans_le hrad_le_sqrt) (by linarith [hs.2])
    have hdiv := (div_lt_iff₀ (Real.sqrt_pos.mpr hrad_pos)).mpr hnum_lt
    rw [domainWallRHS_apply]
    linarith [show (Real.exp s - 1) / Real.sqrt (bornInfeldRadical 3 s) =
      -((1 - Real.exp s) / Real.sqrt (bornInfeldRadical 3 s)) by ring]
  have hpot_eq : domainWallPotential 3 v = ∫ s in v..0, (-2 * domainWallRHS 3 s) := by
    rw [domainWallPotential_def, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    congr 1; ext s; ring
  have hsq_eq : ∫ s in v..0, (-2 * s) = v ^ 2 := by
    have hd : ∀ s ∈ uIcc v 0, HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-2 * s) s := fun s _ ↦
      (hasDerivAt_pow 2 s).neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) v 0)]
    simp
  have hcont_rhs : ContinuousOn (fun s ↦ -2 * domainWallRHS 3 s) (Icc v 0) :=
    ((continuousOn_domainWallRHS_Iic (by norm_num)).const_mul (-2)).mono fun _ hs ↦ hs.2
  have hcont_lin : ContinuousOn (fun s : ℝ ↦ -2 * s) (Icc v 0) :=
    Continuous.continuousOn (by fun_prop)
  have hpos := intervalIntegral.integral_pos hv1 (hcont_lin.sub hcont_rhs) (fun s hs ↦ by
      simp only [Pi.sub_apply]
      rcases hs.2.eq_or_lt with rfl | hlt
      · simp
      · have hs_ioo : s ∈ Ioo (-1 / 4 : ℝ) 0 := ⟨hv0.trans hs.1, hlt⟩
        linarith [hrhs_gt s hs_ioo])
    ⟨v / 2, ⟨by linarith, by linarith⟩, by
      simp only [Pi.sub_apply]
      have hv2_ioo : v / 2 ∈ Ioo (-1 / 4 : ℝ) 0 := ⟨by linarith, by linarith⟩
      linarith [hrhs_gt (v / 2) hv2_ioo]⟩
  simp only [Pi.sub_apply] at hpos
  rw [intervalIntegral.integral_sub (hcont_lin.intervalIntegrable_of_Icc hv1.le)
    (hcont_rhs.intervalIntegrable_of_Icc hv1.le), hsq_eq, ← hpot_eq] at hpos
  linarith

/-- **Counterexample to the literal text of equation (2.16)**: because `main.tex` prints
$\mathrm{e}^{u(x)-u(x)-1} = e^{-1}$, for any admissible $\beta < 4$, any $\varepsilon$, and a
Higgs-to-magnetic domain wall $u$, the upper inequality $2 e^{u(x) - u(x) - 1} < u(x)^2$ fails for
all sufficiently negative $x$. -/
theorem errata_ineq_2_16_literal_fails {β : ℝ} (hβ : IsAdmissibleBornParam β) (ε : ℝ) :
    ∃ u : ℝ → ℝ, IsHiggsToMagneticWall β u ∧
      ∃ x₀ : ℝ, ∀ x < x₀,
        ¬ ((1 - ε) * (u x) ^ 2 < 2 * Real.exp (u x - u x - 1) ∧
          2 * Real.exp (u x - u x - 1) < (u x) ^ 2) := by
  obtain ⟨u, hu⟩ := exists_isHiggsToMagneticWall ((isAdmissibleBornParam_iff).mp hβ)
  have hbot : Tendsto u atBot (𝓝 0) := ((isHiggsToMagneticWall_def β u).mp hu).2.1
  have hsq_tend : Tendsto (fun x ↦ (u x) ^ 2) atBot (𝓝 0) := by
    simpa using hbot.pow 2
  have hpos : 0 < 2 * Real.exp (-1 : ℝ) := by positivity
  obtain ⟨x₀, hx₀⟩ := eventually_atBot.mp (hsq_tend.eventually (Iio_mem_nhds hpos))
  refine ⟨u, hu, x₀, fun x hx ⟨_, hlt⟩ ↦ ?_⟩
  have hlt' := hx₀ x hx.le
  rw [show u x - u x - 1 = (-1 : ℝ) by ring] at hlt
  linarith

/-- **Counterexample to equation (2.17)**: at $\beta = 3 \in (0, 4)$ and $\varepsilon = 1/4$,
for every Higgs-to-magnetic domain wall $u$, every threshold $x_0$ satisfying
$e^{u(x)} > 1 - \varepsilon$ for $x < x_0$, and every $x < x_0$, the printed double inequality
$\frac{(4 - \beta)^{1/4}}{\sqrt{2(1 - \varepsilon)}} \ln |u(x)/u(x_0)| < x - x_0
< \ln |u(x)/u(x_0)|$ fails because the printed lower bound strictly exceeds the printed upper
bound. Moreover, the printed lower bound itself fails at all sufficiently negative
$x < x_0$. -/
theorem errata_ineq_2_17_fails_for_three :
    IsAdmissibleBornParam 3 ∧ (0 : ℝ) < 3 ∧ (3 : ℝ) < 4 ∧
    ∃ u : ℝ → ℝ, IsHiggsToMagneticWall 3 u ∧
      (∀ x₀ : ℝ, (∀ x < x₀, 1 - (1 / 4 : ℝ) < Real.exp (u x)) →
        ∀ x < x₀,
          ¬ (((4 - (3 : ℝ)) ^ (1 / 4 : ℝ) / Real.sqrt (2 * (1 - (1 / 4 : ℝ)))) *
              Real.log |u x / u x₀| < x - x₀ ∧
            x - x₀ < Real.log |u x / u x₀|)) ∧
      (∃ x₀ : ℝ, (∀ x < x₀, 1 - (1 / 4 : ℝ) < Real.exp (u x)) ∧
        ∀ x < x₀,
          ¬ (((4 - (3 : ℝ)) ^ (1 / 4 : ℝ) / Real.sqrt (2 * (1 - (1 / 4 : ℝ)))) *
              Real.log |u x / u x₀| < x - x₀)) := by
  have hβ_adm : IsAdmissibleBornParam 3 := (isAdmissibleBornParam_iff).mpr (by norm_num)
  obtain ⟨u, hu⟩ := exists_isHiggsToMagneticWall (by norm_num : (3 : ℝ) < 4)
  have hcoef : (4 - (3 : ℝ)) ^ (1 / 4 : ℝ) / Real.sqrt (2 * (1 - (1 / 4 : ℝ))) < 1 := by
    rw [show (4 - (3 : ℝ)) = 1 by norm_num, Real.one_rpow]
    have hsqrt_gt : 1 < Real.sqrt (2 * (1 - (1 / 4 : ℝ))) := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    exact (div_lt_one (zero_lt_one.trans hsqrt_gt)).mpr hsqrt_gt
  have hlog_neg : ∀ {x₀ x : ℝ}, x < x₀ → Real.log |u x / u x₀| < 0 := fun {x₀ x} hx ↦ by
    have huneg := neg_of_isHiggsToMagneticWall hu
    have hanti : StrictAnti u := strictAnti_of_deriv_neg (deriv_neg_of_isHiggsToMagneticWall hu)
    have hlt_u : u x₀ < u x := hanti hx
    have hpos_div : 0 < (-u x) / (-u x₀) :=
      div_pos (neg_pos.mpr (huneg x)) (neg_pos.mpr (huneg x₀))
    have hlt_one : (-u x) / (-u x₀) < 1 := (div_lt_one (neg_pos.mpr (huneg x₀))).mpr (by linarith)
    have habs_eq : |u x / u x₀| = (-u x) / (-u x₀) := by
      rw [abs_div, abs_of_neg (huneg x), abs_of_neg (huneg x₀)]
    rw [habs_eq]
    exact Real.log_neg hpos_div hlt_one
  refine ⟨hβ_adm, by norm_num, by norm_num, u, hu, ?_, ?_⟩
  · intro x₀ _ x hx ⟨hlo, hhi⟩
    have hln := hlog_neg hx
    have hcmp : Real.log |u x / u x₀| <
        ((4 - (3 : ℝ)) ^ (1 / 4 : ℝ) / Real.sqrt (2 * (1 - (1 / 4 : ℝ)))) *
          Real.log |u x / u x₀| := by
      nlinarith
    linarith
  · have hbot : Tendsto u atBot (𝓝 0) := ((isHiggsToMagneticWall_def 3 u).mp hu).2.1
    have hthr : max (-1 / 4 : ℝ) (Real.log (1 - (1 / 4 : ℝ))) < 0 :=
      max_lt (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
    obtain ⟨x₀, hx₀⟩ := eventually_atBot.mp (hbot.eventually (Ioi_mem_nhds hthr))
    have hexp_ok : ∀ x < x₀, 1 - (1 / 4 : ℝ) < Real.exp (u x) := fun x hx ↦ by
      have hgt : Real.log (1 - (1 / 4 : ℝ)) < u x := (le_max_right _ _).trans_lt (hx₀ x hx.le)
      have h1 := Real.exp_lt_exp.mpr hgt
      rwa [Real.exp_log (by norm_num)] at h1
    refine ⟨x₀, hexp_ok, fun x hx hlo ↦ ?_⟩
    have huneg := neg_of_isHiggsToMagneticWall hu
    have hode := ((isHiggsToMagneticWall_def 3 u).mp hu).1
    rw [isDomainWallODE_def] at hode
    have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hode t).2.1.continuousAt
    have hcont_du : Continuous (deriv u) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hode t).2.2.continuousAt
    have hcont_ratio : Continuous (fun t ↦ deriv u t / u t) :=
      hcont_du.div hcont_u fun t ↦ (huneg t).ne
    have hlog_deriv : ∀ t ∈ uIcc x x₀,
        HasDerivAt (fun s ↦ Real.log (-u s)) (deriv u t / u t) t := fun t _ ↦
      (((hode t).2.1.neg).log (neg_ne_zero.mpr (huneg t).ne)).congr_deriv (neg_div_neg_eq _ _)
    have hint_eq : ∫ t in x..x₀, deriv u t / u t = Real.log (-u x₀) - Real.log (-u x) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv
        (hcont_ratio.intervalIntegrable x x₀)
    have hratio_lt : ∀ t ∈ Icc x x₀, deriv u t / u t < 1 := fun t ht ↦ by
      have hut_gt : (-1 / 4 : ℝ) < u t := (le_max_left _ _).trans_lt (hx₀ t ht.2)
      have hut_neg : u t < 0 := huneg t
      have hpot := domainWallPotential_lt_sq_of_three hut_gt hut_neg
      rw [← deriv_sq_eq_domainWallPotential_of_isHiggsToMagneticWall hu t] at hpot
      have hsq_lt : (-deriv u t) ^ 2 < (-u t) ^ 2 := by linarith
      have hneg_lt : -deriv u t < -u t :=
        lt_of_pow_lt_pow_left₀ 2 (neg_pos.mpr hut_neg).le hsq_lt
      rw [← neg_div_neg_eq (deriv u t) (u t), div_lt_one (neg_pos.mpr hut_neg)]
      exact hneg_lt
    have hint_lt : ∫ t in x..x₀, deriv u t / u t < x₀ - x := by
      have hpos := intervalIntegral.integral_pos hx
        (continuousOn_const.sub hcont_ratio.continuousOn)
        (fun t ht ↦ sub_nonneg.mpr (hratio_lt t (Ioc_subset_Icc_self ht)).le)
        ⟨x, ⟨le_rfl, hx.le⟩, sub_pos.mpr (hratio_lt x ⟨le_rfl, hx.le⟩)⟩
      simp only [Pi.sub_apply] at hpos
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable x x₀)
        (hcont_ratio.intervalIntegrable x x₀),
        intervalIntegral.integral_const, smul_eq_mul] at hpos
      linarith
    have hlog_ratio : Real.log |u x / u x₀| = -(Real.log (-u x₀) - Real.log (-u x)) := by
      rw [abs_div, abs_of_neg (huneg x), abs_of_neg (huneg x₀),
        Real.log_div (neg_pos.mpr (huneg x)).ne' (neg_pos.mpr (huneg x₀)).ne']
      ring
    have hx_lt_log : x - x₀ < Real.log |u x / u x₀| := by
      linarith [hint_eq, hint_lt, hlog_ratio]
    have hln := hlog_neg hx
    have hcmp : Real.log |u x / u x₀| <
        ((4 - (3 : ℝ)) ^ (1 / 4 : ℝ) / Real.sqrt (2 * (1 - (1 / 4 : ℝ)))) *
          Real.log |u x / u x₀| := by
      nlinarith
    linarith

end Papers.arxiv_2307_06539
