module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bialas, Zdzislaw Burda, Desmond A.
   Johnston, "R\'enyi Entropy of Zeta-Urns", arXiv:2307.14472 (v1),
   https://arxiv.org/abs/2307.14472, DOI: https://doi.org/10.1103/PhysRevE.108.064108. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2307_14472.ThermoPotential

import PaperLib.Analysis.SpecialFunctions.PolylogIntegerSingularity
import PaperLib.Analysis.SpecialFunctions.PolylogSingularity
import PaperLib.Analysis.SpecialFunctions.RealPolylog
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Critical Singularities of `φ(β, r)` Across `β ∈ (2, 3)`, `β = 3`, and `β > 3`

Formalizes the critical-point radial singularity analysis of `thermoPotential β r` (`φ(β, r)`) as
`r → critR β⁺` from *R\'enyi Entropy of Zeta-Urns* (`arXiv:2307.14472v1`, Section 3 and Appendix):

* Higher radial derivatives `∂_α^2 rMap(β, α)` and `∂_r^3 φ(β, r)` in the fluid phase.
* Regime `2 < β < 3`: leading singular exponent `critExponent β = (3 - β) / (β - 2)`,
  Case-1 repair of `Eq. (622)` (`critE β = critD β / (β - 2)` vs. `(β - 2) * D`),
  and third-order transition at `β = 5 / 2` versus divergence to `-∞` for `5 / 2 < β < 3`.
* Regime `β = 3`: exact logarithmic-scaling asymptotics and Case-2 refutations
  (`not_tendsto_deriv_two_thermoPotential_three_atTop`,
  `not_tendsto_deriv_two_thermoPotential_three_atBot`, `eq_428_eq_logs_paper_disproof`) proving
  `∂_r^2 φ(3, r) → 0` rather than diverging logarithmically, plus `∂_r^3 φ(3, r) → -∞`.
* Regime `β > 3`: strict determinant positivity `zeta_det_pos`, finite second-order jump
  discontinuity at `critR β`, subleading singular terms `(r - r_c)^{β - 3}` (non-integer `β`) and
  `(r - r_c)^{n - 3} log(r - r_c)` (integer `n ≥ 4`), and global non-smoothness
  `¬ ContDiffAt ℝ ∞ (thermoPotential β) (critR β)` for all `β > 2`.

## Source correspondence & errata

* `main.tex` (`arXiv:2307.14472v1`), Section 3 (`L421-L443`) and
  Appendix (`L560-L713`).
* Case-1 repair: `main.tex:622` states `E = (β - 2) D`; true value `critE β = critD β / (β - 2)`
  (`eq_622_paper_counterexample`).
* Case-2 refutation: `main.tex:428, 437, 671-678` claim `∂_r^2 φ(3, r)` diverges logarithmically;
  in fact `(-log(r - r_c)) * ∂_r^2 φ(3, r) → -ζ(2)^3 / ζ(3)^2` and `∂_r^2 φ(3, r) → 0`.
-/

public section

namespace Papers.arxiv_2307_14472

open scoped BigOperators Finset Topology ContDiff Nat
open Filter Asymptotics

/-! ### Higher Fluid-Phase Derivatives -/

/-- Second `α`-derivative of `rMap β` for `α > 0`, expressed in terms of
`Li_β, Li_{β-1}, Li_{β-2}, Li_{β-3}` at `Real.exp (-α)`. -/
theorem hasDerivAt_deriv_rMap_alpha (β : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (deriv (rMap β))
      ((2 * Real.polylog β (Real.exp (-α)) * Real.polylog (β - 2) (Real.exp (-α)) ^ 2 -
          Real.polylog (β - 1) (Real.exp (-α)) ^ 2 * Real.polylog (β - 2) (Real.exp (-α)) -
          Real.polylog β (Real.exp (-α)) * Real.polylog (β - 1) (Real.exp (-α)) *
            Real.polylog (β - 3) (Real.exp (-α))) /
        Real.polylog (β - 1) (Real.exp (-α)) ^ 3) α := by
  have hne : ∀ {x}, 0 < x → Real.polylog (β - 1) (Real.exp (-x)) ≠ 0 := fun hx ↦
    (Real.polylog_pos _ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩).ne'
  have h1 := hasDerivAt_polylog_exp_neg (β - 1) hα
  have h2 := hasDerivAt_polylog_exp_neg (β - 2) hα
  rw [show β - 1 - 1 = β - 2 by ring] at h1; rw [show β - 2 - 1 = β - 3 by ring] at h2
  refine ((((hasDerivAt_polylog_exp_neg β hα).mul h2).div (h1.pow 2)
    (pow_ne_zero 2 (hne hα)) |>.sub_const 1).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hα] with x (hx : 0 < x)
      simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
      rw [(hasDerivAt_rMap_alpha β hx).deriv, sub_div, div_self (pow_ne_zero 2 (hne hx))])
    ).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.add_one_sub_one, pow_one]; field_simp [hne hα]; ring

/-- Third radial derivative of `thermoPotential β` in the fluid phase `critR β < r < 1`:
`∂_r^3 φ(β, r) = (r'^2 + r * r'') / (r^2 * r'^3)` where `r' = ∂_α rMap(β, α)` and
`r'' = ∂_α^2 rMap(β, α)` at `α = saddleAlpha β r`. -/
theorem hasDerivAt_deriv_two_thermoPotential_r_fluid {β r : ℝ} (hr1 : critR β < r) (hr2 : r < 1) :
    HasDerivAt (fun x ↦ deriv (deriv (thermoPotential β)) x)
      ((deriv (rMap β) (saddleAlpha β r) ^ 2 + r * deriv (deriv (rMap β)) (saddleAlpha β r)) /
        (r ^ 2 * deriv (rMap β) (saddleAlpha β r) ^ 3)) r := by
  have hα := saddleAlpha_pos hr1 hr2; have hd_rm2 := hasDerivAt_deriv_rMap_alpha β hα
  have hr_pos := (critR_nonneg β).trans_lt hr1; have hrm_pos := deriv_rMap_alpha_pos β hα
  refine ((((hasDerivAt_id r).mul ((hd_rm2.congr_deriv hd_rm2.deriv.symm).comp r
    (hasDerivAt_saddleAlpha_r hr1 hr2))).inv (mul_pos hr_pos hrm_pos).ne').neg
    |>.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hr1 hr2] with x hx
      exact (hasDerivAt_deriv_thermoPotential_r_fluid hx.1 hx.2).deriv)).congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply, id_eq, one_mul]
  field_simp [hr_pos.ne', hrm_pos.ne']

/-! ### Common Polylogarithm Asymptotic and Smooth-Series Helpers -/

private noncomputable def ζre (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re
private noncomputable def ζdet (β : ℝ) : ℝ := ζre β * ζre (β - 2) - ζre (β - 1) ^ 2
private lemma ζre_pos {s : ℝ} (hs : 1 < s) : 0 < ζre s :=
  zero_lt_one.trans (re_riemannZeta_gt_one hs)
private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
private lemma polylog_exp_neg_ne (s : ℝ) {α : ℝ} (hα : 0 < α) :
    Real.polylog s (Real.exp (-α)) ≠ 0 :=
  (Real.polylog_pos s ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩).ne'
private lemma abs_exp_neg_lt_one {α : ℝ} (hα : 0 < α) : |Real.exp (-α)| < 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
private lemma tendsto_congr_eq {α β : Type*} [TopologicalSpace β] {F : Filter α}
    {f g : α → β} {a b : β} (hf : Tendsto f F (nhds a)) (hab : a = b) (hfg : f =ᶠ[F] g) :
    Tendsto g F (nhds b) := (hab ▸ hf).congr' hfg
private lemma tendsto_id_nhdsGT (a : ℝ) : Tendsto (fun r : ℝ ↦ r)
    (nhdsWithin a (Set.Ioi a)) (nhds a) := continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
private lemma tendsto_sub_nhdsGT_zero (a : ℝ) :
    Tendsto (fun r : ℝ ↦ r - a) (nhdsWithin a (Set.Ioi a)) (nhdsWithin 0 (Set.Ioi 0)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_sub_right a).tendsto a).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ (hr : a < _) ↦ sub_pos.mpr hr)
private lemma tendsto_rpow_nhdsGT_zero_of_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simpa [Real.zero_rpow hp.ne'] using ((continuous_id.rpow_const (p := p)
    fun _ ↦ Or.inr hp.le).continuousAt.tendsto (x := 0)).mono_left nhdsWithin_le_nhds
private lemma isLittleO_of_ne_zero {α : Type*} {F : Filter α} {f g : α → ℝ}
    (hg : ∀ᶠ x in F, g x ≠ 0) (ht : Tendsto (fun x ↦ f x / g x) F (nhds 0)) : f =o[F] g :=
  Asymptotics.isLittleO_of_tendsto' (hg.mono fun _ h1 h2 ↦ absurd h2 h1) ht
private lemma eventually_saddleAlpha_lt_one (β : ℝ) :
    ∀ᶠ r in nhdsWithin (critR β) (Set.Ioi (critR β)), saddleAlpha β r < 1 :=
  (tendsto_saddleAlpha_nhdsGT_critR β).eventually (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
private lemma tendsto_neg_log_nhdsGT_zero : Tendsto (fun α : ℝ ↦ -Real.log α)
    (nhdsWithin 0 (Set.Ioi 0)) atTop := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
private lemma tendsto_exp_neg_nhdsGT_zero :
    Tendsto (fun α : ℝ ↦ Real.exp (-α)) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Iio 1)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
    simpa [Function.comp_def] using ((Real.continuous_exp.comp continuous_neg).tendsto
      (0 : ℝ)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall
      fun _ (h : 0 < _) ↦ Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
private lemma tendsto_polylog_exp_neg_nhdsGT_zero {s : ℝ} (hs : 1 < s) :
    Tendsto (fun α : ℝ ↦ Real.polylog s (Real.exp (-α)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ζre s)) :=
  (Real.tendsto_polylog_nhdsLT_one_of_one_lt hs).comp tendsto_exp_neg_nhdsGT_zero
private lemma tendsto_sub_div_of_hasDerivWithinAt_Ici {f : ℝ → ℝ} {f' a : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ici a) a) :
    Tendsto (fun x ↦ (f x - f a) / (x - a)) (nhdsWithin a (Set.Ioi a)) (nhds f') := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope] at hf
  exact (hf.mono_left (nhdsWithin_mono a fun _ h ↦ ⟨h, (Set.mem_Ioi.mp h).ne'⟩)).congr'
    (Eventually.of_forall fun _ ↦ by simp [slope_def_field])
private lemma hasDerivWithinAt_polylog_exp_neg_zero {s : ℝ} (hs : 2 < s) :
    HasDerivWithinAt (fun α : ℝ ↦ Real.polylog s (Real.exp (-α))) (-ζre (s - 1)) (Set.Ici 0) 0 :=
  hasDerivWithinAt_Ici_of_tendsto_deriv zero_lt_one (((Real.continuousOn_polylog_Icc
    (by linarith)).comp (Real.continuous_exp.comp continuous_neg).continuousOn fun _ hα ↦
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ici.mp hα])⟩)
    |>.continuousWithinAt Set.self_mem_Ici) (fun _ hα ↦ hasDerivAt_polylog_exp_neg s hα.1)
    (by simpa using (tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < s - 1)).neg)
private lemma tendsto_polylog_exp_neg_sub_zeta_div_of_two_lt {s : ℝ} (hs : 2 < s) :
    Tendsto (fun α : ℝ ↦ (Real.polylog s (Real.exp (-α)) - ζre s) / α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-ζre (s - 1))) := by
  have h := tendsto_sub_div_of_hasDerivWithinAt_Ici (hasDerivWithinAt_polylog_exp_neg_zero hs)
  rw [neg_zero, Real.exp_zero, Real.polylog_one_right_eq_re_riemannZeta (by linarith)] at h
  simpa [sub_zero, ζre] using h
private lemma tendsto_polylog_exp_neg_mul_rpow {s : ℝ} (hs : s < 1) :
    Tendsto (fun α : ℝ ↦ Real.polylog s (Real.exp (-α)) * α ^ (1 - s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.Gamma (1 - s))) := by
  have hg : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hs)).ne'
  refine tendsto_congr_eq (((Asymptotics.isEquivalent_iff_tendsto_one
    (eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ by
      simp only [Function.comp_apply, Real.log_exp, neg_neg]
      exact mul_ne_zero hg (Real.rpow_pos_of_pos hα _).ne')).mp
    ((Real.isEquivalent_polylog_nhdsLT_one hs).comp_tendsto tendsto_exp_neg_nhdsGT_zero)).const_mul
    (Real.Gamma (1 - s))) (mul_one _) ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  simp only [Pi.div_apply, Function.comp_apply, Real.log_exp, neg_neg]
  rw [← mul_div_assoc, mul_div_mul_left _ _ hg, div_eq_mul_inv, ← Real.rpow_neg hα.le, neg_sub]
private lemma rMap_sub_critR_eq {β α : ℝ} (hβ2 : 2 < β) (hα : 0 < α) :
    rMap β α - critR β = ((Real.polylog β (Real.exp (-α)) - ζre β) * ζre (β - 1) -
      ζre β * (Real.polylog (β - 1) (Real.exp (-α)) - ζre (β - 1))) /
        (Real.polylog (β - 1) (Real.exp (-α)) * ζre (β - 1)) := by
  have hz1 : ζre (β - 1) ≠ 0 := (ζre_pos (by linarith)).ne'
  rw [rMap_def, critR_of_gt_two hβ2]; dsimp only [ζre] at hz1 ⊢
  rw [div_sub_div _ _ (polylog_exp_neg_ne (β - 1) hα) hz1]; congr 1; ring
private lemma contDiffAt_re_neg_zero {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 (2 * Real.pi))) :
    ContDiffAt ℝ ∞ (fun α : ℝ ↦ (F (-(α : ℂ))).re) 0 := by
  have h0 : ContDiffAt ℝ ∞ F (-(0 : ℝ) : ℂ) := by
    simpa using ((hF.analyticOnNhd Metric.isOpen_ball 0
      (Metric.mem_ball_self two_pi_pos)).contDiffAt (n := (∞ : ℕ∞ω))).restrict_scalars (𝕜 := ℝ)
  exact (Complex.reCLM.contDiff.contDiffAt (x := _)).comp (0 : ℝ)
    (h0.comp (0 : ℝ) ((Complex.ofRealCLM.contDiff (n := (∞ : ℕ∞ω))).neg.contDiffAt (x := 0)))
private lemma hasDerivAt_re_neg_zero {F : ℂ → ℂ} {d : ℂ} (hF : HasDerivAt F d 0) :
    HasDerivAt (fun α : ℝ ↦ (F (-(α : ℂ))).re) (-d.re) 0 :=
  ((Complex.reCLM.hasFDerivAt.comp (0 : ℝ) (((by simpa using hF : HasDerivAt F d (-(0 : ℝ) :
    ℂ)).hasFDerivAt.restrictScalars ℝ).comp (0 : ℝ) Complex.ofRealCLM.hasFDerivAt.neg)).hasDerivAt
    ).congr_deriv (by simp)
private noncomputable def cZetaSeries (s : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, riemannZeta ((s : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * z ^ k
private noncomputable def zetaRegSeries (s α : ℝ) : ℝ := (cZetaSeries s (-(α : ℂ))).re
private lemma summable_norm_cZetaSeries_term (s : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2 * Real.pi) :
    Summable fun k : ℕ ↦ ‖riemannZeta ((s : ℂ) - (k : ℂ)) / (k.factorial : ℂ)‖ * r ^ k := by
  let K₀ : ℕ := Nat.ceil (max 0 (s + 1)); let α : ℝ := (K₀ : ℝ) + 1 - s
  have hα : 1 < α := by dsimp [α]; linarith [(le_max_right 0 (s + 1)).trans (Nat.le_ceil _)]
  have hbase := ((Complex.summable_zeta_div_factorial_mul_pow (α := α) (μ := (r : ℂ)) hα
    (by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr)).norm.congr fun j ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]).mul_left (r ^ K₀)
  refine (summable_nat_add_iff K₀).1 (hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_)
  rw [show (s : ℂ) - ((j + K₀ : ℕ) : ℂ) = 1 - (α : ℂ) - (j : ℂ) by dsimp [α]; push_cast; ring,
    norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast, Nat.add_comm j K₀, pow_add,
    ← mul_assoc, mul_comm _ (r ^ K₀), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (norm_nonneg _) (by positivity) (mod_cast Nat.factorial_le (Nat.le_add_left j K₀)))
    (by positivity)) (by positivity)
private lemma summable_cZetaSeries (s : ℝ) {μ : ℂ} (hμ : ‖μ‖ < 2 * Real.pi) :
    Summable fun k : ℕ ↦ riemannZeta ((s : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * μ ^ k :=
  (summable_norm_cZetaSeries_term s (norm_nonneg μ) hμ).of_norm_bounded fun _ ↦ by
    rw [norm_mul, norm_pow]
private lemma cZetaSeries_zero (s : ℝ) : cZetaSeries s 0 = riemannZeta (s : ℂ) := by
  dsimp [cZetaSeries]; rw [(summable_cZetaSeries s (by simpa using two_pi_pos)).tsum_eq_zero_add]
  simp
private lemma hasDerivAt_cZetaSeries (s : ℝ) {μ : ℂ} (hμ : ‖μ‖ < 2 * Real.pi) :
    HasDerivAt (cZetaSeries s) (cZetaSeries (s - 1) μ) μ := by
  let r : ℝ := (‖μ‖ + 2 * Real.pi) / 2
  have hr_pos : 0 < r := half_pos (add_pos_of_nonneg_of_pos (norm_nonneg μ) two_pi_pos)
  have hμ_mem : μ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith
  let g' : ℕ → ℂ → ℂ := fun k z ↦ Nat.casesOn k 0 fun m ↦
    riemannZeta (((s - 1 : ℝ) : ℂ) - (m : ℂ)) / (m.factorial : ℂ) * z ^ m
  let u : ℕ → ℝ := fun k ↦ Nat.casesOn k 0 fun m ↦
    ‖riemannZeta (((s - 1 : ℝ) : ℂ) - (m : ℂ)) / (m.factorial : ℂ)‖ * r ^ m
  have hu : Summable u := (summable_nat_add_iff 1).1 (by
    simpa [u] using summable_norm_cZetaSeries_term (s - 1) hr_pos.le (by dsimp [r]; linarith))
  have hg' : ∀ k z, z ∈ Metric.ball (0 : ℂ) r → ‖g' k z‖ ≤ u k := fun k z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz; cases k with
    | zero => simp [g', u]
    | succ m =>
      dsimp [g', u]; rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le m) (norm_nonneg _)
  refine (show HasDerivAt (cZetaSeries s) _ μ from hasDerivAt_tsum_of_isPreconnected hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (fun k z _ ↦ by
      cases k with
      | zero => simpa [g'] using hasDerivAt_const z (riemannZeta (s : ℂ))
      | succ m =>
        refine ((hasDerivAt_pow (m + 1) z).const_mul _).congr_deriv ?_; dsimp [g']
        rw [Nat.factorial_succ, show (s : ℂ) - ((m + 1 : ℕ) : ℂ) = ((s - 1 : ℝ) : ℂ) - (m : ℂ)
          by push_cast; ring]; push_cast
        field_simp [(mod_cast Nat.succ_ne_zero m : (m + 1 : ℂ) ≠ 0)])
    hg' (Metric.mem_ball_self hr_pos) (summable_cZetaSeries s (by simpa using two_pi_pos))
    hμ_mem).congr_deriv ?_
  rw [(hu.of_norm_bounded fun k ↦ hg' k μ hμ_mem).tsum_eq_zero_add]; simp [g', cZetaSeries]
private lemma contDiffAt_zetaRegSeries_zero (s : ℝ) : ContDiffAt ℝ ∞ (zetaRegSeries s) 0 :=
  contDiffAt_re_neg_zero fun _ hz ↦ (hasDerivAt_cZetaSeries s (by
    simpa [Metric.mem_ball, dist_zero_right] using hz)).differentiableAt.differentiableWithinAt
private lemma zetaRegSeries_zero (s : ℝ) : zetaRegSeries s 0 = ζre s := by
  simp [zetaRegSeries, cZetaSeries_zero, ζre]
private lemma hasDerivAt_zetaRegSeries_zero (s : ℝ) :
    HasDerivAt (zetaRegSeries s) (-ζre (s - 1)) 0 :=
  (hasDerivAt_re_neg_zero (hasDerivAt_cZetaSeries s (by simpa using two_pi_pos))).congr_deriv
    (by rw [cZetaSeries_zero]; rfl)
private lemma polylog_exp_neg_eq_Gamma_add_zetaRegSeries {s : ℝ} (hs : 1 < s)
    (hs_nat : ∀ n : ℕ, s ≠ n) {α : ℝ} (hα : 0 < α) (hα_lt : α < 2 * Real.pi) :
    Real.polylog s (Real.exp (-α)) = Real.Gamma (1 - s) * α ^ (s - 1) + zetaRegSeries s α := by
  have hc := Complex.polylog_exp_eq_Gamma_add_tsum hs hs_nat (by simpa using hα.le)
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hα.ne'))
    (by simpa [Complex.norm_real, Real.norm_of_nonneg hα.le] using hα_lt)
  rw [Real.polylog_eq_re_complexPolylog s (abs_exp_neg_lt_one hα), Complex.ofReal_exp,
    Complex.ofReal_neg, hc, Complex.add_re]; congr 1
  rw [show Complex.Gamma (1 - (s : ℂ)) * (-(-(α : ℂ))) ^ ((s : ℂ) - 1) =
    ((Real.Gamma (1 - s) * α ^ (s - 1) : ℝ) : ℂ) by
    rw [neg_neg, show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; ring,
      show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      ← Complex.ofReal_cpow hα.le, Complex.ofReal_mul], Complex.ofReal_re]

/-! ### Regime `β ∈ (2, 3)` (`x = (3 - β) / (β - 2)` and Case-1 Repair of `Eq. (622)`) -/

/-- Singular exponent `x(β) = (3 - β) / (β - 2)` (`Eq. (x)`). -/
noncomputable def critExponent (β : ℝ) : ℝ := (3 - β) / (β - 2)
/-- Definitional formula for `critExponent`. -/
theorem critExponent_def (β : ℝ) : critExponent β = (3 - β) / (β - 2) := by
  dsimp only [critExponent]
/-- Leading inverse-density coefficient `B(β) = -ζ(β) Γ(2 - β) / ζ(β - 1)^2` for `β ∈ (2, 3)`. -/
noncomputable def critB (β : ℝ) : ℝ :=
  -(riemannZeta (β : ℂ)).re * Real.Gamma (2 - β) / ((riemannZeta ((β - 1 : ℝ) : ℂ)).re) ^ 2
/-- Definitional formula for `critB`. -/
theorem critB_def (β : ℝ) : critB β = -(riemannZeta (β : ℂ)).re * Real.Gamma (2 - β) /
    ((riemannZeta ((β - 1 : ℝ) : ℂ)).re) ^ 2 := by dsimp only [critB]
/-- Saddle-point inversion coefficient `C(β) = B(β)^{-1/(β - 2)}` for `β ∈ (2, 3)`. -/
noncomputable def critC (β : ℝ) : ℝ := (critB β) ^ (-(1 / (β - 2)))
/-- Definitional formula for `critC`. -/
theorem critC_def (β : ℝ) : critC β = (critB β) ^ (-(1 / (β - 2))) := by dsimp only [critC]
/-- Linear generating-function coefficient `a₁(β) = ζ(β - 1) / ζ(β)`. -/
noncomputable def critA1 (β : ℝ) : ℝ :=
  (riemannZeta ((β - 1 : ℝ) : ℂ)).re / (riemannZeta (β : ℂ)).re
/-- Definitional formula for `critA1`. -/
theorem critA1_def (β : ℝ) : critA1 β =
    (riemannZeta ((β - 1 : ℝ) : ℂ)).re / (riemannZeta (β : ℂ)).re := by dsimp only [critA1]
/-- First-derivative singular coefficient `D(β) = a₁(β) * C(β)` for `β ∈ (2, 3)`. -/
noncomputable def critD (β : ℝ) : ℝ := critA1 β * critC β
/-- Definitional formula for `critD`. -/
theorem critD_def (β : ℝ) : critD β = critA1 β * critC β := by dsimp only [critD]
/-- Corrected second-derivative singular coefficient `E(β) = D(β) / (β - 2)` for
`β ∈ (2, 3)` (repairing `main.tex:622`). -/
noncomputable def critE (β : ℝ) : ℝ := critD β / (β - 2)
/-- Definitional formula for `critE`. -/
theorem critE_def (β : ℝ) : critE β = critD β / (β - 2) := by dsimp only [critE]
private lemma gamma_three_sub {β : ℝ} (hβ2 : 2 < β) :
    Real.Gamma (3 - β) = (2 - β) * Real.Gamma (2 - β) := by
  rw [show 3 - β = (2 - β) + 1 by ring]; exact Real.Gamma_add_one (by linarith)
/-- For `β ∈ (2, 3)`, `0 < critB β`. -/
theorem critB_pos {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) : 0 < critB β := by
  have hgam2 : Real.Gamma (2 - β) < 0 := by
    have := gamma_three_sub hβ2; nlinarith [Real.Gamma_pos_of_pos (by linarith : 0 < 3 - β)]
  rw [critB_def, neg_mul]
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (ζre_pos (by linarith)) hgam2))
    (sq_pos_of_ne_zero (ζre_pos (by linarith)).ne')
/-- For `β ∈ (2, 3)`, `0 < critC β`. -/
theorem critC_pos {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) : 0 < critC β :=
  critC_def β ▸ Real.rpow_pos_of_pos (critB_pos hβ2 hβ3) _
/-- For `2 < β`, `0 < critA1 β`. -/
theorem critA1_pos {β : ℝ} (hβ2 : 2 < β) : 0 < critA1 β :=
  critA1_def β ▸ div_pos (ζre_pos (by linarith)) (ζre_pos (by linarith))
/-- For `β ∈ (2, 3)`, `0 < critD β`. -/
theorem critD_pos {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) : 0 < critD β :=
  critD_def β ▸ mul_pos (critA1_pos hβ2) (critC_pos hβ2 hβ3)
/-- For `β ∈ (2, 3)`, `0 < critE β`. -/
theorem critE_pos {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) : 0 < critE β :=
  critE_def β ▸ div_pos (critD_pos hβ2 hβ3) (by linarith)

/-- Small-`α` expansion of `rMap β α - critR β` for `β ∈ (2, 3)`:
`(rMap β α - critR β) / α ^ (β - 2) → critB β` as `α → 0⁺`. -/
theorem tendsto_rMap_sub_critR_div_rpow {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) :
    Tendsto (fun α ↦ (rMap β α - critR β) / α ^ (β - 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (critB β)) := by
  have hnat1 : ∀ n : ℕ, β - 1 ≠ n := fun n _ ↦ by
    rcases le_or_gt n 1 with h | h
    · have : (n : ℝ) ≤ 1 := mod_cast h; linarith
    · have : (2 : ℝ) ≤ n := mod_cast (by omega : 2 ≤ n); linarith
  have hreg : Tendsto (fun α : ℝ ↦ (zetaRegSeries (β - 1) α - ζre (β - 1)) / α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-ζre (β - 2))) := by
    simpa [zetaRegSeries_zero, sub_zero, show (β - 1 : ℝ) - 1 = β - 2 by ring] using
      tendsto_sub_div_of_hasDerivWithinAt_Ici
        (hasDerivAt_zetaRegSeries_zero (β - 1)).hasDerivWithinAt
  have hsub : ∀ α : ℝ, 0 < α → α ^ (3 - β) = α / α ^ (β - 2) := fun α hα ↦ by
    rw [show (3 - β : ℝ) = 1 - (β - 2) by ring, Real.rpow_sub hα, Real.rpow_one]
  have hdiv1 : Tendsto (fun α : ℝ ↦ (Real.polylog (β - 1) (Real.exp (-α)) - ζre (β - 1)) /
      α ^ (β - 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.Gamma (2 - β))) := by
    refine tendsto_congr_eq ((tendsto_const_nhds (x := Real.Gamma (2 - β))).add (hreg.mul
      (tendsto_rpow_nhdsGT_zero_of_pos (by linarith : 0 < 3 - β))))
      (by rw [mul_zero, add_zero]) ?_
    filter_upwards [Ioo_mem_nhdsGT two_pi_pos] with α hα
    rw [polylog_exp_neg_eq_Gamma_add_zetaRegSeries (by linarith) hnat1 hα.1 hα.2,
      show (1 : ℝ) - (β - 1) = 2 - β by ring, show (β - 1 : ℝ) - 1 = β - 2 by ring, hsub α hα.1]
    field_simp [hα.1.ne', (Real.rpow_pos_of_pos hα.1 _).ne']; ring
  have hdiv0 : Tendsto (fun α : ℝ ↦ (Real.polylog β (Real.exp (-α)) - ζre β) / α ^ (β - 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_congr_eq ((tendsto_polylog_exp_neg_sub_zeta_div_of_two_lt hβ2).mul
      (tendsto_rpow_nhdsGT_zero_of_pos (by linarith : 0 < 3 - β))) (mul_zero _)
      (eventually_nhdsWithin_of_forall fun α (h : 0 < α) ↦ by
        dsimp only; rw [hsub α h]; field_simp [h.ne', (Real.rpow_pos_of_pos h _).ne'])
  have hz1 : ζre (β - 1) ≠ 0 := (ζre_pos (by linarith)).ne'
  refine tendsto_congr_eq (((hdiv0.mul_const (ζre (β - 1))).sub (hdiv1.const_mul (ζre β))).div
    ((tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 1)).mul_const (ζre (β - 1)))
    (mul_ne_zero hz1 hz1)) (by rw [critB_def]; dsimp only [ζre]; ring)
    (eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ by
      dsimp only [Pi.div_apply]; rw [rMap_sub_critR_eq hβ2 hα]
      field_simp [(Real.rpow_pos_of_pos hα _).ne', hz1, polylog_exp_neg_ne (β - 1) hα])

/-- Small-`(r - critR β)` asymptotic of `saddleAlpha β r` for `β ∈ (2, 3)`:
`saddleAlpha β r / (r - critR β) ^ (1 / (β - 2)) → critC β` as `r → critR β⁺`. -/
theorem tendsto_saddleAlpha_div_rpow {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) :
    Tendsto (fun r ↦ saddleAlpha β r / (r - critR β) ^ (1 / (β - 2)))
      (nhdsWithin (critR β) (Set.Ioi (critR β))) (nhds (critC β)) := by
  have hne : β - 2 ≠ 0 := by linarith
  refine tendsto_congr_eq ((Real.continuousAt_rpow_const (critB β) (-(1 / (β - 2)))
    (Or.inl (critB_pos hβ2 hβ3).ne')).tendsto.comp ((tendsto_rMap_sub_critR_div_rpow hβ2 hβ3).comp
    (tendsto_saddleAlpha_nhdsGT_critR β))) (critC_def β).symm ?_
  filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with r hr
  have hα := saddleAlpha_pos hr.1 hr.2; have hsub := sub_pos.mpr hr.1
  dsimp only [Function.comp_apply]
  rw [rMap_saddleAlpha hr.1 hr.2, Real.div_rpow hsub.le (Real.rpow_pos_of_pos hα _).le,
    ← Real.rpow_mul hα.le, show (β - 2) * -(1 / (β - 2)) = -1 by field_simp [hne],
    Real.rpow_neg_one, div_inv_eq_mul, Real.rpow_neg hsub.le, mul_comm, ← div_eq_mul_inv]

/-- First radial derivative expansion for `β ∈ (2, 3)`:
`(∂_r φ(β, r) - log ζ(β)) / (r - critR β) ^ (1 / (β - 2)) → -critD β` as `r → critR β⁺`. -/
theorem tendsto_deriv_thermoPotential_r_sub_log_zeta_div {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) :
    Tendsto (fun r ↦ (deriv (thermoPotential β) r - Real.log (riemannZeta (β : ℂ)).re) /
        (r - critR β) ^ (1 / (β - 2)))
      (nhdsWithin (critR β) (Set.Ioi (critR β))) (nhds (-critD β)) := by
  have hp0 : Real.polylog β (Real.exp (-0)) = ζre β := by
    rw [neg_zero, Real.exp_zero, Real.polylog_one_right_eq_re_riemannZeta (by linarith)]; rfl
  have hK := tendsto_sub_div_of_hasDerivWithinAt_Ici (f := generatingFun β) (f' := -critA1 β) (by
    refine ((hp0 ▸ Real.hasDerivAt_log (ζre_pos (by linarith)).ne').comp_hasDerivWithinAt 0
      (hasDerivWithinAt_polylog_exp_neg_zero hβ2)).congr (fun α _ ↦ generatingFun_def β α)
      (by simp [generatingFun_def]) |>.congr_deriv ?_
    rw [critA1_def, hp0]; dsimp only [ζre]; ring)
  rw [generatingFun_def, hp0] at hK; simp only [sub_zero, ζre] at hK
  refine tendsto_congr_eq ((hK.comp (tendsto_saddleAlpha_nhdsGT_critR β)).mul
    (tendsto_saddleAlpha_div_rpow hβ2 hβ3)) (by rw [neg_mul, ← critD_def]) ?_
  filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with r hr
  dsimp only [Function.comp_apply]; rw [(hasDerivAt_thermoPotential_r_fluid hr.1 hr.2).deriv]
  field_simp [(saddleAlpha_pos hr.1 hr.2).ne']

private lemma tendsto_deriv_rMap_mul_rpow_two_three {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) :
    Tendsto (fun α : ℝ ↦ deriv (rMap β) α * α ^ (3 - β))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((β - 2) * critB β)) := by
  have hL2 := tendsto_polylog_exp_neg_mul_rpow (by linarith : β - 2 < 1)
  rw [show 1 - (β - 2) = 3 - β by ring] at hL2
  have hL1 := tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 1)
  refine tendsto_congr_eq ((((tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β)).mul hL2
    ).sub ((hL1.pow 2).mul (tendsto_rpow_nhdsGT_zero_of_pos (by linarith : 0 < 3 - β)))).div
    (hL1.pow 2) (pow_ne_zero 2 (ζre_pos (by linarith)).ne'))
    (by rw [gamma_three_sub hβ2, critB_def]; dsimp only [ζre]; ring)
    (eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ by
      dsimp only [Pi.div_apply]; rw [(hasDerivAt_rMap_alpha β hα).deriv]
      field_simp [polylog_exp_neg_ne (β - 1) hα])

/-- Second radial derivative singular asymptotic for `β ∈ (2, 3)`:
`∂_r^2 φ(β, r) / (r - critR β) ^ critExponent β → -critE β` as `r → critR β⁺`,
where `critE β = critD β / (β - 2)` (repairing `main.tex:622`). -/
theorem tendsto_deriv_two_thermoPotential_r_div_two_three {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) :
    Tendsto (fun r ↦ deriv (deriv (thermoPotential β)) r / (r - critR β) ^ critExponent β)
      (nhdsWithin (critR β) (Set.Ioi (critR β))) (nhds (-critE β)) := by
  have hB := critB_pos hβ2 hβ3; have hCB : (critB β)⁻¹ * (critC β) ^ (3 - β) = critC β := by
    rw [critC_def, ← Real.rpow_neg_one (critB β), ← Real.rpow_mul hB.le, ← Real.rpow_add hB]
    congr 1; field_simp [show β - 2 ≠ 0 by linarith]; ring
  refine tendsto_congr_eq ((((tendsto_id_nhdsGT (critR β)).mul
    ((tendsto_deriv_rMap_mul_rpow_two_three hβ2 hβ3).comp (tendsto_saddleAlpha_nhdsGT_critR β))
    ).inv₀ (mul_ne_zero (critR_pos hβ2).ne' (mul_ne_zero (by linarith) hB.ne'))).neg.mul
    ((tendsto_saddleAlpha_div_rpow hβ2 hβ3).rpow_const (p := 3 - β)
      (Or.inl (critC_pos hβ2 hβ3).ne'))) (by
      rw [mul_inv, mul_inv, show -((critR β)⁻¹ * ((β - 2)⁻¹ * (critB β)⁻¹)) * critC β ^ (3 - β) =
        -((critR β)⁻¹ * ((critB β)⁻¹ * critC β ^ (3 - β)) * (β - 2)⁻¹) by ring, hCB,
        show (critR β)⁻¹ = critA1 β by rw [critR_of_gt_two hβ2, critA1_def, inv_div],
        ← critD_def, ← div_eq_mul_inv, ← critE_def]) ?_
  filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with r hr
  have hα := saddleAlpha_pos hr.1 hr.2; have hsub := sub_pos.mpr hr.1
  dsimp only [Function.comp_apply]; rw [(hasDerivAt_deriv_thermoPotential_r_fluid hr.1 hr.2).deriv,
    show (saddleAlpha β r / (r - critR β) ^ (1 / (β - 2))) ^ (3 - β) =
      saddleAlpha β r ^ (3 - β) / (r - critR β) ^ critExponent β by
      rw [Real.div_rpow hα.le (Real.rpow_pos_of_pos hsub _).le, ← Real.rpow_mul hsub.le,
        critExponent_def]; congr 2; ring]
  field_simp [((critR_nonneg β).trans_lt hr.1).ne', (deriv_rMap_alpha_pos β hα).ne',
    (Real.rpow_pos_of_pos hα _).ne']

/-- Case-1 counterexample to `main.tex:622`: at `β = 5 / 2`, the source's formula `(β - 2) * D`
disagrees with the true second-derivative coefficient `critE β = critD β / (β - 2)`. -/
theorem eq_622_paper_counterexample : ((5 / 2 : ℝ) - 2) * critD (5 / 2) ≠ critE (5 / 2) := by
  have hD := critD_pos (by norm_num : (2 : ℝ) < 5 / 2) (by norm_num)
  rw [critE_def]; intro h; norm_num at h; linarith

/-- For `β ∈ (2, 3)`, `∂_r^2 φ(β, r) → 0` as `r → critR β⁺`. -/
theorem tendsto_deriv_two_thermoPotential_r_zero_of_two_lt_three {β : ℝ} (hβ2 : 2 < β)
    (hβ3 : β < 3) :
    Tendsto (fun r ↦ deriv (deriv (thermoPotential β)) r)
      (nhdsWithin (critR β) (Set.Ioi (critR β))) (nhds 0) :=
  tendsto_congr_eq ((tendsto_deriv_two_thermoPotential_r_div_two_three hβ2 hβ3).mul
    ((tendsto_rpow_nhdsGT_zero_of_pos (critExponent_def β ▸ div_pos (by linarith)
      (by linarith))).comp (tendsto_sub_nhdsGT_zero (critR β)))) (mul_zero _)
    (eventually_nhdsWithin_of_forall fun _ (hr : critR β < _) ↦ by
      dsimp only [Function.comp_apply]
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (sub_pos.mpr hr) _).ne'])

private lemma rpow_three_sub_sq_mul {α β : ℝ} (hα : 0 < α) :
    (α ^ (3 - β)) ^ 2 * α ^ (β - 2) = α ^ (4 - β) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hα.le, ← Real.rpow_add hα]; congr 1; norm_num; ring
private lemma tendsto_deriv_two_rMap_mul_rpow_two_three {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) :
    Tendsto (fun α : ℝ ↦ deriv (deriv (rMap β)) α * α ^ (4 - β))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((β - 3) * (β - 2) * critB β)) := by
  have hL0 := tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β)
  have hL1 := tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 1)
  have hL2 := tendsto_polylog_exp_neg_mul_rpow (by linarith : β - 2 < 1)
  have hL3 := tendsto_polylog_exp_neg_mul_rpow (by linarith : β - 3 < 1)
  rw [show 1 - (β - 2) = 3 - β by ring] at hL2; rw [show 1 - (β - 3) = 4 - β by ring] at hL3
  have hz1 : ζre (β - 1) ≠ 0 := (ζre_pos (by linarith)).ne'
  refine tendsto_congr_eq (((((hL0.const_mul 2).mul (hL2.pow 2)).mul
    (tendsto_rpow_nhdsGT_zero_of_pos (by linarith : 0 < β - 2))).sub
    (((hL1.pow 2).mul hL2).mul (tendsto_id_nhdsGT 0)) |>.sub ((hL0.mul hL1).mul hL3)).div
    (hL1.pow 3) (pow_ne_zero 3 hz1)) (by
      rw [show Real.Gamma (4 - β) = (3 - β) * Real.Gamma (3 - β) by
        rw [show 4 - β = (3 - β) + 1 by ring]; exact Real.Gamma_add_one (by linarith),
        gamma_three_sub hβ2, critB_def]; dsimp only [ζre] at hz1 ⊢; field_simp [hz1]; ring)
    (eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ by
      dsimp only [Pi.div_apply]; rw [(hasDerivAt_deriv_rMap_alpha β hα).deriv]
      set L0 := Real.polylog β (Real.exp (-α)); set L1 := Real.polylog (β - 1) (Real.exp (-α))
      set L2 := Real.polylog (β - 2) (Real.exp (-α)); set L3 := Real.polylog (β - 3) (Real.exp (-α))
      rw [show (2 * L0 * (L2 * α ^ (3 - β)) ^ 2 * α ^ (β - 2) - L1 ^ 2 * (L2 * α ^ (3 - β)) * α -
        L0 * L1 * (L3 * α ^ (4 - β))) / L1 ^ 3 = (2 * L0 * L2 ^ 2 * ((α ^ (3 - β)) ^ 2 *
        α ^ (β - 2)) - L1 ^ 2 * L2 * (α ^ (3 - β) * α) - L0 * L1 * L3 * α ^ (4 - β)) / L1 ^ 3
        by ring, rpow_three_sub_sq_mul hα, show α ^ (3 - β) * α = α ^ (4 - β) by
          rw [show (4 - β : ℝ) = (3 - β) + 1 by ring, Real.rpow_add hα, Real.rpow_one]]
      field_simp [polylog_exp_neg_ne (β - 1) hα])

private lemma tendsto_deriv_three_thermoPotential_r_mul_rpow {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) :
    Tendsto (fun r ↦ deriv^[3] (thermoPotential β) r * (saddleAlpha β r) ^ (2 * β - 5))
      (nhdsWithin (critR β) (Set.Ioi (critR β)))
      (nhds ((β - 3) / (critR β * (β - 2) ^ 2 * critB β ^ 2))) := by
  have hα_lim := tendsto_saddleAlpha_nhdsGT_critR β; have hB := critB_pos hβ2 hβ3
  have hd1 := (tendsto_deriv_rMap_mul_rpow_two_three hβ2 hβ3).comp hα_lim
  refine tendsto_congr_eq ((((hd1.pow 2).mul ((tendsto_rpow_nhdsGT_zero_of_pos
    (by linarith : 0 < β - 2)).comp hα_lim)).add ((tendsto_id_nhdsGT (critR β)).mul
    ((tendsto_deriv_two_rMap_mul_rpow_two_three hβ2 hβ3).comp hα_lim))).div
    (((tendsto_id_nhdsGT (critR β)).pow 2).mul (hd1.pow 3)) (mul_ne_zero (pow_ne_zero 2
      (critR_pos hβ2).ne') (pow_ne_zero 3 (mul_ne_zero (by linarith) hB.ne')))) (by
      field_simp [(critR_pos hβ2).ne', show β - 2 ≠ 0 by linarith, hB.ne']; ring) ?_
  filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with r hr
  have hα := saddleAlpha_pos hr.1 hr.2
  change _ = deriv (fun x ↦ deriv (deriv (thermoPotential β)) x) r * saddleAlpha β r ^ (2 * β - 5)
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [(hasDerivAt_deriv_two_thermoPotential_r_fluid hr.1 hr.2).deriv]
  set d1 := deriv (rMap β) (saddleAlpha β r); set d2 := deriv (deriv (rMap β)) (saddleAlpha β r)
  set p := (saddleAlpha β r) ^ (3 - β); set s := (saddleAlpha β r) ^ (4 - β)
  rw [show ((d1 * p) ^ 2 * saddleAlpha β r ^ (β - 2) + r * (d2 * s)) / (r ^ 2 * (d1 * p) ^ 3) =
      ((d1 ^ 2 * (p ^ 2 * saddleAlpha β r ^ (β - 2)) + r * d2 * s) / (r ^ 2 * d1 ^ 3 * p ^ 3))
    by ring, rpow_three_sub_sq_mul hα, show (d1 ^ 2 * s + r * d2 * s) / (r ^ 2 * d1 ^ 3 * p ^ 3) =
      ((d1 ^ 2 + r * d2) / (r ^ 2 * d1 ^ 3)) * (s / p ^ 3) by
      field_simp [((critR_nonneg β).trans_lt hr.1).ne', (deriv_rMap_alpha_pos β hα).ne',
        (Real.rpow_pos_of_pos hα _).ne'], show s / p ^ 3 = saddleAlpha β r ^ (2 * β - 5) by
      dsimp [p, s]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hα.le, ← Real.rpow_sub hα]
      congr 1; norm_num; ring]

/-- At `β = 5 / 2`, the third radial derivative `∂_r^3 φ(5/2, r)` converges to the finite
negative value `-critE (5 / 2) < 0` as `r → critR (5/2)⁺`. -/
theorem tendsto_deriv_three_thermoPotential_r_five_halves :
    Tendsto (fun r ↦ deriv^[3] (thermoPotential (5 / 2)) r)
      (nhdsWithin (critR (5 / 2)) (Set.Ioi (critR (5 / 2)))) (nhds (-critE (5 / 2))) := by
  have hB := critB_pos (by norm_num : (2 : ℝ) < 5 / 2) (by norm_num)
  refine tendsto_congr_eq (tendsto_deriv_three_thermoPotential_r_mul_rpow (β := 5 / 2) (by norm_num)
    (by norm_num)) (by
      rw [critE_def, critD_def, critC_def, show -(1 / ((5 / 2 : ℝ) - 2)) = -(2 : ℝ) by norm_num,
        Real.rpow_neg hB.le, Real.rpow_two, critA1_def,
        show (riemannZeta ((5 / 2 - 1 : ℝ) : ℂ)).re / (riemannZeta ((5 / 2 : ℝ) : ℂ)).re =
          (critR (5 / 2))⁻¹ by rw [critR_of_gt_two (by norm_num), inv_div]]
      field_simp [(critR_pos (by norm_num : (2 : ℝ) < 5 / 2)).ne', hB.ne']; norm_num)
    (eventually_nhdsWithin_of_forall fun _ _ ↦ by
      dsimp only; rw [show (2 : ℝ) * (5 / 2) - 5 = 0 by norm_num, Real.rpow_zero, mul_one])

private lemma tendsto_atBot_of_mul_pos_tendsto_neg {α : Type*} {F : Filter α} {f p : α → ℝ}
    {L : ℝ} (hL : L < 0) (hmul : Tendsto (fun x ↦ f x * p x) F (nhds L))
    (hp0 : Tendsto p F (nhds 0)) (hp_pos : ∀ᶠ x in F, 0 < p x) : Tendsto f F atBot := by
  refine tendsto_neg_atTop_iff.mp ((Filter.Tendsto.pos_mul_atTop (neg_pos.mpr hL) hmul.neg
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (s := Set.Ioi 0) _ hp0 hp_pos))).congr' ?_)
  filter_upwards [hp_pos] with x hx
  dsimp only [Function.comp_apply]; rw [neg_mul, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]

/-- For `β ∈ (5 / 2, 3)`, `∂_r^3 φ(β, r) → -∞` (`atBot`) as `r → critR β⁺`. -/
theorem tendsto_deriv_three_thermoPotential_r_atBot {β : ℝ} (hβ52 : 5 / 2 < β) (hβ3 : β < 3) :
    Tendsto (fun r ↦ deriv^[3] (thermoPotential β) r)
      (nhdsWithin (critR β) (Set.Ioi (critR β))) atBot :=
  tendsto_atBot_of_mul_pos_tendsto_neg (div_neg_of_neg_of_pos (by linarith) (mul_pos (mul_pos
    (critR_pos (by linarith)) (sq_pos_of_ne_zero (by linarith)))
    (sq_pos_of_ne_zero (critB_pos (by linarith) hβ3).ne')))
    (tendsto_deriv_three_thermoPotential_r_mul_rpow (by linarith) hβ3)
    ((tendsto_rpow_nhdsGT_zero_of_pos (by linarith : 0 < 2 * β - 5)).comp
      (tendsto_saddleAlpha_nhdsGT_critR β)) (by
      filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with r hr
      exact Real.rpow_pos_of_pos (saddleAlpha_pos hr.1 hr.2) _)

/-! ### Regime `β = 3` (Logarithmic Scaling and Case-2 Disproofs of `Eq. (428)` / `Eq. (logs)`) -/

private lemma ζre2_ne : ζre 2 ≠ 0 := (ζre_pos (by norm_num : (1 : ℝ) < 2)).ne'
private lemma ζre3_ne : ζre 3 ≠ 0 := (ζre_pos (by norm_num : (1 : ℝ) < 3)).ne'
private lemma critR_three_eq : critR 3 = (riemannZeta 3).re / (riemannZeta 2).re := by
  rw [critR_of_gt_two (by norm_num)]; norm_num
private lemma tendsto_mul_neg_log_pow_nhdsGT_zero (n : ℕ) :
    Tendsto (fun α : ℝ ↦ α * (-Real.log α) ^ n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp tendsto_neg_log_nhdsGT_zero).congr'
    (eventually_nhdsWithin_of_forall fun α (h : 0 < α) ↦ by
      dsimp only [Function.comp_apply]; rw [neg_neg, Real.exp_log h, mul_comm])
private lemma tendsto_one_sub_exp_neg_div_nhdsGT_zero :
    Tendsto (fun α : ℝ ↦ (1 - Real.exp (-α)) / α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hd : HasDerivAt (fun α : ℝ ↦ 1 - Real.exp (-α)) 1 0 := by
    simpa using ((hasDerivAt_neg (0 : ℝ)).exp).const_sub 1
  exact ((hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsWithin_mono 0 fun _ h ↦ (Set.mem_Ioi.mp h).ne')).congr'
    (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp [smul_eq_mul, div_eq_inv_mul])
private lemma tendsto_polylog_one_exp_neg_div_neg_log :
    Tendsto (fun α : ℝ ↦ Real.polylog 1 (Real.exp (-α)) / (-Real.log α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine tendsto_congr_eq ((tendsto_const_nhds (x := (1 : ℝ))).sub ((by
    simpa [Real.log_one] using tendsto_one_sub_exp_neg_div_nhdsGT_zero.log one_ne_zero :
      Tendsto (fun α : ℝ ↦ Real.log ((1 - Real.exp (-α)) / α))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)).div_atTop tendsto_neg_log_nhdsGT_zero))
    (sub_zero 1) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  rw [Real.polylog_one_eq (abs_exp_neg_lt_one hα.1),
    show 1 - Real.exp (-α) = α * ((1 - Real.exp (-α)) / α) by field_simp [hα.1.ne'],
    Real.log_mul hα.1.ne' (div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr hα.1))) hα.1).ne']
  field_simp [(Real.log_neg hα.1 hα.2).ne]; ring
private lemma tendsto_polylog_zero_exp_neg_mul :
    Tendsto (fun α : ℝ ↦ α * Real.polylog 0 (Real.exp (-α)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  tendsto_congr_eq ((tendsto_exp_neg_nhdsGT_zero.mono_right nhdsWithin_le_nhds).div
    tendsto_one_sub_exp_neg_div_nhdsGT_zero one_ne_zero) (div_one 1)
    (eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ by
      dsimp only [Pi.div_apply]; rw [Real.polylog_zero_weight_eq (abs_exp_neg_lt_one hα)]
      field_simp [hα.ne'])

/-- Small-`α` expansion of `rMap 3 α - critR 3`:
`(rMap 3 α - critR 3) / (-α * Real.log α) → ζ(3) / ζ(2)^2` as `α → 0⁺`. -/
theorem tendsto_rMap_three_sub_critR_div_neg_mul_log :
    Tendsto (fun α ↦ (rMap 3 α - critR 3) / (-α * Real.log α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((riemannZeta 3).re / ((riemannZeta 2).re) ^ 2)) := by
  have h3 : Tendsto (fun α : ℝ ↦ (Real.polylog 3 (Real.exp (-α)) - (riemannZeta 3).re) / α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(riemannZeta 2).re)) := by
    convert Real.tendsto_polylog_exp_neg_sub_zeta_div (n := 3) (le_refl 3) using 3; norm_num
  have hterm1 : Tendsto (fun α : ℝ ↦ (Real.polylog 3 (Real.exp (-α)) - (riemannZeta 3).re) /
      (-α * Real.log α) * (riemannZeta 2).re) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_congr_eq ((h3.mul (by simpa using (tendsto_inv_atBot_zero.comp
      Real.tendsto_log_nhdsGT_zero).neg)).mul_const (riemannZeta 2).re)
      (by norm_num) (Eventually.of_forall fun _ ↦ by ring)
  refine tendsto_congr_eq ((hterm1.add (Real.tendsto_polylog_two_exp_neg_sub_zeta_div.const_mul
    (riemannZeta 3).re)).div ((tendsto_polylog_exp_neg_nhdsGT_zero
    (by norm_num : (1 : ℝ) < 2)).mul_const (riemannZeta 2).re)
    (mul_ne_zero (by simpa [ζre] using ζre2_ne) (by simpa [ζre] using ζre2_ne)))
    (by dsimp only [ζre]; norm_num; ring) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  dsimp only [Pi.div_apply]; rw [rMap_sub_critR_eq (by norm_num : (2 : ℝ) < 3) hα.1]
  dsimp only [ζre]; norm_num; field_simp [hα.1.ne', (Real.log_neg hα.1 hα.2).ne]; ring

private lemma tendsto_r_sub_critR_three_div :
    Tendsto (fun r ↦ (r - critR 3) / (-saddleAlpha 3 r * Real.log (saddleAlpha 3 r)))
      (nhdsWithin (critR 3) (Set.Ioi (critR 3)))
      (nhds ((riemannZeta 3).re / (riemannZeta 2).re ^ 2)) :=
  (tendsto_rMap_three_sub_critR_div_neg_mul_log.comp (tendsto_saddleAlpha_nhdsGT_critR 3)).congr'
    (by filter_upwards [Ioo_mem_nhdsGT (critR_lt_one 3)] with r hr
        dsimp only [Function.comp_apply]; rw [rMap_saddleAlpha hr.1 hr.2])

/-- Logarithmic scale equivalence for `β = 3`:
`(-Real.log (r - critR 3)) / (-Real.log (saddleAlpha 3 r)) → 1` as `r → critR 3⁺`. -/
theorem tendsto_neg_log_sub_critR_div_neg_log_saddleAlpha :
    Tendsto (fun r ↦ (-Real.log (r - critR 3)) / (-Real.log (saddleAlpha 3 r)))
      (nhdsWithin (critR 3) (Set.Ioi (critR 3))) (nhds 1) := by
  have hy_top := tendsto_neg_log_nhdsGT_zero.comp (tendsto_saddleAlpha_nhdsGT_critR 3)
  refine tendsto_congr_eq (((tendsto_const_nhds (x := (1 : ℝ))).sub (((Real.continuousAt_log
    (div_ne_zero ζre3_ne (pow_ne_zero 2 ζre2_ne))).tendsto.comp
    tendsto_r_sub_critR_three_div).div_atTop hy_top)).sub
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hy_top)) (by norm_num) ?_
  filter_upwards [Ioo_mem_nhdsGT (critR_lt_one 3), eventually_saddleAlpha_lt_one 3] with r hr hα1
  have hα_pos := saddleAlpha_pos hr.1 hr.2; have hlog_neg := Real.log_neg hα_pos hα1
  have hy_pos : 0 < -Real.log (saddleAlpha 3 r) := neg_pos.mpr hlog_neg
  dsimp only [Function.comp_apply, id_eq]
  rw [show -saddleAlpha 3 r * Real.log (saddleAlpha 3 r) =
      saddleAlpha 3 r * (-Real.log (saddleAlpha 3 r)) by ring, Real.log_div (sub_pos.mpr hr.1).ne'
    (mul_pos hα_pos hy_pos).ne', Real.log_mul hα_pos.ne' hy_pos.ne']
  field_simp [hy_pos.ne', hlog_neg.ne]; ring

/-- Small-`(r - critR 3)` asymptotic of `saddleAlpha 3 r`:
`(saddleAlpha 3 r * (-Real.log (r - critR 3))) / (r - critR 3) → ζ(2)^2 / ζ(3)`
as `r → critR 3⁺`. -/
theorem tendsto_saddleAlpha_three_mul_neg_log_div :
    Tendsto (fun r ↦ (saddleAlpha 3 r * (-Real.log (r - critR 3))) / (r - critR 3))
      (nhdsWithin (critR 3) (Set.Ioi (critR 3)))
      (nhds (((riemannZeta 2).re) ^ 2 / (riemannZeta 3).re)) := by
  refine tendsto_congr_eq (tendsto_neg_log_sub_critR_div_neg_log_saddleAlpha.mul
    ((tendsto_rMap_three_sub_critR_div_neg_mul_log.comp (tendsto_saddleAlpha_nhdsGT_critR 3)).inv₀
      (div_ne_zero ζre3_ne (pow_ne_zero 2 ζre2_ne)))) (by rw [one_mul, inv_div]) ?_
  filter_upwards [Ioo_mem_nhdsGT (critR_lt_one 3), eventually_saddleAlpha_lt_one 3] with r hr hα1
  dsimp only [Function.comp_apply]; rw [rMap_saddleAlpha hr.1 hr.2]
  field_simp [(Real.log_neg (saddleAlpha_pos hr.1 hr.2) hα1).ne, (sub_pos.mpr hr.1).ne']

private lemma tendsto_deriv_rMap_three_div_neg_log :
    Tendsto (fun α : ℝ ↦ deriv (rMap 3) α / (-Real.log α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((riemannZeta 3).re / ((riemannZeta 2).re) ^ 2)) := by
  have hL2 := tendsto_polylog_exp_neg_nhdsGT_zero (by norm_num : (1 : ℝ) < 2)
  refine tendsto_congr_eq ((((tendsto_polylog_exp_neg_nhdsGT_zero (by norm_num : (1 : ℝ) < 3)).mul
    tendsto_polylog_one_exp_neg_div_neg_log).sub ((hL2.pow 2).div_atTop
    tendsto_neg_log_nhdsGT_zero)).div (hL2.pow 2) (pow_ne_zero 2 ζre2_ne))
    (by dsimp only [ζre]; norm_num) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  dsimp only [Pi.div_apply]; rw [(hasDerivAt_rMap_alpha 3 hα.1).deriv,
    show (3 : ℝ) - 1 = 2 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num]
  field_simp [(Real.log_neg hα.1 hα.2).ne]; ring

/-- Exact logarithmic scaling of `∂_r^2 φ(3, r)` as `r → critR 3⁺`:
`(-Real.log (r - critR 3)) * ∂_r^2 φ(3, r) → -ζ(2)^3 / ζ(3)^2`. -/
theorem tendsto_deriv_two_thermoPotential_r_three_mul_neg_log :
    Tendsto (fun r ↦ (-Real.log (r - critR 3)) * deriv (deriv (thermoPotential 3)) r)
      (nhdsWithin (critR 3) (Set.Ioi (critR 3)))
      (nhds (-((riemannZeta 2).re) ^ 3 / ((riemannZeta 3).re) ^ 2)) := by
  refine tendsto_congr_eq (tendsto_neg_log_sub_critR_div_neg_log_saddleAlpha.mul
    (((tendsto_id_nhdsGT (critR 3)).mul (tendsto_deriv_rMap_three_div_neg_log.comp
      (tendsto_saddleAlpha_nhdsGT_critR 3))).inv₀ (mul_ne_zero (critR_pos
      (by norm_num : (2 : ℝ) < 3)).ne' (div_ne_zero ζre3_ne (pow_ne_zero 2 ζre2_ne)))).neg) (by
      rw [critR_three_eq]; have h2 := ζre2_ne; have h3 := ζre3_ne
      dsimp only [ζre] at h2 h3; norm_num at h2 h3; field_simp [h2, h3]) ?_
  filter_upwards [Ioo_mem_nhdsGT (critR_lt_one 3), eventually_saddleAlpha_lt_one 3] with r hr hα1
  have hα_pos := saddleAlpha_pos hr.1 hr.2
  dsimp only [Function.comp_apply]; rw [(hasDerivAt_deriv_thermoPotential_r_fluid hr.1 hr.2).deriv]
  field_simp [((critR_nonneg 3).trans_lt hr.1).ne', (deriv_rMap_alpha_pos 3 hα_pos).ne',
    (Real.log_neg hα_pos hα1).ne]

/-- For `β = 3`, `∂_r^2 φ(3, r) → 0` as `r → critR 3⁺` (contrary to the paper's claim of a
logarithmic divergence). -/
theorem tendsto_deriv_two_thermoPotential_r_three_zero :
    Tendsto (fun r ↦ deriv (deriv (thermoPotential 3)) r)
      (nhdsWithin (critR 3) (Set.Ioi (critR 3))) (nhds 0) :=
  (tendsto_deriv_two_thermoPotential_r_three_mul_neg_log.div_atTop
    (tendsto_neg_log_nhdsGT_zero.comp (tendsto_sub_nhdsGT_zero (critR 3)))).congr' (by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : critR 3 < critR 3 + 1)] with r hr
    dsimp only [Function.comp_apply]
    field_simp [(Real.log_neg (sub_pos.mpr hr.1) (by linarith [hr.2])).ne])

/-- Case-2 refutation (`main.tex:437, 675-678`): `∂_r^2 φ(3, r)` does not diverge to `+∞` as
`r → critR 3⁺`. -/
theorem not_tendsto_deriv_two_thermoPotential_three_atTop :
    ¬ Tendsto (fun r ↦ deriv (deriv (thermoPotential 3)) r)
        (nhdsWithin (critR 3) (Set.Ioi (critR 3))) atTop := fun htop ↦ by
  obtain ⟨r, _, _⟩ := ((tendsto_deriv_two_thermoPotential_r_three_zero.eventually
    (Iio_mem_nhds zero_lt_one)).and (htop.eventually (Ici_mem_atTop 1))).exists; linarith

/-- Case-2 refutation (`main.tex:437, 675-678`): `∂_r^2 φ(3, r)` does not diverge to `-∞` as
`r → critR 3⁺`. -/
theorem not_tendsto_deriv_two_thermoPotential_three_atBot :
    ¬ Tendsto (fun r ↦ deriv (deriv (thermoPotential 3)) r)
        (nhdsWithin (critR 3) (Set.Ioi (critR 3))) atBot := fun hbot ↦ by
  obtain ⟨r, _, _⟩ := ((tendsto_deriv_two_thermoPotential_r_three_zero.eventually
    (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))).and
    (hbot.eventually (Iic_mem_atBot (-1)))).exists; linarith

/-- Case-2 refutation of `Eq. (428)` and `Eq. (logs)` (`main.tex:428, 671-678`): for every
`d₁, D : ℝ` with `D ≠ 0`, `∂_r^2 φ(3, r)` cannot match `-d₁ + D + D * log(r - critR 3) + o(1)` or
`D * log(r - critR 3) + o(log(r - critR 3))` as `r → critR 3⁺`. -/
theorem eq_428_eq_logs_paper_disproof (d₁ D : ℝ) (hD : D ≠ 0) :
    ¬ Tendsto (fun r ↦ deriv (deriv (thermoPotential 3)) r -
        (-d₁ + D + D * Real.log (r - critR 3)))
      (nhdsWithin (critR 3) (Set.Ioi (critR 3))) (nhds 0) ∧
    ¬ ((fun r ↦ deriv (deriv (thermoPotential 3)) r - D * Real.log (r - critR 3))
      =o[nhdsWithin (critR 3) (Set.Ioi (critR 3))] (fun r ↦ Real.log (r - critR 3))) := by
  have hlog : Tendsto (fun r ↦ Real.log (r - critR 3))
      (nhdsWithin (critR 3) (Set.Ioi (critR 3))) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_sub_nhdsGT_zero (critR 3))
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hlin : Tendsto (fun r ↦ Real.log (r - critR 3))
        (nhdsWithin (critR 3) (Set.Ioi (critR 3))) (nhds (-((-d₁ + D) / D))) :=
      tendsto_congr_eq (((tendsto_deriv_two_thermoPotential_r_three_zero.sub h1).sub_const
        (-d₁ + D)).div_const D) (by rw [sub_self, zero_sub, neg_div])
        (Eventually.of_forall fun r ↦ by field_simp [hD]; ring)
    obtain ⟨r, _, _⟩ := ((hlin.eventually (Ioi_mem_nhds (sub_one_lt _))).and
      (hlog.eventually (Iic_mem_atBot (-((-d₁ + D) / D) - 1)))).exists; linarith
  · have hsub := h2.tendsto_div_nhds_zero.sub
      (tendsto_deriv_two_thermoPotential_r_three_zero.div_atBot hlog); rw [sub_zero] at hsub
    exact hD (neg_eq_zero.mp (tendsto_const_nhds_iff.mp (hsub.congr' (by
      filter_upwards [hlog.eventually_lt_atBot 0] with r hr; field_simp [hr.ne]; ring))))

private lemma tendsto_mul_polylog_one_pow_nhdsGT_zero (k : ℕ) :
    Tendsto (fun α : ℝ ↦ α * Real.polylog 1 (Real.exp (-α)) ^ k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine tendsto_congr_eq ((tendsto_mul_neg_log_pow_nhdsGT_zero k).mul
    (tendsto_polylog_one_exp_neg_div_neg_log.pow k)) (by rw [one_pow, mul_one]) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k (neg_ne_zero.mpr
    (Real.log_neg hα.1 hα.2).ne))]

private lemma tendsto_mul_deriv_two_rMap_three :
    Tendsto (fun α : ℝ ↦ α * deriv (deriv (rMap 3)) α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(riemannZeta 3).re / ((riemannZeta 2).re) ^ 2)) := by
  have hL3 := tendsto_polylog_exp_neg_nhdsGT_zero (by norm_num : (1 : ℝ) < 3)
  have hL2 := tendsto_polylog_exp_neg_nhdsGT_zero (by norm_num : (1 : ℝ) < 2)
  refine tendsto_congr_eq (((((hL3.const_mul 2).mul (tendsto_mul_polylog_one_pow_nhdsGT_zero 2)).sub
    ((hL2.pow 2).mul (tendsto_mul_polylog_one_pow_nhdsGT_zero 1))).sub
    ((hL3.mul hL2).mul tendsto_polylog_zero_exp_neg_mul)).div (hL2.pow 3) (pow_ne_zero 3 ζre2_ne))
    (by have h2 := ζre2_ne; dsimp only [ζre] at h2 ⊢; norm_num at h2 ⊢; field_simp [h2])
    (eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ by
      dsimp only [Pi.div_apply]; rw [(hasDerivAt_deriv_rMap_alpha 3 hα).deriv,
        show (3 : ℝ) - 1 = 2 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num,
        show (3 : ℝ) - 3 = 0 by norm_num]; simp only [pow_one]; ring)

/-- True third-order logarithmic divergence rate for `β = 3`:
`((r - critR 3) * (-Real.log (r - critR 3)) ^ 2) * ∂_r^3 φ(3, r) → -ζ(2)^3 / ζ(3)^2`
as `r → critR 3⁺`. -/
theorem tendsto_deriv_three_thermoPotential_r_three_mul :
    Tendsto (fun r ↦ ((r - critR 3) * (-Real.log (r - critR 3)) ^ 2) *
        deriv^[3] (thermoPotential 3) r)
      (nhdsWithin (critR 3) (Set.Ioi (critR 3)))
      (nhds (-((riemannZeta 2).re) ^ 3 / ((riemannZeta 3).re) ^ 2)) := by
  have hα := tendsto_saddleAlpha_nhdsGT_critR 3
  have hd1 := tendsto_deriv_rMap_three_div_neg_log.comp hα
  refine tendsto_congr_eq ((tendsto_r_sub_critR_three_div.mul
    (tendsto_neg_log_sub_critR_div_neg_log_saddleAlpha.pow 2)).mul
    ((((tendsto_mul_neg_log_pow_nhdsGT_zero 2).comp hα).mul (hd1.pow 2) |>.add
      ((tendsto_id_nhdsGT (critR 3)).mul (tendsto_mul_deriv_two_rMap_three.comp hα))).div
      (((tendsto_id_nhdsGT (critR 3)).pow 2).mul (hd1.pow 3)) (by
        rw [critR_three_eq]; exact mul_ne_zero (pow_ne_zero 2 (div_ne_zero ζre3_ne ζre2_ne))
          (pow_ne_zero 3 (div_ne_zero ζre3_ne (pow_ne_zero 2 ζre2_ne)))))) (by
      have h2 := ζre2_ne; have h3 := ζre3_ne; dsimp only [ζre] at h2 h3; norm_num at h2 h3
      rw [critR_three_eq]; field_simp [h2, h3]; ring) ?_
  filter_upwards [Ioo_mem_nhdsGT (critR_lt_one 3), eventually_saddleAlpha_lt_one 3] with r hr hα1
  have hα_pos := saddleAlpha_pos hr.1 hr.2
  change _ = ((r - critR 3) * (-Real.log (r - critR 3)) ^ 2) *
    deriv (fun x ↦ deriv (deriv (thermoPotential 3)) x) r
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [(hasDerivAt_deriv_two_thermoPotential_r_fluid hr.1 hr.2).deriv]
  field_simp [((critR_nonneg 3).trans_lt hr.1).ne', (deriv_rMap_alpha_pos 3 hα_pos).ne',
    hα_pos.ne', (Real.log_neg hα_pos hα1).ne]

/-- For `β = 3`, `∂_r^3 φ(3, r) → -∞` (`atBot`) as `r → critR 3⁺`. -/
theorem tendsto_deriv_three_thermoPotential_r_three_atBot :
    Tendsto (fun r ↦ deriv^[3] (thermoPotential 3) r)
      (nhdsWithin (critR 3) (Set.Ioi (critR 3))) atBot :=
  tendsto_atBot_of_mul_pos_tendsto_neg (div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (pow_pos (ζre_pos (by norm_num : (1 : ℝ) < 2)) 3))
      (sq_pos_of_ne_zero ζre3_ne))
    (by simpa [mul_comm, ζre] using tendsto_deriv_three_thermoPotential_r_three_mul)
    ((tendsto_mul_neg_log_pow_nhdsGT_zero 2).comp (tendsto_sub_nhdsGT_zero (critR 3)))
    (by filter_upwards [Ioo_mem_nhdsGT (by linarith : critR 3 < critR 3 + 1)] with r hr
        have hs := sub_pos.mpr hr.1; exact mul_pos hs (sq_pos_of_ne_zero
          (neg_ne_zero.mpr (Real.log_neg hs (by linarith [hr.2])).ne)))

/-! ### Regime `β > 3` (2nd-Order Jump, Subleading Singularities, and Global Non-Smoothness) -/

/-- Strict convexity/determinant positivity `ζ(β) ζ(β - 2) - ζ(β - 1)^2 > 0` for `β > 3`. -/
theorem zeta_det_pos {β : ℝ} (hβ3 : 3 < β) :
    0 < (riemannZeta (β : ℂ)).re * (riemannZeta ((β - 2 : ℝ) : ℂ)).re -
      ((riemannZeta ((β - 1 : ℝ) : ℂ)).re) ^ 2 := by
  let w : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ (-β)
  let S (j N : ℕ) : ℝ := ∑ i ∈ Finset.range N, w i * (i + 1 : ℝ) ^ j
  have hS : ∀ j ≤ 2, Tendsto (S j) atTop (nhds (ζre (β - j))) := fun j hj ↦ by
    have hj1 : 1 < β - j := by have : (j : ℝ) ≤ 2 := mod_cast hj; linarith
    have hsum := ((Real.summable_polylog_term_one_iff (β - j)).2 hj1).hasSum.tendsto_sum_nat
    rw [← Real.polylog_def, Real.polylog_one_right_eq_re_riemannZeta hj1] at hsum
    refine hsum.congr' (Eventually.of_forall fun N ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
    dsimp [w, S]; rw [one_pow, one_div, ← Real.rpow_neg (by positivity),
      show -(β - (j : ℝ)) = -β + j by ring, Real.rpow_add (by positivity), Real.rpow_natCast]
  have hlb : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (-β) / 2 ≤ S 0 N * S 2 N - S 1 N ^ 2 :=
    eventually_atTop.mpr ⟨2, fun N hN ↦ by
      have hid : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          w i * w j * ((i + 1 : ℝ) - (j + 1 : ℝ)) ^ 2 = 2 * (S 0 N * S 2 N - S 1 N ^ 2) := by
        simp_rw [show ∀ i j, w i * w j * ((i + 1 : ℝ) - (j + 1 : ℝ)) ^ 2 =
          (w i * (i + 1 : ℝ) ^ 2) * w j + w i * (w j * (j + 1 : ℝ) ^ 2) -
          2 * ((w i * (i + 1 : ℝ)) * (w j * (j + 1 : ℝ))) from fun _ _ ↦ by ring]
        simp only [S, pow_zero, pow_one, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul]; ring
      have h01 : (2 : ℝ) ^ (-β) = w 0 * w 1 * (((0 : ℕ) : ℝ) + 1 - ((1 : ℕ) + 1 : ℝ)) ^ 2 := by
        dsimp [w]; norm_num
      have hge1 : (2 : ℝ) ^ (-β) ≤
          ∑ j ∈ Finset.range N, w 0 * w j * (((0 : ℕ) : ℝ) + 1 - (j + 1 : ℝ)) ^ 2 :=
        h01 ▸ Finset.single_le_sum
          (f := fun j ↦ w 0 * w j * (((0 : ℕ) : ℝ) + 1 - (j + 1 : ℝ)) ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 1 < N))
      linarith [hge1.trans (Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.range N,
        w i * w j * ((i + 1 : ℝ) - (j + 1 : ℝ)) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr (by omega : 0 < N)))]⟩
  exact lt_of_lt_of_le (by positivity) (ge_of_tendsto (by
    simpa [ζre] using
      ((hS 0 (by omega)).mul (hS 2 (by omega))).sub ((hS 1 (by omega)).pow 2)) hlb)

/-- Finite second-order jump value (`Eq. (b3d)`) for `β > 3`:
`∂_r^2 φ(β, r) → -ζ(β - 1)^3 / (ζ(β) * (ζ(β) ζ(β - 2) - ζ(β - 1)^2)) < 0` as `r → critR β⁺`. -/
theorem tendsto_deriv_two_thermoPotential_r_gt_three {β : ℝ} (hβ3 : 3 < β) :
    Tendsto (fun r ↦ deriv (deriv (thermoPotential β)) r)
      (nhdsWithin (critR β) (Set.Ioi (critR β)))
      (nhds (-((riemannZeta ((β - 1 : ℝ) : ℂ)).re) ^ 3 /
        ((riemannZeta (β : ℂ)).re *
          ((riemannZeta (β : ℂ)).re * (riemannZeta ((β - 2 : ℝ) : ℂ)).re -
            ((riemannZeta ((β - 1 : ℝ) : ℂ)).re) ^ 2)))) := by
  have hα := tendsto_saddleAlpha_nhdsGT_critR β
  have hL0 := (tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β)).comp hα
  have hL1 := (tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 1)).comp hα
  refine (((hL1.pow 3).neg).div (hL0.mul ((hL0.mul ((tendsto_polylog_exp_neg_nhdsGT_zero
    (by linarith : 1 < β - 2)).comp hα)).sub (hL1.pow 2))) (mul_ne_zero (ζre_pos
    (by linarith)).ne' (zeta_det_pos hβ3).ne')).congr'
    (by filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with r hr
        exact (deriv_two_thermoPotential_r_fluid_eq_polylog hr.1 hr.2).symm)

private lemma tendsto_rMap_sub_critR_div_gt_three {β : ℝ} (hβ3 : 3 < β) :
    Tendsto (fun α ↦ (rMap β α - critR β) / α) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ζdet β / ζre (β - 1) ^ 2)) := by
  have h1 := tendsto_polylog_exp_neg_sub_zeta_div_of_two_lt (by linarith : 2 < β - 1)
  rw [show (β - 1 : ℝ) - 1 = β - 2 by ring] at h1
  have hz1 : ζre (β - 1) ≠ 0 := (ζre_pos (by linarith)).ne'
  refine tendsto_congr_eq ((((tendsto_polylog_exp_neg_sub_zeta_div_of_two_lt (by linarith : 2 < β)
    ).mul_const (ζre (β - 1))).sub (h1.const_mul (ζre β))).div ((tendsto_polylog_exp_neg_nhdsGT_zero
      (by linarith : 1 < β - 1)).mul_const (ζre (β - 1))) (mul_ne_zero hz1 hz1))
    (by dsimp only [ζdet]; ring) (eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ by
      dsimp only [Pi.div_apply]; rw [rMap_sub_critR_eq (by linarith) hα]
      field_simp [hα.ne', polylog_exp_neg_ne (β - 1) hα, hz1])

/-- Linear asymptotic of `saddleAlpha β r` for `β > 3`:
`saddleAlpha β r / (r - critR β) → ζ(β - 1)^2 / (ζ(β) ζ(β - 2) - ζ(β - 1)^2)`
as `r → critR β⁺`. -/
theorem tendsto_saddleAlpha_div_gt_three {β : ℝ} (hβ3 : 3 < β) :
    Tendsto (fun r ↦ saddleAlpha β r / (r - critR β))
      (nhdsWithin (critR β) (Set.Ioi (critR β)))
      (nhds (((riemannZeta ((β - 1 : ℝ) : ℂ)).re) ^ 2 /
        ((riemannZeta (β : ℂ)).re * (riemannZeta ((β - 2 : ℝ) : ℂ)).re -
          ((riemannZeta ((β - 1 : ℝ) : ℂ)).re) ^ 2))) :=
  tendsto_congr_eq (((tendsto_rMap_sub_critR_div_gt_three hβ3).comp
    (tendsto_saddleAlpha_nhdsGT_critR β)).inv₀
    (div_pos (zeta_det_pos hβ3) (sq_pos_of_ne_zero (ζre_pos (by linarith)).ne')).ne')
    (inv_div _ _) (by
      filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with r hr
      simp [Function.comp_apply, rMap_saddleAlpha hr.1 hr.2, inv_div])

private noncomputable def zetaRegIntSeries (m : ℕ) (α : ℝ) : ℝ :=
  (Complex.zetaSeriesWithoutPole m (-(α : ℂ))).re +
    (-1 : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) * (harmonic (m - 1) : ℝ) * α ^ (m - 1)
private lemma contDiffAt_zetaRegIntSeries_zero {m : ℕ} (hm : 1 ≤ m) :
    ContDiffAt ℝ ∞ (zetaRegIntSeries m) 0 :=
  (contDiffAt_re_neg_zero fun _ hz ↦ by
    have hd := Complex.hasDerivAt_zetaSeriesWithoutPole (m - 1)
      (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    rw [show (m - 1) + 1 = m by omega] at hd
    exact hd.differentiableAt.differentiableWithinAt).add
    ((contDiff_const.mul (contDiff_id.pow (m - 1))).contDiffAt (x := 0))
private lemma zetaRegIntSeries_zero {m : ℕ} (hm : 2 ≤ m) :
    zetaRegIntSeries m 0 = ζre m := by
  simp [ζre, zetaRegIntSeries, Complex.zetaSeriesWithoutPole_zero_of_ne_one (by omega : m ≠ 1),
    zero_pow (by omega : m - 1 ≠ 0)]
private lemma hasDerivAt_zetaRegIntSeries_zero {m : ℕ} (hm : 3 ≤ m) :
    HasDerivAt (zetaRegIntSeries m) (-ζre (m - 1 : ℕ)) 0 := by
  have h0 : HasDerivAt (Complex.zetaSeriesWithoutPole m)
      (Complex.zetaSeriesWithoutPole (m - 1) 0) 0 := by
    simpa [show m - 1 + 1 = m by omega] using Complex.hasDerivAt_zetaSeriesWithoutPole
      (m - 1) (by simpa [norm_zero] using two_pi_pos : ‖(0 : ℂ)‖ < 2 * Real.pi)
  rw [Complex.zetaSeriesWithoutPole_zero_of_ne_one (by omega : m - 1 ≠ 1)] at h0
  refine (((hasDerivAt_re_neg_zero h0).add ((hasDerivAt_pow (m - 1) (0 : ℝ)).const_mul _))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [ζre]; simp [Complex.ofReal_natCast, zero_pow (by omega : m - 1 - 1 ≠ 0)]
private lemma tendsto_polylog_int_sub_reg_div {m j : ℕ} (hm : 2 ≤ m) (hjm : j ≤ m - 1) :
    Tendsto (fun α : ℝ ↦ (Real.polylog (m : ℝ) (Real.exp (-α)) - zetaRegIntSeries m α) /
        (α ^ j * Real.log α)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if j = m - 1 then -((-1 : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) else 0)) := by
  have hlim : Tendsto (fun α : ℝ ↦ -((-1 : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
      α ^ (m - 1 - j)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if j = m - 1 then -((-1 : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) else 0)) := by
    split_ifs with h
    · subst h; simp
    · simpa [zero_pow (by omega : m - 1 - j ≠ 0)] using (((continuous_pow (m - 1 - j)).continuousAt
        (x := (0 : ℝ)).tendsto).mono_left nhdsWithin_le_nhds).const_mul
        (-((-1 : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)))
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one two_pi_pos)] with α hα
  have hc := Complex.polylog_exp_eq_harmonic_add_tsum hm (by simpa using hα.1.le)
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hα.1.ne')) (by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hα.1.le]
      exact hα.2.trans_le (min_le_right _ _))
  dsimp only [zetaRegIntSeries]
  rw [Real.polylog_eq_re_complexPolylog m (abs_exp_neg_lt_one hα.1), Complex.ofReal_natCast,
    Complex.ofReal_exp, Complex.ofReal_neg, hc, Complex.add_re,
    show (-(α : ℂ)) ^ (m - 1) / ((m - 1).factorial : ℂ) * ((harmonic (m - 1) : ℂ) -
      Complex.log (-(-(α : ℂ)))) = ((((-1 : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) *
      ((harmonic (m - 1) : ℝ) - Real.log α) * α ^ (m - 1)) : ℝ) : ℂ) by
      rw [neg_neg, ← Complex.ofReal_log hα.1.le, neg_pow]; push_cast; ring, Complex.ofReal_re,
    show α ^ (m - 1) = α ^ j * α ^ (m - 1 - j) by rw [← pow_add, Nat.add_sub_of_le hjm]]
  field_simp [hα.1.ne', (Real.log_neg hα.1 (hα.2.trans_le (min_le_left _ _))).ne]; ring
private noncomputable def taylorPoly (f : ℝ → ℝ) (k : ℕ) (s : Set ℝ) (x₀ : ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    Polynomial.C (((i.factorial : ℝ)⁻¹) * iteratedDerivWithin i f s x₀) * Polynomial.X ^ i
private lemma natDegree_taylorPoly_le (f : ℝ → ℝ) (k : ℕ) (s : Set ℝ) (x₀ : ℝ) :
    (taylorPoly f k s x₀).natDegree ≤ k := Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hi ↦
  (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
private lemma eval_taylorPoly_eq (f : ℝ → ℝ) (k : ℕ) (s : Set ℝ) (x₀ x : ℝ) :
    (taylorPoly f k s x₀).eval (x - x₀) = taylorWithinEval f k s x₀ x := by
  rw [taylorPoly, taylor_within_apply, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]; ring
private lemma tendsto_eval_div_pow_natTrailingDegree (R : Polynomial ℝ) :
    Tendsto (fun t : ℝ ↦ R.eval t / t ^ R.natTrailingDegree)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (R.coeff R.natTrailingDegree)) := by
  set k := R.natTrailingDegree; let Q : Polynomial ℝ := ∑ i ∈ Finset.range (R.natDegree + 1),
    Polynomial.C (R.coeff i) * Polynomial.X ^ (i - k)
  have hQ0 : Q.eval 0 = R.coeff k := by
    dsimp only [Q]; rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single k (fun i _ hi ↦
      by rcases lt_or_gt_of_ne hi with h | h
         · simp [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h]
         · simp [zero_pow (by omega : i - k ≠ 0)])
      fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Polynomial.natTrailingDegree_le_natDegree R))) hk]; simp [k]
  refine (hQ0 ▸ (Q.continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds)).congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  dsimp only [Q]; rw [Polynomial.eval_eq_sum_range (p := R), Finset.sum_div,
    ← Polynomial.coe_evalRingHom, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : i < k
  · simp [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hik]
  · simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    rw [← pow_sub_mul_pow t (by omega : k ≤ i)]; field_simp [ht.ne']
private lemma eventually_pow_ne_zero (k : ℕ) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ^ k ≠ 0 :=
  eventually_nhdsWithin_of_forall fun _ (ht : 0 < _) ↦ pow_ne_zero _ ht.ne'
private lemma eventually_pow_mul_log_ne_zero (k : ℕ) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ^ k * Real.log t ≠ 0 := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact mul_ne_zero (pow_ne_zero _ ht.1.ne') (Real.log_neg ht.1 ht.2).ne
private lemma not_tendsto_poly_div (R : Polynomial ℝ) {ψ : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hψ : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ψ t ≠ 0)
    (hcmp : (fun t ↦ t ^ R.natTrailingDegree) =o[nhdsWithin 0 (Set.Ioi 0)] ψ ∨
      ψ =o[nhdsWithin 0 (Set.Ioi 0)] (fun t ↦ t ^ R.natTrailingDegree)) :
    ¬ Tendsto (fun t : ℝ ↦ R.eval t / ψ t) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  intro hlim; by_cases hR : R = 0
  · subst hR; exact hL (by simpa using hlim : (0 : ℝ) = L).symm
  · have hp := tendsto_eval_div_pow_natTrailingDegree R
    have hev := (eventually_pow_ne_zero R.natTrailingDegree).and hψ; rcases hcmp with h | h
    · exact hL (tendsto_nhds_unique hlim (tendsto_congr_eq (hp.mul h.tendsto_div_nhds_zero)
        (mul_zero _) (hev.mono fun _ ⟨h1, h2⟩ ↦ by field_simp [h1, h2])))
    · exact (Polynomial.trailingCoeff_ne_zero.mpr hR) (tendsto_nhds_unique hp (tendsto_congr_eq
        (hlim.mul h.tendsto_div_nhds_zero) (mul_zero _)
        (hev.mono fun _ ⟨h1, h2⟩ ↦ by field_simp [h1, h2])))
private lemma isLittleO_rpow_nhdsGT_zero {a b : ℝ} (hab : a < b) :
    (fun x : ℝ ↦ x ^ b) =o[nhdsWithin 0 (Set.Ioi 0)] (fun x ↦ x ^ a) :=
  isLittleO_of_ne_zero (eventually_nhdsWithin_of_forall fun _ (h : 0 < _) ↦
    (Real.rpow_pos_of_pos h _).ne') ((tendsto_rpow_nhdsGT_zero_of_pos (sub_pos.mpr hab)).congr'
    (eventually_nhdsWithin_of_forall fun _ (h : 0 < _) ↦ Real.rpow_sub h b a))
private lemma not_tendsto_poly_div_rpow (R : Polynomial ℝ) {p L : ℝ}
    (hp_nat : ∀ k : ℕ, p ≠ k) (hL : L ≠ 0) :
    ¬ Tendsto (fun t : ℝ ↦ R.eval t / t ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  refine not_tendsto_poly_div R hL (eventually_nhdsWithin_of_forall fun _ (h : 0 < _) ↦
    (Real.rpow_pos_of_pos h _).ne') ?_
  rcases lt_or_gt_of_ne (hp_nat R.natTrailingDegree) with h | h
  · exact Or.inl (by simpa [Real.rpow_natCast] using isLittleO_rpow_nhdsGT_zero h)
  · exact Or.inr (by simpa [Real.rpow_natCast] using isLittleO_rpow_nhdsGT_zero h)
private lemma not_tendsto_poly_div_pow_mul_log (R : Polynomial ℝ) {k₀ : ℕ} {L : ℝ} (hL : L ≠ 0) :
    ¬ Tendsto (fun t : ℝ ↦ R.eval t / (t ^ k₀ * Real.log t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  have hψ := eventually_pow_mul_log_ne_zero k₀
  refine not_tendsto_poly_div R hL hψ ?_; set k := R.natTrailingDegree
  rcases lt_or_ge k k₀ with hk | hk
  · refine Or.inr (isLittleO_of_ne_zero (eventually_pow_ne_zero k) (tendsto_congr_eq
      (((continuous_pow (k₀ - k - 1)).continuousAt (x := (0 : ℝ)).tendsto.mono_left
        nhdsWithin_le_nhds).mul (tendsto_mul_neg_log_pow_nhdsGT_zero 1).neg)
      (by rw [neg_zero, mul_zero]) (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        dsimp only; rw [← pow_sub_mul_pow t hk.le, show t ^ (k₀ - k) = t ^ (k₀ - k - 1) * t by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; field_simp [pow_ne_zero _ ht.ne'])))
  · refine Or.inl (isLittleO_of_ne_zero hψ ((((continuous_pow (k - k₀)).continuousAt
      (x := (0 : ℝ)).tendsto).mono_left nhdsWithin_le_nhds).div_atBot
      Real.tendsto_log_nhdsGT_zero |>.congr' ?_))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [← pow_sub_mul_pow t hk]; field_simp [pow_ne_zero _ ht.1.ne', (Real.log_neg ht.1 ht.2).ne]
private lemma contDiffWithinAt_Ici_deriv_two_taylor {f : ℝ → ℝ} {r_c : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hf : ContDiffWithinAt ℝ m f (Set.Ici r_c) r_c) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ m - 2 ∧
      (fun r ↦ deriv (deriv f) r - Q.eval (r - r_c)) =o[nhdsWithin r_c (Set.Ioi r_c)]
        (fun r ↦ (r - r_c) ^ (m - 2)) := by
  obtain ⟨u, huo, hxu, hcd⟩ := hf.contDiffOn' (le_refl _) (by simp)
  rw [Set.insert_eq_of_mem Set.self_mem_Ici] at hcd
  obtain ⟨v, hv, hv_sub⟩ := Metric.isOpen_iff.mp huo r_c hxu
  let s : Set ℝ := Set.Icc r_c (r_c + v / 2)
  have hcd_s : ContDiffOn ℝ m f s := hcd.mono fun x hx ↦ ⟨hx.1, hv_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2])⟩
  have hus : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hcast : ∀ a b : ℕ, a + 1 ≤ b → ((a : ℕ∞ω) + 1 ≤ (b : ℕ∞ω)) := fun a b hab ↦ by
    rw [← Nat.cast_succ]; exact_mod_cast hab
  let g : ℝ → ℝ := iteratedDerivWithin 2 f s
  have hg_cd : ContDiffOn ℝ (m - 2 : ℕ) g s := by
    rw [show g = derivWithin (derivWithin f s) s from
      by dsimp [g]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]]
    exact (hcd_s.derivWithin hus (hcast (m - 1) m (by omega))).derivWithin hus
      (hcast (m - 2) (m - 1) (by omega))
  have htay := (taylor_isLittleO (convex_Icc r_c (r_c + v / 2)) (Set.left_mem_Icc.mpr (by linarith))
    hg_cd).mono (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsGT (by linarith)) Set.Ioo_subset_Icc_self)))
  refine ⟨taylorPoly g (m - 2) s r_c, natDegree_taylorPoly_le _ _ _ _, htay.congr' ?_ .rfl⟩
  filter_upwards [Ioo_mem_nhdsGT (by linarith : r_c < r_c + v / 2)] with r hr
  have hcd2 : ContDiffAt ℝ (2 : ℕ) f r := (hcd_s.contDiffAt (mem_nhds_iff.mpr
    ⟨_, Set.Ioo_subset_Icc_self, isOpen_Ioo, hr⟩)).of_le (by exact_mod_cast hm)
  rw [show g r = deriv (deriv f) r from by
    dsimp [g]; rw [iteratedDerivWithin_eq_iteratedDeriv hus hcd2 (Set.Ioo_subset_Icc_self hr),
      iteratedDeriv_succ, iteratedDeriv_one], eval_taylorPoly_eq]
private noncomputable def critSecondF (p : ℝ × ℝ × ℝ) : ℝ :=
  -p.2.1 ^ 3 / (p.1 * (p.1 * p.2.2 - p.2.1 ^ 2))
private noncomputable def scaleEquiv (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  { toFun := (c * ·), invFun := (c⁻¹ * ·), map_add' := mul_add c,
    map_smul' := fun _ _ ↦ by simp [smul_eq_mul]; ring,
    left_inv := fun _ ↦ by field_simp [hc], right_inv := fun _ ↦ by field_simp [hc],
    continuous_toFun := continuous_const_mul c, continuous_invFun := continuous_const_mul c⁻¹ }
private lemma tendsto_norm_lip_sub_div {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Filter α} {Φ : E → ℝ} {u v : α → E} {d : α → ℝ} {p : E}
    (hΦ : ContDiffAt ℝ ∞ Φ p) (hu : Tendsto u L (nhds p)) (hv : Tendsto v L (nhds p))
    (huv : Tendsto (fun x ↦ ‖u x - v x‖ / ‖d x‖) L (nhds 0)) :
    Tendsto (fun x ↦ ‖(Φ (u x) - Φ (v x)) / d x‖) L (nhds 0) := by
  obtain ⟨K, t, ht, hLip⟩ := (hΦ.of_le (by simp)).exists_lipschitzOnWith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using huv.const_mul (K : ℝ)) (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hu.eventually ht, hv.eventually ht] with x h1 h2
  rw [norm_div, ← mul_div_assoc]; exact div_le_div_of_nonneg_right
    (by simpa [dist_eq_norm] using hLip.dist_le_mul _ h1 _ h2) (norm_nonneg _)
private lemma subleading_deriv_two_engine {β : ℝ} (hβ3 : 3 < β)
    {g₀ g₁ g₂ ψ ψ_r : ℝ → ℝ} {k : ℕ} {cδ cψ : ℝ}
    (hg₀_cd : ContDiffAt ℝ ∞ g₀ 0) (hg₁_cd : ContDiffAt ℝ ∞ g₁ 0) (hg₂_cd : ContDiffAt ℝ ∞ g₂ 0)
    (hg₀_0 : g₀ 0 = ζre β) (hg₁_0 : g₁ 0 = ζre (β - 1)) (hg₂_0 : g₂ 0 = ζre (β - 2))
    (hg₀_d : HasDerivAt g₀ (-ζre (β - 1)) 0) (hg₁_d : HasDerivAt g₁ (-ζre (β - 2)) 0)
    (hδ₀ : (fun α ↦ Real.polylog β (Real.exp (-α)) - g₀ α) =o[nhdsWithin 0 (Set.Ioi 0)] ψ)
    (hδ₁ : (fun α ↦ Real.polylog (β - 1) (Real.exp (-α)) - g₁ α) =o[nhdsWithin 0 (Set.Ioi 0)] ψ)
    (hδ₂ : Tendsto (fun α ↦ (Real.polylog (β - 2) (Real.exp (-α)) - g₂ α) / ψ α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds cδ))
    (hψ_r : Tendsto (fun r ↦ ψ (saddleAlpha β r) / ψ_r (r - critR β))
      (nhdsWithin (critR β) (Set.Ioi (critR β))) (nhds cψ))
    (hψ_ne : ∀ᶠ α in nhdsWithin 0 (Set.Ioi 0), ψ α ≠ 0)
    (ho_pow : (fun r ↦ (r - critR β) ^ k) =o[nhdsWithin (critR β) (Set.Ioi (critR β))]
      (fun r ↦ ψ_r (r - critR β))) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧
      Tendsto (fun r ↦ (deriv (deriv (thermoPotential β)) r - P.eval (r - critR β)) /
          ψ_r (r - critR β))
        (nhdsWithin (critR β) (Set.Ioi (critR β)))
        (nhds (ζre (β - 1) ^ 3 / ζdet β ^ 2 * cδ * cψ)) := by
  let r_c := critR β; have hz0 := ζre_pos (by linarith : 1 < β)
  have hz1 := ζre_pos (by linarith : 1 < β - 1); have hΔ := zeta_det_pos hβ3
  have hb₁ : 0 < ζdet β / ζre (β - 1) ^ 2 := div_pos hΔ (by positivity)
  have hF_cd : ContDiffAt ℝ ∞ critSecondF (ζre β, ζre (β - 1), ζre (β - 2)) :=
    (contDiffAt_snd.fst.pow 3).neg.div (contDiffAt_fst.mul
      ((contDiffAt_fst.mul contDiffAt_snd.snd).sub (contDiffAt_snd.fst.pow 2)))
      (mul_ne_zero hz0.ne' hΔ.ne')
  have hα := tendsto_saddleAlpha_nhdsGT_critR β
  have hL0 := tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β)
  have hL1 := tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 1)
  have hL2 := tendsto_polylog_exp_neg_nhdsGT_zero (by linarith : 1 < β - 2)
  have hgt : ∀ {g : ℝ → ℝ} {c}, ContDiffAt ℝ ∞ g 0 → g 0 = c →
      Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := fun hc h0 ↦
    h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg₀_t := hgt hg₀_cd hg₀_0; have hg₁_t := hgt hg₁_cd hg₁_0; have hg₂_t := hgt hg₂_cd hg₂_0
  let R_reg : ℝ → ℝ := fun α ↦ g₀ α / g₁ α
  have hR_cd : ContDiffAt ℝ ∞ R_reg 0 := hg₀_cd.div hg₁_cd (hg₁_0 ▸ hz1.ne')
  have hR0 : R_reg 0 = r_c := by
    dsimp [R_reg, r_c]; rw [hg₀_0, hg₁_0, critR_of_gt_two (by linarith)]; rfl
  have hR_d : HasDerivAt R_reg (ζdet β / ζre (β - 1) ^ 2) 0 :=
    (hg₀_d.div hg₁_d (hg₁_0 ▸ hz1.ne')).congr_deriv (by
      rw [hg₀_0, hg₁_0]; dsimp only [ζdet]; field_simp [hz1.ne']; ring)
  have hf' : HasFDerivAt R_reg (scaleEquiv _ hb₁.ne' : ℝ →L[ℝ] ℝ) 0 :=
    hR_d.hasFDerivAt.congr_fderiv (by ext; simp [scaleEquiv, smul_eq_mul, mul_comm])
  let α_reg : ℝ → ℝ := hR_cd.localInverse hf' (by simp)
  have hα_reg_cd : ContDiffAt ℝ ∞ α_reg r_c := hR0 ▸ hR_cd.to_localInverse hf' (by simp)
  have hα_reg_0 : α_reg r_c = 0 := hR0 ▸ hR_cd.localInverse_apply_image hf' (by simp)
  have hα_left := (hR_cd.hasStrictFDerivAt hf' (by simp)).eventually_left_inverse
  let Φ_reg : ℝ → ℝ := critSecondF ∘ fun α ↦ (g₀ α, g₁ α, g₂ α)
  have hΦ_cd : ContDiffAt ℝ ∞ Φ_reg 0 := (show ContDiffAt ℝ ∞ critSecondF (g₀ 0, g₁ 0, g₂ 0) by
    rw [hg₀_0, hg₁_0, hg₂_0]; exact hF_cd).comp (0 : ℝ) (hg₀_cd.prodMk (hg₁_cd.prodMk hg₂_cd))
  let S_reg : ℝ → ℝ := fun r ↦ Φ_reg (α_reg r)
  obtain ⟨u, hu, hS_on⟩ := ((hα_reg_0 ▸ hΦ_cd).comp r_c hα_reg_cd).contDiffOn
    (by simp : ((k : ℕ) : ℕ∞ω) ≤ ∞) (by simp)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let P : Polynomial ℝ := taylorPoly S_reg k (Metric.closedBall r_c δ) r_c
  have hPiece1 : Tendsto (fun r ↦ (S_reg r - P.eval (r - r_c)) / ψ_r (r - r_c))
      (nhdsWithin r_c (Set.Ioi r_c)) (nhds 0) :=
    ((((taylor_isLittleO (convex_closedBall _ _) (Metric.mem_closedBall_self hδ.le)
      (hS_on.mono hδ_sub)).mono (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset
        (Ioo_mem_nhdsGT (by linarith : r_c < r_c + δ)) fun _ hx ↦ Metric.mem_closedBall.mpr
          (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2]))))).congr
      (fun r ↦ by dsimp only [Function.comp_def, S_reg]; rw [eval_taylorPoly_eq])
      (fun _ ↦ rfl)).trans ho_pow).tendsto_div_nhds_zero
  have hscale : ∀ {A : ℝ → ℝ}, Tendsto (fun r ↦ ‖A r / ψ (saddleAlpha β r)‖)
      (nhdsWithin r_c (Set.Ioi r_c)) (nhds 0) →
      Tendsto (fun r ↦ A r / ψ_r (r - r_c)) (nhdsWithin r_c (Set.Ioi r_c)) (nhds 0) := fun hA ↦
    tendsto_congr_eq ((tendsto_zero_iff_norm_tendsto_zero.mpr hA).mul hψ_r) (zero_mul _) (by
      filter_upwards [hα.eventually hψ_ne] with r hne; dsimp only [r_c]; field_simp [hne])
  have hR_o : (fun α ↦ rMap β α - R_reg α) =o[nhdsWithin 0 (Set.Ioi 0)] ψ :=
    isLittleO_of_ne_zero hψ_ne (tendsto_congr_eq (((hδ₀.tendsto_div_nhds_zero.mul hg₁_t).sub
      (hg₀_t.mul hδ₁.tendsto_div_nhds_zero)).div (hL1.mul hg₁_t) (mul_ne_zero hz1.ne' hz1.ne'))
      (by rw [zero_mul, mul_zero, sub_self, zero_div]) (by
        filter_upwards [hL1.eventually_ne hz1.ne', hg₁_t.eventually_ne hz1.ne', hψ_ne] with
          α h1 h2 h3
        dsimp only [R_reg, Pi.div_apply]; rw [rMap_def]; field_simp [h1, h2, h3]; ring))
  have hα_err : Tendsto (fun r ↦ ‖saddleAlpha β r - α_reg r‖ / ‖ψ (saddleAlpha β r)‖)
      (nhdsWithin r_c (Set.Ioi r_c)) (nhds 0) :=
    (tendsto_norm_lip_sub_div (d := fun r ↦ ψ (saddleAlpha β r)) hα_reg_cd
      ((hR0 ▸ hR_cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp hα)
      (tendsto_id_nhdsGT r_c) (tendsto_congr_eq (hR_o.tendsto_div_nhds_zero.comp hα).norm
        norm_zero (by
          filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with r hr
          simp [Function.comp_apply, rMap_saddleAlpha hr.1 hr.2, norm_div, norm_sub_rev]))).congr'
      (by
        filter_upwards [hα.eventually (nhdsWithin_le_nhds hα_left)] with r hleft
        dsimp only [Function.comp_apply] at hleft ⊢
        rw [show α_reg (R_reg (saddleAlpha β r)) = saddleAlpha β r from hleft, norm_div])
  have hratio0 := tendsto_norm_lip_sub_div hΦ_cd (hα.mono_right nhdsWithin_le_nhds)
    (hα_reg_0 ▸ hα_reg_cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hα_err
  have hnorm_o : Tendsto (fun α ↦ ‖(critSecondF (Real.polylog β (Real.exp (-α)),
      Real.polylog (β - 1) (Real.exp (-α)), g₂ α) - critSecondF (g₀ α, g₁ α, g₂ α)) / ψ α‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_norm_lip_sub_div hF_cd (hL0.prodMk_nhds (hL1.prodMk_nhds hg₂_t))
      (hg₀_t.prodMk_nhds (hg₁_t.prodMk_nhds hg₂_t))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
          simpa using hδ₀.tendsto_div_nhds_zero.norm.add hδ₁.tendsto_div_nhds_zero.norm)
        (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun α ↦ by
          rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
          simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs]
          exact max_le (le_add_of_nonneg_right (abs_nonneg _))
            (max_le (le_add_of_nonneg_left (abs_nonneg _)) (by positivity))))
  have hPiece4 : Tendsto (fun r ↦ (deriv (deriv (thermoPotential β)) r -
      critSecondF (Real.polylog β (Real.exp (-saddleAlpha β r)),
        Real.polylog (β - 1) (Real.exp (-saddleAlpha β r)), g₂ (saddleAlpha β r))) /
      ψ_r (r - r_c)) (nhdsWithin r_c (Set.Ioi r_c))
      (nhds (ζre (β - 1) ^ 3 / ζdet β ^ 2 * cδ * cψ)) := by
    have h0 := hL0.comp hα; have h1 := hL1.comp hα; have hg2 := hg₂_t.comp hα
    refine tendsto_congr_eq ((((h1.pow 3).div (((h0.mul (hL2.comp hα)).sub (h1.pow 2)).mul
      ((h0.mul hg2).sub (h1.pow 2))) (mul_ne_zero hΔ.ne' hΔ.ne')).mul (hδ₂.comp hα)).mul hψ_r)
      (by dsimp only [ζdet]; ring) ?_
    filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β), h0.eventually_ne hz0.ne',
      ((h0.mul (hL2.comp hα)).sub (h1.pow 2)).eventually_ne hΔ.ne',
      ((h0.mul hg2).sub (h1.pow 2)).eventually_ne hΔ.ne', hα.eventually hψ_ne] with
      r hr h0n hΔ1 hΔ2 hψn
    dsimp only [critSecondF, Function.comp_apply, Pi.div_apply] at h0n hΔ1 hΔ2 ⊢
    rw [deriv_two_thermoPotential_r_fluid_eq_polylog hr.1 hr.2]
    field_simp [h0n, hΔ1, hΔ2, hψn]; ring
  exact ⟨P, natDegree_taylorPoly_le _ _ _ _, tendsto_congr_eq
    (((hPiece1.add (hscale hratio0)).add (hscale (hnorm_o.comp hα))).add hPiece4) (by ring)
    (Eventually.of_forall fun _ ↦ by dsimp [Φ_reg, S_reg]; ring)⟩
private lemma not_contDiffWithinAt_Ici_of_poly_subleading {f : ℝ → ℝ} {r_c : ℝ} {m : ℕ}
    (hm : 2 ≤ m) {ψ : ℝ → ℝ} {P : Polynomial ℝ} {L : ℝ}
    (hP : Tendsto (fun r ↦ (deriv (deriv f) r - P.eval (r - r_c)) / ψ (r - r_c))
      (nhdsWithin r_c (Set.Ioi r_c)) (nhds L))
    (hpow : (fun r ↦ (r - r_c) ^ (m - 2)) =o[nhdsWithin r_c (Set.Ioi r_c)] (fun r ↦ ψ (r - r_c)))
    (hnot : ∀ R : Polynomial ℝ, ¬ Tendsto (fun t ↦ R.eval t / ψ t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) : ¬ ContDiffWithinAt ℝ m f (Set.Ici r_c) r_c := by
  intro hcd; obtain ⟨Q, _, hQ_o⟩ := contDiffWithinAt_Ici_deriv_two_taylor hm hcd
  have hshift : Tendsto (fun t : ℝ ↦ r_c + t) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin r_c (Set.Ioi r_c)) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_const_add r_c).tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ (ht : 0 < _) ↦ lt_add_of_pos_right _ ht)
  refine hnot (Q - P) (tendsto_congr_eq ((hP.sub (hQ_o.trans hpow).tendsto_div_nhds_zero).comp
    hshift) (sub_zero L) (Eventually.of_forall fun t ↦ by
    dsimp only [Function.comp_def]; rw [add_sub_cancel_left, Polynomial.eval_sub]; ring))

/-- Subleading singular term for non-integer `β > 3` and non-smoothness of order `⌈β⌉`
at `critR β`. -/
theorem subleading_deriv_two_non_int {β : ℝ} (hβ3 : 3 < β) (hβ_nat : ∀ n : ℕ, β ≠ n) :
    (∃ P : Polynomial ℝ, P.natDegree ≤ Nat.ceil β - 3 ∧
      Tendsto (fun r ↦ (deriv (deriv (thermoPotential β)) r - P.eval (r - critR β)) /
          (r - critR β) ^ (β - 3))
        (nhdsWithin (critR β) (Set.Ioi (critR β)))
        (nhds (((riemannZeta ((β - 1 : ℝ) : ℂ)).re) ^ 3 /
          ((riemannZeta (β : ℂ)).re * (riemannZeta ((β - 2 : ℝ) : ℂ)).re -
            ((riemannZeta ((β - 1 : ℝ) : ℂ)).re) ^ 2) ^ 2 *
          Real.Gamma (3 - β) *
          (((riemannZeta (β : ℂ)).re * (riemannZeta ((β - 2 : ℝ) : ℂ)).re -
              ((riemannZeta ((β - 1 : ℝ) : ℂ)).re) ^ 2) /
            ((riemannZeta ((β - 1 : ℝ) : ℂ)).re) ^ 2) ^ (3 - β)))) ∧
    ¬ ContDiffWithinAt ℝ (Nat.ceil β) (thermoPotential β) (Set.Ici (critR β)) (critR β) := by
  have hnat1 : ∀ n : ℕ, β - 1 ≠ n := fun n _ ↦ hβ_nat (n + 1) (by push_cast; linarith)
  have hnat2 : ∀ n : ℕ, β - 2 ≠ n := fun n _ ↦ hβ_nat (n + 2) (by push_cast; linarith)
  let ψ : ℝ → ℝ := (· ^ (β - 3)); let r_c := critR β
  have hψ_ne : ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0), ψ α ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ (h : 0 < _) ↦ (Real.rpow_pos_of_pos h _).ne'
  have hδ_o : ∀ {s : ℝ}, 1 < s → (∀ m : ℕ, s ≠ m) → β - 3 < s - 1 →
      (fun α ↦ Real.polylog s (Real.exp (-α)) - zetaRegSeries s α)
        =o[nhdsWithin 0 (Set.Ioi 0)] ψ := fun hs hsn hlt ↦
    ((isLittleO_rpow_nhdsGT_zero hlt).const_mul_left _).congr' (by
      filter_upwards [Ioo_mem_nhdsGT two_pi_pos] with α hα
      rw [polylog_exp_neg_eq_Gamma_add_zetaRegSeries hs hsn hα.1 hα.2]; ring) .rfl
  let b₁ : ℝ := ζdet β / ζre (β - 1) ^ 2
  have hb₁ : 0 < b₁ := div_pos (zeta_det_pos hβ3) (sq_pos_of_ne_zero (ζre_pos (by linarith)).ne')
  have hψ_r : Tendsto (fun r ↦ ψ (saddleAlpha β r) / ψ (r - r_c))
      (nhdsWithin r_c (Set.Ioi r_c)) (nhds (b₁ ^ (3 - β))) :=
    tendsto_congr_eq ((by simpa [r_c, b₁, ζdet, ζre, inv_div] using
      tendsto_saddleAlpha_div_gt_three hβ3 : Tendsto (fun r ↦ saddleAlpha β r / (r - r_c))
        (nhdsWithin r_c (Set.Ioi r_c)) (nhds b₁⁻¹)).rpow_const (p := β - 3)
      (Or.inl (inv_ne_zero hb₁.ne')))
      (by rw [Real.inv_rpow hb₁.le, ← Real.rpow_neg hb₁.le, neg_sub])
      (by filter_upwards [Ioo_mem_nhdsGT (critR_lt_one β)] with r hr
          exact Real.div_rpow (saddleAlpha_pos hr.1 hr.2).le (sub_pos.mpr hr.1).le _)
  have hceil4 : 4 ≤ Nat.ceil β := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by linarith : (3 : ℝ) < β))
  have hβ_lt_ceil : β < Nat.ceil β := lt_of_le_of_ne (Nat.le_ceil β) fun h ↦ hβ_nat _ h
  have ho_sub : ∀ {m : ℕ}, 3 ≤ m → (Nat.ceil β : ℝ) ≤ m → (fun r ↦ (r - r_c) ^ (m - 3))
      =o[nhdsWithin r_c (Set.Ioi r_c)] (fun r ↦ ψ (r - r_c)) := fun {m} hm hcm ↦
    ((isLittleO_rpow_nhdsGT_zero (b := (m - 3 : ℕ))
      (by rw [Nat.cast_sub hm]; norm_num; linarith)).comp_tendsto
      (tendsto_sub_nhdsGT_zero r_c)).congr_left fun r ↦ by
      dsimp [Function.comp_apply]; rw [Real.rpow_natCast]
  obtain ⟨P, hP_deg, hP_lim⟩ := subleading_deriv_two_engine hβ3
    (contDiffAt_zetaRegSeries_zero β) (contDiffAt_zetaRegSeries_zero (β - 1))
    (contDiffAt_zetaRegSeries_zero (β - 2)) (zetaRegSeries_zero β) (zetaRegSeries_zero (β - 1))
    (zetaRegSeries_zero (β - 2)) (hasDerivAt_zetaRegSeries_zero β)
    (by simpa [show (β - 1 : ℝ) - 1 = β - 2 by ring] using hasDerivAt_zetaRegSeries_zero (β - 1))
    (hδ_o (by linarith) hβ_nat (by linarith)) (hδ_o (by linarith) hnat1 (by linarith))
    ((tendsto_const_nhds (x := Real.Gamma (3 - β))).congr' (by
      filter_upwards [Ioo_mem_nhdsGT two_pi_pos] with α hα
      rw [polylog_exp_neg_eq_Gamma_add_zetaRegSeries (by linarith) hnat2 hα.1 hα.2,
        show 1 - (β - 2) = 3 - β by ring, show (β - 2 : ℝ) - 1 = β - 3 by ring]
      dsimp [ψ]; field_simp [(Real.rpow_pos_of_pos hα.1 _).ne']; ring))
    hψ_r hψ_ne (ho_sub (by omega) le_rfl)
  refine ⟨⟨P, hP_deg, hP_lim⟩, not_contDiffWithinAt_Ici_of_poly_subleading (by omega) hP_lim
    (by rw [show Nat.ceil β - 2 = (Nat.ceil β + 1) - 3 by omega]
        exact ho_sub (by omega) (by push_cast; linarith))
    (fun R ↦ not_tendsto_poly_div_rpow R (fun k hk ↦ hβ_nat (k + 3) (by push_cast; linarith))
      (mul_ne_zero (mul_ne_zero (div_pos (pow_pos (ζre_pos (by linarith)) 3)
        (sq_pos_of_ne_zero (zeta_det_pos hβ3).ne')).ne'
        (Real.Gamma_ne_zero fun m hm ↦ hβ_nat (m + 3) (by push_cast; linarith)))
        (Real.rpow_pos_of_pos hb₁ _).ne'))⟩

/-- Subleading logarithmic singular term for integer `n ≥ 4` and non-smoothness of order `n` at
`critR n`. -/
theorem subleading_deriv_two_int {n : ℕ} (hn : 4 ≤ n) :
    (∃ P : Polynomial ℝ, P.natDegree ≤ n - 3 ∧
      Tendsto (fun r ↦ (deriv (deriv (thermoPotential (n : ℝ))) r -
          P.eval (r - critR (n : ℝ))) /
          ((r - critR (n : ℝ)) ^ (n - 3) * Real.log (r - critR (n : ℝ))))
        (nhdsWithin (critR (n : ℝ)) (Set.Ioi (critR (n : ℝ))))
        (nhds (-(((riemannZeta ((n - 1 : ℕ) : ℂ)).re) ^ 3 /
          ((riemannZeta (n : ℂ)).re * (riemannZeta ((n - 2 : ℕ) : ℂ)).re -
            ((riemannZeta ((n - 1 : ℕ) : ℂ)).re) ^ 2) ^ 2) *
          ((-1 : ℝ) ^ (n - 3) / ((n - 3).factorial : ℝ)) *
          (((riemannZeta (n : ℂ)).re * (riemannZeta ((n - 2 : ℕ) : ℂ)).re -
              ((riemannZeta ((n - 1 : ℕ) : ℂ)).re) ^ 2) /
            ((riemannZeta ((n - 1 : ℕ) : ℂ)).re) ^ 2) ^ (-(n - 3 : ℝ))))) ∧
    ¬ ContDiffWithinAt ℝ n (thermoPotential (n : ℝ))
        (Set.Ici (critR (n : ℝ))) (critR (n : ℝ)) := by
  have hn3 : (3 : ℝ) < n := mod_cast (by omega : 3 < n)
  let ψ : ℝ → ℝ := fun x ↦ x ^ (n - 3) * Real.log x; let r_c := critR (n : ℝ)
  have hψ_ne := eventually_pow_mul_log_ne_zero (n - 3)
  have hc1 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc2 : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  let Δ : ℝ := (riemannZeta (n : ℂ)).re * (riemannZeta ((n - 2 : ℕ) : ℂ)).re -
    ((riemannZeta ((n - 1 : ℕ) : ℂ)).re) ^ 2
  let z₁ : ℝ := (riemannZeta ((n - 1 : ℕ) : ℂ)).re
  have hdet_eq : ζdet (n : ℝ) = Δ := by dsimp only [ζdet, ζre, Δ]; rw [hc1, hc2]; simp
  have hz1_eq : ζre ((n : ℝ) - 1) = z₁ := by dsimp only [ζre, z₁]; rw [hc1]; simp
  have hΔ_pos : 0 < Δ := hdet_eq ▸ zeta_det_pos hn3
  have hz1_pos : 0 < z₁ := hz1_eq ▸ ζre_pos (by linarith)
  have hb₁ : 0 < Δ / z₁ ^ 2 := div_pos hΔ_pos (sq_pos_of_ne_zero hz1_pos.ne')
  have hα_inv : Tendsto (fun r ↦ saddleAlpha (n : ℝ) r / (r - r_c))
      (nhdsWithin r_c (Set.Ioi r_c)) (nhds ((Δ / z₁ ^ 2)⁻¹)) := by
    dsimp only [r_c]; rw [← hz1_eq, ← hdet_eq]
    simpa [ζdet, ζre, inv_div] using tendsto_saddleAlpha_div_gt_three hn3
  have hlog_r : Tendsto (fun r ↦ Real.log (r - r_c)) (nhdsWithin r_c (Set.Ioi r_c)) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_sub_nhdsGT_zero r_c)
  have hψ_r : Tendsto (fun r ↦ ψ (saddleAlpha (n : ℝ) r) / ψ (r - r_c))
      (nhdsWithin r_c (Set.Ioi r_c)) (nhds ((Δ / z₁ ^ 2) ^ (-(n - 3 : ℝ)))) := by
    have hlog_ratio : Tendsto (fun r ↦ Real.log (saddleAlpha (n : ℝ) r) / Real.log (r - r_c))
        (nhdsWithin r_c (Set.Ioi r_c)) (nhds 1) :=
      tendsto_congr_eq ((tendsto_const_nhds (x := (1 : ℝ))).add
        (((Real.continuousAt_log (inv_ne_zero hb₁.ne')).tendsto.comp hα_inv).div_atBot hlog_r))
        (add_zero 1) (by
          filter_upwards [Ioo_mem_nhdsGT (critR_lt_one (n : ℝ)), hlog_r.eventually_lt_atBot 0] with
            r hr hln
          dsimp only [Function.comp_apply]
          rw [Real.log_div (saddleAlpha_pos hr.1 hr.2).ne' (sub_pos.mpr hr.1).ne']
          field_simp [hln.ne]; ring)
    exact tendsto_congr_eq ((hα_inv.pow (n - 3)).mul hlog_ratio) (by
      rw [inv_pow, ← Real.rpow_natCast (Δ / z₁ ^ 2) (n - 3), ← Real.rpow_neg hb₁.le, mul_one,
        Nat.cast_sub (by omega : 3 ≤ n)]; push_cast; rfl)
      (Eventually.of_forall fun _ ↦ by dsimp [ψ]; rw [div_pow]; ring)
  have ho_sub : ∀ {j : ℕ}, (fun r ↦ (r - r_c) ^ (n - 3 + j))
      =o[nhdsWithin r_c (Set.Ioi r_c)] (fun r ↦ ψ (r - r_c)) := fun {j} ↦
    isLittleO_of_ne_zero ((tendsto_sub_nhdsGT_zero r_c).eventually hψ_ne)
      ((((continuous_pow j).continuousAt.tendsto.comp ((tendsto_sub_nhdsGT_zero
        r_c).mono_right nhdsWithin_le_nhds)).div_atBot hlog_r).congr' (by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : r_c < r_c + 1)] with r hr
        have hs := sub_pos.mpr hr.1; dsimp [ψ, Function.comp_apply]; rw [pow_add]
        field_simp [hs.ne', (Real.log_neg hs (by linarith [hr.2])).ne]))
  obtain ⟨P, hP_deg, hP_lim⟩ := subleading_deriv_two_engine hn3
    (contDiffAt_zetaRegIntSeries_zero (by omega)) (contDiffAt_zetaRegIntSeries_zero (by omega))
    (contDiffAt_zetaRegIntSeries_zero (by omega)) (zetaRegIntSeries_zero (by omega))
    (hc1 ▸ zetaRegIntSeries_zero (by omega)) (hc2 ▸ zetaRegIntSeries_zero (by omega))
    (by simpa [hc1] using hasDerivAt_zetaRegIntSeries_zero (by omega : 3 ≤ n))
    (by simpa [hc1, hc2, show n - 1 - 1 = n - 2 by omega] using
        hasDerivAt_zetaRegIntSeries_zero (by omega : 3 ≤ n - 1))
    (isLittleO_of_ne_zero hψ_ne (by simpa [show n - 3 ≠ n - 1 by omega] using
      tendsto_polylog_int_sub_reg_div (m := n) (j := n - 3) (by omega) (by omega)))
    (isLittleO_of_ne_zero hψ_ne (by simpa [hc1, ψ, show n - 3 ≠ n - 1 - 1 by omega] using
      tendsto_polylog_int_sub_reg_div (m := n - 1) (j := n - 3) (by omega) (by omega)))
    (by simpa [hc2, show n - 2 - 1 = n - 3 by omega] using
      tendsto_polylog_int_sub_reg_div (m := n - 2) (j := n - 3) (by omega) (by omega))
    hψ_r hψ_ne (ho_sub (j := 0))
  rw [hz1_eq, hdet_eq, mul_neg, ← neg_mul] at hP_lim
  exact ⟨⟨P, hP_deg, hP_lim⟩, not_contDiffWithinAt_Ici_of_poly_subleading (by omega : 2 ≤ n)
    hP_lim (by simpa [show n - 3 + 1 = n - 2 by omega] using ho_sub (j := 1))
    fun R ↦ not_tendsto_poly_div_pow_mul_log R (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (div_pos (pow_pos hz1_pos 3) (sq_pos_of_ne_zero hΔ_pos.ne')).ne')
      (div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
      (Real.rpow_pos_of_pos hb₁ _).ne')⟩

private lemma continuousAt_iterate_deriv_of_contDiffAt {f : ℝ → ℝ} {x₀ : ℝ} {m : ℕ}
    (hcd : ContDiffAt ℝ ∞ f x₀) : ContinuousAt (deriv^[m] f) x₀ := by
  obtain ⟨u, hu, hcd_u⟩ := hcd.contDiffOn (by simp : ((m : ℕ) : ℕ∞ω) ≤ ∞) (by simp)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hu
  refine (((hcd_u.mono hδ_sub).continuousOn_iteratedDerivWithin (le_refl _)
    Metric.isOpen_ball.uniqueDiffOn).continuousAt (Metric.ball_mem_nhds _ hδ)).congr
    (by filter_upwards [Metric.ball_mem_nhds x₀ hδ] with _ hr
        exact iteratedDerivWithin_of_isOpen_eq_iterate Metric.isOpen_ball hr)
private lemma iterate_deriv_left_eq {f : ℝ → ℝ} {a c : ℝ} {m : ℕ} (hcd : ContDiffAt ℝ ∞ f a)
    (heq : ∀ᶠ r in nhdsWithin a (Set.Iio a), deriv^[m] f r = c) : deriv^[m] f a = c :=
  tendsto_nhds_unique ((continuousAt_iterate_deriv_of_contDiffAt hcd).tendsto.mono_left
    nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm))
private lemma iterate_deriv_thermoPotential_cond {β r : ℝ} (hr : r < critR β) :
    ∀ m : ℕ, 1 ≤ m → deriv^[m] (deriv (thermoPotential β)) r = 0 := fun m hm ↦ by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | h0
    · exact deriv_two_thermoPotential_r_cond hr
    · have heq : deriv^[m] (deriv (thermoPotential β)) =ᶠ[nhds r] fun _ ↦ (0 : ℝ) :=
        eventually_nhds_iff.mpr ⟨Set.Iio (critR β), fun _ hx ↦ ih hx (by omega), isOpen_Iio, hr⟩
      rw [Function.iterate_succ_apply', heq.deriv_eq, deriv_const]

/-- Global non-smoothness at the phase transition: for every `β > 2`, `thermoPotential β` is not
`C^∞` at `critR β`. -/
theorem not_contDiffAt_thermoPotential_critR {β : ℝ} (hβ2 : 2 < β) :
    ¬ ContDiffAt ℝ ∞ (thermoPotential β) (critR β) := by
  intro hcd; rcases lt_trichotomy β 3 with hβ3 | rfl | hβ3
  · let k : ℕ := Nat.ceil (1 / (β - 2)) + 1
    obtain ⟨u, hu, hcd_u⟩ := hcd.contDiffOn (by simp : ((k + 1 : ℕ) : ℕ∞ω) ≤ ∞) (by simp)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hu
    let s : Set ℝ := Metric.ball (critR β) δ
    have htay := taylor_isLittleO (convex_ball (critR β) δ) (Metric.mem_ball_self hδ)
      ((hcd_u.mono hδ_sub).deriv_of_isOpen Metric.isOpen_ball
        (by rw [← Nat.cast_one, ← Nat.cast_add]))
    rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hδ)] at htay
    have hd1_0 : deriv (thermoPotential β) (critR β) = Real.log (ζre β) :=
      iterate_deriv_left_eq (m := 1) hcd (eventually_nhdsWithin_of_forall
        fun _ (hr : _ < critR β) ↦ (hasDerivAt_thermoPotential_r_cond hr).deriv)
    have hdi_0 : ∀ i : ℕ, 1 ≤ i →
        iteratedDerivWithin i (deriv (thermoPotential β)) s (critR β) = 0 := fun i hi ↦ by
      rw [iteratedDerivWithin_of_isOpen_eq_iterate Metric.isOpen_ball (Metric.mem_ball_self hδ),
        ← Function.iterate_succ_apply deriv i (thermoPotential β)]
      exact iterate_deriv_left_eq (m := i + 1) hcd (eventually_nhdsWithin_of_forall fun _ hr ↦
        Function.iterate_succ_apply deriv i (thermoPotential β) ▸
          iterate_deriv_thermoPotential_cond hr i hi)
    have hk_gt : 1 / (β - 2) < (k : ℝ) := by
      have := Nat.le_ceil (1 / (β - 2)); dsimp [k]; push_cast; linarith
    have hpow_o : (fun r ↦ (r - critR β) ^ k) =o[nhdsWithin (critR β) (Set.Ioi (critR β))]
        (fun r ↦ (r - critR β) ^ (1 / (β - 2))) :=
      ((isLittleO_rpow_nhdsGT_zero hk_gt).comp_tendsto (tendsto_sub_nhdsGT_zero (critR β))
        ).congr_left fun _ ↦ by dsimp [Function.comp_apply]; rw [Real.rpow_natCast]
    exact (neg_lt_zero.mpr (critD_pos hβ2 hβ3)).ne (tendsto_nhds_unique
      (tendsto_deriv_thermoPotential_r_sub_log_zeta_div hβ2 hβ3)
      (((htay.mono nhdsWithin_le_nhds).congr_left fun r ↦ by
        rw [taylor_within_apply, Finset.sum_range_succ']
        simp [s, hd1_0, iteratedDerivWithin_zero, hdi_0, ζre]).trans hpow_o).tendsto_div_nhds_zero)
  · obtain ⟨r, _, _⟩ := (((continuousAt_iterate_deriv_of_contDiffAt (m := 3) hcd).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (critR 3)))).eventually
      (Ioi_mem_nhds (sub_one_lt _)) |>.and
      (tendsto_deriv_three_thermoPotential_r_three_atBot.eventually
        (Iic_mem_atBot (deriv^[3] (thermoPotential 3) (critR 3) - 1)))).exists; linarith
  · exact (div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos (ζre_pos (by linarith)) 3))
      (mul_pos (ζre_pos (by linarith)) (zeta_det_pos hβ3))).ne (tendsto_nhds_unique
      (tendsto_deriv_two_thermoPotential_r_gt_three hβ3)
      ((iterate_deriv_left_eq (m := 2) hcd (eventually_nhdsWithin_of_forall
        fun _ ↦ deriv_two_thermoPotential_r_cond)) ▸
        (continuousAt_iterate_deriv_of_contDiffAt (m := 2) hcd).tendsto.mono_left
          nhdsWithin_le_nhds))

end Papers.arxiv_2307_14472
