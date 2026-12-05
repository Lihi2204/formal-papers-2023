module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexander Domoshnitsky,
   John Ioannis Stavroulakis, "Semicycles and correlated asymptotics of oscillatory solutions to
   second-order delay differential equations", arXiv:2306.13228 (v1),
   https://arxiv.org/abs/2306.13228, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127875. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2306_13228.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Nonpositive-Coefficient Asymptotic Dichotomy and Azbelev Wronskian Criteria

Asymptotic classification of solutions to $x''(t) + p(t) x(t - \tau(t)) = 0$ for nonpositive
coefficient $p \le 0$, Gustafson–Ladde unboundedness under monotone delayed argument, equivalence
between positive nonincreasing solutions, supersolutions, and nonvanishing Azbelev Wronskian at
$L^1_{\mathrm{loc}}$ generality, and the $2 / e$ Azbelev Wronskian criterion under standard Lean
axioms.

## Main declarations
- `not_integrableOn_abs_Ici_iff_lintegral_eq_top`, `not_integrableOn_abs_Ici_iff`: infinite tail
  integral $\int_0^\infty |p(t)|\,dt = \infty$ characterizations and shift invariance.
- `pos_sol_dichotomy_of_nonpos`, `eventually_pos_sol_dichotomy_of_nonpos`: Kamenskii asymptotic
  dichotomy for positive solutions under $p \le 0$ and $\int_0^\infty |p(t)|\,dt = \infty$.
- `unbounded_of_nonoscillatory_of_limsup_gt_one`,
  `not_isBounded_of_nonoscillatory_of_limsup_gt_one`: Gustafson–Ladde unboundedness of
  nonoscillatory solutions when $t \mapsto t - \tau(t)$ is nondecreasing.
- `IsAzbelevSuperSol`, `exists_pos_antitone_superSol_iff_sol`,
  `exists_pos_antitone_isAzbelevSol_iff_wronskian_ne_zero`,
  `exists_pos_antitone_superSol_iff_wronskian_ne_zero`: Azbelev Wronskian positivity equivalences
  at $L^1_{\mathrm{loc}}$ generality without boundedness assumptions on $p$ or $\tau$.
- `azbelevWronskian_ne_zero_of_le_two_div_exp`, `azbelevWronskian_pos_of_le_two_div_exp`,
  `exists_pos_antitone_isDelayEqSolFrom_of_le_two_div_exp`: $2 / e$ Wronskian nonvanishing criterion
  and classical Carathéodory positive nonincreasing solution bridge.

## Source correspondence (`main.tex`, `arXiv:2306.13228v1`)
- `main.tex:1165–1188`: `not_integrableOn_abs_Ici_iff_lintegral_eq_top`,
  `not_integrableOn_abs_Ici_iff`, `pos_sol_dichotomy_of_nonpos`,
  `eventually_pos_sol_dichotomy_of_nonpos`.
- `main.tex:1209–1222`, `\label{3.07}`: `unbounded_of_nonoscillatory_of_limsup_gt_one`,
  `not_isBounded_of_nonoscillatory_of_limsup_gt_one`.
- `main.tex:1228–1253`, `\label{Lemma12}`, `\label{5.30}`, `\label{5.31}`: `IsAzbelevSuperSol`,
  `exists_pos_antitone_superSol_iff_sol`, `exists_pos_antitone_isAzbelevSol_iff_wronskian_ne_zero`,
  `exists_pos_antitone_superSol_iff_wronskian_ne_zero`.
- `main.tex:1255–1268`: `azbelevWronskian_ne_zero_of_le_two_div_exp`,
  `azbelevWronskian_pos_of_le_two_div_exp`.
- `main.tex:1444–1450`: `exists_pos_antitone_isDelayEqSolFrom_of_le_two_div_exp`.
-/

public section

namespace Papers.arxiv_2306_13228

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Infinite tail integral guards and calculus helpers -/

/-- For an a.e. strongly measurable coefficient $p$, non-integrability of $|p|$ on $[0, +\infty)$
is equivalent to $\int_0^\infty |p(t)|\,dt = +\infty$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem not_integrableOn_abs_Ici_iff_lintegral_eq_top {p : ℝ → ℝ}
    (hp : AEStronglyMeasurable p volume) :
    ¬ IntegrableOn (fun t ↦ |p t|) (Ici 0) volume ↔
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal |p t| = ⊤ := by
  have hmeas : AEStronglyMeasurable (fun t ↦ |p t|) (volume.restrict (Ici 0)) := hp.norm.restrict
  rw [IntegrableOn, Integrable, and_iff_right hmeas, HasFiniteIntegral, not_lt_top_iff]
  have heq : (∫⁻ a in Ici (0 : ℝ), ‖|p a|‖ₑ) = ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal |p t| :=
    lintegral_congr fun t ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_abs]
  rw [heq]

private lemma integrableOn_abs_Icc {p : ℝ → ℝ} (hp : LocallyIntegrable p volume) (u v : ℝ) :
    IntegrableOn (fun t ↦ |p t|) (Icc u v) volume :=
  (hp.integrableOn_isCompact isCompact_Icc).norm

private lemma integrableOn_abs_Ici_iff_of_locallyIntegrable {p : ℝ → ℝ}
    (hp : LocallyIntegrable p volume) (a b : ℝ) :
    IntegrableOn (fun t ↦ |p t|) (Ici a) volume ↔
      IntegrableOn (fun t ↦ |p t|) (Ici b) volume := by
  have hstep {u v : ℝ} (huv : u ≤ v) :
      IntegrableOn (fun t ↦ |p t|) (Ici u) volume ↔
        IntegrableOn (fun t ↦ |p t|) (Ici v) volume := by
    rw [← Icc_union_Ici_eq_Ici huv, integrableOn_union, and_iff_right (integrableOn_abs_Icc hp u v)]
  exact (le_total a b).elim hstep fun hba ↦ (hstep hba).symm

/-- For $p \in L^\infty(\mathbb{R})$, non-integrability of $|p|$ on $[0, +\infty)$ is invariant
under shifting the lower limit of integration to any $a \in \mathbb{R}$. -/
theorem not_integrableOn_abs_Ici_iff {p : ℝ → ℝ} (hp : MemLp p ⊤ volume) (a : ℝ) :
    ¬ IntegrableOn (fun t ↦ |p t|) (Ici 0) volume ↔
      ¬ IntegrableOn (fun t ↦ |p t|) (Ici a) volume :=
  not_congr (integrableOn_abs_Ici_iff_of_locallyIntegrable (hp.locallyIntegrable le_top) 0 a)

private lemma tendsto_integral_abs_atTop_of_not_integrableOn {p : ℝ → ℝ} {a : ℝ}
    (hp : LocallyIntegrable p volume) (hdiv : ¬ IntegrableOn (fun t ↦ |p t|) (Ici a) volume) :
    Tendsto (fun t ↦ ∫ r in a..t, |p r|) atTop atTop := by
  set F : ℝ → ℝ := fun t ↦ ∫ r in a..t, |p r|
  have hmono : MonotoneOn F (Ici a) := fun u hu v _ huv ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr (integrableOn_abs_Icc hp a u))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr (integrableOn_abs_Icc hp u v))
    have hnn : 0 ≤ ∫ r in u..v, |p r| :=
      intervalIntegral.integral_nonneg huv fun r _ ↦ abs_nonneg (p r)
    change (∫ r in a..u, |p r|) ≤ ∫ r in a..v, |p r|; linarith
  rw [Filter.tendsto_atTop_atTop]; intro M; by_contra! hlt
  have hle : ∀ t ≥ a, F t ≤ M := fun t ht ↦ by
    by_contra! hgt; obtain ⟨s, hts, hsM⟩ := hlt t
    exact hsM.not_ge (hgt.le.trans (hmono ht (ht.trans hts) hts))
  have hi_Ioi : IntegrableOn (fun r ↦ |p r|) (Ioi a) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (μ := volume) (l := atTop) (b := id) M a
      (fun t ↦ (integrableOn_abs_Icc hp a t).mono_set Ioc_subset_Icc_self) tendsto_id
      (eventually_atTop.mpr ⟨a, fun t ht ↦ by
        change (∫ r in a..t, ‖|p r|‖) ≤ M
        simpa only [Real.norm_eq_abs, abs_abs] using hle t ht⟩)
  exact hdiv ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr hi_Ioi)

private lemma integral_nonpos_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ u ∈ Icc a b, f u ≤ 0) : (∫ u in a..b, f u) ≤ 0 := by
  have h : 0 ≤ ∫ u in a..b, -f u :=
    intervalIntegral.integral_nonneg hab fun u hu ↦ neg_nonneg.mpr (hf u hu)
  rw [intervalIntegral.integral_neg] at h; linarith

private lemma monotoneOn_Icc_of_ac_ae_deriv_nonneg {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval g a b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ deriv g t) : MonotoneOn g (Icc a b) :=
  fun u hu v hv huv ↦ by
    have hac_uv : AbsolutelyContinuousOnInterval g u v :=
      hac.mono (by rw [uIcc_of_le huv, uIcc_of_le hab]; exact Icc_subset_Icc hu.1 hv.2)
    have hsub := hac_uv.integral_deriv_eq_sub
    have hnn : 0 ≤ ∫ t in u..v, deriv g t := intervalIntegral.integral_nonneg_of_ae_restrict huv
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hu.1 hv.2) hd)
    linarith

private lemma integral_derivWithin_eq_sub_of_ac {x : ℝ → ℝ} {s₀ u v : ℝ}
    (hsu : s₀ ≤ u) (huv : u ≤ v) (hac : AbsolutelyContinuousOnInterval x s₀ v) :
    (∫ r in u..v, derivWithin x (Ici s₀) r) = x v - x u := by
  rcases huv.eq_or_lt with rfl | hlt; · simp
  have hsub : uIcc u v ⊆ uIcc s₀ v := by
    rw [uIcc_of_le huv, uIcc_of_le (hsu.trans huv)]; exact Icc_subset_Icc_left hsu
  have hcongr : ∀ᵐ r, r ∈ uIoc u v → derivWithin x (Ici s₀) r = deriv x r := by
    filter_upwards [(by simp [ae_iff, measure_singleton] : ∀ᵐ r : ℝ, r ≠ u)] with r _ hrm
    exact derivWithin_of_mem_nhds (Ici_mem_nhds (hsu.trans_lt (uIoc_of_le hlt.le ▸ hrm).1))
  rw [intervalIntegral.integral_congr_ae hcongr, (hac.mono hsub).integral_deriv_eq_sub]

private lemma antitoneOn_Ici_of_derivWithin_nonpos {x : ℝ → ℝ} {s₀ a : ℝ} (hsa : s₀ ≤ a)
    (hx_cont : ContinuousOn x (Ici s₀))
    (hx_hd : ∀ t > s₀, HasDerivAt x (derivWithin x (Ici s₀) t) t)
    (hnp : ∀ t ≥ a, derivWithin x (Ici s₀) t ≤ 0) : AntitoneOn x (Ici a) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici a) (hx_cont.mono (Ici_subset_Ici.mpr hsa))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hx_hd t (hsa.trans_lt ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at ht; rw [(hx_hd t (hsa.trans_lt ht)).deriv]; exact hnp t (mem_Ioi.mp ht).le

private lemma sub_ge_mul_of_derivWithin_ge {x : ℝ → ℝ} {s₀ a t c : ℝ} (hsa : s₀ ≤ a)
    (hat : a ≤ t) (hx_cont : ContinuousOn x (Ici s₀))
    (hx_hd : ∀ r > s₀, HasDerivAt x (derivWithin x (Ici s₀) r) r)
    (hge : ∀ r ≥ a, c ≤ derivWithin x (Ici s₀) r) : x a + c * (t - a) ≤ x t := by
  have hm : MonotoneOn (fun r ↦ x r - c * r) (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a)
      ((hx_cont.mono (Ici_subset_Ici.mpr hsa)).sub (continuousOn_const.mul continuousOn_id))
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Ici] at hr
      exact ((hx_hd r (hsa.trans_lt hr)).sub ((hasDerivAt_id r).const_mul c))
        |>.differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hr
      have hd : HasDerivAt (fun q ↦ x q - c * q) (derivWithin x (Ici s₀) r - c) r :=
        ((hx_hd r (hsa.trans_lt hr)).sub ((hasDerivAt_id' r).const_mul c)).congr_deriv (by ring)
      rw [hd.deriv]; linarith [hge r (mem_Ioi.mp hr).le]
  have hle := hm self_mem_Ici hat hat; dsimp only at hle; linarith

/-! ### Kamenskii asymptotic dichotomy for nonpositive coefficient -/

private lemma pos_sol_monotone_derivWithin {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hp_nonpos : ∀ t, p t ≤ 0)
    (hx_pos : ∀ t ≥ s - maxDelay τ s, 0 < x t) :
    MonotoneOn (derivWithin x (Ici (s - maxDelay τ s))) (Ici s) := by
  set s₀ := s - maxDelay τ s; set x' := derivWithin x (Ici s₀)
  have hs0s : s₀ ≤ s := sub_le_self s (maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s)
  have hae_nn : ∀ᵐ t ∂volume.restrict (Ici s), 0 ≤ deriv x' t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, ae_le_maxDelay hx.memLp_delay s,
      hx.ae_hasDerivAt] with t hts hτt hd
    rw [hd.deriv, show -p t * x (t - τ t) = |p t| * x (t - τ t) by
      rw [abs_of_nonpos (hp_nonpos t)]]
    exact mul_nonneg (abs_nonneg _) (hx_pos _ (by linarith [mem_Ici.mp hts])).le
  exact fun u hu v hv huv ↦ monotoneOn_Icc_of_ac_ae_deriv_nonneg hv
    ((hx.ac_deriv (hs0s.trans hv)).mono
      (by rw [uIcc_of_le hv, uIcc_of_le (hs0s.trans hv)]; exact Icc_subset_Icc_left hs0s))
    (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hae_nn)
    ⟨hu, huv⟩ ⟨hv, le_rfl⟩ huv

/-- Under nonpositive coefficient $p \le 0$ with $\int_0^\infty |p(t)|\,dt = \infty$, every
positive solution $x$ of $x''(t) + p(t) x(t - \tau(t)) = 0$ on $[s, +\infty)$ satisfies either
$\lim_{t \to \infty} x(t) = \lim_{t \to \infty} x'(t) = +\infty$, or $x$ is nonincreasing on
$[s, +\infty)$ with $x'(t) \le 0$ and $\lim_{t \to \infty} x(t) = \lim_{t \to \infty} x'(t) = 0$. -/
theorem pos_sol_dichotomy_of_nonpos {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hp_nonpos : ∀ t, p t ≤ 0)
    (hp_div : ¬ IntegrableOn (fun t ↦ |p t|) (Ici 0) volume)
    (hx_pos : ∀ t ≥ s - maxDelay τ s, 0 < x t) :
    (Tendsto x atTop atTop ∧ Tendsto (deriv x) atTop atTop) ∨
      (Tendsto x atTop (𝓝 0) ∧ AntitoneOn x (Ici s) ∧
        (∀ t ≥ s, derivWithin x (Ici (s - maxDelay τ s)) t ≤ 0) ∧
        Tendsto (deriv x) atTop (𝓝 0)) := by
  set s₀ := s - maxDelay τ s; set x' := derivWithin x (Ici s₀)
  have hτm_nn : 0 ≤ maxDelay τ s := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  have hs0s : s₀ ≤ s := sub_le_self s hτm_nn
  have hp_loc : LocallyIntegrable p volume := hx.memLp_p.locallyIntegrable le_top
  have hx'_mono : MonotoneOn x' (Ici s) := pos_sol_monotone_derivWithin hx hp_nonpos hx_pos
  have hx'_eq_deriv : x' =ᶠ[atTop] deriv x := eventually_atTop.mpr
    ⟨s + 1, fun t ht ↦ hx.derivWithin_eq_deriv_of_gt (by linarith)⟩
  have h_diff {a t : ℝ} (ha : s ≤ a) (hat : a ≤ t) :
      x' t - x' a = ∫ r in a..t, |p r| * x (r - τ r) := by
    have hint := (hx.isDelayEqSolOnIcc (ha.trans hat)).integrableOn_mul_delay
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
        (hint.mono_set (Icc_subset_Icc_right hat)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr
        (hint.mono_set (Icc_subset_Icc_left ha)))
    have h1 := hx.derivWithin_eq_sub_integral ha
    have h2 := hx.derivWithin_eq_sub_integral (ha.trans hat)
    have hneg : -(∫ r in a..t, p r * x (r - τ r)) = ∫ r in a..t, |p r| * x (r - τ r) := by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [abs_of_nonpos (hp_nonpos r)]; ring
    linarith
  have h_int_ge {a t c : ℝ} (ha : s ≤ a) (hat : a ≤ t)
      (hc : ∀ u ≥ a - maxDelay τ s, c ≤ x u) : c * (∫ r in a..t, |p r|) ≤ x' t - x' a := by
    rw [h_diff ha hat, ← intervalIntegral.integral_const_mul]
    have hint_l : IntervalIntegrable (fun r ↦ c * |p r|) volume a t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr (integrableOn_abs_Icc hp_loc a t))
        |>.const_mul c
    have hint_r : IntervalIntegrable (fun r ↦ |p r| * x (r - τ r)) volume a t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr
        (((hx.isDelayEqSolOnIcc (ha.trans hat)).integrableOn_mul_delay.mono_set
          (Icc_subset_Icc_left ha)).neg)).congr fun r _ ↦ by
        rw [Pi.neg_apply, abs_of_nonpos (hp_nonpos r)]; ring
    refine intervalIntegral.integral_mono_ae_restrict hat hint_l hint_r ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (fun r (hr : r ∈ Icc a t) ↦ ha.trans hr.1)
        (ae_le_maxDelay hx.memLp_delay s)] with r hr hτr
    rw [mul_comm c]; exact mul_le_mul_of_nonneg_left (hc _ (by linarith [hr.1])) (abs_nonneg _)
  by_cases hpos_d : ∃ t₁ ≥ s, 0 < x' t₁
  · obtain ⟨t₁, ht₁s, hxt₁⟩ := hpos_d
    have hlin : ∀ t ≥ t₁, x t₁ + x' t₁ * (t - t₁) ≤ x t := fun t ht ↦
      sub_ge_mul_of_derivWithin_ge (hs0s.trans ht₁s) ht hx.continuousOn
        (fun _ ↦ hx.hasDerivAt_of_gt) fun r hr ↦ hx'_mono ht₁s (ht₁s.trans hr) hr
    refine Or.inl ⟨tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨t₁, hlin⟩)
      (tendsto_atTop_add_const_left atTop (x t₁)
        ((tendsto_atTop_add_const_right atTop (-t₁) tendsto_id).const_mul_atTop' hxt₁)), ?_⟩
    rw [← tendsto_congr' hx'_eq_deriv]
    set t₂ := t₁ + maxDelay τ s
    have ht₂s : s ≤ t₂ := by linarith
    have ht₂_div := (not_integrableOn_abs_Ici_iff hx.memLp_p t₂).mp hp_div
    refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨t₂, fun t ht ↦ ?_⟩)
      (tendsto_atTop_add_const_left atTop (x' t₂)
        ((tendsto_integral_abs_atTop_of_not_integrableOn hp_loc ht₂_div).const_mul_atTop'
          (hx_pos t₁ (hs0s.trans ht₁s))))
    have hge := h_int_ge ht₂s ht fun u hu ↦ by
      have hl := hlin u (by linarith); nlinarith [show 0 ≤ u - t₁ by linarith]
    linarith
  · push Not at hpos_d
    have hx_anti : AntitoneOn x (Ici s) := antitoneOn_Ici_of_derivWithin_nonpos hs0s
      hx.continuousOn (fun _ ↦ hx.hasDerivAt_of_gt) hpos_d
    refine Or.inr ⟨?_, hx_anti, hpos_d, ?_⟩
    · have hbdd_x : BddBelow (x '' Ici s) :=
        ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hx_pos t (hs0s.trans ht)).le⟩
      have hbdd_rx : BddBelow (range fun t : Ici s ↦ x t) :=
        ⟨0, by rintro _ ⟨t, rfl⟩; exact (hx_pos t.1 (hs0s.trans t.2)).le⟩
      have htend_x := TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici hx_anti hbdd_x
      set c := ⨅ t : Ici s, x t
      have hc_nn : 0 ≤ c :=
        have : Nonempty (Ici s) := ⟨⟨s, self_mem_Ici⟩⟩
        le_ciInf fun t ↦ (hx_pos t.1 (hs0s.trans t.2)).le
      have hc_eq : c = 0 := by
        by_contra hc_ne
        have hc_pos : 0 < c := hc_nn.lt_of_ne' hc_ne
        set t₂ := s + maxDelay τ s
        have ht₂s : s ≤ t₂ := le_add_of_nonneg_right hτm_nn
        have ht₂_div := (not_integrableOn_abs_Ici_iff hx.memLp_p t₂).mp hp_div
        obtain ⟨T, hT⟩ := Filter.tendsto_atTop_atTop.mp
          (tendsto_integral_abs_atTop_of_not_integrableOn hp_loc ht₂_div) (-x' t₂ / c + 1)
        set q := max T t₂
        have hge := h_int_ge ht₂s (le_max_right T t₂) (c := c) fun u hu ↦
          ciInf_le hbdd_rx ⟨u, mem_Ici.mpr (by dsimp only [t₂] at hu; linarith)⟩
        have hlt_q := hT q (le_max_left T t₂)
        have hub : (∫ r in t₂..q, |p r|) ≤ -x' t₂ / c :=
          (le_div_iff₀' hc_pos).mpr (by linarith [hpos_d q (ht₂s.trans (le_max_right T t₂))])
        linarith
      exact hc_eq ▸ htend_x
    · rw [← tendsto_congr' hx'_eq_deriv]
      have hbdd_d : BddAbove (x' '' Ici s) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hpos_d t ht⟩
      have hbdd_rd : BddAbove (range fun t : Ici s ↦ x' t) :=
        ⟨0, by rintro _ ⟨t, rfl⟩; exact hpos_d t.1 t.2⟩
      have htend_d := TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici hx'_mono hbdd_d
      set L := ⨆ t : Ici s, x' t
      have hL_np : L ≤ 0 :=
        have : Nonempty (Ici s) := ⟨⟨s, self_mem_Ici⟩⟩
        ciSup_le fun t ↦ hpos_d t.1 t.2
      have hL_eq : L = 0 := by
        by_contra hL_ne
        have hL_neg : L < 0 := hL_np.lt_of_ne hL_ne
        set T := s + (x s + 1) / (-L)
        have hTs : s ≤ T :=
          le_add_of_nonneg_right (div_nonneg (by linarith [hx_pos s hs0s]) (neg_pos.mpr hL_neg).le)
        have hm : AntitoneOn (fun r ↦ x r - L * r) (Ici s) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici s)
            ((hx.continuousOn.mono (Ici_subset_Ici.mpr hs0s)).sub
              (continuousOn_const.mul continuousOn_id))
            (fun r hr ↦ ?_) (fun r hr ↦ ?_)
          · rw [interior_Ici] at hr
            exact ((hx.hasDerivAt_of_gt (hs0s.trans_lt hr)).fun_sub
              ((hasDerivAt_id' r).const_mul L)).differentiableAt.differentiableWithinAt
          · rw [interior_Ici] at hr
            have hd : HasDerivAt (fun q ↦ x q - L * q) (x' r - L) r :=
              ((hx.hasDerivAt_of_gt (hs0s.trans_lt hr)).fun_sub
                ((hasDerivAt_id' r).const_mul L)).congr_deriv (by ring)
            rw [hd.deriv]; linarith [le_ciSup hbdd_rd ⟨r, (mem_Ioi.mp hr).le⟩]
        have hle := hm self_mem_Ici hTs hTs; dsimp only at hle
        have hmul : L * (T - s) = -(x s + 1) := by
          dsimp only [T]; rw [add_sub_cancel_left]; field_simp [(neg_pos.mpr hL_neg).ne']
        linarith [hx_pos T (hs0s.trans hTs)]
      exact hL_eq ▸ htend_d

/-- Eventually-positive form of the nonpositive-coefficient asymptotic dichotomy: if $x$ is a
solution from $s$ that is strictly positive on $[s_1 - \tau_m(s_1), +\infty)$ for some $s_1 \ge s$,
then either $x, x' \to +\infty$ or $x$ decreases to $0$ on $[s_1, +\infty)$ with $x' \to 0$. -/
theorem eventually_pos_sol_dichotomy_of_nonpos {p τ x : ℝ → ℝ} {s s₁ : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hp_nonpos : ∀ t, p t ≤ 0)
    (hp_div : ¬ IntegrableOn (fun t ↦ |p t|) (Ici 0) volume)
    (hs₁ : s ≤ s₁) (hx_pos : ∀ t ≥ s₁ - maxDelay τ s₁, 0 < x t) :
    (Tendsto x atTop atTop ∧ Tendsto (deriv x) atTop atTop) ∨
      (Tendsto x atTop (𝓝 0) ∧ AntitoneOn x (Ici s₁) ∧
        (∀ t ≥ s₁, derivWithin x (Ici (s₁ - maxDelay τ s₁)) t ≤ 0) ∧
        Tendsto (deriv x) atTop (𝓝 0)) :=
  pos_sol_dichotomy_of_nonpos (hx.mono hs₁) hp_nonpos hp_div hx_pos

/-! ### Gustafson–Ladde unboundedness under monotone delayed argument -/

private lemma exists_forall_delay_le_of_monotone_sub {τ : ℝ → ℝ}
    (hτ_lp : MemLp τ ⊤ volume) (h_mono : Monotone (fun t ↦ t - τ t)) :
    ∃ B ≥ 0, ∀ t, τ t ≤ B := by
  set Δ := essSup (fun u ↦ |τ u|) volume
  refine ⟨Δ + 1, by linarith [essSup_abs_nonneg hτ_lp], fun t ↦ ?_⟩
  have hne : NeZero (volume.restrict (Icc (t - 1) t)) :=
    ⟨fun h ↦ by
      have hv := congrArg (· univ) h
      simp [Real.volume_Icc] at hv⟩
  have := ae_neBot.mpr (NeZero.ne (volume.restrict (Icc (t - 1) t)))
  have hae : ∀ᵐ u ∂volume.restrict (Icc (t - 1) t), u ∈ Icc (t - 1) t ∧ |τ u| ≤ Δ :=
    (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae (ae_abs_le_essSup hτ_lp))
  obtain ⟨u, hu_mem, hu_le⟩ := hae.exists
  have hsub := h_mono hu_mem.2
  linarith [le_abs_self (τ u), hu_mem.1]

private lemma not_bounded_of_eventually_pos_of_limsup_gt_one {p τ x : ℝ → ℝ} {s₀ s₁ M : ℝ}
    (hx : IsDelayEqSolFrom p τ x s₀) (hp_nonpos : ∀ t, p t ≤ 0)
    (h_mono : Monotone (fun t ↦ t - τ t))
    (h_limsup : 1 < Filter.limsup (fun t ↦ ∫ s in (t - τ t)..t, (s - t + τ t) * |p s|) atTop)
    (hs₁ : s₀ ≤ s₁) (hx_pos : ∀ t ≥ s₁, 0 < x t) (hx_bdd : ∀ t ≥ s₀, x t ≤ M) : False := by
  obtain ⟨B, hB_nn, hτB⟩ := exists_forall_delay_le_of_monotone_sub hx.memLp_delay h_mono
  set g : ℝ → ℝ := fun t ↦ ∫ s in (t - τ t)..t, (s - t + τ t) * |p s|
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦
    intervalIntegral.integral_nonneg (sub_le_self t (hx.delay_nonneg t)) fun s hs ↦
      mul_nonneg (by linarith [hs.1]) (abs_nonneg _)
  have hg_cobdd : IsCoboundedUnder (· ≤ ·) atTop g :=
    ⟨0, fun a (ha : ∀ᶠ t in atTop, g t ≤ a) ↦ let ⟨t, ht⟩ := ha.exists; (hg_nn t).trans ht⟩
  have hfreq : ∃ᶠ t in atTop, 1 < g t := Filter.frequently_lt_of_lt_limsup hg_cobdd h_limsup
  set s₂ := s₁ + B
  have hs02 : s₀ ≤ s₂ := by linarith
  have hx₂ : IsDelayEqSolFrom p τ x s₂ := hx.mono hs02
  have hmax₂ : maxDelay τ s₂ ≤ B :=
    (maxDelay_le_iff hx.memLp_delay hx.delay_nonneg hB_nn).mpr (.of_forall hτB)
  set s₂₀ := s₂ - maxDelay τ s₂; set x' := derivWithin x (Ici s₂₀)
  have hs20_le : s₂₀ ≤ s₂ := sub_le_self s₂ (maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s₂)
  have hx₂_pos : ∀ t ≥ s₂₀, 0 < x t := fun t ht ↦ hx_pos t (by linarith)
  have hx'_mono : MonotoneOn x' (Ici s₂) := pos_sol_monotone_derivWithin hx₂ hp_nonpos hx₂_pos
  have hx'_np : ∀ t ≥ s₂, x' t ≤ 0 := fun t₁ ht₁ ↦ by
    by_contra! hpos
    set T := t₁ + (max M (x t₁) - x t₁ + 1) / x' t₁
    have hTt₁ : t₁ ≤ T := le_add_of_nonneg_right
      (div_nonneg (by linarith [le_max_right M (x t₁)]) hpos.le)
    have hge := sub_ge_mul_of_derivWithin_ge (hs20_le.trans ht₁) hTt₁ hx₂.continuousOn
      (fun _ ↦ hx₂.hasDerivAt_of_gt) fun r hr ↦ hx'_mono ht₁ (ht₁.trans hr) hr
    have hmul : x' t₁ * (T - t₁) = max M (x t₁) - x t₁ + 1 := by
      dsimp only [T]; rw [add_sub_cancel_left]; field_simp [hpos.ne']
    linarith [hx_bdd T (hs02.trans (ht₁.trans hTt₁)), le_max_left M (x t₁)]
  have hx_anti : AntitoneOn x (Ici s₂) := antitoneOn_Ici_of_derivWithin_nonpos hs20_le
    hx₂.continuousOn (fun _ ↦ hx₂.hasDerivAt_of_gt) hx'_np
  obtain ⟨t, ht_ge, hgt⟩ := Filter.frequently_atTop.mp hfreq (s₂ + 2 * B)
  set a := t - τ t
  have hat : a ≤ t := sub_le_self t (hx.delay_nonneg t)
  have has₂ : s₂ ≤ a := by linarith [hτB t]
  have hsub_at : uIcc a t ⊆ uIcc s₂₀ t := by
    rw [uIcc_of_le hat, uIcc_of_le (hs20_le.trans (has₂.trans hat))]
    exact Icc_subset_Icc (hs20_le.trans has₂) le_rfl
  have hf_ac : AbsolutelyContinuousOnInterval (fun r ↦ r - a) a t :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact (congrArg abs (by ring : u - a - (v - a) = u - v)).le).lipschitzOnWith
      |>.absolutelyContinuousOnInterval
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (f' := fun _ ↦ 1) hf_ac ((hx₂.ac_deriv (hs20_le.trans (has₂.trans hat))).mono hsub_at)
    (.of_forall fun r _ ↦ ((hasDerivAt_id r).sub (hasDerivAt_const r a)).congr_deriv (by ring))
    (by filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hx₂.ae_hasDerivAt] with r hr hrm
        exact hr (has₂.trans (uIoc_of_le hat ▸ hrm).1.le))
  have hx_diff := integral_derivWithin_eq_sub_of_ac (hs20_le.trans has₂) hat
    (hx₂.ac (hs20_le.trans (has₂.trans hat)))
  have hibp_lhs : (∫ r in a..t, (r - a) * (-p r * x (r - τ r))) =
      ∫ r in a..t, (r - t + τ t) * |p r| * x (r - τ r) :=
    intervalIntegral.integral_congr fun r _ ↦ by
      dsimp only [a]; rw [abs_of_nonpos (hp_nonpos r)]; ring
  rw [hibp_lhs, show (∫ r in a..t, (1 : ℝ) * x' r) = x t - x a by simpa [one_mul] using hx_diff,
    sub_self, zero_mul, sub_zero, show t - a = τ t by dsimp only [a]; ring] at hibp
  have ha_ge : s₂ + B ≤ a := by dsimp only [a]; linarith [ht_ge, hτB t]
  have hp_loc : LocallyIntegrable p volume := hx.memLp_p.locallyIntegrable le_top
  have hint_lhs : IntervalIntegrable (fun r ↦ x a * ((r - t + τ t) * |p r|)) volume a t :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr
      (integrableOn_abs_Icc hp_loc a t)).mul_continuousOn
      ((continuousOn_id.sub (continuousOn_const (c := t))).add
        (continuousOn_const (c := τ t)))).const_mul (x a) |>.congr fun _ _ ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring
  have hint_rhs : IntervalIntegrable (fun r ↦ (r - t + τ t) * |p r| * x (r - τ r)) volume a t :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr
      (((hx₂.isDelayEqSolOnIcc (has₂.trans hat)).integrableOn_mul_delay.mono_set
        (Icc_subset_Icc_left has₂)).neg)).mul_continuousOn
      (continuousOn_id.sub (continuousOn_const (c := a)))).congr fun r _ ↦ by
      dsimp only [a, Pi.neg_apply, Pi.sub_apply, id_eq]; rw [abs_of_nonpos (hp_nonpos r)]; ring
  have hint_ge : x a * g t ≤ ∫ r in a..t, (r - t + τ t) * |p r| * x (r - τ r) := by
    have hmono_i := intervalIntegral.integral_mono_on hat hint_lhs hint_rhs fun r hr ↦ by
      have hxa_le : x a ≤ x (r - τ r) :=
        hx_anti (mem_Ici.mpr (by linarith [hr.1, ha_ge, hτB r])) has₂ (h_mono hr.2)
      rw [mul_comm (x a)]
      exact mul_le_mul_of_nonneg_left hxa_le
        (mul_nonneg (by dsimp only [a] at hr; linarith [hr.1]) (abs_nonneg _))
    rwa [intervalIntegral.integral_const_mul] at hmono_i
  have hxt_pos : 0 < x t := hx_pos t (by linarith)
  have hxa_pos : 0 < x a := hx_pos a (by linarith)
  have hmul_np : τ t * x' t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hx.delay_nonneg t) (hx'_np t (has₂.trans hat))
  have hxa_gt : x a * g t < x a := by linarith
  exact hxa_gt.not_ge (le_mul_of_one_le_right hxa_pos.le hgt.le)

/-- Under nonpositive coefficient $p \le 0$, monotone delayed argument $t \mapsto t - \tau(t)$, and
$\limsup_{t \to \infty} \int_{t - \tau(t)}^t (s - t + \tau(t)) |p(s)|\,ds > 1$, every
nonoscillatory solution $x$ of $x''(t) + p(t) x(t - \tau(t)) = 0$ from $s_0$ is unbounded on
$[s_0, +\infty)$. -/
theorem unbounded_of_nonoscillatory_of_limsup_gt_one {p τ x : ℝ → ℝ} {s₀ : ℝ}
    (hx : IsDelayEqSolFrom p τ x s₀) (hp_nonpos : ∀ t, p t ≤ 0)
    (h_mono : Monotone (fun t ↦ t - τ t))
    (h_limsup : 1 < Filter.limsup (fun t ↦ ∫ s in (t - τ t)..t, (s - t + τ t) * |p s|) atTop)
    (h_nonosc : ¬ IsOscillatoryFrom x s₀) :
    ∀ M : ℝ, ∃ t ≥ s₀, M < |x t| := by
  intro M; by_contra! hbdd
  rw [isOscillatoryFrom_iff] at h_nonosc; push Not at h_nonosc
  obtain ⟨s₁, hs₁, hne⟩ := h_nonosc
  have hcont_s₁ : ContinuousOn x (Ici s₁) := hx.continuousOn.mono (Ici_subset_Ici.mpr
    ((sub_le_self s₀ (maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s₀)).trans hs₁))
  rcases lt_or_gt_of_ne (hne s₁ le_rfl) with hneg | hpos
  · have hx_neg : ∀ t ≥ s₁, x t < 0 := fun t ht ↦ by
      by_contra! hge
      obtain ⟨c, hc, hxc⟩ := intermediate_value_Icc ht (hcont_s₁.mono Icc_subset_Ici_self)
        ⟨hneg.le, (hge.lt_of_ne' (hne t ht)).le⟩
      exact hne c hc.1 hxc
    exact not_bounded_of_eventually_pos_of_limsup_gt_one hx.neg hp_nonpos h_mono h_limsup hs₁
      (fun t ht ↦ neg_pos.mpr (hx_neg t ht))
      (fun t ht ↦ (le_abs_self (-x t)).trans (by simpa using hbdd t ht))
  · have hx_pos : ∀ t ≥ s₁, 0 < x t := fun t ht ↦ by
      by_contra! hle
      obtain ⟨c, hc, hxc⟩ := intermediate_value_Icc' ht (hcont_s₁.mono Icc_subset_Ici_self)
        ⟨(hle.lt_of_ne (hne t ht)).le, hpos.le⟩
      exact hne c hc.1 hxc
    exact not_bounded_of_eventually_pos_of_limsup_gt_one hx hp_nonpos h_mono h_limsup hs₁
      hx_pos (fun t ht ↦ (le_abs_self (x t)).trans (hbdd t ht))

/-- Metric-boundedness form of Gustafson–Ladde unboundedness: under $p \le 0$, monotone
$t \mapsto t - \tau(t)$, and $\limsup_{t \to \infty} \int_{t - \tau(t)}^t (s - t + \tau(t))
|p(s)|\,ds > 1$, the image $x([s_0, +\infty))$ of any nonoscillatory solution is unbounded. -/
theorem not_isBounded_of_nonoscillatory_of_limsup_gt_one {p τ x : ℝ → ℝ} {s₀ : ℝ}
    (hx : IsDelayEqSolFrom p τ x s₀) (hp_nonpos : ∀ t, p t ≤ 0)
    (h_mono : Monotone (fun t ↦ t - τ t))
    (h_limsup : 1 < Filter.limsup (fun t ↦ ∫ s in (t - τ t)..t, (s - t + τ t) * |p s|) atTop)
    (h_nonosc : ¬ IsOscillatoryFrom x s₀) :
    ¬ Bornology.IsBounded (x '' Ici s₀) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]; rintro ⟨M, hM⟩
  obtain ⟨t, ht, hgt⟩ :=
    unbounded_of_nonoscillatory_of_limsup_gt_one hx hp_nonpos h_mono h_limsup h_nonosc M
  have hle : |x t| ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨t, ht, rfl⟩
  linarith

/-! ### Azbelev zero-history supersolutions and Wronskian positivity equivalences -/

/-- Azbelev zero-history supersolution of $x''(t) + p(t) x(t - \tau(t)) \ge 0$ on $[0, +\infty)$
with $x(t) = 0$ for $t < 0$, allowing jump discontinuity at $t = 0$, at $L^1_{\mathrm{loc}}$
generality. -/
def IsAzbelevSuperSol (p τ x : ℝ → ℝ) : Prop :=
  MeasureTheory.LocallyIntegrable p MeasureTheory.volume ∧
  AEMeasurable τ MeasureTheory.volume ∧ (∀ t, 0 ≤ τ t) ∧ (∀ t < 0, x t = 0) ∧
  (∀ b ≥ 0, AbsolutelyContinuousOnInterval x 0 b ∧
    AbsolutelyContinuousOnInterval (derivWithin x (Set.Ici 0)) 0 b) ∧
  ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0),
    0 ≤ deriv (derivWithin x (Set.Ici 0)) t + p t * x (t - τ t)

/-- Explicit definition of `IsAzbelevSuperSol`. -/
theorem isAzbelevSuperSol_def (p τ x : ℝ → ℝ) :
    IsAzbelevSuperSol p τ x = (LocallyIntegrable p volume ∧ AEMeasurable τ volume ∧
      (∀ t, 0 ≤ τ t) ∧ (∀ t < 0, x t = 0) ∧
      (∀ b ≥ 0, AbsolutelyContinuousOnInterval x 0 b ∧
        AbsolutelyContinuousOnInterval (derivWithin x (Ici 0)) 0 b) ∧
      ∀ᵐ t ∂volume.restrict (Ici 0),
        0 ≤ deriv (derivWithin x (Ici 0)) t + p t * x (t - τ t)) := by rfl

/-- Simp characterization of `IsAzbelevSuperSol`. -/
@[simp, grind =]
theorem isAzbelevSuperSol_iff (p τ x : ℝ → ℝ) :
    IsAzbelevSuperSol p τ x ↔ LocallyIntegrable p volume ∧ AEMeasurable τ volume ∧
      (∀ t, 0 ≤ τ t) ∧ (∀ t < 0, x t = 0) ∧
      (∀ b ≥ 0, AbsolutelyContinuousOnInterval x 0 b ∧
        AbsolutelyContinuousOnInterval (derivWithin x (Ici 0)) 0 b) ∧
      ∀ᵐ t ∂volume.restrict (Ici 0),
        0 ≤ deriv (derivWithin x (Ici 0)) t + p t * x (t - τ t) := by rfl

/-- Every Azbelev solution of $x''(t) + p(t) x(t - \tau(t)) = 0$ is an Azbelev supersolution. -/
theorem IsAzbelevSol.isAzbelevSuperSol {p τ x : ℝ → ℝ} (hx : IsAzbelevSol p τ x) :
    IsAzbelevSuperSol p τ x :=
  ⟨hx.locallyIntegrable_p, hx.aemeasurable_delay, hx.delay_nonneg, fun _ ↦ hx.eq_zero_of_lt_zero,
    fun _ hb ↦ ⟨hx.ac hb, hx.ac_deriv hb⟩,
    hx.ae_hasDerivAt.mono fun _ hd ↦ by rw [hd.deriv]; linarith⟩

/-- Under $p \in L^1_{\mathrm{loc}}$ and $\tau \ge 0$ measurable, nonvanishing of the Azbelev
Wronskian on $[0, +\infty)$ is equivalent to strict positivity $W(t) > 0$ on $[0, +\infty)$. -/
theorem azbelevWronskian_pos_iff_ne_zero {p τ : ℝ → ℝ} (hp : LocallyIntegrable p volume)
    (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t) :
    (∀ t ≥ 0, 0 < azbelevWronskian p τ t) ↔ ∀ t ≥ 0, azbelevWronskian p τ t ≠ 0 := by
  refine ⟨fun h t ht ↦ (h t ht).ne', fun h t ht ↦ ?_⟩
  by_contra! hle
  have hlt : azbelevWronskian p τ t < 0 := hle.lt_of_ne (h t ht)
  have hw0 : 0 < azbelevWronskian p τ 0 := by rw [azbelevWronskian_zero]; exact zero_lt_one
  obtain ⟨c, hc, hwc⟩ := intermediate_value_Icc' ht
    ((continuousOn_azbelevWronskian hp hτ hτ_nn).mono Icc_subset_Ici_self) ⟨hlt.le, hw0.le⟩
  exact h c hc.1 hwc

private lemma pos_of_continuousOn_zero_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hf0 : 0 < f 0) (hstep : ∀ t₀ > 0, (∀ u ∈ Icc 0 t₀, 0 ≤ f u) → 0 < f t₀) :
    ∀ t ≥ 0, 0 < f t := fun T hT ↦ by
  by_contra! hnp
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hT (hf.mono Icc_subset_Ici_self) ⟨hnp, hf0.le⟩
  set Z := Icc 0 T ∩ f ⁻¹' {0}
  have hZ_cl : IsClosed Z :=
    (hf.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  set t₀ := sInf Z
  have ht₀_m : t₀ ∈ Z := hZ_cl.csInf_mem ⟨c, hc, hfc⟩ (bddBelow_Icc.mono inter_subset_left)
  have ht₀_pos : 0 < t₀ := ht₀_m.1.1.lt_of_ne' fun h0 ↦ by
    linarith [show f t₀ = 0 from ht₀_m.2, h0 ▸ hf0]
  have hf_nn : ∀ u ∈ Icc 0 t₀, 0 ≤ f u := fun u hu ↦ by
    rcases hu.2.eq_or_lt with rfl | hlt; · exact (show f t₀ = 0 from ht₀_m.2).ge
    by_contra! hfu
    obtain ⟨q, hq, hfq⟩ :=
      intermediate_value_Icc' hu.1 (hf.mono Icc_subset_Ici_self) ⟨hfu.le, hf0.le⟩
    have hq_mem : q ∈ Z := ⟨⟨hq.1, hq.2.trans (hlt.le.trans ht₀_m.1.2)⟩, hfq⟩
    have hle_q : t₀ ≤ q := csInf_le (bddBelow_Icc.mono inter_subset_left) hq_mem
    linarith [hq.2]
  linarith [hstep t₀ ht₀_pos hf_nn, show f t₀ = 0 from ht₀_m.2]

private lemma azbelev_fundamental_bounds_of_nonpos {p τ : ℝ → ℝ}
    (hp : LocallyIntegrable p volume) (hτ : AEMeasurable τ volume)
    (hτ_nn : ∀ t, 0 ≤ τ t) (hp_nonpos : ∀ t, p t ≤ 0) :
    (∀ t ≥ 0, 1 ≤ azbelevZ p τ t ∧ 0 ≤ derivWithin (azbelevZ p τ) (Ici 0) t) ∧
    (∀ t ≥ 0, t ≤ azbelevY p τ t ∧ 1 ≤ derivWithin (azbelevY p τ) (Ici 0) t) := by
  set z := azbelevZ p τ; set y := azbelevY p τ
  have hz := isAzbelevSol_azbelevZ hp hτ hτ_nn; have hy := isAzbelevSol_azbelevY hp hτ hτ_nn
  have hz_pos : ∀ t ≥ 0, 0 < z t := pos_of_continuousOn_zero_pos hz.continuousOn
    (by simp [z]) fun t₀ ht₀ hz_ge ↦ by
      have hvol := hz.eq_add_mul_sub_integral ht₀.le ⟨ht₀.le, le_rfl⟩
      have hnp : (∫ r in (0 : ℝ)..t₀, (t₀ - r) * p r * z (r - τ r)) ≤ 0 :=
        integral_nonpos_of_le ht₀.le fun r hr ↦ mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith [hr.2]) (hp_nonpos r))
          ((lt_or_ge (r - τ r) 0).elim (fun h ↦ (azbelevZ_of_lt_zero p τ h).ge)
            fun h ↦ hz_ge _ ⟨h, by linarith [hr.2, hτ_nn r]⟩)
      simp only [z, azbelevZ_zero, derivWithin_azbelevZ_zero, zero_mul, add_zero] at hvol hnp ⊢
      linarith
  have hy'_pos : ∀ t ≥ 0, 0 < derivWithin y (Ici 0) t := pos_of_continuousOn_zero_pos
    hy.continuousOn_derivWithin (by simp [y]) fun t₀ ht₀ hy'_ge ↦ by
      have hy_ge : ∀ u ∈ Icc 0 t₀, 0 ≤ y u := fun u hu ↦ by
        have hs := integral_derivWithin_eq_sub_of_ac le_rfl hu.1 (hy.ac hu.1)
        have hnn : 0 ≤ ∫ r in (0 : ℝ)..u, derivWithin y (Ici 0) r :=
          intervalIntegral.integral_nonneg hu.1 fun r hr ↦ hy'_ge r ⟨hr.1, hr.2.trans hu.2⟩
        linarith [azbelevY_zero p τ]
      have hdeq := hy.derivWithin_eq_sub_integral ht₀.le ⟨ht₀.le, le_rfl⟩
      have hnp : (∫ r in (0 : ℝ)..t₀, p r * y (r - τ r)) ≤ 0 :=
        integral_nonpos_of_le ht₀.le fun r hr ↦ mul_nonpos_of_nonpos_of_nonneg
          (hp_nonpos r) ((lt_or_ge (r - τ r) 0).elim (fun h ↦ (azbelevY_of_lt_zero p τ h).ge)
            fun h ↦ hy_ge _ ⟨h, by linarith [hr.2, hτ_nn r]⟩)
      simp only [y, derivWithin_azbelevY_zero] at hdeq hnp ⊢; linarith
  have hy_nn : ∀ t ≥ 0, 0 ≤ y t := fun t ht ↦ by
    have hs := integral_derivWithin_eq_sub_of_ac le_rfl ht (hy.ac ht)
    have hnn : 0 ≤ ∫ r in (0 : ℝ)..t, derivWithin y (Ici 0) r :=
      intervalIntegral.integral_nonneg ht fun r hr ↦ (hy'_pos r hr.1).le
    linarith [azbelevY_zero p τ]
  have hz_del (r : ℝ) : 0 ≤ z (r - τ r) := (lt_or_ge (r - τ r) 0).elim
    (fun h ↦ (azbelevZ_of_lt_zero p τ h).ge) fun h ↦ (hz_pos _ h).le
  have hy_del (r : ℝ) : 0 ≤ y (r - τ r) := (lt_or_ge (r - τ r) 0).elim
    (fun h ↦ (azbelevY_of_lt_zero p τ h).ge) fun h ↦ hy_nn _ h
  refine ⟨fun t ht ↦ ⟨?_, ?_⟩, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hvol := hz.eq_add_mul_sub_integral ht ⟨ht, le_rfl⟩
    have hnp : (∫ r in (0 : ℝ)..t, (t - r) * p r * z (r - τ r)) ≤ 0 :=
      integral_nonpos_of_le ht fun r hr ↦ mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [hr.2]) (hp_nonpos r)) (hz_del r)
    simp only [z, azbelevZ_zero, derivWithin_azbelevZ_zero, zero_mul, add_zero] at hvol hnp ⊢
    linarith
  · have hdeq := hz.derivWithin_eq_sub_integral ht ⟨ht, le_rfl⟩
    have hnp : (∫ r in (0 : ℝ)..t, p r * z (r - τ r)) ≤ 0 :=
      integral_nonpos_of_le ht fun r _ ↦ mul_nonpos_of_nonpos_of_nonneg (hp_nonpos r) (hz_del r)
    simp only [z, derivWithin_azbelevZ_zero, zero_sub] at hdeq hnp ⊢; linarith
  · have hvol := hy.eq_add_mul_sub_integral ht ⟨ht, le_rfl⟩
    have hnp : (∫ r in (0 : ℝ)..t, (t - r) * p r * y (r - τ r)) ≤ 0 :=
      integral_nonpos_of_le ht fun r hr ↦ mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [hr.2]) (hp_nonpos r)) (hy_del r)
    simp only [y, azbelevY_zero, derivWithin_azbelevY_zero, one_mul, zero_add] at hvol hnp ⊢
    linarith
  · have hdeq := hy.derivWithin_eq_sub_integral ht ⟨ht, le_rfl⟩
    have hnp : (∫ r in (0 : ℝ)..t, p r * y (r - τ r)) ≤ 0 :=
      integral_nonpos_of_le ht fun r _ ↦ mul_nonpos_of_nonpos_of_nonneg (hp_nonpos r) (hy_del r)
    simp only [y, derivWithin_azbelevY_zero] at hdeq hnp ⊢; linarith

/-- If $p \le 0$ and the delay differential inequality $x''(t) + p(t) x(t - \tau(t)) \ge 0$ admits
a strictly positive nonincreasing Azbelev supersolution on $[0, +\infty)$, then the Azbelev
Wronskian has no zeros on $[0, +\infty)$. -/
theorem azbelevWronskian_ne_zero_of_exists_pos_antitone_superSol {p τ x : ℝ → ℝ}
    (hx : IsAzbelevSuperSol p τ x) (hp_nonpos : ∀ t, p t ≤ 0)
    (hx_pos : ∀ t ≥ 0, 0 < x t) (hx_anti : AntitoneOn x (Ici 0)) :
    ∀ t ≥ 0, azbelevWronskian p τ t ≠ 0 := by
  obtain ⟨hp, hτ, hτ_nn, hx_lt, hx_ac, hx_ineq⟩ := (isAzbelevSuperSol_iff p τ x).mp hx
  obtain ⟨_, hy_bds⟩ := azbelev_fundamental_bounds_of_nonpos hp hτ hτ_nn hp_nonpos
  have hz := isAzbelevSol_azbelevZ hp hτ hτ_nn; have hy := isAzbelevSol_azbelevY hp hτ hτ_nn
  intro b hb0 hWb
  have hb_pos : 0 < b := hb0.lt_of_ne' fun h0 ↦ by
    subst h0; rw [azbelevWronskian_zero] at hWb; exact one_ne_zero hWb
  set ψ : ℝ → ℝ := fun t ↦ azbelevY p τ b * azbelevZ p τ t - azbelevZ p τ b * azbelevY p τ t
  have hψ : IsAzbelevSol p τ ψ :=
    (hz.const_mul (azbelevY p τ b)).sub (hy.const_mul (azbelevZ p τ b))
  have hx_cont : ContinuousOn x (Icc 0 b) := by
    simpa [uIcc_of_le hb0] using (hx_ac b hb0).1.continuousOn
  have hq_cont : ContinuousOn (fun t ↦ ψ t / x t) (Icc 0 b) :=
    (hψ.continuousOn.mono Icc_subset_Ici_self).div hx_cont fun t ht ↦ (hx_pos t ht.1).ne'
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb0) hq_cont
  set lam := ψ t_max / x t_max
  have hlam_pos : 0 < lam := (div_pos (by simp [ψ, hb_pos.trans_le (hy_bds b hb0).1])
    (hx_pos 0 le_rfl)).trans_le (hmax ⟨le_rfl, hb0⟩)
  set w : ℝ → ℝ := fun t ↦ lam * x t - ψ t
  have hw_del_nn : ∀ r ∈ Icc 0 b, 0 ≤ w (r - τ r) := fun r hr ↦ by
    rcases lt_or_ge (r - τ r) 0 with hlt | hge
    · simp [w, hx_lt _ hlt, hψ.eq_zero_of_lt_zero hlt]
    · have hm := (div_le_iff₀ (hx_pos _ hge)).mp (hmax ⟨hge, by linarith [hr.2, hτ_nn r]⟩)
      dsimp only [w]; linarith
  set w' : ℝ → ℝ := fun t ↦ lam * derivWithin x (Ici 0) t - derivWithin ψ (Ici 0) t
  have hw'_ac : AbsolutelyContinuousOnInterval w' 0 b :=
    ((hx_ac b hb0).2.const_mul lam).sub (hψ.ac_deriv hb0)
  have hw'_ae_nn : ∀ᵐ t ∂volume.restrict (Icc 0 b), 0 ≤ deriv w' t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (hx_ac b hb0).2.ae_differentiableAt,
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hx_ineq,
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hψ.ae_hasDerivAt]
      with t ht hdx hxi hdψ
    have hdw' := ((hdx (uIcc_of_le hb0 ▸ ht)).hasDerivAt.const_mul lam).sub hdψ
    rw [show w' = (fun s ↦ lam * derivWithin x (Ici 0) s) - derivWithin ψ (Ici 0) from rfl,
      hdw'.deriv]
    have hm := mul_le_mul_of_nonneg_left hxi hlam_pos.le
    have hnn := mul_nonneg (neg_nonneg.mpr (hp_nonpos t)) (hw_del_nn t ht)
    dsimp only [w] at hnn; linarith
  have hw'_mono := monotoneOn_Icc_of_ac_ae_deriv_nonneg hb0 hw'_ac hw'_ae_nn
  have hw'b_np : w' b ≤ 0 := by
    have hψ'b : derivWithin ψ (Ici 0) b = 0 := by
      have hd : HasDerivWithinAt ψ
          (azbelevY p τ b * derivWithin (azbelevZ p τ) (Ici 0) b -
            azbelevZ p τ b * derivWithin (azbelevY p τ) (Ici 0) b) (Ici 0) b :=
        ((hz.hasDerivWithinAt hb0).const_mul (azbelevY p τ b)).sub
          ((hy.hasDerivWithinAt hb0).const_mul (azbelevZ p τ b))
      rw [hd.derivWithin (uniqueDiffOn_Ici 0 b hb0)]
      rw [azbelevWronskian_apply] at hWb; linarith
    dsimp only [w']; rw [hψ'b, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hx_anti.derivWithin_nonpos
  have hdx_sub := integral_derivWithin_eq_sub_of_ac ht_max.1 ht_max.2 (hx_ac b hb0).1
  have hdψ_sub := integral_derivWithin_eq_sub_of_ac ht_max.1 ht_max.2 (hψ.ac hb0)
  have hx'_cont : ContinuousOn (derivWithin x (Ici 0)) (uIcc t_max b) :=
    (hx_ac b hb0).2.continuousOn.mono
      (by rw [uIcc_of_le ht_max.2, uIcc_of_le hb0]; exact Icc_subset_Icc_left ht_max.1)
  have hψ'_cont : ContinuousOn (derivWithin ψ (Ici 0)) (uIcc t_max b) :=
    uIcc_of_le ht_max.2 ▸ hψ.continuousOn_derivWithin.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht_max.1))
  have hw_diff : w b - w t_max = ∫ r in t_max..b, w' r := by
    rw [show w' = fun r ↦ lam * derivWithin x (Ici 0) r - derivWithin ψ (Ici 0) r from rfl,
      intervalIntegral.integral_sub (hx'_cont.intervalIntegrable.const_mul lam)
        hψ'_cont.intervalIntegrable, intervalIntegral.integral_const_mul, hdx_sub, hdψ_sub]
    dsimp only [w]; ring
  have hw_int_np : (∫ r in t_max..b, w' r) ≤ 0 := integral_nonpos_of_le ht_max.2 fun r hr ↦
    (hw'_mono ⟨ht_max.1.trans hr.1, hr.2⟩ ⟨hb0, le_rfl⟩ hr.2).trans hw'b_np
  have hwt_max : w t_max = 0 := by
    dsimp only [w, lam]; rw [div_mul_cancel₀ _ (hx_pos t_max ht_max.1).ne', sub_self]
  have hwb_pos : 0 < w b := by
    have hψb : ψ b = 0 := by dsimp only [ψ]; ring
    dsimp only [w]; rw [hψb, sub_zero]; exact mul_pos hlam_pos (hx_pos b hb0)
  linarith

/-- If $p \le 0$ and the Azbelev Wronskian has no zeros on $[0, +\infty)$, then
$x''(t) + p(t) x(t - \tau(t)) = 0$ admits a strictly positive nonincreasing Azbelev solution on
$[0, +\infty)$. -/
theorem exists_pos_antitone_isAzbelevSol_of_wronskian_ne_zero {p τ : ℝ → ℝ}
    (hp : LocallyIntegrable p volume) (hτ : AEMeasurable τ volume)
    (hτ_nn : ∀ t, 0 ≤ τ t) (hp_nonpos : ∀ t, p t ≤ 0)
    (hW : ∀ t ≥ 0, azbelevWronskian p τ t ≠ 0) :
    ∃ x : ℝ → ℝ, IsAzbelevSol p τ x ∧ (∀ t ≥ 0, 0 < x t) ∧ AntitoneOn x (Ici 0) := by
  have hW_pos := (azbelevWronskian_pos_iff_ne_zero hp hτ hτ_nn).mpr hW
  obtain ⟨_, hy_bds⟩ := azbelev_fundamental_bounds_of_nonpos hp hτ hτ_nn hp_nonpos
  set z := azbelevZ p τ; set y := azbelevY p τ
  set z' := derivWithin z (Ici 0); set y' := derivWithin y (Ici 0)
  have hz := isAzbelevSol_azbelevZ hp hτ hτ_nn; have hy := isAzbelevSol_azbelevY hp hτ hτ_nn
  have hq_anti : StrictAntiOn (fun t ↦ z t / y t) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      ((hz.continuousOn.mono Ioi_subset_Ici_self).div (hy.continuousOn.mono Ioi_subset_Ici_self)
        fun t ht ↦ ((mem_Ioi.mp ht).trans_le (hy_bds t (mem_Ioi.mp ht).le).1).ne') ?_
    rw [interior_Ioi]; intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hyt_pos : 0 < y t := ht_pos.trans_le (hy_bds t ht_pos.le).1
    have hdq := ((hz.hasDerivWithinAt ht_pos.le).hasDerivAt (Ici_mem_nhds ht)).div
      ((hy.hasDerivWithinAt ht_pos.le).hasDerivAt (Ici_mem_nhds ht)) hyt_pos.ne'
    change deriv (z / y) t < 0; rw [hdq.deriv]
    have hw := hW_pos t ht_pos.le; rw [azbelevWronskian_apply] at hw
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hyt_pos)
  set μ : ℝ → ℝ := fun T ↦ z' T / y' T
  have hμ_lt_q : ∀ T > 0, μ T < z T / y T := fun T hT ↦ by
    rw [div_lt_div_iff₀ (zero_lt_one.trans_le (hy_bds T hT.le).2) (hT.trans_le (hy_bds T hT.le).1)]
    have hw := hW_pos T hT.le; rw [azbelevWronskian_apply] at hw; linarith
  have hμ_mono : MonotoneOn μ (Ici 0) := fun t ht T _ htT ↦ by
    rcases htT.eq_or_lt with rfl | hlt; · exact le_rfl
    have hT_pos : 0 < T := ht.trans_lt hlt
    set uT : ℝ → ℝ := fun s ↦ z s - μ T * y s
    have huT : IsAzbelevSol p τ uT := hz.sub (hy.const_mul (μ T))
    have huT_deriv : ∀ s ≥ 0, derivWithin uT (Ici 0) s = z' s - μ T * y' s := fun s hs ↦
      ((hz.hasDerivWithinAt hs).sub ((hy.hasDerivWithinAt hs).const_mul (μ T))).derivWithin
        (uniqueDiffOn_Ici 0 s hs)
    have huT_pos : ∀ s ∈ Icc 0 T, 0 < uT s := fun s hs ↦ by
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · simp [uT, z, y]
      · have hys : 0 < y s := hs_pos.trans_le (hy_bds s hs_pos.le).1
        have hq_le : z T / y T ≤ z s / y s :=
          hs.2.eq_or_lt.elim (fun h ↦ by simp [h]) fun hsT ↦ (hq_anti hs_pos hT_pos hsT).le
        have hmul := (lt_div_iff₀ hys).mp ((hμ_lt_q T hT_pos).trans_le hq_le)
        dsimp only [uT]; linarith
    have hae_nn : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ deriv (derivWithin uT (Ici 0)) r := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self huT.ae_hasDerivAt] with r hr hd
      rw [hd.deriv, show -p r * uT (r - τ r) = |p r| * uT (r - τ r) by
        rw [abs_of_nonpos (hp_nonpos r)]]
      exact mul_nonneg (abs_nonneg _) ((lt_or_ge (r - τ r) 0).elim
        (fun h ↦ (huT.eq_zero_of_lt_zero h).ge)
        fun h ↦ (huT_pos _ ⟨h, by linarith [hr.2, hτ_nn r]⟩).le)
    have huT'_le := monotoneOn_Icc_of_ac_ae_deriv_nonneg hT_pos.le (huT.ac_deriv hT_pos.le) hae_nn
      ⟨ht, htT⟩ ⟨hT_pos.le, le_rfl⟩ htT
    rw [huT_deriv t ht, huT_deriv T hT_pos.le] at huT'_le
    have hy'T : 0 < y' T := zero_lt_one.trans_le (hy_bds T hT_pos.le).2
    have hcancel : z' T - μ T * y' T = 0 := by
      dsimp only [μ]; rw [div_mul_cancel₀ _ hy'T.ne', sub_self]
    rw [hcancel] at huT'_le
    exact (div_le_iff₀ (zero_lt_one.trans_le (hy_bds t ht).2)).mpr (by linarith)
  have hμ_ub : ∀ t₂ > 0, ∀ T ≥ 0, μ T ≤ z t₂ / y t₂ := fun t₂ ht₂ T hT ↦
    (le_or_gt T t₂).elim (fun h ↦ (hμ_mono hT ht₂.le h).trans (hμ_lt_q t₂ ht₂).le)
      fun h ↦ (hμ_lt_q T (ht₂.trans h)).le.trans (hq_anti ht₂ (ht₂.trans h) h).le
  have hbdd : BddAbove (μ '' Ici 0) :=
    ⟨z 1 / y 1, by rintro _ ⟨T, hT, rfl⟩; exact hμ_ub 1 zero_lt_one T hT⟩
  set μ_star := sSup (μ '' Ici 0)
  set u : ℝ → ℝ := fun t ↦ z t - μ_star * y t
  have hu : IsAzbelevSol p τ u := hz.sub (hy.const_mul μ_star)
  have hu_deriv : ∀ t ≥ 0, derivWithin u (Ici 0) t = z' t - μ_star * y' t := fun t ht ↦
    ((hz.hasDerivWithinAt ht).sub ((hy.hasDerivWithinAt ht).const_mul μ_star)).derivWithin
      (uniqueDiffOn_Ici 0 t ht)
  refine ⟨u, hu, fun t ht ↦ ?_, ?_⟩
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp [u, z, y]
    · have hyt : 0 < y t := ht_pos.trans_le (hy_bds t ht).1
      have hsup_le : μ_star ≤ z (t + 1) / y (t + 1) :=
        csSup_le ⟨μ 0, 0, self_mem_Ici, rfl⟩
          (by rintro _ ⟨T, hT, rfl⟩; exact hμ_ub (t + 1) (by linarith) T hT)
      have hlt_q : z (t + 1) / y (t + 1) < z t / y t :=
        hq_anti ht_pos (mem_Ioi.mpr (by linarith)) (lt_add_one t)
      have hmul := (lt_div_iff₀ hyt).mp (hsup_le.trans_lt hlt_q)
      dsimp only [u]; linarith
  · refine antitoneOn_Ici_of_derivWithin_nonpos le_rfl hu.continuousOn
      (fun t ht ↦ (hu.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)) fun r hr ↦ ?_
    rw [hu_deriv r hr]
    have hmul := (div_le_iff₀ (zero_lt_one.trans_le (hy_bds r hr).2)).mp
      (le_csSup hbdd ⟨r, hr, rfl⟩)
    linarith

/-- For $p \in L^1_{\mathrm{loc}}(\mathbb{R})$ with $p \le 0$ and measurable $\tau \ge 0$,
existence of a positive nonincreasing Azbelev supersolution of
$x''(t) + p(t) x(t - \tau(t)) \ge 0$ on $[0, +\infty)$ is equivalent to existence of a positive
nonincreasing Azbelev solution of $x''(t) + p(t) x(t - \tau(t)) = 0$ on $[0, +\infty)$. -/
theorem exists_pos_antitone_superSol_iff_sol {p τ : ℝ → ℝ}
    (hp : LocallyIntegrable p volume) (hτ : AEMeasurable τ volume)
    (hτ_nn : ∀ t, 0 ≤ τ t) (hp_nonpos : ∀ t, p t ≤ 0) :
    (∃ x, IsAzbelevSuperSol p τ x ∧ (∀ t ≥ 0, 0 < x t) ∧ AntitoneOn x (Ici 0)) ↔
      (∃ x, IsAzbelevSol p τ x ∧ (∀ t ≥ 0, 0 < x t) ∧ AntitoneOn x (Ici 0)) :=
  ⟨fun ⟨_, hx, hpos, hanti⟩ ↦ exists_pos_antitone_isAzbelevSol_of_wronskian_ne_zero hp hτ hτ_nn
      hp_nonpos (azbelevWronskian_ne_zero_of_exists_pos_antitone_superSol hx hp_nonpos hpos hanti),
    fun ⟨x, hx, hpos, hanti⟩ ↦ ⟨x, hx.isAzbelevSuperSol, hpos, hanti⟩⟩

/-- For $p \in L^1_{\mathrm{loc}}(\mathbb{R})$ with $p \le 0$ and measurable $\tau \ge 0$,
existence of a positive nonincreasing Azbelev solution on $[0, +\infty)$ is equivalent to
nonvanishing of the Azbelev Wronskian on $[0, +\infty)$. -/
theorem exists_pos_antitone_isAzbelevSol_iff_wronskian_ne_zero {p τ : ℝ → ℝ}
    (hp : LocallyIntegrable p volume) (hτ : AEMeasurable τ volume)
    (hτ_nn : ∀ t, 0 ≤ τ t) (hp_nonpos : ∀ t, p t ≤ 0) :
    (∃ x, IsAzbelevSol p τ x ∧ (∀ t ≥ 0, 0 < x t) ∧ AntitoneOn x (Ici 0)) ↔
      ∀ t ≥ 0, azbelevWronskian p τ t ≠ 0 :=
  ⟨fun ⟨_, hx, hpos, hanti⟩ ↦ azbelevWronskian_ne_zero_of_exists_pos_antitone_superSol
      hx.isAzbelevSuperSol hp_nonpos hpos hanti,
    exists_pos_antitone_isAzbelevSol_of_wronskian_ne_zero hp hτ hτ_nn hp_nonpos⟩

/-- For $p \in L^1_{\mathrm{loc}}(\mathbb{R})$ with $p \le 0$ and measurable $\tau \ge 0$,
existence of a positive nonincreasing Azbelev supersolution on $[0, +\infty)$ is equivalent to
nonvanishing of the Azbelev Wronskian on $[0, +\infty)$. -/
theorem exists_pos_antitone_superSol_iff_wronskian_ne_zero {p τ : ℝ → ℝ}
    (hp : LocallyIntegrable p volume) (hτ : AEMeasurable τ volume)
    (hτ_nn : ∀ t, 0 ≤ τ t) (hp_nonpos : ∀ t, p t ≤ 0) :
    (∃ x, IsAzbelevSuperSol p τ x ∧ (∀ t ≥ 0, 0 < x t) ∧ AntitoneOn x (Ici 0)) ↔
      ∀ t ≥ 0, azbelevWronskian p τ t ≠ 0 :=
  (exists_pos_antitone_superSol_iff_sol hp hτ hτ_nn hp_nonpos).trans
    (exists_pos_antitone_isAzbelevSol_iff_wronskian_ne_zero hp hτ hτ_nn hp_nonpos)

/-! ### The $2 / e$ Azbelev Wronskian criterion and classical Carathéodory bridge -/

private lemma exists_nontrivial_azbelevSol_terminal_zero_of_wronskian_zero {p τ : ℝ → ℝ} {b : ℝ}
    (hp : LocallyIntegrable p volume) (hτ : AEMeasurable τ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hb : 0 < b) (hWb : azbelevWronskian p τ b = 0) :
    ∃ u : ℝ → ℝ, IsAzbelevSol p τ u ∧ u b = 0 ∧ derivWithin u (Ici 0) b = 0 ∧
      ∃ s ∈ Icc 0 b, u s ≠ 0 := by
  set z := azbelevZ p τ; set y := azbelevY p τ
  set z' := derivWithin z (Ici 0); set y' := derivWithin y (Ici 0)
  have hz := isAzbelevSol_azbelevZ hp hτ hτ_nn; have hy := isAzbelevSol_azbelevY hp hτ hτ_nn
  rw [azbelevWronskian_apply] at hWb
  have hnontriv {c₁ c₂ : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
      ∃ s ∈ Icc 0 b, c₁ * z s + c₂ * y s ≠ 0 := by
    by_contra! hall
    have hc₁ : c₁ = 0 := by simpa [z, y] using hall 0 ⟨le_rfl, hb.le⟩
    have hd_comb : HasDerivWithinAt (fun s ↦ c₁ * z s + c₂ * y s) c₂ (Ici 0) 0 :=
      (((hz.hasDerivWithinAt le_rfl).const_mul c₁).add
        ((hy.hasDerivWithinAt le_rfl).const_mul c₂)).congr_deriv (by simp)
    have hd_zero : HasDerivWithinAt (fun s ↦ c₁ * z s + c₂ * y s) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq
        (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hb, fun s hs ↦ hall s ⟨hs.2, (mem_Iio.mp hs.1).le⟩⟩)
        (hall 0 ⟨le_rfl, hb.le⟩)
    have hc₂ : c₂ = 0 := (hd_comb.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)).symm.trans
      (hd_zero.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici))
    exact hc.elim (· hc₁) (· hc₂)
  have hcomb (c₁ c₂ : ℝ) : IsAzbelevSol p τ (fun s ↦ c₁ * z s + c₂ * y s) ∧
      derivWithin (fun s ↦ c₁ * z s + c₂ * y s) (Ici 0) b = c₁ * z' b + c₂ * y' b :=
    ⟨(hz.const_mul c₁).add (hy.const_mul c₂),
      (((hz.hasDerivWithinAt hb.le).const_mul c₁).add
        ((hy.hasDerivWithinAt hb.le).const_mul c₂)).derivWithin (uniqueDiffOn_Ici 0 b hb.le)⟩
  by_cases hzb : z b = 0
  · by_cases hz'b : z' b = 0
    · obtain ⟨hu, hdu⟩ := hcomb 1 0
      exact ⟨_, hu, by simp [hzb], by rw [hdu]; simp [hz'b], hnontriv (Or.inl one_ne_zero)⟩
    · have hprod0 : z' b * y b = 0 := by
        have hWb' : z b * y' b - z' b * y b = 0 := hWb
        rw [hzb, zero_mul, zero_sub, neg_eq_zero] at hWb'; exact hWb'
      have hyb : y b = 0 := (mul_eq_zero.mp hprod0).resolve_left hz'b
      obtain ⟨hu, hdu⟩ := hcomb (-y' b) (z' b)
      exact ⟨_, hu, by simp [hzb, hyb], by rw [hdu]; ring, hnontriv (Or.inr hz'b)⟩
  · obtain ⟨hu, hdu⟩ := hcomb (-y b) (z b)
    exact ⟨_, hu, by ring, by rw [hdu]; linarith, hnontriv (Or.inr hzb)⟩

private lemma backward_volterra_of_terminal_zero {p τ u : ℝ → ℝ} {b t : ℝ}
    (hu : IsAzbelevSol p τ u) (hb : 0 ≤ b) (hub : u b = 0)
    (hu'b : derivWithin u (Ici 0) b = 0) (ht : t ∈ Icc 0 b) :
    u t = -∫ r in t..b, (r - t) * p r * u (r - τ r) := by
  have heq_b := hu.eq_add_mul_sub_integral hb ⟨hb, le_rfl⟩
  have hdeq_b := hu.derivWithin_eq_sub_integral hb ⟨hb, le_rfl⟩
  have heq_t := hu.eq_add_mul_sub_integral hb ht
  rw [hub] at heq_b; rw [hu'b] at hdeq_b
  have hint_f := hu.integrableOn_mul_delay hb
  have hi_0b_f := (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr hint_f
  have hi_0b_rf : IntervalIntegrable (fun r ↦ (b - r) * p r * u (r - τ r)) volume 0 b :=
    (hi_0b_f.mul_continuousOn ((continuousOn_const (c := b)).sub continuousOn_id)).congr
      fun _ _ ↦ by dsimp only [Pi.sub_apply, id_eq]; ring
  have hi_c {c d : ℝ} (hc : c ∈ Icc 0 b) (hd : d ∈ Icc 0 b) (hcd : c ≤ d) :
      IntervalIntegrable (fun r ↦ (t - r) * p r * u (r - τ r)) volume c d :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (hint_f.mono_set (Icc_subset_Icc hc.1 hd.2))).mul_continuousOn
      ((continuousOn_const (c := t)).sub continuousOn_id)).congr fun _ _ ↦ by
      dsimp only [Pi.sub_apply, id_eq]; ring
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hi_c ⟨le_rfl, hb⟩ ht ht.1) (hi_c ht ⟨hb, le_rfl⟩ ht.2)
  have hlin : derivWithin u (Ici 0) 0 * (t - b) +
      (∫ r in (0 : ℝ)..b, (b - r) * p r * u (r - τ r)) =
      ∫ r in (0 : ℝ)..b, (t - r) * p r * u (r - τ r) := by
    have hu'0 : derivWithin u (Ici 0) 0 = ∫ r in (0 : ℝ)..b, p r * u (r - τ r) := by linarith
    rw [hu'0, mul_comm _ (t - b), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi_0b_f.const_mul (t - b)) hi_0b_rf]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hneg : (∫ r in t..b, (t - r) * p r * u (r - τ r)) =
      -∫ r in t..b, (r - t) * p r * u (r - τ r) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith

/-- Under $p, \tau \in L^\infty(\mathbb{R})$ with $\tau \ge 0$ and
$\tau_m(0) \sqrt{\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)|} \le 2 / e$, the Azbelev Wronskian of
$x''(t) + p(t) x(t - \tau(t)) = 0$ has no zeros on $[0, +\infty)$. -/
theorem azbelevWronskian_ne_zero_of_le_two_div_exp {p τ : ℝ → ℝ}
    (hp : MemLp p ⊤ volume) (hτ_lp : MemLp τ ⊤ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (h_bound : maxDelay τ 0 * Real.sqrt (essSup (fun t ↦ |p t|) volume) ≤ 2 / Real.exp 1) :
    ∀ t ≥ 0, azbelevWronskian p τ t ≠ 0 := by
  have hp_loc : LocallyIntegrable p volume := hp.locallyIntegrable le_top
  have hτ_aem : AEMeasurable τ volume := hτ_lp.aestronglyMeasurable.aemeasurable
  intro b hb0 hWb
  have hb : 0 < b := hb0.lt_of_ne' fun h0 ↦ by
    subst h0; rw [azbelevWronskian_zero] at hWb; exact one_ne_zero hWb
  obtain ⟨u, hu, hub, hu'b, s_nz, hs_nz, hus_nz⟩ :=
    exists_nontrivial_azbelevSol_terminal_zero_of_wronskian_zero hp_loc hτ_aem hτ_nn hb hWb
  set M := essSup (fun r ↦ |p r|) volume; set τ_m := maxDelay τ 0
  have hM_nn : 0 ≤ M := essSup_abs_nonneg hp
  have hτm_nn : 0 ≤ τ_m := maxDelay_nonneg hτ_lp hτ_nn 0
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hp_ae : ∀ᵐ r ∂volume, p r = 0 := (essSup_abs_eq_zero_iff hp).mp hM0.symm
    have hus0 : u s_nz = 0 := by
      rw [backward_volterra_of_terminal_zero hu hb0 hub hu'b hs_nz, neg_eq_zero]
      have hcongr : (∫ r in s_nz..b, (r - s_nz) * p r * u (r - τ r)) = ∫ _ in s_nz..b, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (hp_ae.mono fun r hr _ ↦ by simp [hr])
      rw [hcongr, intervalIntegral.integral_zero]
    exact hus_nz hus0
  · set lam : ℝ := if τ_m = 0 then Real.sqrt M else 2 / τ_m
    have hlam_pos : 0 < lam := by
      dsimp only [lam]; split_ifs with h0
      · exact Real.sqrt_pos.mpr hM_pos
      · exact div_pos zero_lt_two (hτm_nn.lt_of_ne' h0)
    have hM_exp_le : M * Real.exp (lam * τ_m) ≤ lam ^ 2 := by
      dsimp only [lam]; split_ifs with h0
      · rw [h0, mul_zero, Real.exp_zero, mul_one, Real.sq_sqrt hM_pos.le]
      · have hτm_pos : 0 < τ_m := hτm_nn.lt_of_ne' h0
        rw [div_mul_cancel₀ 2 h0, show Real.exp 2 = Real.exp 1 ^ 2 by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring]
        have hsq : (τ_m * Real.sqrt M) ^ 2 ≤ (2 / Real.exp 1) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hτm_nn (Real.sqrt_nonneg M)) h_bound 2
        rw [mul_pow, Real.sq_sqrt hM_pos.le, div_pow] at hsq
        rw [div_pow, le_div_iff₀ (sq_pos_of_pos hτm_pos)]
        linarith [(le_div_iff₀ (sq_pos_of_pos (Real.exp_pos 1))).mp hsq]
    set φ : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * |u s|
    have hφ_cont : ContinuousOn φ (Icc 0 b) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hu.continuousOn.mono Icc_subset_Ici_self).abs
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb0) hφ_cont
    set Φ := φ t₀
    have hΦ_pos : 0 < Φ :=
      (mul_pos (Real.exp_pos _) (abs_pos.mpr hus_nz)).trans_le (hmax hs_nz)
    have ht₀_lt : t₀ < b := ht₀.2.lt_of_ne fun htb ↦ by
      have h0 : Φ = 0 := by simp [Φ, φ, htb, hub]
      linarith
    have hint_dom : IntervalIntegrable
        (fun r ↦ M * Φ * Real.exp (-lam * (r - τ_m)) * (r - t₀)) volume t₀ b :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const)))).mul (continuous_id.sub continuous_const))
        |>.intervalIntegrable t₀ b
    have hae_bound : ∀ᵐ r, r ∈ Ioc t₀ b →
        ‖(r - t₀) * p r * u (r - τ r)‖ ≤
          M * Φ * Real.exp (-lam * (r - τ_m)) * (r - t₀) := by
      filter_upwards [ae_abs_le_essSup hp,
        (ae_restrict_iff' measurableSet_Ici).mp (ae_le_maxDelay hτ_lp 0)] with r hpr hτr hrm
      have hτr_le : τ r ≤ τ_m := hτr (ht₀.1.trans hrm.1.le)
      have hur_le : |u (r - τ r)| ≤ Φ * Real.exp (-lam * (r - τ_m)) := by
        rcases lt_or_ge (r - τ r) 0 with hlt | hge
        · rw [hu.eq_zero_of_lt_zero hlt, abs_zero]
          exact mul_nonneg hΦ_pos.le (Real.exp_nonneg _)
        · have hφ_le : Real.exp (lam * (r - τ r)) * |u (r - τ r)| ≤ Φ :=
            hmax ⟨hge, by linarith [hrm.2, hτ_nn r]⟩
          have hm := mul_le_mul_of_nonneg_right hφ_le (Real.exp_nonneg (-lam * (r - τ r)))
          rw [mul_right_comm, ← Real.exp_add,
            show lam * (r - τ r) + -lam * (r - τ r) = 0 by ring, Real.exp_zero, one_mul] at hm
          exact hm.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith)) hΦ_pos.le)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hrm.1.le)]
      have hm1 := mul_le_mul hpr hur_le (abs_nonneg _) hM_nn
      have hm2 := mul_le_mul_of_nonneg_right hm1 (sub_nonneg.mpr hrm.1.le)
      linarith
    have hnorm_le : |u t₀| ≤
        ∫ r in t₀..b, M * Φ * Real.exp (-lam * (r - τ_m)) * (r - t₀) := by
      rw [backward_volterra_of_terminal_zero hu hb0 hub hu'b ht₀, abs_neg, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le ht₀_lt.le hae_bound hint_dom
    have hΦ_le : Φ ≤
        Φ * M * Real.exp (lam * τ_m) * ∫ r in t₀..b, (r - t₀) * Real.exp (-lam * (r - t₀)) := by
      have hm := mul_le_mul_of_nonneg_left hnorm_le (Real.exp_nonneg (lam * t₀))
      rw [← intervalIntegral.integral_const_mul] at hm
      refine hm.trans_eq (by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        have hexp : Real.exp (lam * t₀) * Real.exp (-lam * (r - τ_m)) =
            Real.exp (lam * τ_m) * Real.exp (-lam * (r - t₀)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (lam * t₀) * (M * Φ * Real.exp (-lam * (r - τ_m)) * (r - t₀))
            = M * Φ * (r - t₀) * (Real.exp (lam * t₀) * Real.exp (-lam * (r - τ_m))) := by ring
          _ = M * Φ * (r - t₀) * (Real.exp (lam * τ_m) * Real.exp (-lam * (r - t₀))) := by rw [hexp]
          _ = Φ * M * Real.exp (lam * τ_m) * ((r - t₀) * Real.exp (-lam * (r - t₀))) := by ring)
    set F : ℝ → ℝ := fun r ↦ -((1 + lam * (r - t₀)) * Real.exp (-lam * (r - t₀))) / lam ^ 2
    have hF_deriv : ∀ r ∈ uIcc t₀ b,
        HasDerivAt F ((r - t₀) * Real.exp (-lam * (r - t₀))) r := fun r _ ↦ by
      have hd1 : HasDerivAt (fun q ↦ 1 + lam * (q - t₀)) lam r := by
        simpa using (((hasDerivAt_id r).sub_const t₀).const_mul lam).const_add 1
      have hd2 : HasDerivAt (fun q ↦ Real.exp (-lam * (q - t₀)))
          (-lam * Real.exp (-lam * (r - t₀))) r := by
        simpa [mul_comm] using (((hasDerivAt_id r).sub_const t₀).const_mul (-lam)).exp
      exact ((hd1.mul hd2).neg.div_const (lam ^ 2)).congr_deriv (by
        field_simp [hlam_pos.ne']; ring)
    have hint_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (((continuous_id.sub continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))))
        |>.intervalIntegrable t₀ b)
    have hint_lt : (∫ r in t₀..b, (r - t₀) * Real.exp (-lam * (r - t₀))) < 1 / lam ^ 2 := by
      rw [hint_eval]
      have hpos_num : 0 < (1 + lam * (b - t₀)) * Real.exp (-lam * (b - t₀)) :=
        mul_pos (by nlinarith) (Real.exp_pos _)
      have heq_diff : F b - F t₀ =
          (1 - (1 + lam * (b - t₀)) * Real.exp (-lam * (b - t₀))) / lam ^ 2 := by
        dsimp only [F]; simp only [sub_self, mul_zero, add_zero, Real.exp_zero, mul_one]; ring
      rw [heq_diff]; exact div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hlam_pos)
    have hlt1 : Φ < Φ * M * Real.exp (lam * τ_m) * (1 / lam ^ 2) :=
      hΦ_le.trans_lt (mul_lt_mul_of_pos_left hint_lt
        (mul_pos (mul_pos hΦ_pos hM_pos) (Real.exp_pos _)))
    have hle2 : Φ * M * Real.exp (lam * τ_m) * (1 / lam ^ 2) ≤ Φ := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_exp_le hΦ_pos.le)
        (one_div_nonneg.mpr (sq_nonneg lam))
      refine (le_of_eq (by ring)).trans (hm.trans_eq ?_)
      field_simp [hlam_pos.ne']
    linarith

/-- Strict positivity form of the $2 / e$ Azbelev Wronskian criterion: under $p, \tau \in
L^\infty(\mathbb{R})$ with $\tau \ge 0$ and
$\tau_m(0) \sqrt{\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)|} \le 2 / e$, we have
$W(t) > 0$ for all $t \ge 0$. -/
theorem azbelevWronskian_pos_of_le_two_div_exp {p τ : ℝ → ℝ}
    (hp : MemLp p ⊤ volume) (hτ_lp : MemLp τ ⊤ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (h_bound : maxDelay τ 0 * Real.sqrt (essSup (fun t ↦ |p t|) volume) ≤ 2 / Real.exp 1) :
    ∀ t ≥ 0, 0 < azbelevWronskian p τ t :=
  (azbelevWronskian_pos_iff_ne_zero (hp.locallyIntegrable le_top)
    hτ_lp.aestronglyMeasurable.aemeasurable hτ_nn).mpr
    (azbelevWronskian_ne_zero_of_le_two_div_exp hp hτ_lp hτ_nn h_bound)

/-- Under $p, \tau \in L^\infty(\mathbb{R})$ with $\tau \ge 0$, $p \le 0$, and
$\tau_m(s) \sqrt{\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)|} \le 2 / e$, there exists a classical
Carathéodory solution $x$ of $x''(t) + p(t) x(t - \tau(t)) = 0$ on $[s, +\infty)$ that is strictly
positive and nonincreasing on $[s - \tau_m(s), +\infty)$. -/
theorem exists_pos_antitone_isDelayEqSolFrom_of_le_two_div_exp {p τ : ℝ → ℝ} {s : ℝ}
    (hp : MemLp p ⊤ volume) (hτ_lp : MemLp τ ⊤ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hp_nonpos : ∀ t, p t ≤ 0)
    (h_bound : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |p t|) volume) ≤ 2 / Real.exp 1) :
    ∃ x : ℝ → ℝ, IsDelayEqSolFrom p τ x s ∧ (∀ t ≥ s - maxDelay τ s, 0 < x t) ∧
      AntitoneOn x (Ici (s - maxDelay τ s)) := by
  set s₀ := s - maxDelay τ s
  have hτm_nn : 0 ≤ maxDelay τ s := maxDelay_nonneg hτ_lp hτ_nn s
  have hmp_add : MeasurePreserving (fun r : ℝ ↦ r + s₀) volume volume :=
    measurePreserving_add_right volume s₀
  set p_til : ℝ → ℝ := (Ici (s - s₀)).indicator fun r ↦ p (r + s₀)
  set τ_til : ℝ → ℝ := (Ici (s - s₀)).indicator fun r ↦ τ (r + s₀)
  have hp_til : MemLp p_til ⊤ volume :=
    (hp.comp_measurePreserving hmp_add).indicator measurableSet_Ici.nullMeasurableSet
  have hτ_til : MemLp τ_til ⊤ volume :=
    (hτ_lp.comp_measurePreserving hmp_add).indicator measurableSet_Ici.nullMeasurableSet
  have hτ_til_nn : ∀ r, 0 ≤ τ_til r := fun r ↦ by
    dsimp only [τ_til]; rw [Set.indicator_apply]; split_ifs <;> [exact hτ_nn _; exact le_rfl]
  have hp_til_np : ∀ r, p_til r ≤ 0 := fun r ↦ by
    dsimp only [p_til]; rw [Set.indicator_apply]; split_ifs <;> [exact hp_nonpos _; exact le_rfl]
  have hess_le : essSup (fun r ↦ |p_til r|) volume ≤ essSup (fun t ↦ |p t|) volume := by
    rw [← essSup_abs_shift p s₀, essSup_abs_le_iff hp_til
      (essSup_abs_shift p s₀ ▸ essSup_abs_nonneg hp)]
    filter_upwards [ae_abs_le_essSup (hp.comp_measurePreserving hmp_add)] with r hr
    refine ( ?_ : |p_til r| ≤ |p (r + s₀)|).trans hr
    dsimp only [p_til]; rw [Set.indicator_apply]; split_ifs <;> simp
  have hmax_le : maxDelay τ_til 0 ≤ maxDelay τ s := by
    rw [maxDelay_le_iff hτ_til hτ_til_nn hτm_nn]
    have hae : ∀ᵐ r ∂volume, r ∈ Ici (s - s₀) → τ (r + s₀) ≤
        maxDelay (fun q ↦ τ (q + s₀)) (s - s₀) :=
      (ae_restrict_iff' measurableSet_Ici).mp
        (ae_le_maxDelay (hτ_lp.comp_measurePreserving hmp_add) (s - s₀))
    rw [maxDelay_shift, sub_add_cancel] at hae
    refine ae_restrict_of_ae (hae.mono fun r hr ↦ ?_)
    dsimp only [τ_til]; rw [Set.indicator_apply]; split_ifs with hmem
    · exact hr hmem
    · exact hτm_nn
  have h_bound_til :
      maxDelay τ_til 0 * Real.sqrt (essSup (fun r ↦ |p_til r|) volume) ≤ 2 / Real.exp 1 :=
    (mul_le_mul hmax_le (Real.sqrt_le_sqrt hess_le) (Real.sqrt_nonneg _) hτm_nn).trans h_bound
  obtain ⟨u, hu, hu_pos, hu_anti⟩ := exists_pos_antitone_isAzbelevSol_of_wronskian_ne_zero
    (hp_til.locallyIntegrable le_top) hτ_til.aestronglyMeasurable.aemeasurable hτ_til_nn hp_til_np
    (azbelevWronskian_ne_zero_of_le_two_div_exp hp_til hτ_til hτ_til_nn h_bound_til)
  set x : ℝ → ℝ := fun t ↦ u (t - s₀)
  set u' := derivWithin u (Ici 0)
  have hx_hd : ∀ t ∈ Ici s₀, HasDerivWithinAt x (u' (t - s₀)) (Ici s₀) t := fun t ht ↦
    (((hu.hasDerivWithinAt (sub_nonneg.mpr (mem_Ici.mp ht))).scomp t
      ((hasDerivAt_id t).sub_const s₀).hasDerivWithinAt
      (fun q hq ↦ mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hq)))).congr_deriv (by ring))
  have hx_deriv : ∀ t ∈ Ici s₀, derivWithin x (Ici s₀) t = u' (t - s₀) := fun t ht ↦
    (hx_hd t ht).derivWithin (uniqueDiffOn_Ici s₀ t ht)
  refine ⟨x, (isDelayEqSolFrom_iff p τ x s).mpr ⟨hp, hτ_lp, hτ_nn, fun b hb ↦ ?_, ?_⟩,
    fun t ht ↦ hu_pos (t - s₀) (sub_nonneg.mpr ht),
    fun t₁ ht₁ t₂ ht₂ h12 ↦ hu_anti (sub_nonneg.mpr ht₁) (sub_nonneg.mpr ht₂)
      (sub_le_sub_right h12 s₀)⟩
  · have hb0 : 0 ≤ b - s₀ := sub_nonneg.mpr hb
    have hmaps : MapsTo (fun t : ℝ ↦ 1 * t + -s₀) (uIcc s₀ b) (uIcc 0 (b - s₀)) := by
      rw [uIcc_of_le hb, uIcc_of_le hb0]; exact fun _ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
    exact ⟨((hu.ac hb0).comp_affine 1 (-s₀) hmaps).congr fun q _ ↦ by
        change u (1 * q + -s₀) = u (q - s₀); congr 1; ring,
      ((hu.ac_deriv hb0).comp_affine 1 (-s₀) hmaps).congr fun q hq ↦ by
        rw [hx_deriv q (uIcc_of_le hb ▸ hq).1]
        change u' (1 * q + -s₀) = u' (q - s₀); congr 1; ring⟩
  · have hm_sub : Measurable (fun t : ℝ ↦ t - s₀) := measurable_sub_const s₀
    have hqmp_res : QuasiMeasurePreserving (fun t : ℝ ↦ t - s₀)
        (volume.restrict (Ici s)) (volume.restrict (Ici 0)) :=
      ⟨hm_sub.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ by
        rw [Measure.restrict_apply hA] at hA0
        rw [Measure.map_apply hm_sub hA, Measure.restrict_apply (hm_sub hA)]
        have hsub : (fun t ↦ t - s₀) ⁻¹' A ∩ Ici s ⊆ (fun t ↦ t - s₀) ⁻¹' (A ∩ Ici 0) :=
          fun t ⟨htA, hts⟩ ↦ ⟨htA, mem_Ici.mpr (by linarith [mem_Ici.mp hts])⟩
        refine measure_mono_null hsub ?_
        rwa [(measurePreserving_sub_right volume s₀).measure_preimage
          (hA.inter measurableSet_Ici).nullMeasurableSet]⟩
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ s),
      hqmp_res.ae hu.ae_hasDerivAt] with t hts hts_ne hd
    have hs0_lt : s₀ < t := (sub_le_self s hτm_nn).trans_lt ((mem_Ici.mp hts).lt_of_ne' hts_ne)
    have hmem_til : t - s₀ ∈ Ici (s - s₀) := mem_Ici.mpr (sub_le_sub_right (mem_Ici.mp hts) s₀)
    have hp_eq : p_til (t - s₀) = p t := by
      dsimp only [p_til]; rw [Set.indicator_of_mem hmem_til, sub_add_cancel]
    have hτ_eq : τ_til (t - s₀) = τ t := by
      dsimp only [τ_til]; rw [Set.indicator_of_mem hmem_til, sub_add_cancel]
    have hd_comp : HasDerivAt (fun q ↦ u' (q - s₀)) (-p t * x (t - τ t)) t := by
      have h1 := hd.comp t ((hasDerivAt_id' t).sub_const s₀)
      refine h1.congr_deriv ?_
      rw [hp_eq, hτ_eq, show t - s₀ - τ t = t - τ t - s₀ by ring, mul_one]
    exact hd_comp.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hs0_lt] with q hq using hx_deriv q (mem_Ioi.mp hq).le)

end Papers.arxiv_2306_13228
