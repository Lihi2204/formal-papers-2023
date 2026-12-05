module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2307_13195.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Target Cascade System Lyapunov Stability (Theorem 2)

This module formalizes Section 4 and Appendix A.1 of `arXiv:2307.13195v1`: `targetLyapunov`,
quadratic
equivalence (`targetLyapunov_le`, `le_targetLyapunov`), and Theorem 2
(`targetSystem_expStable`), proved under standard Lean axioms.

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 4 (`\label{sec-stability}`, eqs. (39)–(40), lines 469–489): `targetLyapunov`,
    `targetSystem_expStable`.
  - Appendix A.1 (`\label{target_system_stability}`, eqs. (163)–(183), lines 1236–1359):
    `targetLyapunov_le`, `le_targetLyapunov`, dissipation inequality, and exponential decay.

## Formalization Notes

Appendix A.1 of `arXiv:2307.13195v1` has minor proof-internal typos leaving Theorem 2 true for
adjusted constants:
1. Line 1243 cites the original system instead of the target cascade, line 1246 (inside eq.
   (164)) omits $\delta$ in $p\delta e^{-\delta x}\|\alpha\|_E^2$, and lines 1247, 1254, 1262 write
   $\kappa[t,\xi]$ for $\kappa[x,\xi]$.
2. Eq. (165) (line 1263) and eqs. (169)–(172) (lines 1279, 1290, 1295) omit the factor $3$ from
   applying $2\langle a, b\rangle_E \le \|a\|_E^2 + \|b\|_E^2$ to $W\beta$, $\int_0^x\kappa\beta$,
   and $\int_0^x\boldsymbol{C}\alpha$, write $\boldsymbol{L}^{-1}$ / $M_{\boldsymbol{L}^{-1}}$
   for $(\boldsymbol{L}^{-1})^2$ / $3 M_{\boldsymbol{L}^{-1}}^2$, and write
   $\frac{p}{\delta} M_{\boldsymbol{C}}^2$ inside $\boldsymbol{P}$ after factoring $p$.
3. Eqs. (168), (173), (175) (lines 1272, 1301, 1306) write $(p e^{-\delta} \|q\|_E - 1)\beta(t,0)^2$
   and $p < e^{\delta}/\|q\|_E$ for $(p \|q\|_E^2 - 1)\beta(t,0)^2$ and $p < \|q\|_E^{-2}$.
4. Eq. (176) (line 1312) omits $e^{-\delta}$ in $p(\delta - \delta^*)$ and writes
   $\frac{p}{\delta}(M_\kappa^2 + \delta M_W^2)$ for $1 - p(M_\kappa^2/\delta + M_W^2)$.
5. Eqs. (179)–(183) (lines 1334, 1339, 1354–1356) swap $m_\mu \leftrightarrow M_\mu$ (requiring
   $M_\mu^{-1}$ in the lower bound and $2 m_\mu^{-1}$ in the upper bound), use
   $M_{\boldsymbol{L}^{-1}}^{-1}$ in place of the coercivity constant $c_{\boldsymbol{L}^{-1}}$,
   and write $2 c_1$ for $2 c_2$ in the denominator of $\tau$.
-/

public section

open Set MeasureTheory intervalIntegral
open scoped InnerProductSpace Interval Topology

namespace Papers.arxiv_2307_13195

/-! ### 1. Target Lyapunov Functional and Quadratic Equivalence -/

/-- The weighted Lyapunov functional $V(t)$ for the target cascade PDE system (eqs. (39)–(40)). -/
noncomputable def targetLyapunov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L_inv : ℝ → E →L[ℝ] E) (mu : ℝ → ℝ) (p delta : ℝ)
    (alpha : ℝ → ℝ → E) (beta : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  p * (∫ x in (0 : ℝ)..1,
    Real.exp (-(delta * x)) * ⟪alpha t x, L_inv x (alpha t x)⟫_ℝ) +
    ∫ x in (0 : ℝ)..1, ((1 + x) / mu x) * (beta t x) ^ 2

/-- Function-level definitional equation for `targetLyapunov`. -/
theorem targetLyapunov_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L_inv : ℝ → E →L[ℝ] E) (mu : ℝ → ℝ) (p delta : ℝ)
    (alpha : ℝ → ℝ → E) (beta : ℝ → ℝ → ℝ) :
    targetLyapunov L_inv mu p delta alpha beta = fun t ↦
      p * (∫ x in (0 : ℝ)..1,
        Real.exp (-(delta * x)) * ⟪alpha t x, L_inv x (alpha t x)⟫_ℝ) +
        ∫ x in (0 : ℝ)..1, ((1 + x) / mu x) * (beta t x) ^ 2 := by
  ext t; rw [targetLyapunov]

/-- Pointwise evaluation equation for `targetLyapunov`. -/
@[simp]
theorem targetLyapunov_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L_inv : ℝ → E →L[ℝ] E) (mu : ℝ → ℝ) (p delta : ℝ)
    (alpha : ℝ → ℝ → E) (beta : ℝ → ℝ → ℝ) (t : ℝ) :
    targetLyapunov L_inv mu p delta alpha beta t =
      p * (∫ x in (0 : ℝ)..1,
        Real.exp (-(delta * x)) * ⟪alpha t x, L_inv x (alpha t x)⟫_ℝ) +
        ∫ x in (0 : ℝ)..1, ((1 + x) / mu x) * (beta t x) ^ 2 := by
  rw [targetLyapunov]

private lemma continuousOn_exp_neg_mul (delta : ℝ) :
    ContinuousOn (fun x ↦ Real.exp (-(delta * x))) unitIcc :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn

private lemma continuousOn_unitIcc_inv_mu {mu : ℝ → ℝ}
    (hmu_cont : ContinuousOn mu unitIcc) (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x) :
    ContinuousOn (fun x ↦ (1 + x) / mu x) unitIcc :=
  (continuousOn_const.add continuousOn_id).div hmu_cont fun x hx ↦ (hmu_pos x hx).ne'

private lemma intervalIntegrable_targetLyapunov_parts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L_inv : ℝ → E →L[ℝ] E} {mu : ℝ → ℝ} {p delta : ℝ}
    {u : ℝ → E} {v : ℝ → ℝ} (hL : ContinuousOn L_inv unitIcc)
    (hmu : ContinuousOn mu unitIcc) (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (hu : ContinuousOn u unitIcc) (hv : ContinuousOn v unitIcc) :
    IntervalIntegrable (fun x ↦ p * (Real.exp (-(delta * x)) * ⟪u x, L_inv x (u x)⟫_ℝ))
        volume 0 1 ∧
      IntervalIntegrable (fun x ↦ ((1 + x) / mu x) * (v x) ^ 2) volume 0 1 :=
  ⟨(((continuousOn_exp_neg_mul delta).mul (hu.inner (hL.clm_apply hu))).const_smul
      p).intervalIntegrable_of_Icc zero_le_one,
    ((continuousOn_unitIcc_inv_mu hmu hmu_pos).mul (hv.pow 2)).intervalIntegrable_of_Icc
      zero_le_one⟩

/-- Upper quadratic equivalence bound between `targetLyapunov` and `jointSpatialNorm`
(corrected eq. (180) of `arXiv:2307.13195v1`). -/
theorem targetLyapunov_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L_inv : ℝ → E →L[ℝ] E} {mu : ℝ → ℝ} {p delta M_Linv m_mu : ℝ}
    {alpha : ℝ → ℝ → E} {beta : ℝ → ℝ → ℝ} {t : ℝ}
    (hp : 0 < p) (hdelta : 0 < delta) (hL_inv_cont : ContinuousOn L_inv unitIcc)
    (hL_inv_norm : ∀ x ∈ unitIcc, ‖L_inv x‖ ≤ M_Linv) (hmu_cont : ContinuousOn mu unitIcc)
    (hm_mu : 0 < m_mu) (hmu_low : ∀ x ∈ unitIcc, m_mu ≤ mu x)
    (halpha_cont : ContinuousOn (alpha t) unitIcc) (hbeta_cont : ContinuousOn (beta t) unitIcc) :
    targetLyapunov L_inv mu p delta alpha beta t ≤
      (p * M_Linv + 2 * m_mu⁻¹) * jointSpatialNorm (alpha t) (beta t) ^ 2 := by
  have hM_nn : 0 ≤ M_Linv := (norm_nonneg _).trans (hL_inv_norm 0 zero_mem_unitIcc)
  have hmu_pos : ∀ x ∈ unitIcc, 0 < mu x := fun x hx ↦ hm_mu.trans_le (hmu_low x hx)
  obtain ⟨hint1, hint2⟩ := intervalIntegrable_targetLyapunov_parts (p := p) (delta := delta)
    hL_inv_cont hmu_cont hmu_pos halpha_cont hbeta_cont
  have hint_g : IntervalIntegrable
      (fun x ↦ (p * M_Linv + 2 * m_mu⁻¹) * (‖alpha t x‖ ^ 2 + (beta t x) ^ 2)) volume 0 1 :=
    (((halpha_cont.norm.pow 2).add (hbeta_cont.pow 2)).const_smul
      (p * M_Linv + 2 * m_mu⁻¹)).intervalIntegrable_of_Icc zero_le_one
  rw [targetLyapunov_apply, jointSpatialNorm_sq, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_mono_on zero_le_one (hint1.add hint2) hint_g fun x hxI ↦ ?_
  have hexp_le : Real.exp (-(delta * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hdelta.le hxI.1))
  have hinner_le : ⟪alpha t x, L_inv x (alpha t x)⟫_ℝ ≤ M_Linv * ‖alpha t x‖ ^ 2 :=
    (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (((L_inv x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hL_inv_norm x hxI) (norm_nonneg _)))
        (norm_nonneg _)).trans_eq (by ring)
  have hprod : Real.exp (-(delta * x)) * ⟪alpha t x, L_inv x (alpha t x)⟫_ℝ ≤
      M_Linv * ‖alpha t x‖ ^ 2 := by
    rcases le_total 0 ⟪alpha t x, L_inv x (alpha t x)⟫_ℝ with hpos | hneg
    · exact (mul_le_mul_of_nonneg_right hexp_le hpos).trans ((one_mul _).le.trans hinner_le)
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg).trans
        (mul_nonneg hM_nn (sq_nonneg _))
  have hterm1 : p * (Real.exp (-(delta * x)) * ⟪alpha t x, L_inv x (alpha t x)⟫_ℝ) ≤
      p * M_Linv * ‖alpha t x‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hprod hp.le).trans_eq (by ring)
  have hmu_frac : (1 + x) / mu x ≤ 2 * m_mu⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (by linarith [hxI.2]) ((inv_le_inv₀ (hmu_pos x hxI) hm_mu).2
      (hmu_low x hxI)) (inv_nonneg.2 (hmu_pos x hxI).le) (by norm_num)
  have hterm2 := mul_le_mul_of_nonneg_right hmu_frac (sq_nonneg (beta t x))
  have h1 : p * M_Linv * ‖alpha t x‖ ^ 2 ≤ (p * M_Linv + 2 * m_mu⁻¹) * ‖alpha t x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity : 0 ≤ 2 * m_mu⁻¹)) (sq_nonneg ‖alpha t x‖)
  have h2 : 2 * m_mu⁻¹ * (beta t x) ^ 2 ≤ (p * M_Linv + 2 * m_mu⁻¹) * (beta t x) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hp.le hM_nn))
      (sq_nonneg (beta t x))
  exact (add_le_add (hterm1.trans h1) (hterm2.trans h2)).trans_eq (by ring)

/-- Lower quadratic equivalence bound between `jointSpatialNorm` and `targetLyapunov`
(corrected eq. (179) of `arXiv:2307.13195v1`). -/
theorem le_targetLyapunov
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L_inv : ℝ → E →L[ℝ] E} {mu : ℝ → ℝ} {p delta c_Linv M_mu : ℝ}
    {alpha : ℝ → ℝ → E} {beta : ℝ → ℝ → ℝ} {t : ℝ}
    (hp : 0 < p) (hdelta : 0 < delta) (hL_inv_cont : ContinuousOn L_inv unitIcc)
    (hc_Linv : 0 < c_Linv)
    (hL_inv_coercive : ∀ x ∈ unitIcc, ∀ a : E, c_Linv * ‖a‖ ^ 2 ≤ ⟪a, L_inv x a⟫_ℝ)
    (hmu_cont : ContinuousOn mu unitIcc) (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (hmu_high : ∀ x ∈ unitIcc, mu x ≤ M_mu)
    (halpha_cont : ContinuousOn (alpha t) unitIcc) (hbeta_cont : ContinuousOn (beta t) unitIcc) :
    min (p * Real.exp (-delta) * c_Linv) M_mu⁻¹ * jointSpatialNorm (alpha t) (beta t) ^ 2 ≤
      targetLyapunov L_inv mu p delta alpha beta t := by
  have hM_mu : 0 < M_mu := (hmu_pos 0 zero_mem_unitIcc).trans_le (hmu_high 0 zero_mem_unitIcc)
  set c1 : ℝ := min (p * Real.exp (-delta) * c_Linv) M_mu⁻¹
  have hint_g : IntervalIntegrable (fun x ↦ c1 * (‖alpha t x‖ ^ 2 + (beta t x) ^ 2))
      volume 0 1 :=
    (((halpha_cont.norm.pow 2).add (hbeta_cont.pow 2)).const_smul
      c1).intervalIntegrable_of_Icc zero_le_one
  obtain ⟨hint1, hint2⟩ := intervalIntegrable_targetLyapunov_parts (p := p) (delta := delta)
    hL_inv_cont hmu_cont hmu_pos halpha_cont hbeta_cont
  rw [targetLyapunov_apply, jointSpatialNorm_sq, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_mono_on zero_le_one hint_g (hint1.add hint2) fun x hxI ↦ ?_
  have hexp_ge : Real.exp (-delta) ≤ Real.exp (-(delta * x)) :=
    Real.exp_le_exp.mpr (by nlinarith [hxI.2, hdelta])
  have hterm1 : p * Real.exp (-delta) * c_Linv * ‖alpha t x‖ ^ 2 ≤
      p * (Real.exp (-(delta * x)) * ⟪alpha t x, L_inv x (alpha t x)⟫_ℝ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul hexp_ge (hL_inv_coercive x hxI (alpha t x))
      (by positivity) (Real.exp_pos _).le) hp.le).trans_eq' (by ring)
  have hmu_frac : M_mu⁻¹ ≤ (1 + x) / mu x := by
    rw [div_eq_mul_inv]
    exact (one_mul M_mu⁻¹).symm.le.trans <| mul_le_mul (by linarith [hxI.1])
      ((inv_le_inv₀ hM_mu (hmu_pos x hxI)).2 (hmu_high x hxI))
      (inv_nonneg.2 hM_mu.le) (by linarith [hxI.1])
  have hterm2 := mul_le_mul_of_nonneg_right hmu_frac (sq_nonneg (beta t x))
  have hc1 := mul_le_mul_of_nonneg_right (min_le_left (p * Real.exp (-delta) * c_Linv) M_mu⁻¹)
    (sq_nonneg ‖alpha t x‖)
  have hc2 := mul_le_mul_of_nonneg_right (min_le_right (p * Real.exp (-delta) * c_Linv) M_mu⁻¹)
    (sq_nonneg (beta t x))
  exact (mul_add c1 _ _).le.trans (add_le_add (hc1.trans hterm1) (hc2.trans hterm2))

/-! ### 2. Differentiation, Integration by Parts, and Integral Bounds -/

private lemma exists_closedBall_prod_unitIcc_subset {V_dom : Set (ℝ × ℝ)} (hV_open : IsOpen V_dom)
    (hV_sub : Ici (0 : ℝ) ×ˢ unitIcc ⊆ V_dom) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    ∃ r > 0, Metric.closedBall t0 r ×ˢ unitIcc ⊆ V_dom := by
  have hsub : ({t0} : Set ℝ) ×ˢ unitIcc ⊆ V_dom := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩; rw [mem_singleton_iff] at ht; exact hV_sub ⟨ht ▸ ht0, hx⟩
  obtain ⟨U, W, hU, _, ht0U, hW_sub, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_unitIcc hV_open hsub
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU t0 (ht0U (mem_singleton t0))
  exact ⟨r / 2, half_pos hr_pos, fun p hp ↦
    hUW ⟨hr_sub (Metric.closedBall_subset_ball (half_lt_self hr_pos) hp.1), hW_sub hp.2⟩⟩

private lemma hasDerivAt_fst_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {V_dom : Set (ℝ × ℝ)} (hV_open : IsOpen V_dom)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) V_dom) {t x : ℝ} (hp : (t, x) ∈ V_dom) :
    HasDerivAt (fun τ ↦ f τ x) (fderiv ℝ (Function.uncurry f) (t, x) (1, 0)) t := by
  simpa [Function.comp_def] using ((hf.differentiableOn one_ne_zero (t, x) hp).differentiableAt
    (hV_open.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_snd_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {V_dom : Set (ℝ × ℝ)} (hV_open : IsOpen V_dom)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) V_dom) {t x : ℝ} (hp : (t, x) ∈ V_dom) :
    HasDerivAt (fun ξ ↦ f t ξ) (fderiv ℝ (Function.uncurry f) (t, x) (0, 1)) x := by
  simpa [Function.comp_def] using ((hf.differentiableOn one_ne_zero (t, x) hp).differentiableAt
    (hV_open.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

private lemma continuousOn_fderiv_dir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {V_dom : Set (ℝ × ℝ)} (hV_open : IsOpen V_dom)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) V_dom) (v : ℝ × ℝ) :
    ContinuousOn (fun p ↦ fderiv ℝ (Function.uncurry f) p v) V_dom :=
  (hf.continuousOn_fderiv_of_isOpen hV_open le_rfl).clm_apply continuousOn_const

private lemma hasDerivAt_integral_unitIcc_of_const_bound
    (F F' : ℝ → ℝ → ℝ) {t0 r C : ℝ} (hr : 0 < r)
    (hF_cont : ∀ t ∈ Metric.ball t0 r, ContinuousOn (F t) unitIcc)
    (hF'_cont : ContinuousOn (F' t0) unitIcc)
    (hbound : ∀ x ∈ unitIcc, ∀ t ∈ Metric.ball t0 r, ‖F' t x‖ ≤ C)
    (hdiff : ∀ x ∈ unitIcc, ∀ t ∈ Metric.ball t0 r, HasDerivAt (fun τ ↦ F τ x) (F' t x) t) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1, F t x) (∫ x in (0 : ℝ)..1, F' t0 x) t0 := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t0 r) (bound := fun _ ↦ C) (Metric.ball_mem_nhds t0 hr) ?_
    ((hF_cont t0 (Metric.mem_ball_self hr)).intervalIntegrable_of_Icc zero_le_one)
    (by rw [uIoc_of_le zero_le_one]
        exact ((hF'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards [Metric.ball_mem_nhds t0 hr] with t ht
    rw [uIoc_of_le zero_le_one]
    exact ((hF_cont t ht).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Filter.Eventually.of_forall fun x hx t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at hx; exact hbound x (Ioc_subset_Icc_self hx) t ht
  · refine Filter.Eventually.of_forall fun x hx t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at hx; exact hdiff x (Ioc_subset_Icc_self hx) t ht

private lemma hasDerivAt_targetLyapunov
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L_inv : ℝ → E →L[ℝ] E} {mu : ℝ → ℝ} {p delta M_Linv m_mu : ℝ}
    {alpha : ℝ → ℝ → E} {beta : ℝ → ℝ → ℝ} {V_dom : Set (ℝ × ℝ)}
    (hV_open : IsOpen V_dom) (hV_sub : Ici (0 : ℝ) ×ˢ unitIcc ⊆ V_dom)
    (halpha_cd : ContDiffOn ℝ 1 (Function.uncurry alpha) V_dom)
    (hbeta_cd : ContDiffOn ℝ 1 (Function.uncurry beta) V_dom)
    (hdelta : 0 < delta) (hL_inv_cont : ContinuousOn L_inv unitIcc)
    (hL_inv_sa : ∀ x ∈ unitIcc, ∀ a b : E, ⟪a, L_inv x b⟫_ℝ = ⟪L_inv x a, b⟫_ℝ)
    (hL_inv_norm : ∀ x ∈ unitIcc, ‖L_inv x‖ ≤ M_Linv)
    (hmu_cont : ContinuousOn mu unitIcc) (hm_mu : 0 < m_mu)
    (hmu_low : ∀ x ∈ unitIcc, m_mu ≤ mu x) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    HasDerivAt (targetLyapunov L_inv mu p delta alpha beta)
      (p * (∫ x in (0 : ℝ)..1, 2 * Real.exp (-(delta * x)) *
          ⟪L_inv x (alpha t0 x), fderiv ℝ (Function.uncurry alpha) (t0, x) (1, 0)⟫_ℝ) +
        ∫ x in (0 : ℝ)..1, ((1 + x) / mu x) *
          (2 * beta t0 x * fderiv ℝ (Function.uncurry beta) (t0, x) (1, 0))) t0 := by
  obtain ⟨r, hr_pos, hr_sub⟩ := exists_closedBall_prod_unitIcc_subset hV_open hV_sub ht0
  let at_ : ℝ → ℝ → E := fun t x ↦ fderiv ℝ (Function.uncurry alpha) (t, x) (1, 0)
  let bt_ : ℝ → ℝ → ℝ := fun t x ↦ fderiv ℝ (Function.uncurry beta) (t, x) (1, 0)
  have hK : IsCompact (Metric.closedBall t0 r ×ˢ unitIcc) :=
    (isCompact_closedBall t0 r).prod isCompact_unitIcc
  have hat_cont := continuousOn_fderiv_dir hV_open halpha_cd (1, 0)
  have hbt_cont := continuousOn_fderiv_dir hV_open hbeta_cd (1, 0)
  obtain ⟨B_a, hBa⟩ := hK.exists_bound_of_continuousOn (halpha_cd.continuousOn.mono hr_sub)
  obtain ⟨B_at, hBat⟩ := hK.exists_bound_of_continuousOn (hat_cont.mono hr_sub)
  obtain ⟨B_b, hBb⟩ := hK.exists_bound_of_continuousOn (hbeta_cd.continuousOn.mono hr_sub)
  obtain ⟨B_bt, hBbt⟩ := hK.exists_bound_of_continuousOn (hbt_cont.mono hr_sub)
  have hpt0 : (t0, (0 : ℝ)) ∈ Metric.closedBall t0 r ×ˢ unitIcc :=
    ⟨Metric.mem_closedBall_self hr_pos.le, zero_mem_unitIcc⟩
  have hBa_nn : 0 ≤ B_a := (norm_nonneg _).trans (hBa (t0, 0) hpt0)
  have hBb_nn : 0 ≤ B_b := (norm_nonneg _).trans (hBb (t0, 0) hpt0)
  have hBbt_nn : 0 ≤ B_bt := (norm_nonneg _).trans (hBbt (t0, 0) hpt0)
  have hM_nn : 0 ≤ M_Linv := (norm_nonneg _).trans (hL_inv_norm 0 zero_mem_unitIcc)
  have hmu_pos : ∀ x ∈ unitIcc, 0 < mu x := fun x hx ↦ hm_mu.trans_le (hmu_low x hx)
  have hslice_a : ∀ t ∈ Metric.ball t0 r, ContinuousOn (alpha t) unitIcc := fun t ht ↦
    halpha_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ hr_sub ⟨Metric.ball_subset_closedBall ht, hx⟩
  have hslice_b : ∀ t ∈ Metric.ball t0 r, ContinuousOn (beta t) unitIcc := fun t ht ↦
    hbeta_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ hr_sub ⟨Metric.ball_subset_closedBall ht, hx⟩
  have hD1 : HasDerivAt
      (fun t ↦ ∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * ⟪alpha t x, L_inv x (alpha t x)⟫_ℝ)
      (∫ x in (0 : ℝ)..1, 2 * Real.exp (-(delta * x)) *
        ⟪L_inv x (alpha t0 x), at_ t0 x⟫_ℝ) t0 := by
    refine hasDerivAt_integral_unitIcc_of_const_bound
      (fun t x ↦ Real.exp (-(delta * x)) * ⟪alpha t x, L_inv x (alpha t x)⟫_ℝ)
      (fun t x ↦ 2 * Real.exp (-(delta * x)) * ⟪L_inv x (alpha t x), at_ t x⟫_ℝ)
      (C := 2 * M_Linv * B_a * B_at) hr_pos ?_ ?_ ?_ ?_
    · exact fun t ht ↦ (continuousOn_exp_neg_mul delta).mul
        ((hslice_a t ht).inner (hL_inv_cont.clm_apply (hslice_a t ht)))
    · exact (continuousOn_const.mul (continuousOn_exp_neg_mul delta)).mul
        ((hL_inv_cont.clm_apply (hslice_a t0 (Metric.mem_ball_self hr_pos))).inner
          (hat_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ hr_sub ⟨Metric.mem_closedBall_self hr_pos.le, hx⟩))
    · intro x hxI t ht
      have hpt : (t, x) ∈ Metric.closedBall t0 r ×ˢ unitIcc :=
        ⟨Metric.ball_subset_closedBall ht, hxI⟩
      have hexp_le := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hdelta.le hxI.1))
      have h1 : ‖⟪L_inv x (alpha t x), at_ t x⟫_ℝ‖ ≤ M_Linv * B_a * B_at :=
        (norm_inner_le_norm _ _).trans <|
          mul_le_mul (((L_inv x).le_opNorm _).trans (mul_le_mul (hL_inv_norm x hxI)
            (hBa (t, x) hpt) (norm_nonneg _) hM_nn))
            (hBat (t, x) hpt) (norm_nonneg _) (mul_nonneg hM_nn hBa_nn)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) h1 (abs_nonneg _)
        (by norm_num)).trans_eq (by ring)
    · intro x hxI t ht
      have ha_d := hasDerivAt_fst_of_contDiffOn hV_open halpha_cd
        (hr_sub ⟨Metric.ball_subset_closedBall ht, hxI⟩)
      have hinn := ha_d.inner ℝ ((L_inv x).hasFDerivAt.comp_hasDerivAt t ha_d)
      have hderiv_eq : ⟪alpha t x, L_inv x (at_ t x)⟫_ℝ + ⟪at_ t x, L_inv x (alpha t x)⟫_ℝ =
          2 * ⟪L_inv x (alpha t x), at_ t x⟫_ℝ := by
        rw [hL_inv_sa x hxI (alpha t x) (at_ t x), real_inner_comm (at_ t x)]; ring
      dsimp only [Function.comp_def] at hinn
      change HasDerivAt _ (⟪alpha t x, L_inv x (at_ t x)⟫_ℝ +
        ⟪at_ t x, L_inv x (alpha t x)⟫_ℝ) t at hinn
      rw [hderiv_eq] at hinn
      simpa [mul_assoc, mul_left_comm, mul_comm] using hinn.const_mul (Real.exp (-(delta * x)))
  have hD2 : HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1, ((1 + x) / mu x) * (beta t x) ^ 2)
      (∫ x in (0 : ℝ)..1, ((1 + x) / mu x) * (2 * beta t0 x * bt_ t0 x)) t0 := by
    refine hasDerivAt_integral_unitIcc_of_const_bound
      (fun t x ↦ ((1 + x) / mu x) * (beta t x) ^ 2)
      (fun t x ↦ ((1 + x) / mu x) * (2 * beta t x * bt_ t x))
      (C := (2 * m_mu⁻¹) * (2 * B_b * B_bt)) hr_pos ?_ ?_ ?_ ?_
    · exact fun t ht ↦ (continuousOn_unitIcc_inv_mu hmu_cont hmu_pos).mul ((hslice_b t ht).pow 2)
    · exact (continuousOn_unitIcc_inv_mu hmu_cont hmu_pos).mul
        ((continuousOn_const.mul (hslice_b t0 (Metric.mem_ball_self hr_pos))).mul
          (hbt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ hr_sub ⟨Metric.mem_closedBall_self hr_pos.le, hx⟩))
    · intro x hxI t ht
      have hpt : (t, x) ∈ Metric.closedBall t0 r ×ˢ unitIcc :=
        ⟨Metric.ball_subset_closedBall ht, hxI⟩
      have hfrac : |(1 + x) / mu x| ≤ 2 * m_mu⁻¹ := by
        rw [abs_of_nonneg (div_nonneg (by linarith [hxI.1]) (hmu_pos x hxI).le), div_eq_mul_inv]
        exact mul_le_mul (by linarith [hxI.2]) ((inv_le_inv₀ (hmu_pos x hxI) hm_mu).2
          (hmu_low x hxI)) (inv_nonneg.2 (hmu_pos x hxI).le) (by norm_num)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul hfrac (mul_le_mul (mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using hBb (t, x) hpt) (by norm_num))
        (by simpa [Real.norm_eq_abs] using hBbt (t, x) hpt) (abs_nonneg _)
        (mul_nonneg (by norm_num) hBb_nn)) (by positivity) (by positivity)
    · intro x hxI t ht
      have hb_d := hasDerivAt_fst_of_contDiffOn hV_open hbeta_cd
        (hr_sub ⟨Metric.ball_subset_closedBall ht, hxI⟩)
      have hsq : HasDerivAt (fun τ ↦ (beta τ x) ^ 2) (2 * beta t x * bt_ t x) t := by
        convert hb_d.mul hb_d using 1
        · ext τ; simp [Pi.mul_apply, sq]
        · ring
      exact hsq.const_mul ((1 + x) / mu x)
  have hsum := (hD1.const_mul p).add hD2
  have hfun_eq : ((fun y ↦ p * ∫ x in (0 : ℝ)..1,
      Real.exp (-(delta * x)) * ⟪alpha y x, L_inv x (alpha y x)⟫_ℝ) +
      fun t ↦ ∫ x in (0 : ℝ)..1, ((1 + x) / mu x) * (beta t x) ^ 2) =
      targetLyapunov L_inv mu p delta alpha beta := by
    ext t; exact (targetLyapunov_apply L_inv mu p delta alpha beta t).symm
  rwa [hfun_eq] at hsum

private lemma hasDerivAt_exp_neg_mul (delta x : ℝ) :
    HasDerivAt (fun ξ ↦ Real.exp (-(delta * ξ))) (-delta * Real.exp (-(delta * x))) x := by
  have hlin : HasDerivAt (fun ξ ↦ -(delta * ξ)) (-delta) x := by
    simpa [neg_mul] using (hasDerivAt_id x).const_mul (-delta)
  simpa [mul_comm] using hlin.exp

private lemma integral_exp_neg_mul_norm_deriv_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u ux : ℝ → E} (delta : ℝ)
    (hu_cont : ContinuousOn u unitIcc) (hux_cont : ContinuousOn ux unitIcc)
    (hu_deriv : ∀ x ∈ unitIcc, HasDerivAt u (ux x) x) :
    2 * (∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * ⟪u x, ux x⟫_ℝ) =
      Real.exp (-delta) * ‖u 1‖ ^ 2 - ‖u 0‖ ^ 2 +
        delta * (∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * ‖u x‖ ^ 2) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_exp_neg_mul delta x)
    (fun x hx ↦
      (hu_deriv x (by rwa [unitIcc_def, ← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).norm_sq)
    ((continuousOn_const.mul (continuousOn_exp_neg_mul delta)).intervalIntegrable_of_Icc
      zero_le_one)
    ((continuousOn_const.mul (hu_cont.inner hux_cont)).intervalIntegrable_of_Icc zero_le_one)
  have hL : (∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * (2 * ⟪u x, ux x⟫_ℝ)) =
      2 * (∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * ⟪u x, ux x⟫_ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hR : (∫ x in (0 : ℝ)..1, (-delta * Real.exp (-(delta * x))) * ‖u x‖ ^ 2) =
      -delta * (∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * ‖u x‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hL, hR] at hibp
  simp only [mul_one, mul_zero, neg_zero, Real.exp_zero, one_mul] at hibp
  linarith only [hibp]

private lemma integral_one_add_mul_sq_deriv_eq {b bx : ℝ → ℝ}
    (hb_cont : ContinuousOn b unitIcc) (hbx_cont : ContinuousOn bx unitIcc)
    (hb_deriv : ∀ x ∈ unitIcc, HasDerivAt b (bx x) x) :
    ∫ x in (0 : ℝ)..1, (1 + x) * (2 * b x * bx x) =
      2 * (b 1) ^ 2 - (b 0) ^ 2 - ∫ x in (0 : ℝ)..1, (b x) ^ 2 := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ by simpa using (hasDerivAt_id x).const_add (1 : ℝ))
    (fun x hx ↦ by
      simpa [Pi.pow_apply, Nat.add_one_sub_one, pow_one, mul_assoc] using
        (hb_deriv x
          (by rwa [unitIcc_def, ← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).pow 2)
    intervalIntegrable_const
    (((continuousOn_const.mul hb_cont).mul hbx_cont).intervalIntegrable_of_Icc zero_le_one)
  simp only [one_mul, add_zero] at hibp; norm_num at hibp; linarith only [hibp]

private lemma integral_sq_le_integral_sq_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} (hf : ContinuousOn f unitIcc) {x : ℝ} (hx : x ∈ unitIcc) :
    (∫ ξ in (0 : ℝ)..x, ‖f ξ‖) ^ 2 ≤ ∫ ξ in (0 : ℝ)..x, ‖f ξ‖ ^ 2 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  have hf_sub : ContinuousOn (fun ξ ↦ ‖f ξ‖) (Icc 0 x) :=
    (hf.mono (Icc_subset_Icc_right hx.2)).norm
  have h1 : IntervalIntegrable (fun ξ ↦ ‖f ξ‖) volume 0 x := hf_sub.intervalIntegrable_of_Icc hx.1
  have h2 : IntervalIntegrable (fun ξ ↦ ‖f ξ‖ ^ 2) volume 0 x :=
    (hf_sub.pow 2).intervalIntegrable_of_Icc hx.1
  let s : ℝ := (∫ ξ in (0 : ℝ)..x, ‖f ξ‖) / x
  have hnonneg : 0 ≤ ∫ ξ in (0 : ℝ)..x, (‖f ξ‖ - s) ^ 2 :=
    intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
  have hsplit : (∫ ξ in (0 : ℝ)..x, (‖f ξ‖ - s) ^ 2) =
      (∫ ξ in (0 : ℝ)..x, ‖f ξ‖ ^ 2) - (2 * s) * (∫ ξ in (0 : ℝ)..x, ‖f ξ‖) + s ^ 2 * x := by
    rw [show (fun ξ ↦ (‖f ξ‖ - s) ^ 2) = fun ξ ↦ ‖f ξ‖ ^ 2 - (2 * s) * ‖f ξ‖ + s ^ 2 by
        ext ξ; ring,
      intervalIntegral.integral_add (h2.sub (h1.const_mul (2 * s))) intervalIntegrable_const,
      intervalIntegral.integral_sub h2 (h1.const_mul (2 * s)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm x (s ^ 2)]
  have hquad : (2 * s) * (∫ ξ in (0 : ℝ)..x, ‖f ξ‖) - s ^ 2 * x =
      (∫ ξ in (0 : ℝ)..x, ‖f ξ‖) ^ 2 / x := by
    have hsx : s * x = ∫ ξ in (0 : ℝ)..x, ‖f ξ‖ := div_mul_cancel₀ _ hx_pos.ne'
    calc (2 * s) * (∫ ξ in (0 : ℝ)..x, ‖f ξ‖) - s ^ 2 * x
        = 2 * s * (∫ ξ in (0 : ℝ)..x, ‖f ξ‖) - s * (s * x) := by ring
      _ = (∫ ξ in (0 : ℝ)..x, ‖f ξ‖) ^ 2 / x := by rw [hsx]; dsimp only [s]; ring
  have hmul : (∫ ξ in (0 : ℝ)..x, ‖f ξ‖) ^ 2 ≤ x * (∫ ξ in (0 : ℝ)..x, ‖f ξ‖ ^ 2) := by
    rw [← div_le_iff₀' hx_pos]; linarith only [hnonneg, hsplit, hquad]
  have hnn : 0 ≤ ∫ ξ in (0 : ℝ)..x, ‖f ξ‖ ^ 2 :=
    intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
  exact hmul.trans ((mul_le_mul_of_nonneg_right hx.2 hnn).trans_eq (one_mul _))

private lemma norm_integral_sq_le_of_norm_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {g : ℝ → E} {f : ℝ → F} {M x : ℝ}
    (hx : x ∈ unitIcc) (hf : ContinuousOn f unitIcc)
    (hb : ∀ ξ ∈ Ioc 0 x, ‖g ξ‖ ≤ M * ‖f ξ‖) :
    ‖∫ ξ in (0 : ℝ)..x, g ξ‖ ^ 2 ≤ M ^ 2 * ∫ ξ in (0 : ℝ)..x, ‖f ξ‖ ^ 2 := by
  have hg_int : IntervalIntegrable (fun ξ ↦ M * ‖f ξ‖) volume 0 x :=
    (continuousOn_const.mul (hf.mono (Icc_subset_Icc_right hx.2)).norm).intervalIntegrable_of_Icc
      hx.1
  have hle_int : ‖∫ ξ in (0 : ℝ)..x, g ξ‖ ≤ M * ∫ ξ in (0 : ℝ)..x, ‖f ξ‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le hx.1 (Filter.Eventually.of_forall hb) hg_int
  have hsq : ‖∫ ξ in (0 : ℝ)..x, g ξ‖ ^ 2 ≤ (M * ∫ ξ in (0 : ℝ)..x, ‖f ξ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle_int 2
  rw [mul_pow] at hsq
  exact hsq.trans
    (mul_le_mul_of_nonneg_left (integral_sq_le_integral_sq_of_continuousOn hf hx) (sq_nonneg M))

private lemma integral_exp_neg_mul_primitive_le {g : ℝ → ℝ} {delta : ℝ}
    (hdelta : 0 < delta) (hg_cont : ContinuousOn g unitIcc)
    (hg_nn : ∀ x ∈ unitIcc, 0 ≤ g x) :
    (∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * (∫ ξ in (0 : ℝ)..x, g ξ)) ≤
      delta⁻¹ * (∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * g x) := by
  let G : ℝ → ℝ := fun x ↦ ∫ ξ in (0 : ℝ)..x, g ξ
  have hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hG_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt G (g x) x := by
    intro x hx; rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      ((hg_cont.continuousWithinAt (Ioo_subset_Icc_self hx)).continuousAt
        (Icc_mem_nhds hx.1 hx.2))
  let u : ℝ → ℝ := fun x ↦ -delta⁻¹ * Real.exp (-(delta * x))
  have hu_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max 0 1),
      HasDerivAt u (Real.exp (-(delta * x))) x := by
    intro x _
    have hcoef : -delta⁻¹ * (-delta * Real.exp (-(delta * x))) = Real.exp (-(delta * x)) := by
      field_simp [hdelta.ne']
    convert (hasDerivAt_exp_neg_mul delta x).const_mul (-delta⁻¹) using 1
    rw [hcoef]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (continuousOn_const.mul (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
                                exact continuousOn_exp_neg_mul delta))
    (intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc)
    hu_deriv hG_deriv ((continuousOn_exp_neg_mul delta).intervalIntegrable_of_Icc zero_le_one)
    hg_int
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero, Pi.mul_apply] at hibp
  have hu1_le : u 1 * G 1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (inv_nonneg.2 hdelta.le)) (Real.exp_pos _).le)
      (intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ hg_nn x (mem_unitIcc_iff.2 hx))
  have hneg : -∫ x in (0 : ℝ)..1, u x * g x =
      delta⁻¹ * (∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * g x) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [u]; ring
  dsimp only [u, G] at hibp hu1_le hneg ⊢
  linarith only [hibp, hu1_le, hneg]

/-! ### 3. Lyapunov Dissipation and Theorem 2 (`targetSystem_expStable`) -/

private lemma targetLyapunov_dissipation_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L_op Theta : ℝ → E →L[ℝ] E} {L_inv : ℝ → E →L[ℝ] E} {W : ℝ → E} {mu : ℝ → ℝ} {q : E}
    {kappa : ℝ → ℝ → E} {C_op : ℝ → ℝ → E →L[ℝ] E}
    {alpha : ℝ → ℝ → E} {beta : ℝ → ℝ → ℝ} {V_dom : Set (ℝ × ℝ)}
    (hV_open : IsOpen V_dom) (hV_sub : Ici (0 : ℝ) ×ˢ unitIcc ⊆ V_dom)
    (halpha_cd : ContDiffOn ℝ 1 (Function.uncurry alpha) V_dom)
    (hbeta_cd : ContDiffOn ℝ 1 (Function.uncurry beta) V_dom)
    (hsys : IsTargetCascadeSystem L_op Theta W mu q kappa C_op alpha beta)
    {M_W M_kappa M_Theta M_C M_Linv m_mu p delta : ℝ}
    (hp : 0 < p) (hdelta : 0 < delta) (hpq : p * ‖q‖ ^ 2 ≤ 1)
    (hW : ∀ x ∈ unitIcc, ‖W x‖ ≤ M_W) (hkappa : ∀ pr ∈ triDomain, ‖kappa pr.1 pr.2‖ ≤ M_kappa)
    (hTheta : ∀ x ∈ unitIcc, ‖Theta x‖ ≤ M_Theta)
    (hC : ∀ pr ∈ triDomain, ‖C_op pr.1 pr.2‖ ≤ M_C)
    (hL_inv_cont : ContinuousOn L_inv unitIcc)
    (hL_inv_sa : ∀ x ∈ unitIcc, ∀ a b : E, ⟪a, L_inv x b⟫_ℝ = ⟪L_inv x a, b⟫_ℝ)
    (hL_inv_op : ∀ x ∈ unitIcc, ∀ a : E, L_inv x (L_op x a) = a)
    (hL_inv_norm : ∀ x ∈ unitIcc, ‖L_inv x‖ ≤ M_Linv)
    (hmu_cont : ContinuousOn mu unitIcc) (hm_mu : 0 < m_mu)
    (hmu_low : ∀ x ∈ unitIcc, m_mu ≤ mu x) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    ∃ dV, HasDerivAt (targetLyapunov L_inv mu p delta alpha beta) dV t0 ∧
      dV ≤ -(1 - p * (M_kappa ^ 2 / delta + M_W ^ 2)) * (∫ x in (0 : ℝ)..1, (beta t0 x) ^ 2) -
        p * (delta - (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2 + M_C ^ 2 / delta)) *
          (∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * ‖alpha t0 x‖ ^ 2) := by
  have hd := hasDerivAt_targetLyapunov (p := p) hV_open hV_sub halpha_cd hbeta_cd hdelta hL_inv_cont
    hL_inv_sa hL_inv_norm hmu_cont hm_mu hmu_low ht0
  refine ⟨_, hd, ?_⟩
  let at_ : ℝ → E := fun x ↦ fderiv ℝ (Function.uncurry alpha) (t0, x) (1, 0)
  let ax_ : ℝ → E := fun x ↦ fderiv ℝ (Function.uncurry alpha) (t0, x) (0, 1)
  let bt_ : ℝ → ℝ := fun x ↦ fderiv ℝ (Function.uncurry beta) (t0, x) (1, 0)
  let bx_ : ℝ → ℝ := fun x ↦ fderiv ℝ (Function.uncurry beta) (t0, x) (0, 1)
  have hmem : ∀ x ∈ unitIcc, (t0, x) ∈ V_dom := fun x hx ↦ hV_sub ⟨ht0, hx⟩
  have ha_cont : ContinuousOn (fun x ↦ alpha t0 x) unitIcc :=
    halpha_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmem
  have hb_cont : ContinuousOn (fun x ↦ beta t0 x) unitIcc :=
    hbeta_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmem
  have hat_cont : ContinuousOn at_ unitIcc :=
    (continuousOn_fderiv_dir hV_open halpha_cd (1, 0)).comp
      (continuous_const.prodMk continuous_id).continuousOn hmem
  have hax_cont : ContinuousOn ax_ unitIcc :=
    (continuousOn_fderiv_dir hV_open halpha_cd (0, 1)).comp
      (continuous_const.prodMk continuous_id).continuousOn hmem
  have hbx_cont : ContinuousOn bx_ unitIcc :=
    (continuousOn_fderiv_dir hV_open hbeta_cd (0, 1)).comp
      (continuous_const.prodMk continuous_id).continuousOn hmem
  have hpde := (isTargetCascadeSystem_iff L_op Theta W mu q kappa C_op alpha beta).1 hsys
  have hpde_pt : ∀ x ∈ unitIcc, at_ x + L_op x (ax_ x) = Theta x (alpha t0 x) +
      beta t0 x • W x + (∫ ξ in (0 : ℝ)..x, beta t0 ξ • kappa x ξ) +
      (∫ ξ in (0 : ℝ)..x, C_op x ξ (alpha t0 ξ)) ∧ bt_ x = mu x * bx_ x := by
    intro x hx
    obtain ⟨at', ax', bt', bx', hat', hax', hbt', hbx', h1, h2⟩ := hpde.1 t0 ht0 x hx
    rw [hat'.unique (hasDerivAt_fst_of_contDiffOn hV_open halpha_cd (hmem x hx)),
      hax'.unique (hasDerivAt_snd_of_contDiffOn hV_open halpha_cd (hmem x hx))] at h1
    rw [hbt'.unique (hasDerivAt_fst_of_contDiffOn hV_open hbeta_cd (hmem x hx)),
      hbx'.unique (hasDerivAt_snd_of_contDiffOn hV_open hbeta_cd (hmem x hx))] at h2
    exact ⟨h1, sub_eq_zero.mp h2⟩
  have hbc := hpde.2 t0 ht0
  have hbeta_eq : (∫ x in (0 : ℝ)..1, ((1 + x) / mu x) * (2 * beta t0 x * bt_ x)) =
      -(beta t0 0) ^ 2 - ∫ x in (0 : ℝ)..1, (beta t0 x) ^ 2 := by
    have hcongr : (∫ x in (0 : ℝ)..1, ((1 + x) / mu x) * (2 * beta t0 x * bt_ x)) =
        ∫ x in (0 : ℝ)..1, (1 + x) * (2 * beta t0 x * bx_ x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      rw [(hpde_pt x hx).2]; field_simp [(hm_mu.trans_le (hmu_low x hx)).ne']
    rw [hcongr, integral_one_add_mul_sq_deriv_eq hb_cont hbx_cont
      fun x hx ↦ hasDerivAt_snd_of_contDiffOn hV_open hbeta_cd (hmem x hx), hbc.2]
    ring
  let rhs : ℝ → E := fun x ↦ Theta x (alpha t0 x) + beta t0 x • W x +
    (∫ ξ in (0 : ℝ)..x, beta t0 ξ • kappa x ξ) + (∫ ξ in (0 : ℝ)..x, C_op x ξ (alpha t0 ξ))
  let tot_fn : ℝ → ℝ := fun x ↦ 2 * Real.exp (-(delta * x)) * ⟪L_inv x (alpha t0 x), at_ x⟫_ℝ
  let fst_fn : ℝ → ℝ := fun x ↦ -2 * Real.exp (-(delta * x)) * ⟪alpha t0 x, ax_ x⟫_ℝ
  let crs_fn : ℝ → ℝ := fun x ↦ 2 * Real.exp (-(delta * x)) * ⟪L_inv x (alpha t0 x), rhs x⟫_ℝ
  have htot_int : IntervalIntegrable tot_fn volume 0 1 :=
    ((continuousOn_const.mul (continuousOn_exp_neg_mul delta)).mul
      ((hL_inv_cont.clm_apply ha_cont).inner hat_cont)).intervalIntegrable_of_Icc zero_le_one
  have hfst_int : IntervalIntegrable fst_fn volume 0 1 :=
    ((continuousOn_const.mul (continuousOn_exp_neg_mul delta)).mul
      (ha_cont.inner hax_cont)).intervalIntegrable_of_Icc zero_le_one
  have htot_eq : ∀ x ∈ unitIcc, tot_fn x = fst_fn x + crs_fn x := by
    intro x hx; dsimp only [tot_fn, fst_fn, crs_fn, rhs]
    have hp1 : at_ x = -L_op x (ax_ x) + rhs x :=
      eq_add_of_sub_eq' (by rw [sub_eq_add_neg, neg_neg, (hpde_pt x hx).1])
    have hadj : ⟪L_inv x (alpha t0 x), -L_op x (ax_ x)⟫_ℝ = -⟪alpha t0 x, ax_ x⟫_ℝ := by
      rw [inner_neg_right, ← hL_inv_sa x hx (alpha t0 x) (L_op x (ax_ x)), hL_inv_op x hx (ax_ x)]
    rw [hp1, inner_add_right, hadj]; ring
  have hcrs_int : IntervalIntegrable crs_fn volume 0 1 :=
    (htot_int.sub hfst_int).congr_uIoo fun x hx ↦ by
      rw [uIoo_of_le zero_le_one] at hx
      dsimp only [Pi.sub_apply]
      rw [htot_eq x (Ioo_subset_Icc_self hx), add_sub_cancel_left]
  have hsplit_a : (∫ x in (0 : ℝ)..1, tot_fn x) =
      (∫ x in (0 : ℝ)..1, fst_fn x) + (∫ x in (0 : ℝ)..1, crs_fn x) := by
    rw [← intervalIntegral.integral_add hfst_int hcrs_int]
    exact intervalIntegral.integral_congr fun x hx ↦
      htot_eq x (by rwa [unitIcc_def, ← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])
  have hfst_eq : (∫ x in (0 : ℝ)..1, fst_fn x) =
      -Real.exp (-delta) * ‖alpha t0 1‖ ^ 2 + ‖alpha t0 0‖ ^ 2 -
        delta * (∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * ‖alpha t0 x‖ ^ 2) := by
    have hrew : (∫ x in (0 : ℝ)..1, fst_fn x) =
        -(2 * (∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * ⟪alpha t0 x, ax_ x⟫_ℝ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [fst_fn]; ring
    rw [hrew, integral_exp_neg_mul_norm_deriv_eq delta ha_cont hax_cont
      fun x hx ↦ hasDerivAt_snd_of_contDiffOn hV_open halpha_cd (hmem x hx)]
    ring
  have hML_nn : 0 ≤ M_Linv := (norm_nonneg _).trans (hL_inv_norm 0 zero_mem_unitIcc)
  have hb2_int := (hb_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have ha2_int := (ha_cont.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hP1_cont : ContinuousOn (fun x ↦ ∫ ξ in (0 : ℝ)..x, (beta t0 ξ) ^ 2) unitIcc := by
    rw [unitIcc_def, ← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.continuousOn_primitive_interval' hb2_int left_mem_uIcc
  have hP2_cont : ContinuousOn (fun x ↦ ∫ ξ in (0 : ℝ)..x, ‖alpha t0 ξ‖ ^ 2) unitIcc := by
    rw [unitIcc_def, ← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.continuousOn_primitive_interval' ha2_int left_mem_uIcc
  let up_fn : ℝ → ℝ := fun x ↦
    Real.exp (-(delta * x)) * ((2 * M_Linv * M_Theta + 3 * M_Linv ^ 2) * ‖alpha t0 x‖ ^ 2 +
      M_W ^ 2 * (beta t0 x) ^ 2 + M_kappa ^ 2 * (∫ ξ in (0 : ℝ)..x, (beta t0 ξ) ^ 2) +
      M_C ^ 2 * (∫ ξ in (0 : ℝ)..x, ‖alpha t0 ξ‖ ^ 2))
  have hup_cont : ContinuousOn up_fn unitIcc := (continuousOn_exp_neg_mul delta).mul
    ((((continuousOn_const.mul (ha_cont.norm.pow 2)).add
      (continuousOn_const.mul (hb_cont.pow 2))).add (continuousOn_const.mul hP1_cont)).add
      (continuousOn_const.mul hP2_cont))
  have hcrs_le : (∫ x in (0 : ℝ)..1, crs_fn x) ≤ ∫ x in (0 : ℝ)..1, up_fn x := by
    refine intervalIntegral.integral_mono_on zero_le_one hcrs_int
      (hup_cont.intervalIntegrable_of_Icc zero_le_one) fun x hxI ↦ ?_
    set z := L_inv x (alpha t0 x)
    have hz_norm : ‖z‖ ≤ M_Linv * ‖alpha t0 x‖ :=
      ((L_inv x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL_inv_norm x hxI) (norm_nonneg _))
    have hT1 : 2 * ⟪z, Theta x (alpha t0 x)⟫_ℝ ≤ 2 * M_Linv * M_Theta * ‖alpha t0 x‖ ^ 2 := by
      have h1 := real_inner_le_norm z (Theta x (alpha t0 x))
      have h2 := ((Theta x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hTheta x hxI) (norm_nonneg (alpha t0 x)))
      have h3 := mul_le_mul hz_norm h2 (norm_nonneg _) (mul_nonneg hML_nn (norm_nonneg _))
      linarith only [h1, h3, show (M_Linv * ‖alpha t0 x‖) * (M_Theta * ‖alpha t0 x‖) =
        M_Linv * M_Theta * ‖alpha t0 x‖ ^ 2 by ring]
    have hyoung : ∀ b : E, 2 * ⟪z, b⟫_ℝ ≤ M_Linv ^ 2 * ‖alpha t0 x‖ ^ 2 + ‖b‖ ^ 2 := fun b ↦ by
      have h1 : 2 * ⟪z, b⟫_ℝ ≤ ‖z‖ ^ 2 + ‖b‖ ^ 2 := by nlinarith [norm_sub_sq_real z b]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hz_norm 2
      linarith only [h1, h2, show (M_Linv * ‖alpha t0 x‖) ^ 2 =
        M_Linv ^ 2 * ‖alpha t0 x‖ ^ 2 by ring]
    have hW_norm : ‖beta t0 x • W x‖ ^ 2 ≤ M_W ^ 2 * (beta t0 x) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hW x hxI) 2)
        (sq_nonneg _)
    have hk_norm : ‖∫ ξ in (0 : ℝ)..x, beta t0 ξ • kappa x ξ‖ ^ 2 ≤
        M_kappa ^ 2 * ∫ ξ in (0 : ℝ)..x, (beta t0 ξ) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        norm_integral_sq_le_of_norm_le hxI hb_cont fun ξ hξ ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm M_kappa]
          exact mul_le_mul_of_nonneg_left (hkappa (x, ξ) ⟨hξ.1.le, hξ.2, hxI.2⟩) (abs_nonneg _)
    have hC_norm := norm_integral_sq_le_of_norm_le hxI ha_cont fun ξ hξ ↦
      ((C_op x ξ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC (x, ξ) ⟨hξ.1.le, hξ.2, hxI.2⟩) (norm_nonneg _))
    have hadd : 2 * ⟪z, rhs x⟫_ℝ = 2 * ⟪z, Theta x (alpha t0 x)⟫_ℝ +
        2 * ⟪z, beta t0 x • W x⟫_ℝ + 2 * ⟪z, ∫ ξ in (0 : ℝ)..x, beta t0 ξ • kappa x ξ⟫_ℝ +
        2 * ⟪z, ∫ ξ in (0 : ℝ)..x, C_op x ξ (alpha t0 ξ)⟫_ℝ := by
      dsimp only [rhs]; simp only [inner_add_right]; ring
    have htot_pt : 2 * ⟪z, rhs x⟫_ℝ ≤ (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2) * ‖alpha t0 x‖ ^ 2 +
        M_W ^ 2 * (beta t0 x) ^ 2 + M_kappa ^ 2 * (∫ ξ in (0 : ℝ)..x, (beta t0 ξ) ^ 2) +
        M_C ^ 2 * (∫ ξ in (0 : ℝ)..x, ‖alpha t0 ξ‖ ^ 2) := by
      linarith only [hadd, hT1, hyoung (beta t0 x • W x),
        hyoung (∫ ξ in (0 : ℝ)..x, beta t0 ξ • kappa x ξ),
        hyoung (∫ ξ in (0 : ℝ)..x, C_op x ξ (alpha t0 ξ)), hW_norm, hk_norm, hC_norm]
    have hexp := mul_le_mul_of_nonneg_left htot_pt (Real.exp_pos (-(delta * x))).le
    have hmul : crs_fn x = Real.exp (-(delta * x)) * (2 * ⟪z, rhs x⟫_ℝ) := by
      dsimp only [crs_fn, z]; ring
    rw [hmul]; exact hexp
  set A_int : ℝ := ∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * ‖alpha t0 x‖ ^ 2
  set B_int : ℝ := ∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * (beta t0 x) ^ 2
  set P_b : ℝ := ∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * (∫ ξ in (0 : ℝ)..x, (beta t0 ξ) ^ 2)
  set P_a : ℝ := ∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * (∫ ξ in (0 : ℝ)..x, ‖alpha t0 ξ‖ ^ 2)
  have hA_int : IntervalIntegrable (fun x ↦ Real.exp (-(delta * x)) * ‖alpha t0 x‖ ^ 2)
      volume 0 1 :=
    ((continuousOn_exp_neg_mul delta).mul (ha_cont.norm.pow 2)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hB_int : IntervalIntegrable (fun x ↦ Real.exp (-(delta * x)) * (beta t0 x) ^ 2)
      volume 0 1 :=
    ((continuousOn_exp_neg_mul delta).mul (hb_cont.pow 2)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hPb_int : IntervalIntegrable
      (fun x ↦ Real.exp (-(delta * x)) * (∫ ξ in (0 : ℝ)..x, (beta t0 ξ) ^ 2)) volume 0 1 :=
    ((continuousOn_exp_neg_mul delta).mul hP1_cont).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hPa_int : IntervalIntegrable
      (fun x ↦ Real.exp (-(delta * x)) * (∫ ξ in (0 : ℝ)..x, ‖alpha t0 ξ‖ ^ 2)) volume 0 1 :=
    ((continuousOn_exp_neg_mul delta).mul hP2_cont).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hup_eq : (∫ x in (0 : ℝ)..1, up_fn x) =
      (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2) * A_int + M_W ^ 2 * B_int +
        M_kappa ^ 2 * P_b + M_C ^ 2 * P_a := by
    have hrew : up_fn = fun x ↦
        (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2) * (Real.exp (-(delta * x)) * ‖alpha t0 x‖ ^ 2) +
        M_W ^ 2 * (Real.exp (-(delta * x)) * (beta t0 x) ^ 2) +
        M_kappa ^ 2 * (Real.exp (-(delta * x)) * (∫ ξ in (0 : ℝ)..x, (beta t0 ξ) ^ 2)) +
        M_C ^ 2 * (Real.exp (-(delta * x)) * (∫ ξ in (0 : ℝ)..x, ‖alpha t0 ξ‖ ^ 2)) := by
      ext x; dsimp only [up_fn]; ring
    rw [hrew, intervalIntegral.integral_add
        (((hA_int.const_mul _).add (hB_int.const_mul _)).add (hPb_int.const_mul _))
        (hPa_int.const_mul _),
      intervalIntegral.integral_add ((hA_int.const_mul _).add (hB_int.const_mul _))
        (hPb_int.const_mul _),
      intervalIntegral.integral_add (hA_int.const_mul _) (hB_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hPb_le : P_b ≤ delta⁻¹ * B_int := by
    simpa only [Pi.pow_apply] using
      integral_exp_neg_mul_primitive_le hdelta (hb_cont.pow 2) fun x _ ↦ sq_nonneg _
  have hPa_le : P_a ≤ delta⁻¹ * A_int := by
    simpa only [Pi.pow_apply] using
      integral_exp_neg_mul_primitive_le hdelta (ha_cont.norm.pow 2) fun x _ ↦ sq_nonneg _
  have hB_le : B_int ≤ ∫ x in (0 : ℝ)..1, (beta t0 x) ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one hB_int hb2_int fun x hx ↦ by
      simpa using mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hdelta.le hx.1)))
        (sq_nonneg (beta t0 x))
  have hcrs_bd : (∫ x in (0 : ℝ)..1, crs_fn x) ≤
      (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2 + M_C ^ 2 / delta) * A_int +
        (M_kappa ^ 2 / delta + M_W ^ 2) * (∫ x in (0 : ℝ)..1, (beta t0 x) ^ 2) := by
    calc (∫ x in (0 : ℝ)..1, crs_fn x) ≤ ∫ x in (0 : ℝ)..1, up_fn x := hcrs_le
      _ = (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2) * A_int + M_W ^ 2 * B_int +
            M_kappa ^ 2 * P_b + M_C ^ 2 * P_a := hup_eq
      _ ≤ (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2) * A_int + M_W ^ 2 * B_int +
            M_kappa ^ 2 * (delta⁻¹ * B_int) + M_C ^ 2 * (delta⁻¹ * A_int) := by gcongr
      _ = (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2 + M_C ^ 2 / delta) * A_int +
            (M_W ^ 2 + M_kappa ^ 2 * delta⁻¹) * B_int := by simp only [div_eq_mul_inv]; ring
      _ ≤ (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2 + M_C ^ 2 / delta) * A_int +
            (M_kappa ^ 2 / delta + M_W ^ 2) * (∫ x in (0 : ℝ)..1, (beta t0 x) ^ 2) := by
          have hmul := mul_le_mul_of_nonneg_left hB_le
            (by positivity : 0 ≤ M_W ^ 2 + M_kappa ^ 2 * delta⁻¹)
          simp only [div_eq_mul_inv] at hmul ⊢; linarith only [hmul]
  have hbc_q : ‖alpha t0 0‖ ^ 2 = (beta t0 0) ^ 2 * ‖q‖ ^ 2 := by
    rw [hbc.1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hq_term : p * ‖alpha t0 0‖ ^ 2 - (beta t0 0) ^ 2 ≤ 0 := by
    rw [hbc_q, show p * ((beta t0 0) ^ 2 * ‖q‖ ^ 2) - (beta t0 0) ^ 2 =
      (p * ‖q‖ ^ 2 - 1) * (beta t0 0) ^ 2 by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hpq) (sq_nonneg _)
  have ha1_term : 0 ≤ p * Real.exp (-delta) * ‖alpha t0 1‖ ^ 2 := by positivity
  have htot_eq_int : p * (∫ x in (0 : ℝ)..1, tot_fn x) +
        (∫ x in (0 : ℝ)..1, ((1 + x) / mu x) * (2 * beta t0 x * bt_ x)) =
      (p * ‖alpha t0 0‖ ^ 2 - (beta t0 0) ^ 2) - p * Real.exp (-delta) * ‖alpha t0 1‖ ^ 2 -
        p * delta * A_int + p * (∫ x in (0 : ℝ)..1, crs_fn x) -
        ∫ x in (0 : ℝ)..1, (beta t0 x) ^ 2 := by
    rw [hsplit_a, hfst_eq, hbeta_eq]; ring
  have hpcrs : p * (∫ x in (0 : ℝ)..1, crs_fn x) ≤
      p * (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2 + M_C ^ 2 / delta) * A_int +
        p * (M_kappa ^ 2 / delta + M_W ^ 2) * (∫ x in (0 : ℝ)..1, (beta t0 x) ^ 2) := by
    calc p * (∫ x in (0 : ℝ)..1, crs_fn x)
        ≤ p * ((2 * M_Linv * M_Theta + 3 * M_Linv ^ 2 + M_C ^ 2 / delta) * A_int +
            (M_kappa ^ 2 / delta + M_W ^ 2) * (∫ x in (0 : ℝ)..1, (beta t0 x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcrs_bd hp.le
      _ = _ := by ring
  have hrhs_eq :
      -(1 - p * (M_kappa ^ 2 / delta + M_W ^ 2)) * (∫ x in (0 : ℝ)..1, (beta t0 x) ^ 2) -
        p * (delta - (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2 + M_C ^ 2 / delta)) * A_int =
      -(∫ x in (0 : ℝ)..1, (beta t0 x) ^ 2) +
        p * (M_kappa ^ 2 / delta + M_W ^ 2) * (∫ x in (0 : ℝ)..1, (beta t0 x) ^ 2) -
        p * delta * A_int +
        p * (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2 + M_C ^ 2 / delta) * A_int := by ring
  change p * (∫ x in (0 : ℝ)..1, tot_fn x) +
      (∫ x in (0 : ℝ)..1, ((1 + x) / mu x) * (2 * beta t0 x * bt_ x)) ≤ _
  rw [htot_eq_int]; dsimp only [A_int] at hpcrs hrhs_eq ⊢
  rw [hrhs_eq]
  linarith only [hq_term, ha1_term, hpcrs]

private lemma exp_decay_of_hasDerivAt_le {V : ℝ → ℝ} {tauV : ℝ}
    (hd : ∀ t ≥ 0, ∃ dV, HasDerivAt V dV t ∧ dV + tauV * V t ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ V 0 * Real.exp (-(tauV * t)) := by
  let g : ℝ → ℝ := fun τ ↦ Real.exp (tauV * τ) * V τ
  have hg_deriv : ∀ τ ∈ Ici (0 : ℝ), ∃ dg, HasDerivAt g dg τ ∧ dg ≤ 0 := by
    intro τ hτ
    obtain ⟨dV, hdV, hnonpos⟩ := hd τ hτ
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (tauV * s)) (tauV * Real.exp (tauV * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul tauV).exp
    refine ⟨Real.exp (tauV * τ) * (dV + tauV * V τ), ?_,
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnonpos⟩
    have hcoef : tauV * Real.exp (tauV * τ) * V τ + Real.exp (tauV * τ) * dV =
        Real.exp (tauV * τ) * (dV + tauV * V τ) := by ring
    convert hexp_d.mul hdV using 1
    rw [hcoef]
  have hg_anti : AntitoneOn g (Ici (0 : ℝ)) := by
    let g' : ℝ → ℝ := fun τ ↦ if h : τ ∈ Ici (0 : ℝ) then (hg_deriv τ h).choose else 0
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Ici (0 : ℝ))
      (fun τ hτ ↦ (hg_deriv τ hτ).choose_spec.1.continuousAt.continuousWithinAt)
      (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
    · have hτ0 : τ ∈ Ici (0 : ℝ) := interior_subset hτ
      dsimp only [g']; rw [dite_eq_left hτ0]
      exact (hg_deriv τ hτ0).choose_spec.1.hasDerivWithinAt
    · have hτ0 : τ ∈ Ici (0 : ℝ) := interior_subset hτ
      dsimp only [g']; rw [dite_eq_left hτ0]
      exact (hg_deriv τ hτ0).choose_spec.2
  have hVt : Real.exp (tauV * t) * V t ≤ V 0 := by
    simpa [g] using hg_anti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have h1 := mul_le_mul_of_nonneg_right hVt (Real.exp_pos (-(tauV * t))).le
  have h2 : Real.exp (tauV * t) * V t * Real.exp (-(tauV * t)) = V t := by
    rw [mul_assoc, mul_comm (V t), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul]
  rwa [h2] at h1

/-- **Theorem 2** of `arXiv:2307.13195v1`: every $C^1$ solution
$(\alpha, \beta)$ of the target cascade PDE system (`IsTargetCascadeSystem`) with uniformly
bounded coupling coefficients $W$, $\kappa$, $\boldsymbol{\Theta}$, $\boldsymbol{C}$,
continuous self-adjoint positive-definite inverse operator $\boldsymbol{L}_{\mathrm{inv}}(x)$,
and continuous positive transport speed $\mu(x)$ on $[0, 1]$ is exponentially stable in
`jointSpatialNorm`. -/
theorem targetSystem_expStable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L_op Theta : ℝ → E →L[ℝ] E} {L_inv : ℝ → E →L[ℝ] E} {W : ℝ → E} {mu : ℝ → ℝ} {q : E}
    {kappa : ℝ → ℝ → E} {C_op : ℝ → ℝ → E →L[ℝ] E}
    {M_W M_kappa M_Theta M_C M_Linv c_Linv m_mu M_mu : ℝ}
    (hW : ∀ x ∈ unitIcc, ‖W x‖ ≤ M_W) (hkappa : ∀ pr ∈ triDomain, ‖kappa pr.1 pr.2‖ ≤ M_kappa)
    (hTheta : ∀ x ∈ unitIcc, ‖Theta x‖ ≤ M_Theta)
    (hC : ∀ pr ∈ triDomain, ‖C_op pr.1 pr.2‖ ≤ M_C)
    (hL_inv_cont : ContinuousOn L_inv unitIcc)
    (hL_inv_sa : ∀ x ∈ unitIcc, ∀ a b : E, ⟪a, L_inv x b⟫_ℝ = ⟪L_inv x a, b⟫_ℝ)
    (hL_inv_op : ∀ x ∈ unitIcc, ∀ a : E, L_inv x (L_op x a) = a)
    (hL_inv_norm : ∀ x ∈ unitIcc, ‖L_inv x‖ ≤ M_Linv) (hM_Linv : 0 < M_Linv) (hc_Linv : 0 < c_Linv)
    (hL_inv_coercive : ∀ x ∈ unitIcc, ∀ a : E, c_Linv * ‖a‖ ^ 2 ≤ ⟪a, L_inv x a⟫_ℝ)
    (hmu_cont : ContinuousOn mu unitIcc) (hm_mu : 0 < m_mu)
    (hmu_bounds : ∀ x ∈ unitIcc, m_mu ≤ mu x ∧ mu x ≤ M_mu) :
    ∃ C > 0, ∃ τ > 0,
      ∀ {alpha : ℝ → ℝ → E} {beta : ℝ → ℝ → ℝ} {V_dom : Set (ℝ × ℝ)},
        IsOpen V_dom → Ici (0 : ℝ) ×ˢ unitIcc ⊆ V_dom →
        ContDiffOn ℝ 1 (Function.uncurry alpha) V_dom →
        ContDiffOn ℝ 1 (Function.uncurry beta) V_dom →
        IsTargetCascadeSystem L_op Theta W mu q kappa C_op alpha beta →
        ∀ t ≥ 0,
          jointSpatialNorm (alpha t) (beta t) ≤
            C * jointSpatialNorm (alpha 0) (beta 0) * Real.exp (-τ * t) := by
  have hMT_nn : 0 ≤ M_Theta := (norm_nonneg _).trans (hTheta 0 zero_mem_unitIcc)
  set delta : ℝ := 2 + M_C ^ 2 + 2 * M_Linv * M_Theta + 3 * M_Linv ^ 2
  have hdelta_ge2 : 2 ≤ delta := by
    have h1 : 0 ≤ M_C ^ 2 + 2 * M_Linv * M_Theta + 3 * M_Linv ^ 2 := by positivity
    linarith only [h1]
  have hdelta_pos : 0 < delta := by linarith only [hdelta_ge2]
  have hq_pos : 0 < (‖q‖ ^ 2 + 1)⁻¹ := inv_pos.2 (by positivity)
  have hkw_den : 0 < M_kappa ^ 2 + delta * M_W ^ 2 + 1 := by positivity
  set p : ℝ := (1 / 2 : ℝ) *
    min 1 (min ((‖q‖ ^ 2 + 1)⁻¹) (delta / (M_kappa ^ 2 + delta * M_W ^ 2 + 1)))
  have hp_pos : 0 < p :=
    mul_pos (by norm_num) (lt_min zero_lt_one (lt_min hq_pos (div_pos hdelta_pos hkw_den)))
  have hpq : p * ‖q‖ ^ 2 ≤ 1 := by
    have hp1 : p ≤ (1 / 2 : ℝ) * (‖q‖ ^ 2 + 1)⁻¹ :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have hp2 : p ≤ (‖q‖ ^ 2 + 1)⁻¹ := hp1.trans (by linarith only [hq_pos])
    have hmul := mul_le_mul_of_nonneg_right hp2 (by positivity : 0 ≤ ‖q‖ ^ 2 + 1)
    rw [inv_mul_cancel₀ (by positivity)] at hmul
    nlinarith only [hmul, sq_nonneg ‖q‖, hp_pos]
  have hp_beta : 1 / 2 ≤ 1 - p * (M_kappa ^ 2 / delta + M_W ^ 2) := by
    have hp1 : p ≤ (1 / 2 : ℝ) * (delta / (M_kappa ^ 2 + delta * M_W ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    have hnum_nn : 0 ≤ M_kappa ^ 2 + delta * M_W ^ 2 := by positivity
    rw [show M_kappa ^ 2 / delta + M_W ^ 2 = (M_kappa ^ 2 + delta * M_W ^ 2) / delta by
      field_simp [hdelta_pos.ne'] ]
    have h1 := mul_le_mul_of_nonneg_right hp1 (div_nonneg hnum_nn hdelta_pos.le)
    have h2 : ((1 / 2 : ℝ) * (delta / (M_kappa ^ 2 + delta * M_W ^ 2 + 1))) *
          ((M_kappa ^ 2 + delta * M_W ^ 2) / delta) =
        (1 / 2 : ℝ) * ((M_kappa ^ 2 + delta * M_W ^ 2) / (M_kappa ^ 2 + delta * M_W ^ 2 + 1)) := by
      field_simp [hdelta_pos.ne', hkw_den.ne']
    have h3 : (M_kappa ^ 2 + delta * M_W ^ 2) / (M_kappa ^ 2 + delta * M_W ^ 2 + 1) ≤ 1 := by
      rw [div_le_one hkw_den]; linarith
    have h3' := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [h1, h2, h3']
  have hdelta_alpha : 2 ≤ delta - (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2 + M_C ^ 2 / delta) := by
    have hC_le : M_C ^ 2 / delta ≤ M_C ^ 2 :=
      (div_le_iff₀ hdelta_pos).2
        (le_mul_of_one_le_right (sq_nonneg M_C) (by linarith only [hdelta_ge2]))
    linarith only [hC_le]
  set eps : ℝ := min (2 * p * Real.exp (-delta)) (1 / 2)
  have heps_pos : 0 < eps := lt_min (by positivity) (by norm_num)
  have hM_mu : 0 < M_mu := hm_mu.trans_le ((hmu_bounds 0 zero_mem_unitIcc).1.trans
    (hmu_bounds 0 zero_mem_unitIcc).2)
  set c1 : ℝ := min (p * Real.exp (-delta) * c_Linv) M_mu⁻¹
  set c2 : ℝ := p * M_Linv + 2 * m_mu⁻¹
  have hc1_pos : 0 < c1 := lt_min (by positivity) (inv_pos.2 hM_mu)
  have hc2_pos : 0 < c2 := by positivity
  set tauV : ℝ := eps / c2
  refine ⟨Real.sqrt (c2 / c1), Real.sqrt_pos.2 (div_pos hc2_pos hc1_pos),
    tauV / 2, half_pos (div_pos heps_pos hc2_pos),
    fun {alpha beta V_dom} hV_open hV_sub halpha_cd hbeta_cd hsys t ht ↦ ?_⟩
  set V : ℝ → ℝ := targetLyapunov L_inv mu p delta alpha beta
  have hslice_a : ∀ t ≥ 0, ContinuousOn (alpha t) unitIcc := fun t ht ↦
    halpha_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ hV_sub ⟨ht, hx⟩
  have hslice_b : ∀ t ≥ 0, ContinuousOn (beta t) unitIcc := fun t ht ↦
    hbeta_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ hV_sub ⟨ht, hx⟩
  have hV_low : ∀ t ≥ 0, c1 * jointSpatialNorm (alpha t) (beta t) ^ 2 ≤ V t := fun t ht ↦
    le_targetLyapunov hp_pos hdelta_pos hL_inv_cont hc_Linv hL_inv_coercive hmu_cont
      (fun x hx ↦ hm_mu.trans_le (hmu_bounds x hx).1) (fun x hx ↦ (hmu_bounds x hx).2)
      (hslice_a t ht) (hslice_b t ht)
  have hV_high : ∀ t ≥ 0, V t ≤ c2 * jointSpatialNorm (alpha t) (beta t) ^ 2 := fun t ht ↦
    targetLyapunov_le hp_pos hdelta_pos hL_inv_cont hL_inv_norm hmu_cont hm_mu
      (fun x hx ↦ (hmu_bounds x hx).1) (hslice_a t ht) (hslice_b t ht)
  have hdV_bound : ∀ t ≥ 0, ∃ dV, HasDerivAt V dV t ∧ dV + tauV * V t ≤ 0 := by
    intro t ht
    obtain ⟨dV, hdV, hdV_le⟩ := targetLyapunov_dissipation_le hV_open hV_sub halpha_cd hbeta_cd
      hsys hp_pos hdelta_pos hpq hW hkappa hTheta hC hL_inv_cont hL_inv_sa hL_inv_op hL_inv_norm
      hmu_cont hm_mu (fun x hx ↦ (hmu_bounds x hx).1) ht
    refine ⟨dV, hdV, ?_⟩
    have ha2_int := ((hslice_a t ht).norm.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hb2_int := ((hslice_b t ht).pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hA_int := ((continuousOn_exp_neg_mul delta).mul
      ((hslice_a t ht).norm.pow 2)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hA_low : Real.exp (-delta) * (∫ x in (0 : ℝ)..1, ‖alpha t x‖ ^ 2) ≤
        ∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * ‖alpha t x‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on zero_le_one (ha2_int.const_mul _) hA_int fun x hx ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hx.2, hdelta_pos]))
          (sq_nonneg _)
    have hA_nn := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      fun x _ ↦ sq_nonneg ‖alpha t x‖
    have hB_nn := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      fun x _ ↦ sq_nonneg (beta t x)
    have hAw_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * ‖alpha t x‖ ^ 2 :=
      intervalIntegral.integral_nonneg (μ := volume) zero_le_one
        fun x _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg ‖alpha t x‖)
    have h1a : 2 * p * Real.exp (-delta) * (∫ x in (0 : ℝ)..1, ‖alpha t x‖ ^ 2) ≤
        2 * p * (∫ x in (0 : ℝ)..1, Real.exp (-(delta * x)) * ‖alpha t x‖ ^ 2) := by
      rw [mul_assoc (2 * p)]; exact mul_le_mul_of_nonneg_left hA_low (by positivity)
    have h1b := mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hdelta_alpha hp_pos.le] :
        2 * p ≤ p * (delta - (2 * M_Linv * M_Theta + 3 * M_Linv ^ 2 + M_C ^ 2 / delta))) hAw_nn
    have h2 := mul_le_mul_of_nonneg_right hp_beta hB_nn
    have hjs : jointSpatialNorm (alpha t) (beta t) ^ 2 =
        (∫ x in (0 : ℝ)..1, ‖alpha t x‖ ^ 2) + (∫ x in (0 : ℝ)..1, (beta t x) ^ 2) := by
      rw [jointSpatialNorm_sq]
      simpa only [Pi.pow_apply] using intervalIntegral.integral_add ha2_int hb2_int
    have heps1 := mul_le_mul_of_nonneg_right (min_le_left (2 * p * Real.exp (-delta)) (1 / 2))
      hA_nn
    have heps2 := mul_le_mul_of_nonneg_right (min_le_right (2 * p * Real.exp (-delta)) (1 / 2))
      hB_nn
    have hdV_js : dV ≤ -eps * jointSpatialNorm (alpha t) (beta t) ^ 2 := by
      rw [hjs]; linarith only [hdV_le, h1a, h1b, h2, heps1, heps2]
    have hV_div : eps * (V t / c2) ≤ eps * jointSpatialNorm (alpha t) (beta t) ^ 2 :=
      mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hc2_pos).2 (by linarith only [hV_high t ht])) heps_pos.le
    rw [show tauV * V t = eps * (V t / c2) by dsimp only [tauV]; ring]
    linarith only [hdV_js, hV_div]
  have hnorm_sq : jointSpatialNorm (alpha t) (beta t) ^ 2 ≤
      (c2 / c1) * jointSpatialNorm (alpha 0) (beta 0) ^ 2 * Real.exp (-(tauV * t)) := by
    have hbound : c1 * jointSpatialNorm (alpha t) (beta t) ^ 2 ≤
        c2 * jointSpatialNorm (alpha 0) (beta 0) ^ 2 * Real.exp (-(tauV * t)) :=
      (hV_low t ht).trans ((exp_decay_of_hasDerivAt_le hdV_bound ht).trans
        (mul_le_mul_of_nonneg_right (hV_high 0 le_rfl) (Real.exp_pos _).le))
    rw [← le_div_iff₀' hc1_pos] at hbound; exact hbound.trans_eq (by ring)
  have hexp_sq : Real.exp (-(tauV * t)) = (Real.exp (-(tauV / 2 * t))) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp_sq] at hnorm_sq
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq
  rw [Real.sqrt_sq (jointSpatialNorm_nonneg _ _),
    Real.sqrt_mul (mul_nonneg (div_pos hc2_pos hc1_pos).le (sq_nonneg _)),
    Real.sqrt_mul (div_pos hc2_pos hc1_pos).le,
    Real.sqrt_sq (jointSpatialNorm_nonneg _ _),
    Real.sqrt_sq (Real.exp_pos _).le] at hsqrt
  simpa [neg_mul] using hsqrt

end Papers.arxiv_2307_13195
