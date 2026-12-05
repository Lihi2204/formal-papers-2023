module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hedy Attouch, Radu Ioan Bot, and Dang-Khoa Nguyen, "Fast convex optimization via closed-loop time
scaling of gradient dynamics", arXiv:2301.00701 (v1), https://arxiv.org/abs/2301.00701. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_00701/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2301_00701.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homeomorph.Lemmas
import Papers.arxiv_2301_00701.NonlinearGronwall
import Papers.arxiv_2301_00701.SteepestDescent

/-!
# Closed-Loop Time Scaling of Continuous Steepest Descent

Asymptotic convergence analysis of the time-rescaled continuous steepest descent equation
$\dot{y}(t) + \dot{\tau}(t) \nabla f(y(t)) = 0$ on $[t_0, +\infty)$ in a real Hilbert space $H$
under the standing assumption $(\mathcal{A})$ (`IsAdmissibleObjective`), together with its
closed-loop velocity and gradient feedback specializations (`arXiv:2301.00701v1`, Section 2 and
Section 3.4(b)).

To avoid circularity when deducing $\lim_{t \to +\infty} \tau(t) = +\infty$ from energy integral
estimates, we first establish finite-horizon and global energy bounds, global integrability of
$\tau \dot{\tau} \|\nabla f(y)\|^2$ and $(\tau / \dot{\tau}) \|\dot{y}\|^2$, monotonicity of
$t \mapsto \|\nabla f(y(t))\|$, and boundedness of $t \mapsto \tau(t) \|\nabla f(y(t))\|$
directly for any positive strictly increasing $C^1$ time scale $\tau$, without assuming
$\tau(t) \to +\infty$. When $\tau(t) \to +\infty$, we construct the $C^1$ inverse reparametrization
$\sigma = \tau^{-1}$ and transfer the asymptotic rates and weak convergence of unperturbed
continuous steepest descent (`IsSteepestDescent`) to $y$. We then specialize to closed-loop time
scales controlled by the velocity or by the gradient norm, proving polynomial growth lower bounds
for $\tau$, $o$-rates for objective values and gradients, weighted integrability estimates, and weak
trajectory convergence.

## Main declarations

- `Papers.arxiv_2301_00701.IsRescaledSteepestDescent`: solution trajectory predicate for
  $\dot{y}(t) + \dot{\tau}(t) \nabla f(y(t)) = 0$ on $[t_0, +\infty)$, with unfolding API,
  regularity lemmas, and quadratic exponential witness `isRescaledSteepestDescent_half_norm_sq_exp`.
- `Papers.arxiv_2301_00701.rescaledSteepestDescent_integral_grad_le`,
  `Papers.arxiv_2301_00701.rescaledSteepestDescent_integral_vel_le`,
  `Papers.arxiv_2301_00701.rescaledSteepestDescent_integrableOn_grad`,
  `Papers.arxiv_2301_00701.rescaledSteepestDescent_integrableOn_vel`: unconditional
  finite-horizon and global energy integral bounds without assuming $\tau(t) \to +\infty$.
- `Papers.arxiv_2301_00701.rescaledSteepestDescent_antitoneOn_norm_gradient`,
  `Papers.arxiv_2301_00701.rescaledSteepestDescent_tau_mul_norm_gradient_bdd`: unconditional
  nonincreasing gradient norm and uniform bound $\tau(t) \|\nabla f(y(t))\| \le M$.
- `Papers.arxiv_2301_00701.isRescaledSteepestDescent_comp_of_isSteepestDescent`,
  `Papers.arxiv_2301_00701.rescaledSteepestDescent_equiv_steepestDescent`,
  `Papers.arxiv_2301_00701.rescaledSteepestDescent_eq_comp_of_isSteepestDescent`,
  `Papers.arxiv_2301_00701.rescaledSteepestDescent_equiv_closedLoop`,
  `Papers.arxiv_2301_00701.rescaledSteepestDescent_isLittleO_value`,
  `Papers.arxiv_2301_00701.rescaledSteepestDescent_isLittleO_gradient`,
  `Papers.arxiv_2301_00701.rescaledSteepestDescent_weak_converges`: time-rescaling
  equivalence and asymptotic transfer under $\tau(t) \to +\infty$.
- `Papers.arxiv_2301_00701.closedLoopSDVel_tau_lower_bound`,
  `Papers.arxiv_2301_00701.closedLoopSDVel_convergence`: growth lower bound
  $\tau(t) \ge C_1 (t - t_0)^{1 + q - 1/p}$ and full convergence theorem for velocity control.
- `Papers.arxiv_2301_00701.closedLoopSDGrad_tau_lower_bound`,
  `Papers.arxiv_2301_00701.closedLoopSDGrad_integrableOn_sharp`,
  `Papers.arxiv_2301_00701.closedLoopSDGrad_convergence`,
  `Papers.arxiv_2301_00701.closedLoopSDGrad_linJordan_q2`: growth lower bound
  $\tau(t) \ge C_1 (t - t_0)^{pq}$ for all $q > 0$, sharp and stated weighted gradient
  integrability, full convergence theorem for gradient-norm control, and the $q = 2$ comparison
  bounds.

## Source correspondence

Anchored to `ABN-closed-loop-january-2-2023.tex`
(`arXiv:2301.00701v1`):

- `\label{defi lambda-vel_b_general}`, `\label{change var2-b}`: `IsRescaledSteepestDescent`.
- `\label{prop equiv}`: `rescaledSteepestDescent_equiv_steepestDescent`,
  `rescaledSteepestDescent_eq_comp_of_isSteepestDescent`,
  `rescaledSteepestDescent_equiv_closedLoop`, `isRescaledSteepestDescent_comp_of_isSteepestDescent`.
- `\label{change var vel}`: `rescaledSteepestDescent_integrableOn_vel`.
- `\label{change var grad}`: `rescaledSteepestDescent_integrableOn_grad`.
- `\label{change var func}`: `rescaledSteepestDescent_isLittleO_value`.
- `\label{change var norm grad}`: `rescaledSteepestDescent_isLittleO_gradient`.
- `\label{SD-CL-velocity}`, `\label{basic-growth-lambda}`: `closedLoopSDVel_tau_lower_bound`,
  `closedLoopSDVel_convergence`.
- `\label{SD-CL-gradient}`, `\label{eq:est-tau-grad}`: `closedLoopSDGrad_tau_lower_bound`,
  `closedLoopSDGrad_integrableOn_sharp`, `closedLoopSDGrad_convergence`.
- Section 3.4(b): `closedLoopSDGrad_linJordan_q2`.

## Formalization Notes

- In Section 2.1–2.4, the source preprint derives `\eqref{change var vel}` and
  `\eqref{change var grad}` from Proposition `\ref{prop equiv}` under the assumption
  $\lim_{t \to +\infty} \tau(t) = +\infty$, and then invokes `\eqref{change var vel}` /
  `\eqref{change var grad}` to prove $\tau(t) \to +\infty$ in `\ref{SD-CL-velocity}` and
  `\ref{SD-CL-gradient}`. We resolve this circularity by establishing the finite-horizon and
  global energy integral bounds directly from the Lyapunov functional
  $W(t) = \tau(t)(f(y(t)) - \inf_H f) + \frac{1}{2}\|y(t) - x^*\|^2$ without assuming
  $\tau(t) \to +\infty$.
- In `\ref{SD-CL-gradient}` (item (iii)), the displayed exponent on $\|\nabla f(y(t))\|$ is printed
  as $2 + (p - 1) / (pq)$ even though the preceding derivation computes the sharper exponent
  $2 - (p - 1) / (pq)$. Both integrability statements are valid because $\|\nabla f(y(t))\| \to 0$;
  we prove the sharp bound in `closedLoopSDGrad_integrableOn_sharp` and deduce the printed
  exponent in `closedLoopSDGrad_convergence`. Also, the proof of `\ref{SD-CL-gradient}` cites
  `\eqref{est:vel_SD}` instead of `\eqref{change var grad}`, and `\ref{SD-CL-velocity}` /
  `\ref{SD-CL-gradient}` require $0 < t_0$ for $\tau(t_0) > 0$ and the right-hand derivative at
  $t_0$.
-/

public section

namespace Papers.arxiv_2301_00701

open Asymptotics Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

section Helpers

private lemma integrableOn_Ici_of_nonneg_of_intervalIntegral_le {u : ℝ → ℝ} {a C : ℝ}
    (hu_cont : ContinuousOn u (Set.Ici a)) (hu_nonneg : ∀ t ≥ a, 0 ≤ u t)
    (hu_bdd : ∀ T ≥ a, ∫ t in a..T, u t ≤ C) :
    IntegrableOn u (Set.Ici a) := by
  have hu_int : ∀ T : ℝ, IntegrableOn u (Set.Ioc a T) := by
    intro T
    rcases le_total T a with hTa | haT
    · rw [Set.Ioc_eq_empty (not_lt.mpr hTa)]
      exact integrableOn_empty
    · exact ((hu_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
  have hnorm_bdd : ∀ᶠ T in atTop, ∫ t in a..T, ‖u t‖ ≤ C := by
    filter_upwards [Filter.Ici_mem_atTop a] with T hT
    have hcongr : ∫ t in a..T, ‖u t‖ = ∫ t in a..T, u t := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        Real.norm_of_nonneg (hu_nonneg t ht.1.le)
    rw [hcongr]
    exact hu_bdd T hT
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_of_intervalIntegral_norm_bounded C a hu_int tendsto_id hnorm_bdd

private lemma integrableOn_Ici_of_continuousOn_congr_of_le {u v w : ℝ → ℝ} {t₀ T : ℝ}
    (htT : t₀ ≤ T) (hv_cont : ContinuousOn v (Set.Ici t₀))
    (huv : ∀ t ≥ t₀, u t = v t) (hu_nn : ∀ t ≥ t₀, 0 ≤ u t)
    (hw_int : IntegrableOn w (Set.Ici T)) (huw : ∀ t ≥ T, u t ≤ w t) :
    IntegrableOn u (Set.Ici t₀) := by
  have hIcc : IntegrableOn u (Set.Icc t₀ T) :=
    ((hv_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).congr_fun
      (fun t ht ↦ (huv t ht.1).symm) measurableSet_Icc
  have hIci : IntegrableOn u (Set.Ici T) := by
    have hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Ici T)) :=
      (hv_cont.mono (Set.Ici_subset_Ici.mpr htT)).aestronglyMeasurable measurableSet_Ici
    have hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ici T)) :=
      hv_meas.congr (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ici)
        fun t ht ↦ (huv t (htT.trans ht)).symm)
    refine hw_int.mono' hu_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (hu_nn t (htT.trans ht))]
    exact huw t ht
  have hunion : Set.Ici t₀ = Set.Icc t₀ T ∪ Set.Ici T := by
    ext t
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    exact ⟨fun ht ↦ (le_total t T).imp (fun h ↦ ⟨ht, h⟩) id,
      fun h ↦ h.elim (fun h ↦ h.1) (htT.trans ·)⟩
  rw [hunion]
  exact hIcc.union hIci

private lemma continuousOn_closedLoopTimeScale_deriv {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ) (ht₀ : 0 < t₀) (hq : 0 < q) :
    ContinuousOn (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) (Set.Ici t₀) := by
  have h1 : ContinuousOn (fun t ↦ (τ t) ^ ((q - 1) / q)) (Set.Ici t₀) :=
    (hτ_cl.continuousOn hq).rpow_const fun t ht ↦ Or.inl (hτ_cl.pos ht₀ hq ht).ne'
  have h2 : ContinuousOn (fun t ↦ (lam t) ^ (1 / q)) (Set.Ici t₀) :=
    hτ_cl.continuousOn_lam.rpow_const fun t ht ↦ Or.inl (hτ_cl.lam_pos ht).ne'
  exact h1.mul h2

private lemma strictMonoOn_of_hasDerivWithinAt_Ici_pos {t₀ : ℝ} {τ τ' : ℝ → ℝ}
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t) :
    StrictMonoOn τ (Set.Ici t₀) := by
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := τ') (convex_Ici t₀) hτ_cont ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact ((hτ_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact hτ'_pos t ht.le

private lemma local_inverse_Icc {t₀ T : ℝ} {τ τ' : ℝ → ℝ}
    (htT : t₀ < T) (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t) :
    let σ := Function.invFunOn τ (Set.Icc t₀ T)
    MapsTo σ (Set.Icc (τ t₀) (τ T)) (Set.Icc t₀ T) ∧
      (∀ t ∈ Set.Icc t₀ T, σ (τ t) = t) ∧
      (∀ s ∈ Set.Icc (τ t₀) (τ T), τ (σ s) = s) ∧
      ContinuousOn σ (Set.Icc (τ t₀) (τ T)) ∧
      ∀ s ∈ Set.Icc (τ t₀) (τ T),
        HasDerivWithinAt σ (τ' (σ s))⁻¹ (Set.Icc (τ t₀) (τ T)) s := by
  classical
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  have hτ_mono : StrictMonoOn τ (Set.Ici t₀) :=
    strictMonoOn_of_hasDerivWithinAt_Ici_pos hτ'_pos hτ_deriv
  have hτ_mono_Icc : StrictMonoOn τ (Set.Icc t₀ T) := hτ_mono.mono Set.Icc_subset_Ici_self
  have hτ_cont_Icc : ContinuousOn τ (Set.Icc t₀ T) := hτ_cont.mono Set.Icc_subset_Ici_self
  have h_img : τ '' Set.Icc t₀ T = Set.Icc (τ t₀) (τ T) :=
    hτ_cont_Icc.image_Icc_of_monotoneOn htT.le hτ_mono_Icc.monotoneOn
  have h_bij : Set.BijOn τ (Set.Icc t₀ T) (Set.Icc (τ t₀) (τ T)) :=
    ⟨fun t ht ↦ h_img ▸ Set.mem_image_of_mem τ ht, hτ_mono_Icc.injOn, h_img.ge⟩
  set σ : ℝ → ℝ := Function.invFunOn τ (Set.Icc t₀ T)
  have h_maps : MapsTo σ (Set.Icc (τ t₀) (τ T)) (Set.Icc t₀ T) := h_bij.surjOn.mapsTo_invFunOn
  have h_left : ∀ t ∈ Set.Icc t₀ T, σ (τ t) = t := fun t ht ↦ h_bij.injOn.leftInvOn_invFunOn ht
  have h_right : ∀ s ∈ Set.Icc (τ t₀) (τ T), τ (σ s) = s :=
    fun s hs ↦ h_bij.surjOn.rightInvOn_invFunOn hs
  have hσ_cont : ContinuousOn σ (Set.Icc (τ t₀) (τ T)) := by
    let e : Set.Icc t₀ T ≃ Set.Icc (τ t₀) (τ T) := h_bij.equiv τ
    have he_cont : Continuous e := by
      have h1 : Continuous (fun x : Set.Icc t₀ T ↦ τ x.1) :=
        continuousOn_iff_continuous_domRestrict.mp hτ_cont_Icc
      exact h1.subtype_mk _
    let : CompactSpace (Set.Icc t₀ T) := isCompact_iff_compactSpace.mp isCompact_Icc
    let he : Set.Icc t₀ T ≃ₜ Set.Icc (τ t₀) (τ T) := he_cont.homeoOfEquivCompactToT2
    have he_symm_eq : ∀ s : Set.Icc (τ t₀) (τ T), (he.symm s : ℝ) = σ s := by
      intro s
      have h1 : τ (he.symm s : ℝ) = s := congrArg Subtype.val (he.apply_symm_apply s)
      exact h_bij.injOn (he.symm s).2 (h_maps s.2) (h1.trans (h_right s s.2).symm)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp he.symm.continuous).congr he_symm_eq
  refine ⟨h_maps, h_left, h_right, hσ_cont, fun s hs ↦ ?_⟩
  have hσs_ge : t₀ ≤ σ s := (h_maps hs).1
  set d : ℝ := τ' (σ s)
  have hd_pos : 0 < d := hτ'_pos (σ s) hσs_ge
  let d_equiv : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd_pos.ne')
  have hd_fwd : (d_equiv : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d :=
    ContinuousLinearMap.ext fun x ↦ by simp [d_equiv, ContinuousLinearEquiv.unitsEquivAut]
  have hd_bwd : (d_equiv.symm : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d⁻¹ :=
    ContinuousLinearMap.ext fun x ↦ by simp [d_equiv, ContinuousLinearEquiv.unitsEquivAut]
  have hτ_fderiv : HasFDerivWithinAt τ (d_equiv : ℝ →L[ℝ] ℝ) (Set.Ici t₀) (σ s) := by
    rw [hd_fwd]
    exact (hτ_deriv (σ s) hσs_ge).hasFDerivWithinAt
  have hσ_tendsto : Tendsto σ (𝓝[Set.Icc (τ t₀) (τ T)] s) (𝓝[Set.Ici t₀] (σ s)) :=
    (hσ_cont s hs).tendsto_nhdsWithin fun x hx ↦ (h_maps hx).1
  have hfg : ∀ᶠ x in 𝓝[Set.Icc (τ t₀) (τ T)] s, τ (σ x) = x :=
    eventually_mem_nhdsWithin.mono fun x hx ↦ h_right x hx
  have hσ_fderiv := HasFDerivWithinAt.of_local_left_inverse hσ_tendsto hτ_fderiv hs hfg
  rw [hd_bwd] at hσ_fderiv
  simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    one_mul] using hσ_fderiv.hasDerivWithinAt

private lemma closedLoop_tau_openLoop_lower_bound {t₀ q : ℝ} {lam τ : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hq : 0 < q) (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hlam1 : ∀ t ≥ t₀, lam t = 1) :
    ∃ C₁ > 0, ∀ t ≥ t₀, C₁ * (t - t₀) ^ q ≤ τ t := by
  refine ⟨1 / q ^ q, one_div_pos.mpr (Real.rpow_pos_of_pos hq q), fun t ht ↦ ?_⟩
  rw [hτ_cl.apply_eq ht]
  have hint_eq : ∫ r in t₀..t, (lam r) ^ (1 / q) = t - t₀ := by
    have hcongr : ∫ r in t₀..t, (lam r) ^ (1 / q) = ∫ _ in t₀..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le ht] at hr
      rw [hlam1 r hr.1, Real.one_rpow]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hint_eq, add_sub_cancel]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sub_nonneg.mpr ht) (by linarith) hq.le)
    (one_div_pos.mpr (Real.rpow_pos_of_pos hq q)).le

private lemma closedLoop_tau_div_deriv {τ_val lam_val q : ℝ}
    (hτ : 0 < τ_val) (hlam : 0 < lam_val) (hq : 0 < q) :
    τ_val / (τ_val ^ ((q - 1) / q) * lam_val ^ (1 / q)) =
      τ_val ^ (1 / q) * lam_val ^ (-(1 / q)) := by
  rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hτ.le, ← Real.rpow_neg hlam.le, ← mul_assoc]
  nth_rw 1 [(Real.rpow_one τ_val).symm]
  rw [← Real.rpow_add hτ, show (1 : ℝ) + -((q - 1) / q) = 1 / q by field_simp [hq.ne']; ring]

private lemma closedLoop_lam_rpow_of_lt {lam_val x p q : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hlam : 0 < lam_val) (hx_nn : 0 ≤ x)
    (heq : lam_val ^ p * x ^ (p - 1) = 1) :
    0 < x ∧ lam_val ^ (1 / q) = x ^ (-((p - 1) / (p * q))) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, Real.zero_rpow hp1_pos.ne', mul_zero] at heq
    exact zero_ne_one heq
  have hx_pos : 0 < x := lt_of_le_of_ne hx_nn hx_ne.symm
  refine ⟨hx_pos, ?_⟩
  have h1 : lam_val ^ p = (x ^ (p - 1))⁻¹ := eq_inv_of_mul_eq_one_left heq
  rw [← Real.rpow_neg hx_pos.le] at h1
  have h2 := congrArg (fun u ↦ u ^ (1 / (p * q))) h1
  rw [← Real.rpow_mul hlam.le, ← Real.rpow_mul hx_pos.le,
    show p * (1 / (p * q)) = 1 / q by field_simp [hp_pos.ne', hq.ne'],
    show -(p - 1) * (1 / (p * q)) = -((p - 1) / (p * q)) by ring] at h2
  exact h2

private lemma closedLoop_lam_inv_rpow_mul_sq {lam_val x p q : ℝ}
    (hp : 1 ≤ p) (hq : 0 < q) (hlam : 0 < lam_val) (hx_nn : 0 ≤ x)
    (heq : lam_val ^ p * x ^ (p - 1) = 1) :
    lam_val ^ (-(1 / q)) * x ^ 2 = x ^ (2 + (p - 1) / (p * q)) := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · have hlam1 : lam_val = 1 := by
      simpa only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] using heq
    rw [hlam1, Real.one_rpow, one_mul,
      show (2 + (1 - 1) / (1 * q)) = (2 : ℝ) by ring, Real.rpow_two]
  obtain ⟨hx_pos, hlam_q⟩ := closedLoop_lam_rpow_of_lt hp_gt hq hlam hx_nn heq
  have hlam_inv : lam_val ^ (-(1 / q)) = x ^ ((p - 1) / (p * q)) := by
    rw [Real.rpow_neg hlam.le, hlam_q, ← Real.rpow_neg hx_pos.le, neg_neg]
  rw [hlam_inv, ← Real.rpow_two x, ← Real.rpow_add hx_pos, add_comm]

private lemma closedLoop_lam_rpow_mul_sq {lam_val x p q : ℝ}
    (hp : 1 ≤ p) (hq : 0 < q) (hlam : 0 < lam_val) (hx_nn : 0 ≤ x)
    (heq : lam_val ^ p * x ^ (p - 1) = 1) :
    lam_val ^ (1 / q) * x ^ 2 = x ^ (2 - (p - 1) / (p * q)) := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · have hlam1 : lam_val = 1 := by
      simpa only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] using heq
    rw [hlam1, Real.one_rpow, one_mul,
      show (2 - (1 - 1) / (1 * q)) = (2 : ℝ) by ring, Real.rpow_two]
  obtain ⟨hx_pos, hlam_q⟩ := closedLoop_lam_rpow_of_lt hp_gt hq hlam hx_nn heq
  rw [hlam_q, ← Real.rpow_two x, ← Real.rpow_add hx_pos, add_comm, ← sub_eq_add_neg]

private lemma tendsto_tau_atTop_of_lower_bound {t₀ α C₁ : ℝ} {τ : ℝ → ℝ}
    (hα : 0 < α) (hC₁ : 0 < C₁) (hle : ∀ t ≥ t₀, C₁ * (t - t₀) ^ α ≤ τ t) :
    Tendsto τ atTop atTop := by
  have hsub : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  have hrpow : Tendsto (fun t : ℝ ↦ C₁ * (t - t₀) ^ α) atTop atTop :=
    Tendsto.const_mul_atTop hC₁ ((tendsto_rpow_atTop hα).comp hsub)
  refine tendsto_atTop_mono' atTop ?_ hrpow
  filter_upwards [Filter.Ici_mem_atTop t₀] with t ht
  exact hle t ht

private lemma rpow_lower_bound_eventually {t₀ α β C₁ : ℝ} {τ : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hα : 0 < α) (hβ : 0 ≤ β) (hC₁ : 0 < C₁)
    (hle : ∀ t ≥ t₀, C₁ * (t - t₀) ^ α ≤ τ t) :
    ∀ t ≥ 2 * t₀, (C₁ / (2 : ℝ) ^ α) ^ β * t ^ (α * β) ≤ (τ t) ^ β := by
  intro t ht
  have ht_ge : t₀ ≤ t := by linarith
  have ht2_pos : 0 < t / 2 := by linarith
  have ht_pos : 0 < t := by linarith
  have ht2_le : t / 2 ≤ t - t₀ := by linarith
  have h1 : (t / 2) ^ α ≤ (t - t₀) ^ α := Real.rpow_le_rpow ht2_pos.le ht2_le hα.le
  have h2 : (C₁ / (2 : ℝ) ^ α) * t ^ α ≤ C₁ * (t - t₀) ^ α := by
    have hdiv : (t / 2) ^ α = t ^ α / (2 : ℝ) ^ α :=
      Real.div_rpow ht_pos.le (by positivity : (0 : ℝ) ≤ 2) α
    rw [hdiv] at h1
    calc (C₁ / (2 : ℝ) ^ α) * t ^ α = C₁ * (t ^ α / (2 : ℝ) ^ α) := by ring
      _ ≤ C₁ * (t - t₀) ^ α := mul_le_mul_of_nonneg_left h1 hC₁.le
  have hbase : (C₁ / (2 : ℝ) ^ α) * t ^ α ≤ τ t := h2.trans (hle t ht_ge)
  have hcoef_nn : 0 ≤ C₁ / (2 : ℝ) ^ α := div_nonneg hC₁.le (Real.rpow_nonneg (by positivity) _)
  have hpow := Real.rpow_le_rpow (mul_nonneg hcoef_nn (Real.rpow_nonneg ht_pos.le _)) hbase hβ
  rw [Real.mul_rpow hcoef_nn (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le] at hpow
  exact hpow

private lemma isBigO_inv_rpow_of_lower_bound {t₀ α C₁ : ℝ} {τ : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hα : 0 < α) (hC₁ : 0 < C₁)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t) (hle : ∀ t ≥ t₀, C₁ * (t - t₀) ^ α ≤ τ t) :
    (fun t ↦ (τ t)⁻¹) =O[atTop] (fun t ↦ t ^ (-α)) := by
  set c : ℝ := C₁ / (2 : ℝ) ^ α
  have hc_pos : 0 < c := div_pos hC₁ (Real.rpow_pos_of_pos (by norm_num) α)
  refine IsBigO.of_bound c⁻¹ ?_
  filter_upwards [Filter.Ici_mem_atTop (2 * t₀)] with t ht
  have ht2 : 2 * t₀ ≤ t := ht
  have ht_ge : t₀ ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have hlow : c * t ^ α ≤ τ t := by
    have h := rpow_lower_bound_eventually ht₀ hα zero_le_one hC₁ hle t ht2
    simpa only [Real.rpow_one, mul_one] using h
  have hτ_pos_t : 0 < τ t := hτ_pos t ht_ge
  have hinv : (τ t)⁻¹ ≤ (c * t ^ α)⁻¹ := (inv_le_inv₀ hτ_pos_t (by positivity)).mpr hlow
  have hnorm_lhs : ‖(τ t)⁻¹‖ = (τ t)⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos_t.le)
  have hnorm_rhs : ‖t ^ (-α)‖ = (t ^ α)⁻¹ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), Real.rpow_neg ht_pos.le]
  rw [hnorm_lhs, hnorm_rhs, ← mul_inv]
  exact hinv

end Helpers

/-! ### Rescaled continuous steepest descent predicate and API -/

section RescaledSteepestDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Solution trajectory $y : [t_0, +\infty) \to H$ of the time-rescaled continuous steepest
descent equation $\dot{y}(t) + \dot{\tau}(t) \nabla f(y(t)) = 0$ on $[t_0, +\infty)$. -/
def IsRescaledSteepestDescent (f : H → ℝ) (τ' : ℝ → ℝ) (t₀ : ℝ) (y : ℝ → H) : Prop :=
  ∀ t ≥ t₀, HasDerivWithinAt y (-(τ' t • gradient f (y t))) (Set.Ici t₀) t

/-- Definitional unfolding of `IsRescaledSteepestDescent`. -/
theorem isRescaledSteepestDescent_def (f : H → ℝ) (τ' : ℝ → ℝ) (t₀ : ℝ) (y : ℝ → H) :
    IsRescaledSteepestDescent f τ' t₀ y =
      ∀ t ≥ t₀, HasDerivWithinAt y (-(τ' t • gradient f (y t))) (Set.Ici t₀) t := by
  rfl

/-- Characterization of `IsRescaledSteepestDescent`. -/
@[simp, grind =]
theorem isRescaledSteepestDescent_iff {f : H → ℝ} {τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H} :
    IsRescaledSteepestDescent f τ' t₀ y ↔
      ∀ t ≥ t₀, HasDerivWithinAt y (-(τ' t • gradient f (y t))) (Set.Ici t₀) t :=
  Iff.rfl

/-- Derivative within $[t_0, +\infty)$ along a rescaled steepest descent trajectory. -/
theorem IsRescaledSteepestDescent.hasDerivWithinAt {f : H → ℝ} {τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H}
    (hy : IsRescaledSteepestDescent f τ' t₀ y) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt y (-(τ' t • gradient f (y t))) (Set.Ici t₀) t :=
  hy t ht

/-- Two-sided derivative at interior times $t > t_0$ along a rescaled steepest descent
trajectory. -/
theorem IsRescaledSteepestDescent.hasDerivAt {f : H → ℝ} {τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H}
    (hy : IsRescaledSteepestDescent f τ' t₀ y) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt y (-(τ' t • gradient f (y t))) t :=
  (hy t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Formula for `derivWithin` on $[t_0, +\infty)$ along a rescaled steepest descent trajectory. -/
theorem IsRescaledSteepestDescent.derivWithin_eq {f : H → ℝ} {τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H}
    (hy : IsRescaledSteepestDescent f τ' t₀ y) {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin y (Set.Ici t₀) t = -(τ' t • gradient f (y t)) :=
  (hy t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- Formula for `deriv` at interior times $t > t_0$ along a rescaled steepest descent trajectory. -/
theorem IsRescaledSteepestDescent.deriv_eq {f : H → ℝ} {τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H}
    (hy : IsRescaledSteepestDescent f τ' t₀ y) {t : ℝ} (ht : t₀ < t) :
    deriv y t = -(τ' t • gradient f (y t)) :=
  (hy.hasDerivAt ht).deriv

/-- Every rescaled steepest descent trajectory is continuous on $[t_0, +\infty)$. -/
theorem IsRescaledSteepestDescent.continuousOn {f : H → ℝ} {τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H}
    (hy : IsRescaledSteepestDescent f τ' t₀ y) :
    ContinuousOn y (Set.Ici t₀) :=
  fun t ht ↦ (hy t ht).continuousWithinAt

/-- Under an admissible objective $f$ and continuous time-scale derivative $\dot{\tau}$, every
rescaled steepest descent trajectory is of class $C^1$ on $[t_0, +\infty)$. -/
theorem IsRescaledSteepestDescent.contDiffOn {f : H → ℝ} {τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H}
    (hy : IsRescaledSteepestDescent f τ' t₀ y) (hf : IsAdmissibleObjective f)
    (hτ' : ContinuousOn τ' (Set.Ici t₀)) :
    ContDiffOn ℝ 1 y (Set.Ici t₀) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)]
  refine ⟨fun t ht ↦ (hy t ht).differentiableWithinAt, ?_⟩
  have hcont : ContinuousOn (fun t ↦ -(τ' t • gradient f (y t))) (Set.Ici t₀) :=
    (hτ'.smul (hf.continuous_gradient.comp_continuousOn hy.continuousOn)).neg
  exact hcont.congr fun t ht ↦ hy.derivWithin_eq ht

/-- Intended-domain witness for `IsRescaledSteepestDescent`: $y(t) = e^{-\tau(t)} y_0$ solves the
rescaled continuous steepest descent equation for $f(x) = \frac{1}{2}\|x\|^2$ on $[t_0, +\infty)$
whenever $\tau$ has derivative $\dot{\tau}$ within $[t_0, +\infty)$. -/
theorem isRescaledSteepestDescent_half_norm_sq_exp {τ τ' : ℝ → ℝ} (t₀ : ℝ) (y₀ : H)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t) :
    IsRescaledSteepestDescent (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) τ' t₀
      (fun t ↦ Real.exp (-(τ t)) • y₀) := by
  intro t ht
  rw [gradient_half_norm_sq, id_eq]
  have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-(τ u)))
      (Real.exp (-(τ t)) * (-τ' t)) (Set.Ici t₀) t :=
    (hτ_deriv t ht).neg.exp
  have hsmul : HasDerivWithinAt (fun u ↦ Real.exp (-(τ u)) • y₀)
      ((Real.exp (-(τ t)) * (-τ' t)) • y₀) (Set.Ici t₀) t :=
    hexp.smul_const y₀
  convert hsmul using 1
  rw [← neg_smul, smul_smul]
  ring_nf

end RescaledSteepestDescent

/-! ### Direct energy integral bounds and gradient monotonicity -/

section DirectEnergyBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Finite-horizon gradient energy bound for rescaled steepest descent, established directly from
the Lyapunov functional $W(t) = \tau(t)(f(y(t)) - \inf_H f) + \frac{1}{2}\|y(t) - x^*\|^2$
without assuming $\tau(t) \to +\infty$. -/
theorem rescaledSteepestDescent_integral_grad_le {f : H → ℝ} {τ τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H}
    (hf : IsAdmissibleObjective f)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t) (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hy : IsRescaledSteepestDescent f τ' t₀ y) :
    ∃ C₀ > 0, ∀ t ≥ t₀, ∫ r in t₀..t, τ r * τ' r * ‖gradient f (y r)‖ ^ 2 ≤ C₀ := by
  obtain ⟨xStar, hxStar⟩ := hf.minimizers_nonempty
  set W : ℝ → ℝ := fun t ↦ τ t * (f (y t) - ⨅ x, f x) + (1 / 2 : ℝ) * ‖y t - xStar‖ ^ 2
  have hW_nonneg : ∀ t ≥ t₀, 0 ≤ W t := fun t ht ↦ by
    have h1 := (hτ_pos t ht).le
    have h2 := hf.apply_sub_iInf_nonneg (y t)
    dsimp only [W]
    positivity
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  have hW_cont : ContinuousOn W (Set.Ici t₀) :=
    (hτ_cont.mul ((hf.continuous.comp_continuousOn hy.continuousOn).sub continuousOn_const)).add
      (continuousOn_const.mul ((hy.continuousOn.sub continuousOn_const).norm.pow 2))
  have hgrad_cont : ContinuousOn (fun r ↦ τ r * τ' r * ‖gradient f (y r)‖ ^ 2) (Set.Ici t₀) :=
    (hτ_cont.mul hτ'_cont).mul
      ((hf.continuous_gradient.comp_continuousOn hy.continuousOn).norm.pow 2)
  refine ⟨W t₀ + 1, by linarith [hW_nonneg t₀ le_rfl], fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · rw [intervalIntegral.integral_same]
    linarith [hW_nonneg t₀ le_rfl]
  have hW_deriv : ∀ u ∈ Set.Ioo t₀ t, HasDerivWithinAt W
      (τ' u * (f (y u) - ⨅ x, f x) +
        τ u * ⟪gradient f (y u), -(τ' u • gradient f (y u))⟫_ℝ +
        ⟪y u - xStar, -(τ' u • gradient f (y u))⟫_ℝ) (Set.Ioi u) u := by
    intro u hu
    have hu_gt : t₀ < u := hu.1
    have hτ_d : HasDerivAt τ (τ' u) u := (hτ_deriv u hu_gt.le).hasDerivAt (Ici_mem_nhds hu_gt)
    have hy_d : HasDerivAt y (-(τ' u • gradient f (y u))) u := hy.hasDerivAt hu_gt
    have hf_d : HasDerivAt (fun v ↦ f (y v) - ⨅ x, f x)
        ⟪gradient f (y u), -(τ' u • gradient f (y u))⟫_ℝ u := by
      have hd := (hf.hasGradientAt (y u)).hasFDerivAt.comp_hasDerivAt u hy_d
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hd.sub_const (⨅ x, f x)
    have hnorm_d : HasDerivAt (fun v ↦ (1 / 2 : ℝ) * ‖y v - xStar‖ ^ 2)
        ⟪y u - xStar, -(τ' u • gradient f (y u))⟫_ℝ u := by
      have hsq := (hy_d.sub_const xStar).norm_sq
      convert hsq.const_mul (1 / 2 : ℝ) using 1
      ring
    exact ((hτ_d.fun_mul hf_d).fun_add hnorm_d).hasDerivWithinAt
  have hW_le : ∀ u ∈ Set.Ioo t₀ t,
      τ' u * (f (y u) - ⨅ x, f x) +
        τ u * ⟪gradient f (y u), -(τ' u • gradient f (y u))⟫_ℝ +
        ⟪y u - xStar, -(τ' u • gradient f (y u))⟫_ℝ ≤
      -(τ u * τ' u * ‖gradient f (y u)‖ ^ 2) := by
    intro u hu
    have hu_ge : t₀ ≤ u := hu.1.le
    have h1 : ⟪gradient f (y u), -(τ' u • gradient f (y u))⟫_ℝ =
        -(τ' u * ‖gradient f (y u)‖ ^ 2) := by
      rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hsub := hf.subgradient_ineq (y u) xStar
    have hmin : f xStar = ⨅ x, f x := hf.isMinOn_iff_eq_iInf.mp hxStar
    have hinner : ⟪y u - xStar, -(τ' u • gradient f (y u))⟫_ℝ =
        τ' u * ⟪gradient f (y u), xStar - y u⟫_ℝ := by
      rw [inner_neg_right, inner_smul_right, real_inner_comm, ← mul_neg, ← inner_neg_right,
        neg_sub]
    have hineq : ⟪gradient f (y u), xStar - y u⟫_ℝ ≤ -(f (y u) - ⨅ x, f x) := by linarith
    have h2 : ⟪y u - xStar, -(τ' u • gradient f (y u))⟫_ℝ ≤ -(τ' u * (f (y u) - ⨅ x, f x)) := by
      rw [hinner]
      have hmul := mul_le_mul_of_nonneg_left hineq (hτ'_pos u hu_ge).le
      linarith
    rw [h1]
    nlinarith [mul_nonneg (hτ_pos u hu_ge).le
      (mul_nonneg (hτ'_pos u hu_ge).le (sq_nonneg ‖gradient f (y u)‖))]
  have hphi_Icc : IntegrableOn (fun r ↦ -(τ r * τ' r * ‖gradient f (y r)‖ ^ 2)) (Set.Icc t₀ t) :=
    ((hgrad_cont.neg).mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht_gt.le
    (hW_cont.mono Set.Icc_subset_Ici_self) hW_deriv hphi_Icc hW_le
  rw [intervalIntegral.integral_neg] at hftc
  have hWT_nn : 0 ≤ W t := hW_nonneg t ht
  linarith

/-- Finite-horizon velocity energy bound for rescaled steepest descent, without assuming
$\tau(t) \to +\infty$. -/
theorem rescaledSteepestDescent_integral_vel_le {f : H → ℝ} {τ τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H}
    (hf : IsAdmissibleObjective f)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t) (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hy : IsRescaledSteepestDescent f τ' t₀ y) :
    ∃ C₀ > 0, ∀ t ≥ t₀,
      ∫ r in t₀..t, (τ r / τ' r) * ‖derivWithin y (Set.Ici t₀) r‖ ^ 2 ≤ C₀ := by
  obtain ⟨C₀, hC₀, hgrad⟩ :=
    rescaledSteepestDescent_integral_grad_le hf hτ_pos hτ'_pos hτ_deriv hτ'_cont hy
  refine ⟨C₀, hC₀, fun t ht ↦ ?_⟩
  have hcongr :
      ∫ r in t₀..t, (τ r / τ' r) * ‖derivWithin y (Set.Ici t₀) r‖ ^ 2 =
        ∫ r in t₀..t, τ r * τ' r * ‖gradient f (y r)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le ht] at hr
    rw [hy.derivWithin_eq hr.1, norm_neg, norm_smul, Real.norm_of_nonneg (hτ'_pos r hr.1).le,
      mul_pow]
    have hτ'ne : τ' r ≠ 0 := (hτ'_pos r hr.1).ne'
    field_simp [hτ'ne]
  rw [hcongr]
  exact hgrad t ht

/-- Global weighted square-integrability of the gradient along a rescaled steepest descent
trajectory, without assuming $\tau(t) \to +\infty$. -/
theorem rescaledSteepestDescent_integrableOn_grad {f : H → ℝ} {τ τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H}
    (hf : IsAdmissibleObjective f)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t) (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hy : IsRescaledSteepestDescent f τ' t₀ y) :
    IntegrableOn (fun t ↦ τ t * τ' t * ‖gradient f (y t)‖ ^ 2) (Set.Ici t₀) := by
  obtain ⟨C₀, _, hgrad⟩ :=
    rescaledSteepestDescent_integral_grad_le hf hτ_pos hτ'_pos hτ_deriv hτ'_cont hy
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  have hcont : ContinuousOn (fun t ↦ τ t * τ' t * ‖gradient f (y t)‖ ^ 2) (Set.Ici t₀) :=
    (hτ_cont.mul hτ'_cont).mul
      ((hf.continuous_gradient.comp_continuousOn hy.continuousOn).norm.pow 2)
  exact integrableOn_Ici_of_nonneg_of_intervalIntegral_le hcont
    (fun t ht ↦ mul_nonneg (mul_nonneg (hτ_pos t ht).le (hτ'_pos t ht).le) (sq_nonneg _)) hgrad

/-- Global weighted square-integrability of the velocity along a rescaled steepest descent
trajectory, without assuming $\tau(t) \to +\infty$. -/
theorem rescaledSteepestDescent_integrableOn_vel {f : H → ℝ} {τ τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H}
    (hf : IsAdmissibleObjective f)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t) (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hy : IsRescaledSteepestDescent f τ' t₀ y) :
    IntegrableOn (fun t ↦ (τ t / τ' t) * ‖derivWithin y (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₀) := by
  have hgrad := rescaledSteepestDescent_integrableOn_grad hf hτ_pos hτ'_pos hτ_deriv hτ'_cont hy
  refine hgrad.congr_fun (fun t ht ↦ ?_) measurableSet_Ici
  rw [hy.derivWithin_eq ht, norm_neg, norm_smul, Real.norm_of_nonneg (hτ'_pos t ht).le, mul_pow]
  have hτ'ne : τ' t ≠ 0 := (hτ'_pos t ht).ne'
  field_simp [hτ'ne]

/-- Nonincreasing gradient norm along a rescaled steepest descent trajectory, proved directly via
local time-rescaling on bounded intervals without assuming $\tau(t) \to +\infty$. -/
theorem rescaledSteepestDescent_antitoneOn_norm_gradient {f : H → ℝ} {τ τ' : ℝ → ℝ} {t₀ : ℝ}
    {y : ℝ → H} (hf : IsAdmissibleObjective f)
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hy : IsRescaledSteepestDescent f τ' t₀ y) :
    AntitoneOn (fun t ↦ ‖gradient f (y t)‖) (Set.Ici t₀) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  have ht₁_ge : t₀ ≤ t₁ := ht₁
  have ht₂_ge : t₀ ≤ t₂ := ht₂
  set T : ℝ := t₂ + 1
  have htT : t₀ < T := by linarith
  have hτ_mono : StrictMonoOn τ (Set.Ici t₀) :=
    strictMonoOn_of_hasDerivWithinAt_Ici_pos hτ'_pos hτ_deriv
  set s₀ : ℝ := τ t₀
  set S : ℝ := τ T
  set s₁ : ℝ := τ t₁
  set s₂ : ℝ := τ t₂
  have hs₀_le_s₁ : s₀ ≤ s₁ := hτ_mono.monotoneOn le_rfl ht₁ ht₁_ge
  have hs₁_lt_s₂ : s₁ < s₂ := hτ_mono ht₁ ht₂ hlt
  have hs₂_lt_S : s₂ < S :=
    hτ_mono ht₂ (show t₀ ≤ T by dsimp [T]; linarith) (show t₂ < T by dsimp [T]; linarith)
  obtain ⟨hσ_maps, hσ_left, hσ_right, hσ_cont, hσ_deriv⟩ :=
    local_inverse_Icc htT hτ'_pos hτ_deriv
  set σ : ℝ → ℝ := Function.invFunOn τ (Set.Icc t₀ T)
  set z : ℝ → H := fun s ↦ y (σ s)
  have hz_deriv : ∀ s ∈ Set.Icc s₀ S, HasDerivWithinAt z (-gradient f (z s)) (Set.Icc s₀ S) s := by
    intro s hs
    have hσs_mem : σ s ∈ Set.Icc t₀ T := hσ_maps hs
    have hy_d := (hy (σ s) hσs_mem.1).mono (Set.Icc_subset_Ici_self : Set.Icc t₀ T ⊆ Set.Ici t₀)
    have hcomp : HasDerivWithinAt z ((τ' (σ s))⁻¹ • -(τ' (σ s) • gradient f (y (σ s))))
        (Set.Icc s₀ S) s := hy_d.scomp s (hσ_deriv s hs) hσ_maps
    have hτ'ne : τ' (σ s) ≠ 0 := (hτ'_pos (σ s) hσs_mem.1).ne'
    rwa [smul_neg, smul_smul, inv_mul_cancel₀ hτ'ne, one_smul] at hcomp
  have hz_cont : ContinuousOn z (Set.Icc s₀ S) := fun s hs ↦ (hz_deriv s hs).continuousWithinAt
  have hdiff_le : ∀ h : ℝ, 0 < h → h < S - s₂ →
      ‖z (s₂ + h) - z s₂‖ ^ 2 ≤ ‖z (s₁ + h) - z s₁‖ ^ 2 := by
    intro h hh hhS
    let w : ℝ → H := fun s ↦ z (s + h) - z s
    have hIcc_s : Set.Icc s₁ s₂ ⊆ Set.Icc s₀ S :=
      Set.Icc_subset_Icc hs₀_le_s₁ hs₂_lt_S.le
    have hIcc_sh : MapsTo (fun s ↦ s + h) (Set.Icc s₁ s₂) (Set.Icc s₀ S) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hw_cont : ContinuousOn w (Set.Icc s₁ s₂) :=
      (hz_cont.comp (continuous_id.add continuous_const).continuousOn hIcc_sh).sub
        (hz_cont.mono hIcc_s)
    have hw_norm_deriv : ∀ s ∈ interior (Set.Icc s₁ s₂),
        HasDerivWithinAt (fun u ↦ ‖w u‖ ^ 2)
          (2 * ⟪w s, -(gradient f (z (s + h)) - gradient f (z s))⟫_ℝ)
          (interior (Set.Icc s₁ s₂)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hs_in : s ∈ Set.Ioo s₀ S := ⟨lt_of_le_of_lt hs₀_le_s₁ hs.1, lt_trans hs.2 hs₂_lt_S⟩
      have hsh_in : s + h ∈ Set.Ioo s₀ S := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hz_s : HasDerivAt z (-gradient f (z s)) s :=
        (hz_deriv s (Set.Ioo_subset_Icc_self hs_in)).hasDerivAt
          (Icc_mem_nhds hs_in.1 hs_in.2)
      have hz_sh : HasDerivAt (fun u ↦ z (u + h)) (-gradient f (z (s + h))) s := by
        have h1 := (hz_deriv (s + h) (Set.Ioo_subset_Icc_self hsh_in)).hasDerivAt
          (Icc_mem_nhds hsh_in.1 hsh_in.2)
        have h2 : HasDerivAt (fun u : ℝ ↦ u + h) 1 s := (hasDerivAt_id s).add_const h
        simpa only [Function.comp_def, one_smul] using h1.scomp s h2
      have hw_d : HasDerivAt w (-(gradient f (z (s + h)) - gradient f (z s))) s := by
        convert hz_sh.sub hz_s using 1
        abel
      exact hw_d.norm_sq.hasDerivWithinAt
    have hanti_w : AntitoneOn (fun u ↦ ‖w u‖ ^ 2) (Set.Icc s₁ s₂) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₁ s₂)
        (hw_cont.norm.pow 2) hw_norm_deriv fun s _ ↦ ?_
      have hmono := hf.monotone_gradient (z (s + h)) (z s)
      have heq : 2 * ⟪w s, -(gradient f (z (s + h)) - gradient f (z s))⟫_ℝ =
          -2 * ⟪gradient f (z (s + h)) - gradient f (z s), z (s + h) - z s⟫_ℝ := by
        rw [inner_neg_right, real_inner_comm]
        ring
      rw [heq]
      linarith
    exact hanti_w (Set.left_mem_Icc.mpr hs₁_lt_s₂.le) (Set.right_mem_Icc.mpr hs₁_lt_s₂.le)
      hs₁_lt_s₂.le
  have htend : ∀ s ∈ Set.Ico s₀ S,
      Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (z (s + h) - z s)‖) (𝓝[>] 0) (𝓝 ‖gradient f (z s)‖) := by
    intro s hs
    have hslope : Tendsto (slope z s) (𝓝[Set.Icc s₀ S \ {s}] s) (𝓝 (-gradient f (z s))) :=
      hasDerivWithinAt_iff_tendsto_slope.mp (hz_deriv s (Set.Ico_subset_Icc_self hs))
    have hshift : Tendsto (fun h : ℝ ↦ s + h) (𝓝[>] 0) (𝓝[Set.Icc s₀ S \ {s}] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [add_zero] using ((continuous_const_add s).tendsto 0).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2)] with h hh
        have hh1 : 0 < h := hh.1
        have hh2 : h < S - s := hh.2
        exact ⟨⟨by linarith [hs.1], by linarith⟩, (by linarith : s < s + h).ne'⟩
    have hcomp : Tendsto (fun h : ℝ ↦ h⁻¹ • (z (s + h) - z s)) (𝓝[>] 0)
        (𝓝 (-gradient f (z s))) := by
      refine (hslope.comp hshift).congr fun h ↦ ?_
      simp only [Function.comp_def, slope_def_module, add_sub_cancel_left]
    simpa only [Function.comp_def, norm_neg] using continuous_norm.continuousAt.tendsto.comp hcomp
  have hle_z : ‖gradient f (z s₂)‖ ≤ ‖gradient f (z s₁)‖ := by
    refine le_of_tendsto_of_tendsto
      (htend s₂ ⟨hs₀_le_s₁.trans hs₁_lt_s₂.le, hs₂_lt_S⟩)
      (htend s₁ ⟨hs₀_le_s₁, hs₁_lt_s₂.trans hs₂_lt_S⟩) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs₂_lt_S)] with h hh
    have hsq := hdiff_le h hh.1 hh.2
    have hmul : ‖h⁻¹ • (z (s₂ + h) - z s₂)‖ ^ 2 ≤ ‖h⁻¹ • (z (s₁ + h) - z s₁)‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.1.le), mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    nlinarith [norm_nonneg (h⁻¹ • (z (s₂ + h) - z s₂)), norm_nonneg (h⁻¹ • (z (s₁ + h) - z s₁))]
  have hz_s₁ : z s₁ = y t₁ := by
    dsimp [z, s₁]
    rw [hσ_left t₁ ⟨ht₁_ge, hlt.le.trans (by dsimp [T]; linarith)⟩]
  have hz_s₂ : z s₂ = y t₂ := by
    dsimp [z, s₂]
    rw [hσ_left t₂ ⟨ht₂_ge, by dsimp [T]; linarith⟩]
  simpa only [hz_s₁, hz_s₂] using hle_z

/-- Uniform bound on $\tau(t) \|\nabla f(y(t))\|$ along a rescaled steepest descent trajectory,
without assuming $\tau(t) \to +\infty$. -/
theorem rescaledSteepestDescent_tau_mul_norm_gradient_bdd {f : H → ℝ} {τ τ' : ℝ → ℝ} {t₀ : ℝ}
    {y : ℝ → H} (hf : IsAdmissibleObjective f)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t) (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hy : IsRescaledSteepestDescent f τ' t₀ y) :
    ∃ M > 0, ∀ t ≥ t₀, τ t * ‖gradient f (y t)‖ ≤ M := by
  obtain ⟨C₀, hC₀_pos, hgrad_le⟩ :=
    rescaledSteepestDescent_integral_grad_le hf hτ_pos hτ'_pos hτ_deriv hτ'_cont hy
  have hanti :=
    rescaledSteepestDescent_antitoneOn_norm_gradient hf hτ'_pos hτ_deriv hy
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  set M₀ : ℝ := 2 * τ t₀ * ‖gradient f (y t₀)‖
  set M : ℝ := max (max M₀ (Real.sqrt ((8 / 3 : ℝ) * C₀))) 1
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt (τ t) (2 * τ t₀) with hsmall | hlarge
  · have hnorm_le : ‖gradient f (y t)‖ ≤ ‖gradient f (y t₀)‖ := hanti le_rfl ht ht
    have hmul : τ t * ‖gradient f (y t)‖ ≤ M₀ :=
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hnorm_le (by linarith [hτ_pos t₀ le_rfl]))
    exact hmul.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hmem : (1 / 2 : ℝ) * τ t ∈ Set.Icc (τ t₀) (τ t) :=
    ⟨by linarith [hτ_pos t₀ le_rfl], by linarith [hτ_pos t ht]⟩
  obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc ht (hτ_cont.mono Set.Icc_subset_Ici_self) hmem
  have hcont_g : ContinuousOn (fun r ↦ τ r * τ' r * ‖gradient f (y r)‖ ^ 2) (Set.Ici t₀) :=
    (hτ_cont.mul hτ'_cont).mul
      ((hf.continuous_gradient.comp_continuousOn hy.continuousOn).norm.pow 2)
  have hint_sub : ∫ r in u..t, τ r * τ' r * ‖gradient f (y r)‖ ^ 2 ≤ C₀ := by
    have h1 := (hcont_g.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hu.1
    have h2 := (hcont_g.mono (Set.Icc_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr hu.1))).intervalIntegrable_of_Icc (μ := volume) hu.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hnn1 : 0 ≤ ∫ r in t₀..u, τ r * τ' r * ‖gradient f (y r)‖ ^ 2 :=
      intervalIntegral.integral_nonneg hu.1 fun r hr ↦
        mul_nonneg (mul_nonneg (hτ_pos r hr.1).le (hτ'_pos r hr.1).le) (sq_nonneg _)
    linarith [hgrad_le t ht]
  have hmono_int : ∫ r in u..t, τ r * τ' r * ‖gradient f (y t)‖ ^ 2 ≤
      ∫ r in u..t, τ r * τ' r * ‖gradient f (y r)‖ ^ 2 := by
    have hsub2 : Set.Icc u t ⊆ Set.Ici t₀ :=
      Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hu.1)
    refine intervalIntegral.integral_mono_on hu.2
      (((hτ_cont.mul hτ'_cont).mono hsub2).mul continuousOn_const |>.intervalIntegrable_of_Icc hu.2)
      ((hcont_g.mono hsub2).intervalIntegrable_of_Icc hu.2) fun r hr ↦ ?_
    have hr_ge : t₀ ≤ r := hu.1.trans hr.1
    have hsq : ‖gradient f (y t)‖ ^ 2 ≤ ‖gradient f (y r)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hanti hr_ge ht hr.2) 2
    exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (hτ_pos r hr_ge).le (hτ'_pos r hr_ge).le)
  have hftc : ∫ r in u..t, τ r * τ' r = (3 / 8 : ℝ) * (τ t) ^ 2 := by
    have hderiv : ∀ r ∈ Set.Ioo u t,
        HasDerivWithinAt (fun v ↦ (1 / 2 : ℝ) * (τ v) ^ 2) (τ r * τ' r) (Set.Ioi r) r := by
      intro r hr
      have hr_gt : t₀ < r := lt_of_le_of_lt hu.1 hr.1
      have hτ_r := (hτ_deriv r hr_gt.le).hasDerivAt (Ici_mem_nhds hr_gt)
      convert ((hτ_r.pow 2).const_mul (1 / 2 : ℝ)).hasDerivWithinAt using 1
      ring
    have hcont_ττ' : ContinuousOn (fun r ↦ τ r * τ' r) (Set.Icc u t) :=
      (hτ_cont.mul hτ'_cont).mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hu.1))
    have hcont_sq : ContinuousOn (fun v ↦ (1 / 2 : ℝ) * (τ v) ^ 2) (Set.Icc u t) :=
      continuousOn_const.mul ((hτ_cont.mono (Set.Icc_subset_Ici_self.trans
        (Set.Ici_subset_Ici.mpr hu.1))).pow 2)
    have h0 : ∫ r in u..t, τ r * τ' r = (1 / 2 : ℝ) * (τ t) ^ 2 - (1 / 2 : ℝ) * (τ u) ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.2 hcont_sq hderiv
        (hcont_ττ'.intervalIntegrable_of_Icc hu.2)
    rw [h0, hu_eq]
    ring
  have hsq_bound : (τ t * ‖gradient f (y t)‖) ^ 2 ≤ (8 / 3 : ℝ) * C₀ := by
    have hlhs : ∫ r in u..t, τ r * τ' r * ‖gradient f (y t)‖ ^ 2 =
        (3 / 8 : ℝ) * (τ t * ‖gradient f (y t)‖) ^ 2 := by
      rw [intervalIntegral.integral_mul_const, hftc]
      ring
    linarith
  have hsqrt_le : τ t * ‖gradient f (y t)‖ ≤ Real.sqrt ((8 / 3 : ℝ) * C₀) := by
    have h1 := Real.sqrt_le_sqrt hsq_bound
    rwa [Real.sqrt_sq (mul_nonneg (hτ_pos t ht).le (norm_nonneg _))] at h1
  exact hsqrt_le.trans ((le_max_right _ _).trans (le_max_left _ _))

end DirectEnergyBounds

/-! ### Time-rescaling equivalence and asymptotic transfer -/

section TimeRescalingEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Forward time-rescaling direction: if $z : [s_0, +\infty) \to H$ solves continuous steepest
descent and $\tau : [t_0, +\infty) \to [s_0, +\infty)$ has derivative $\dot{\tau}$ within
$[t_0, +\infty)$, then $y(t) = z(\tau(t))$ solves the rescaled steepest descent equation. -/
theorem isRescaledSteepestDescent_comp_of_isSteepestDescent {f : H → ℝ} {τ τ' : ℝ → ℝ}
    {t₀ s₀ : ℝ} {z : ℝ → H}
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ_ge : ∀ t ≥ t₀, s₀ ≤ τ t)
    (hz : IsSteepestDescent f s₀ z) :
    IsRescaledSteepestDescent f τ' t₀ (fun t ↦ z (τ t)) := by
  intro t ht
  have hz_d := hz.hasDerivWithinAt (hτ_ge t ht)
  have hcomp := hz_d.scomp t (hτ_deriv t ht) fun u hu ↦ hτ_ge u hu
  simpa only [Function.comp_def, smul_neg] using hcomp

/-- Time-rescaling equivalence between `IsRescaledSteepestDescent` and `IsSteepestDescent` when
$\tau(t) \to +\infty$: constructs the $C^1$ inverse reparametrization $\sigma = \tau^{-1}$ and the
unperturbed steepest descent trajectory $z(s) = y(\sigma(s))$. -/
theorem rescaledSteepestDescent_equiv_steepestDescent {f : H → ℝ} {τ τ' : ℝ → ℝ} {t₀ : ℝ}
    {y : ℝ → H} (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hτ_div : Tendsto τ atTop atTop)
    (hy : IsRescaledSteepestDescent f τ' t₀ y) :
    ∃ σ : ℝ → ℝ, ∃ z : ℝ → H,
      ContDiffOn ℝ 1 σ (Set.Ici (τ t₀)) ∧
        (∀ s ≥ τ t₀, t₀ ≤ σ s ∧ τ (σ s) = s) ∧
        (∀ t ≥ t₀, σ (τ t) = t) ∧
        IsSteepestDescent f (τ t₀) z ∧
        (∀ t ≥ t₀, y t = z (τ t)) ∧
        (∀ s ≥ τ t₀, z s = y (σ s)) := by
  classical
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  have hτ_mono : StrictMonoOn τ (Set.Ici t₀) :=
    strictMonoOn_of_hasDerivWithinAt_Ici_pos hτ'_pos hτ_deriv
  have h_img : τ '' Set.Ici t₀ = Set.Ici (τ t₀) :=
    hτ_cont.image_Ici_of_monotoneOn hτ_mono.monotoneOn hτ_div
  have h_bij : Set.BijOn τ (Set.Ici t₀) (Set.Ici (τ t₀)) :=
    ⟨fun t ht ↦ h_img ▸ Set.mem_image_of_mem τ ht, hτ_mono.injOn, h_img.ge⟩
  set σ : ℝ → ℝ := Function.invFunOn τ (Set.Ici t₀)
  have hσ_ge : ∀ s ≥ τ t₀, t₀ ≤ σ s := fun s hs ↦ h_bij.surjOn.mapsTo_invFunOn hs
  have hτσ : ∀ s ≥ τ t₀, τ (σ s) = s := fun s hs ↦ h_bij.surjOn.rightInvOn_invFunOn hs
  have hστ : ∀ t ≥ t₀, σ (τ t) = t := fun t ht ↦ h_bij.injOn.leftInvOn_invFunOn ht
  have hσ_deriv : ∀ s ≥ τ t₀, HasDerivWithinAt σ (τ' (σ s))⁻¹ (Set.Ici (τ t₀)) s := by
    intro s hs
    set T : ℝ := σ s + 1
    have htT : t₀ < T := by linarith [hσ_ge s hs]
    have hs_lt_τT : s < τ T := by
      have h1 : σ s < T := by dsimp [T]; linarith
      have h2 := hτ_mono (hσ_ge s hs) (show t₀ ≤ T by dsimp [T]; linarith [hσ_ge s hs]) h1
      rwa [hτσ s hs] at h2
    obtain ⟨hσT_maps, _, hσT_right, _, hσT_deriv⟩ := local_inverse_Icc htT hτ'_pos hτ_deriv
    set σT : ℝ → ℝ := Function.invFunOn τ (Set.Icc t₀ T)
    have heq_on : ∀ u ∈ Set.Icc (τ t₀) (τ T), σT u = σ u := fun u hu ↦
      h_bij.injOn (hσT_maps hu).1 (hσ_ge u hu.1) ((hσT_right u hu).trans (hτσ u hu.1).symm)
    have hnhds : Set.Icc (τ t₀) (τ T) ∈ 𝓝[Set.Ici (τ t₀)] s := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Iio (τ T), Iio_mem_nhds hs_lt_τT, ?_⟩
      rintro u ⟨hu1, hu2⟩
      exact ⟨hu2, le_of_lt hu1⟩
    have hd_T := hσT_deriv s ⟨hs, hs_lt_τT.le⟩
    have hd_σ := (hd_T.congr_of_eventuallyEq
      (eventually_of_mem self_mem_nhdsWithin fun u hu ↦ (heq_on u hu).symm)
      (heq_on s ⟨hs, hs_lt_τT.le⟩).symm).mono_of_mem_nhdsWithin hnhds
    rwa [heq_on s ⟨hs, hs_lt_τT.le⟩] at hd_σ
  have hσ_cont : ContinuousOn σ (Set.Ici (τ t₀)) := fun s hs ↦ (hσ_deriv s hs).continuousWithinAt
  have hσ_c1 : ContDiffOn ℝ 1 σ (Set.Ici (τ t₀)) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici (τ t₀))]
    refine ⟨fun s hs ↦ (hσ_deriv s hs).differentiableWithinAt, ?_⟩
    have hcont_inv : ContinuousOn (fun s ↦ (τ' (σ s))⁻¹) (Set.Ici (τ t₀)) :=
      (hτ'_cont.comp hσ_cont fun s hs ↦ hσ_ge s hs).inv₀ fun s hs ↦
        (hτ'_pos (σ s) (hσ_ge s hs)).ne'
    exact hcont_inv.congr fun s hs ↦ (hσ_deriv s hs).derivWithin (uniqueDiffOn_Ici (τ t₀) s hs)
  set z : ℝ → H := fun s ↦ y (σ s)
  have hz_sd : IsSteepestDescent f (τ t₀) z := by
    rw [isSteepestDescent_iff]
    intro s hs
    have hσs_ge : t₀ ≤ σ s := hσ_ge s hs
    have hcomp : HasDerivWithinAt z ((τ' (σ s))⁻¹ • -(τ' (σ s) • gradient f (y (σ s))))
        (Set.Ici (τ t₀)) s :=
      (hy (σ s) hσs_ge).scomp s (hσ_deriv s hs) fun u hu ↦ hσ_ge u hu
    have hτ'ne : τ' (σ s) ≠ 0 := (hτ'_pos (σ s) hσs_ge).ne'
    rwa [smul_neg, smul_smul, inv_mul_cancel₀ hτ'ne, one_smul] at hcomp
  refine ⟨σ, z, hσ_c1, fun s hs ↦ ⟨hσ_ge s hs, hτσ s hs⟩, hστ, hz_sd, fun t ht ↦ ?_,
    fun s _ ↦ rfl⟩
  dsimp [z]
  rw [hστ t ht]

/-- Specialization of `rescaledSteepestDescent_equiv_steepestDescent` to a closed-loop time
scale `IsClosedLoopTimeScale t₀ q lam τ` with $t_0 > 0$, $q > 0$, and $\tau(t) \to +\infty$. -/
theorem rescaledSteepestDescent_equiv_closedLoop {f : H → ℝ} {q t₀ : ℝ} {lam τ : ℝ → ℝ}
    {y : ℝ → H} (ht₀ : 0 < t₀) (hq : 0 < q)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ) (hτ_div : Tendsto τ atTop atTop)
    (hy : IsRescaledSteepestDescent f (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) t₀ y) :
    ∃ σ : ℝ → ℝ, ∃ z : ℝ → H,
      ContDiffOn ℝ 1 σ (Set.Ici (τ t₀)) ∧
        (∀ s ≥ τ t₀, t₀ ≤ σ s ∧ τ (σ s) = s) ∧
        (∀ t ≥ t₀, σ (τ t) = t) ∧
        IsSteepestDescent f (τ t₀) z ∧
        (∀ t ≥ t₀, y t = z (τ t)) ∧
        (∀ s ≥ τ t₀, z s = y (σ s)) :=
  rescaledSteepestDescent_equiv_steepestDescent
    (fun _ ht ↦ hτ_cl.deriv_timeScale_pos ht₀ hq ht)
    (fun _ ht ↦ hτ_cl.hasDerivWithinAt_timeScale ht₀ hq ht)
    (continuousOn_closedLoopTimeScale_deriv hτ_cl ht₀ hq)
    hτ_div hy

/-- Uniqueness of the unperturbed steepest descent trajectory representing a rescaled steepest
descent trajectory when $\tau(t) \to +\infty$: if $z$ solves continuous steepest descent from
$z(\tau(t_0)) = y(t_0)$, then $y(t) = z(\tau(t))$ for all $t \ge t_0$. -/
theorem rescaledSteepestDescent_eq_comp_of_isSteepestDescent {f : H → ℝ} {τ τ' : ℝ → ℝ}
    {t₀ : ℝ} {y z : ℝ → H} (hf : IsAdmissibleObjective f)
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hτ_div : Tendsto τ atTop atTop)
    (hy : IsRescaledSteepestDescent f τ' t₀ y)
    (hz : IsSteepestDescent f (τ t₀) z) (h0 : z (τ t₀) = y t₀) :
    ∀ t ≥ t₀, y t = z (τ t) := by
  obtain ⟨_, z₀, _, _, _, hz₀_sd, hy_eq, _⟩ :=
    rescaledSteepestDescent_equiv_steepestDescent hτ'_pos hτ_deriv hτ'_cont hτ_div hy
  have hτ_mono : StrictMonoOn τ (Set.Ici t₀) :=
    strictMonoOn_of_hasDerivWithinAt_Ici_pos hτ'_pos hτ_deriv
  have hz₀_init : z₀ (τ t₀) = z (τ t₀) := by
    rw [h0, hy_eq t₀ le_rfl]
  intro t ht
  rw [hy_eq t ht]
  exact steepestDescent_unique hf hz₀_sd hz hz₀_init (τ t) (hτ_mono.monotoneOn le_rfl ht ht)

/-- Objective value convergence rate $f(y(t)) - \inf_H f = o(\tau(t)^{-1})$ for a rescaled
steepest descent trajectory when $\tau(t) \to +\infty$. -/
theorem rescaledSteepestDescent_isLittleO_value {f : H → ℝ} {τ τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H}
    (hf : IsAdmissibleObjective f)
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hτ_div : Tendsto τ atTop atTop)
    (hy : IsRescaledSteepestDescent f τ' t₀ y) :
    (fun t ↦ f (y t) - ⨅ x, f x) =o[atTop] (fun t ↦ (τ t)⁻¹) := by
  obtain ⟨_, z, _, _, _, hz_sd, hy_eq, _⟩ :=
    rescaledSteepestDescent_equiv_steepestDescent hτ'_pos hτ_deriv hτ'_cont hτ_div hy
  have hz_rate := (steepestDescent_asymptotics hf hz_sd).2.2.2.1.comp_tendsto hτ_div
  refine hz_rate.congr' ?_ EventuallyEq.rfl
  filter_upwards [Filter.Ici_mem_atTop t₀] with t ht
  exact congrArg (fun v ↦ f v - ⨅ x, f x) (hy_eq t ht).symm

/-- Gradient decay rate $\|\nabla f(y(t))\| = o(\tau(t)^{-1})$ for a rescaled steepest descent
trajectory when $\tau(t) \to +\infty$. -/
theorem rescaledSteepestDescent_isLittleO_gradient {f : H → ℝ} {τ τ' : ℝ → ℝ} {t₀ : ℝ}
    {y : ℝ → H} (hf : IsAdmissibleObjective f)
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hτ_div : Tendsto τ atTop atTop)
    (hy : IsRescaledSteepestDescent f τ' t₀ y) :
    (fun t ↦ ‖gradient f (y t)‖) =o[atTop] (fun t ↦ (τ t)⁻¹) := by
  obtain ⟨_, z, _, _, _, hz_sd, hy_eq, _⟩ :=
    rescaledSteepestDescent_equiv_steepestDescent hτ'_pos hτ_deriv hτ'_cont hτ_div hy
  have hz_rate := (steepestDescent_asymptotics hf hz_sd).1.comp_tendsto hτ_div
  refine hz_rate.congr' ?_ EventuallyEq.rfl
  filter_upwards [Filter.Ici_mem_atTop t₀] with t ht
  exact congrArg (fun v ↦ ‖gradient f v‖) (hy_eq t ht).symm

/-- Weak convergence of a rescaled steepest descent trajectory $y(t)$ as $t \to +\infty$ to a
global minimizer of $f$ when $\tau(t) \to +\infty$. -/
theorem rescaledSteepestDescent_weak_converges {f : H → ℝ} {τ τ' : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → H}
    (hf : IsAdmissibleObjective f)
    (hτ'_pos : ∀ t ≥ t₀, 0 < τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hτ_div : Tendsto τ atTop atTop)
    (hy : IsRescaledSteepestDescent f τ' t₀ y) :
    ∃ yStar, IsMinOn f Set.univ yStar ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (y t)) atTop (𝓝 (toWeakSpace ℝ H yStar)) := by
  obtain ⟨_, z, _, _, _, hz_sd, hy_eq, _⟩ :=
    rescaledSteepestDescent_equiv_steepestDescent hτ'_pos hτ_deriv hτ'_cont hτ_div hy
  obtain ⟨yStar, hyStar, hz_weak⟩ := (steepestDescent_asymptotics hf hz_sd).2.2.2.2
  refine ⟨yStar, hyStar, (hz_weak.comp hτ_div).congr' ?_⟩
  filter_upwards [Filter.Ici_mem_atTop t₀] with t ht
  exact congrArg (toWeakSpace ℝ H) (hy_eq t ht).symm

private lemma closedLoop_asymptotics_of_lower_bound {f : H → ℝ} {t₀ q α C₁ : ℝ}
    {lam τ : ℝ → ℝ} {y : ℝ → H} (hf : IsAdmissibleObjective f) (ht₀ : 0 < t₀) (hq : 0 < q)
    (hα : 0 < α) (hC₁ : 0 < C₁) (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hy : IsRescaledSteepestDescent f (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) t₀ y)
    (hτ_lb : ∀ t ≥ t₀, C₁ * (t - t₀) ^ α ≤ τ t) :
    (fun t ↦ f (y t) - ⨅ x, f x) =o[atTop] (fun t ↦ t ^ (-α)) ∧
      (fun t ↦ ‖gradient f (y t)‖) =o[atTop] (fun t ↦ t ^ (-α)) ∧
      (∃ yStar, IsMinOn f Set.univ yStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (y t)) atTop (𝓝 (toWeakSpace ℝ H yStar))) := by
  have hτ_div := tendsto_tau_atTop_of_lower_bound hα hC₁ hτ_lb
  have hτ'_cont := continuousOn_closedLoopTimeScale_deriv hτ_cl ht₀ hq
  have hτ_inv_O := isBigO_inv_rpow_of_lower_bound ht₀ hα hC₁ (fun _ ht ↦ hτ_cl.pos ht₀ hq ht) hτ_lb
  have hval := (rescaledSteepestDescent_isLittleO_value hf
    (fun _ ht ↦ hτ_cl.deriv_timeScale_pos ht₀ hq ht)
    (fun _ ht ↦ hτ_cl.hasDerivWithinAt_timeScale ht₀ hq ht)
    hτ'_cont hτ_div hy).trans_isBigO hτ_inv_O
  have hgrad := (rescaledSteepestDescent_isLittleO_gradient hf
    (fun _ ht ↦ hτ_cl.deriv_timeScale_pos ht₀ hq ht)
    (fun _ ht ↦ hτ_cl.hasDerivWithinAt_timeScale ht₀ hq ht)
    hτ'_cont hτ_div hy).trans_isBigO hτ_inv_O
  have hweak := rescaledSteepestDescent_weak_converges hf
    (fun _ ht ↦ hτ_cl.deriv_timeScale_pos ht₀ hq ht)
    (fun _ ht ↦ hτ_cl.hasDerivWithinAt_timeScale ht₀ hq ht)
    hτ'_cont hτ_div hy
  exact ⟨hval, hgrad, hweak⟩

end TimeRescalingEquivalence

/-! ### Closed-loop control of steepest descent via velocity -/

section ClosedLoopVelocity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Lower bound $\tau(t) \ge C_1 (t - t_0)^{1 + q - 1/p}$ for the closed-loop time scale
controlled by the velocity. -/
theorem closedLoopSDVel_tau_lower_bound {f : H → ℝ} {t₀ q p : ℝ} {lam τ : ℝ → ℝ} {y : ℝ → H}
    (hf : IsAdmissibleObjective f) (ht₀ : 0 < t₀) (hq : 0 < q) (hp : 1 ≤ p)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hy : IsRescaledSteepestDescent f (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) t₀ y)
    (hlam_vel : ∀ t ≥ t₀, (lam t) ^ p * ‖derivWithin y (Set.Ici t₀) t‖ ^ (p - 1) = 1) :
    ∃ C₁ > 0, ∀ t ≥ t₀, C₁ * (t - t₀) ^ (1 + q - 1 / p) ≤ τ t := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · rw [show (1 + q - 1 / (1 : ℝ)) = q by ring]
    exact closedLoop_tau_openLoop_lower_bound ht₀.le hq hτ_cl fun r hr ↦ by
      simpa only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] using hlam_vel r hr
  obtain ⟨C₀, hC₀_pos, hint_vel⟩ := rescaledSteepestDescent_integral_vel_le hf
    (fun _ ht ↦ hτ_cl.pos ht₀ hq ht)
    (fun _ ht ↦ hτ_cl.deriv_timeScale_pos ht₀ hq ht)
    (fun _ ht ↦ hτ_cl.hasDerivWithinAt_timeScale ht₀ hq ht)
    (continuousOn_closedLoopTimeScale_deriv hτ_cl ht₀ hq) hy
  set a : ℝ := 1 / q
  set b : ℝ := 1 / q + 2 * p / (p - 1)
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt
  have hp_pos : 0 < p := by linarith
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hab : a < b := by
    dsimp [a, b]
    linarith [show (0 : ℝ) < 2 * p / (p - 1) by positivity]
  have hint_rew : ∀ t ≥ t₀, ∫ r in t₀..t, (τ r) ^ a * (lam r) ^ (-b) ≤ C₀ := by
    intro t ht
    have hcongr : ∫ r in t₀..t, (τ r) ^ a * (lam r) ^ (-b) =
        ∫ r in t₀..t,
          (τ r / ((τ r) ^ ((q - 1) / q) * (lam r) ^ (1 / q))) *
            ‖derivWithin y (Set.Ici t₀) r‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le ht] at hr
      have hr_ge : t₀ ≤ r := hr.1
      have hτ_pos_r : 0 < τ r := hτ_cl.pos ht₀ hq hr_ge
      have hlam_pos_r : 0 < lam r := hτ_cl.lam_pos hr_ge
      obtain ⟨hv_pos, hlam_q⟩ :=
        closedLoop_lam_rpow_of_lt hp_gt hq hlam_pos_r (norm_nonneg _) (hlam_vel r hr_ge)
      have hv_sq : ‖derivWithin y (Set.Ici t₀) r‖ ^ 2 = (lam r) ^ (-(2 * p / (p - 1))) := by
        have h1 : ‖derivWithin y (Set.Ici t₀) r‖ ^ (p - 1) = (lam r) ^ (-p) := by
          rw [Real.rpow_neg hlam_pos_r.le]
          exact eq_inv_of_mul_eq_one_right (hlam_vel r hr_ge)
        have h2 := congrArg (fun u ↦ u ^ (2 / (p - 1))) h1
        rw [← Real.rpow_mul hv_pos.le, ← Real.rpow_mul hlam_pos_r.le,
          show (p - 1) * (2 / (p - 1)) = (2 : ℝ) by field_simp [hp1_pos.ne'],
          show -p * (2 / (p - 1)) = -(2 * p / (p - 1)) by ring, Real.rpow_two] at h2
        exact h2
      rw [closedLoop_tau_div_deriv hτ_pos_r hlam_pos_r hq, hv_sq, mul_assoc,
        ← Real.rpow_add hlam_pos_r]
      congr 2
      dsimp [b]
      ring
    rw [hcongr]
    exact hint_vel t ht
  obtain ⟨C₁, hC₁_pos, hbound⟩ := lower_bound_timeScale_of_integral_le ht₀.le hq hC₀_pos ha_nn hab
    hτ_cl.continuousOn_lam (fun _ ht ↦ hτ_cl.lam_pos ht) (fun _ ht ↦ hτ_cl.apply_eq ht) hint_rew
  have hexp : (q * b + 1) / (b - a) = 1 + q - 1 / p := by
    dsimp [a, b]
    field_simp [hq.ne', hp1_pos.ne', hp_pos.ne']
    ring
  rw [hexp] at hbound
  exact ⟨C₁, hC₁_pos, hbound⟩

/-- Closed-loop control of steepest descent via the velocity: establishes value decay
$o(t^{-(1+q-1/p)})$, gradient decay $o(t^{-(1+q-1/p)})$, weighted velocity integrability, and
weak convergence of $y(t)$ to a global minimizer. -/
theorem closedLoopSDVel_convergence {f : H → ℝ} {t₀ q p : ℝ} {lam τ : ℝ → ℝ} {y : ℝ → H}
    (hf : IsAdmissibleObjective f) (ht₀ : 0 < t₀) (hq : 0 < q) (hp : 1 ≤ p)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hy : IsRescaledSteepestDescent f (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) t₀ y)
    (hlam_vel : ∀ t ≥ t₀, (lam t) ^ p * ‖derivWithin y (Set.Ici t₀) t‖ ^ (p - 1) = 1) :
    (fun t ↦ f (y t) - ⨅ x, f x) =o[atTop] (fun t ↦ t ^ (-(1 + q - 1 / p))) ∧
      (fun t ↦ ‖gradient f (y t)‖) =o[atTop] (fun t ↦ t ^ (-(1 + q - 1 / p))) ∧
      IntegrableOn
        (fun t ↦ t ^ (1 + 1 / q - 1 / (p * q)) *
          ‖derivWithin y (Set.Ici t₀) t‖ ^ (2 + (p - 1) / (p * q)))
        (Set.Ici t₀) ∧
      (∃ yStar, IsMinOn f Set.univ yStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (y t)) atTop (𝓝 (toWeakSpace ℝ H yStar))) := by
  obtain ⟨C₁, hC₁_pos, hτ_lb⟩ := closedLoopSDVel_tau_lower_bound hf ht₀ hq hp hτ_cl hy hlam_vel
  have hp_pos : 0 < p := by linarith
  have hα_pos : 0 < 1 + q - 1 / p := by
    have h1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp_pos.le
    linarith
  obtain ⟨hval, hgrad, hweak⟩ :=
    closedLoop_asymptotics_of_lower_bound hf ht₀ hq hα_pos hC₁_pos hτ_cl hy hτ_lb
  refine ⟨hval, hgrad, ?_, hweak⟩
  have hτ'_cont := continuousOn_closedLoopTimeScale_deriv hτ_cl ht₀ hq
  have hvel_int := rescaledSteepestDescent_integrableOn_vel hf
    (fun _ ht ↦ hτ_cl.pos ht₀ hq ht)
    (fun _ ht ↦ hτ_cl.deriv_timeScale_pos ht₀ hq ht)
    (fun _ ht ↦ hτ_cl.hasDerivWithinAt_timeScale ht₀ hq ht)
    hτ'_cont hy
  set e₁ : ℝ := 1 + 1 / q - 1 / (p * q)
  set e₂ : ℝ := 2 + (p - 1) / (p * q)
  have he₂_pos : 0 < e₂ := by
    have hnn : 0 ≤ (p - 1) / (p * q) := div_nonneg (sub_nonneg.mpr hp) (mul_pos hp_pos hq).le
    dsimp [e₂]
    linarith
  let g_cont : ℝ → ℝ := fun t ↦ t ^ e₁ * ‖-(((τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) •
    gradient f (y t))‖ ^ e₂
  have hg_cont : ContinuousOn g_cont (Set.Ici t₀) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ t ^ e₁) (Set.Ici t₀) :=
      continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ht₀ ht).ne'
    have h2 : ContinuousOn (fun t ↦ -(((τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) •
        gradient f (y t))) (Set.Ici t₀) :=
      (hτ'_cont.smul (hf.continuous_gradient.comp_continuousOn hy.continuousOn)).neg
    exact h1.mul ((h2.norm).rpow_const fun _ _ ↦ Or.inr he₂_pos.le)
  set c : ℝ := (C₁ / (2 : ℝ) ^ (1 + q - 1 / p)) ^ (1 / q)
  have hc_pos : 0 < c :=
    Real.rpow_pos_of_pos (div_pos hC₁_pos (Real.rpow_pos_of_pos (by norm_num) _)) _
  refine integrableOn_Ici_of_continuousOn_congr_of_le (by linarith : t₀ ≤ 2 * t₀) hg_cont
    (fun t ht ↦ by dsimp [g_cont]; rw [hy.derivWithin_eq ht])
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le ht₀ ht).le _)
      (Real.rpow_nonneg (norm_nonneg _) _))
    ((hvel_int.mono_set (Set.Ici_subset_Ici.mpr (by linarith))).const_mul c⁻¹) fun t ht ↦ ?_
  have ht2 : 2 * t₀ ≤ t := ht
  have ht_ge : t₀ ≤ t := by linarith
  have hτ_pow := rpow_lower_bound_eventually ht₀ hα_pos (one_div_nonneg.mpr hq.le) hC₁_pos
    hτ_lb t ht2
  have hexp_eq : (1 + q - 1 / p) * (1 / q) = e₁ := by
    dsimp [e₁]
    field_simp [hq.ne', hp_pos.ne']
    ring
  rw [hexp_eq] at hτ_pow
  have hmul : c * (t ^ e₁ * ‖derivWithin y (Set.Ici t₀) t‖ ^ e₂) ≤
      (τ t) ^ (1 / q) * ‖derivWithin y (Set.Ici t₀) t‖ ^ e₂ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hτ_pow (Real.rpow_nonneg (norm_nonneg _) _)
  have heq_vel : (τ t / ((τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q))) *
      ‖derivWithin y (Set.Ici t₀) t‖ ^ 2 =
      (τ t) ^ (1 / q) * ‖derivWithin y (Set.Ici t₀) t‖ ^ e₂ := by
    rw [closedLoop_tau_div_deriv (hτ_cl.pos ht₀ hq ht_ge) (hτ_cl.lam_pos ht_ge) hq, mul_assoc,
      closedLoop_lam_inv_rpow_mul_sq hp hq (hτ_cl.lam_pos ht_ge) (norm_nonneg _) (hlam_vel t ht_ge)]
  rw [heq_vel]
  exact (le_inv_mul_iff₀ hc_pos).mpr hmul

end ClosedLoopVelocity

/-! ### Closed-loop control of steepest descent via gradient norm -/

section ClosedLoopGradientControl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Lower bound $\tau(t) \ge C_1 (t - t_0)^{pq}$ for the closed-loop time scale controlled by
the gradient norm, valid for all $q > 0$ and $p \ge 1$. -/
theorem closedLoopSDGrad_tau_lower_bound {f : H → ℝ} {t₀ q p : ℝ} {lam τ : ℝ → ℝ} {y : ℝ → H}
    (hf : IsAdmissibleObjective f) (ht₀ : 0 < t₀) (hq : 0 < q) (hp : 1 ≤ p)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hy : IsRescaledSteepestDescent f (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) t₀ y)
    (hlam_grad : ∀ t ≥ t₀, (lam t) ^ p * ‖gradient f (y t)‖ ^ (p - 1) = 1) :
    ∃ C₁ > 0, ∀ t ≥ t₀, C₁ * (t - t₀) ^ (p * q) ≤ τ t := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · rw [one_mul]
    exact closedLoop_tau_openLoop_lower_bound ht₀.le hq hτ_cl fun r hr ↦ by
      simpa only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] using hlam_grad r hr
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt
  obtain ⟨M, hM_pos, hbdd⟩ := rescaledSteepestDescent_tau_mul_norm_gradient_bdd hf
    (fun _ ht ↦ hτ_cl.pos ht₀ hq ht)
    (fun _ ht ↦ hτ_cl.deriv_timeScale_pos ht₀ hq ht)
    (fun _ ht ↦ hτ_cl.hasDerivWithinAt_timeScale ht₀ hq ht)
    (continuousOn_closedLoopTimeScale_deriv hτ_cl ht₀ hq) hy
  have hτ'_lb : ∀ t ≥ t₀,
      M ^ (-((p - 1) / (p * q))) * (τ t) ^ (1 - 1 / (p * q)) ≤
        (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q) := by
    intro t ht
    have hτ_pos_t : 0 < τ t := hτ_cl.pos ht₀ hq ht
    have hlam_pos_t : 0 < lam t := hτ_cl.lam_pos ht
    obtain ⟨hgrad_pos, hlam_pow⟩ :=
      closedLoop_lam_rpow_of_lt hp_gt hq hlam_pos_t (norm_nonneg _) (hlam_grad t ht)
    have hgrad_le : ‖gradient f (y t)‖ ≤ M / τ t := (le_div_iff₀' hτ_pos_t).mpr (hbdd t ht)
    have hexp_nonpos : -((p - 1) / (p * q)) ≤ 0 :=
      neg_nonpos.mpr (div_nonneg hp1_pos.le (mul_pos hp_pos hq).le)
    have hgrad_neg_lb : (M / τ t) ^ (-((p - 1) / (p * q))) ≤
        ‖gradient f (y t)‖ ^ (-((p - 1) / (p * q))) :=
      Real.rpow_le_rpow_of_nonpos hgrad_pos hgrad_le hexp_nonpos
    have hdiv_rw : (M / τ t) ^ (-((p - 1) / (p * q))) =
        M ^ (-((p - 1) / (p * q))) * (τ t) ^ ((p - 1) / (p * q)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hM_pos.le (inv_nonneg.mpr hτ_pos_t.le),
        ← Real.rpow_neg_one, ← Real.rpow_mul hτ_pos_t.le, neg_one_mul, neg_neg]
    rw [hdiv_rw, ← hlam_pow] at hgrad_neg_lb
    have hmul := mul_le_mul_of_nonneg_left hgrad_neg_lb
      (Real.rpow_nonneg hτ_pos_t.le ((q - 1) / q))
    have hlhs : (τ t) ^ ((q - 1) / q) * (M ^ (-((p - 1) / (p * q))) * (τ t) ^ ((p - 1) / (p * q))) =
        M ^ (-((p - 1) / (p * q))) * (τ t) ^ (1 - 1 / (p * q)) := by
      rw [mul_left_comm, ← Real.rpow_add hτ_pos_t]
      congr 2
      field_simp [hp_pos.ne', hq.ne']
      ring
    exact hlhs ▸ hmul
  set α : ℝ := 1 / (p * q)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  set c : ℝ := α * M ^ (-((p - 1) / (p * q)))
  have hc_pos : 0 < c := mul_pos hα_pos (Real.rpow_pos_of_pos hM_pos _)
  set ψ : ℝ → ℝ := fun t ↦ (τ t) ^ α - c * (t - t₀)
  have hψ_cont : ContinuousOn ψ (Set.Ici t₀) :=
    ((hτ_cl.continuousOn hq).rpow_const fun t ht ↦ Or.inl (hτ_cl.pos ht₀ hq ht).ne').sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hψ_deriv : ∀ t ∈ interior (Set.Ici t₀), HasDerivWithinAt ψ
      (α * (τ t) ^ (α - 1) * ((τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) - c)
      (interior (Set.Ici t₀)) t := by
    intro t ht
    rw [interior_Ici] at ht
    have hτ_d := hτ_cl.hasDerivAt_timeScale_of_gt ht₀.le hq ht
    have hpow_d : HasDerivWithinAt (fun v ↦ (τ v) ^ α)
        (α * (τ t) ^ (α - 1) * ((τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)))
        (interior (Set.Ici t₀)) t := by
      convert (hτ_d.rpow_const (p := α) (Or.inl (hτ_cl.pos ht₀ hq ht.le).ne')).hasDerivWithinAt
        using 1
      ring
    have hlin_d : HasDerivWithinAt (fun v : ℝ ↦ c * (v - t₀)) c (interior (Set.Ici t₀)) t := by
      have h1 : HasDerivAt (fun v : ℝ ↦ v - t₀) 1 t := by
        simpa only [id_eq] using (hasDerivAt_id t).sub_const t₀
      have h2 : HasDerivAt (fun v : ℝ ↦ c * (v - t₀)) c t := by
        simpa only [mul_one] using h1.const_mul c
      exact h2.hasDerivWithinAt
    exact hpow_d.sub hlin_d
  have hψ_mono : MonotoneOn ψ (Set.Ici t₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀) hψ_cont hψ_deriv fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hτ_pos_t : 0 < τ t := hτ_cl.pos ht₀ hq ht.le
    have h1 := mul_le_mul_of_nonneg_left (hτ'_lb t ht.le)
      (mul_pos hα_pos (Real.rpow_pos_of_pos hτ_pos_t (α - 1))).le
    have hpow_cancel : (τ t) ^ (α - 1) * (τ t) ^ (1 - 1 / (p * q)) = 1 := by
      rw [← Real.rpow_add hτ_pos_t, show (α - 1) + (1 - 1 / (p * q)) = 0 by dsimp [α]; ring,
        Real.rpow_zero]
    have hlhs : α * (τ t) ^ (α - 1) * (M ^ (-((p - 1) / (p * q))) * (τ t) ^ (1 - 1 / (p * q))) =
        c := by
      calc α * (τ t) ^ (α - 1) * (M ^ (-((p - 1) / (p * q))) * (τ t) ^ (1 - 1 / (p * q)))
          = c * ((τ t) ^ (α - 1) * (τ t) ^ (1 - 1 / (p * q))) := by dsimp [c]; ring
        _ = c * 1 := by rw [hpow_cancel]
        _ = c := mul_one c
    linarith
  refine ⟨c ^ (p * q), Real.rpow_pos_of_pos hc_pos _, fun t ht ↦ ?_⟩
  have hψ_le : ψ t₀ ≤ ψ t := hψ_mono le_rfl ht ht
  have hψ_t₀ : 0 < ψ t₀ := by
    dsimp [ψ]
    rw [sub_self, mul_zero, sub_zero]
    exact Real.rpow_pos_of_pos (hτ_cl.pos ht₀ hq le_rfl) α
  have hlin_le : c * (t - t₀) ≤ (τ t) ^ α := by
    dsimp [ψ] at hψ_le
    linarith
  have hpow := Real.rpow_le_rpow (mul_nonneg hc_pos.le (sub_nonneg.mpr ht)) hlin_le
    (by positivity : 0 ≤ p * q)
  rw [Real.mul_rpow hc_pos.le (sub_nonneg.mpr ht), ← Real.rpow_mul (hτ_cl.pos ht₀ hq ht).le,
    show α * (p * q) = 1 by dsimp [α]; field_simp [hp_pos.ne', hq.ne'], Real.rpow_one] at hpow
  exact hpow

private lemma closedLoopSDGrad_sharp_exp_pos {p q : ℝ} (hp : 0 < p) (hq_pos : 0 < q)
    (hq : 1 / 2 ≤ q) : 0 < 2 - (p - 1) / (p * q) := by
  have h1 : (p - 1) / (p * q) = (1 - 1 / p) * (1 / q) := by field_simp [hp.ne', hq_pos.ne']
  have h2 : 1 / q ≤ 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
  have h3 : 0 < 1 / p := one_div_pos.mpr hp
  nlinarith [one_div_pos.mpr hq_pos]

/-- Sharp weighted gradient integrability estimate for closed-loop gradient control when
$q \ge \frac{1}{2}$ and $p \ge 1$:
$\int_{t_0}^{+\infty} t^{pq(2 - 1/q)} \|\nabla f(y(t))\|^{2 - (p - 1)/(pq)}\,dt < +\infty$. -/
theorem closedLoopSDGrad_integrableOn_sharp {f : H → ℝ} {t₀ q p : ℝ} {lam τ : ℝ → ℝ}
    {y : ℝ → H} (hf : IsAdmissibleObjective f) (ht₀ : 0 < t₀)
    (hq : 1 / 2 ≤ q) (hp : 1 ≤ p)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hy : IsRescaledSteepestDescent f (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) t₀ y)
    (hlam_grad : ∀ t ≥ t₀, (lam t) ^ p * ‖gradient f (y t)‖ ^ (p - 1) = 1) :
    IntegrableOn
      (fun t ↦ t ^ (p * q * (2 - 1 / q)) * ‖gradient f (y t)‖ ^ (2 - (p - 1) / (p * q)))
      (Set.Ici t₀) := by
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by linarith
  have h2q_nn : 0 ≤ 2 - 1 / q := by
    have h1 : 1 / q ≤ 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
    linarith
  have hsharp_pos : 0 < 2 - (p - 1) / (p * q) := closedLoopSDGrad_sharp_exp_pos hp_pos hq_pos hq
  obtain ⟨C₁, hC₁_pos, hτ_lb⟩ :=
    closedLoopSDGrad_tau_lower_bound hf ht₀ hq_pos hp hτ_cl hy hlam_grad
  have hτ'_cont := continuousOn_closedLoopTimeScale_deriv hτ_cl ht₀ hq_pos
  have hgrad_int := rescaledSteepestDescent_integrableOn_grad hf
    (fun _ ht ↦ hτ_cl.pos ht₀ hq_pos ht)
    (fun _ ht ↦ hτ_cl.deriv_timeScale_pos ht₀ hq_pos ht)
    (fun _ ht ↦ hτ_cl.hasDerivWithinAt_timeScale ht₀ hq_pos ht)
    hτ'_cont hy
  set e₁ : ℝ := p * q * (2 - 1 / q)
  set e₂ : ℝ := 2 - (p - 1) / (p * q)
  have hcont : ContinuousOn (fun t ↦ t ^ e₁ * ‖gradient f (y t)‖ ^ e₂) (Set.Ici t₀) :=
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ht₀ ht).ne').mul
      ((hf.continuous_gradient.comp_continuousOn hy.continuousOn).norm.rpow_const
        fun _ _ ↦ Or.inr hsharp_pos.le)
  set c : ℝ := (C₁ / (2 : ℝ) ^ (p * q)) ^ (2 - 1 / q)
  have hc_pos : 0 < c :=
    Real.rpow_pos_of_pos (div_pos hC₁_pos (Real.rpow_pos_of_pos (by norm_num) _)) _
  refine integrableOn_Ici_of_continuousOn_congr_of_le (by linarith : t₀ ≤ 2 * t₀) hcont
    (fun _ _ ↦ rfl)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le ht₀ ht).le _)
      (Real.rpow_nonneg (norm_nonneg _) _))
    ((hgrad_int.mono_set (Set.Ici_subset_Ici.mpr (by linarith))).const_mul c⁻¹) fun t ht ↦ ?_
  have ht2 : 2 * t₀ ≤ t := ht
  have ht_ge : t₀ ≤ t := by linarith
  have hτ_pos_t : 0 < τ t := hτ_cl.pos ht₀ hq_pos ht_ge
  have hτ_pow : τ t * (τ t) ^ ((q - 1) / q) = (τ t) ^ (2 - 1 / q) := by
    nth_rw 1 [(Real.rpow_one (τ t)).symm]
    rw [← Real.rpow_add hτ_pos_t]
    congr 1
    field_simp [hq_pos.ne']
    ring
  have heq_grad : τ t * ((τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) * ‖gradient f (y t)‖ ^ 2 =
      (τ t) ^ (2 - 1 / q) * ‖gradient f (y t)‖ ^ e₂ := by
    rw [show τ t * ((τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) * ‖gradient f (y t)‖ ^ 2 =
        (τ t * (τ t) ^ ((q - 1) / q)) * ((lam t) ^ (1 / q) * ‖gradient f (y t)‖ ^ 2) by ring,
      hτ_pow, closedLoop_lam_rpow_mul_sq hp hq_pos (hτ_cl.lam_pos ht_ge) (norm_nonneg _)
        (hlam_grad t ht_ge)]
  have hτ_lb_pow := rpow_lower_bound_eventually ht₀ (mul_pos hp_pos hq_pos) h2q_nn hC₁_pos
    hτ_lb t ht2
  have hmul : c * (t ^ e₁ * ‖gradient f (y t)‖ ^ e₂) ≤
      (τ t) ^ (2 - 1 / q) * ‖gradient f (y t)‖ ^ e₂ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hτ_lb_pow (Real.rpow_nonneg (norm_nonneg _) _)
  rw [heq_grad]
  exact (le_inv_mul_iff₀ hc_pos).mpr hmul

/-- Closed-loop control of steepest descent via the gradient norm: for $q \ge \frac{1}{2}$ and
$p \ge 1$, establishes value decay $o(t^{-pq})$, gradient decay $o(t^{-pq})$, weighted gradient
integrability with exponent $2 + (p - 1)/(pq)$, and weak convergence of $y(t)$ to a global
minimizer. -/
theorem closedLoopSDGrad_convergence {f : H → ℝ} {t₀ q p : ℝ} {lam τ : ℝ → ℝ} {y : ℝ → H}
    (hf : IsAdmissibleObjective f) (ht₀ : 0 < t₀) (hq : 1 / 2 ≤ q) (hp : 1 ≤ p)
    (hτ_cl : IsClosedLoopTimeScale t₀ q lam τ)
    (hy : IsRescaledSteepestDescent f (fun t ↦ (τ t) ^ ((q - 1) / q) * (lam t) ^ (1 / q)) t₀ y)
    (hlam_grad : ∀ t ≥ t₀, (lam t) ^ p * ‖gradient f (y t)‖ ^ (p - 1) = 1) :
    (fun t ↦ f (y t) - ⨅ x, f x) =o[atTop] (fun t ↦ t ^ (-(p * q))) ∧
      (fun t ↦ ‖gradient f (y t)‖) =o[atTop] (fun t ↦ t ^ (-(p * q))) ∧
      IntegrableOn
        (fun t ↦ t ^ (p * q * (2 - 1 / q)) * ‖gradient f (y t)‖ ^ (2 + (p - 1) / (p * q)))
        (Set.Ici t₀) ∧
      (∃ yStar, IsMinOn f Set.univ yStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (y t)) atTop (𝓝 (toWeakSpace ℝ H yStar))) := by
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by linarith
  have hpq_pos : 0 < p * q := mul_pos hp_pos hq_pos
  obtain ⟨C₁, hC₁_pos, hτ_lb⟩ :=
    closedLoopSDGrad_tau_lower_bound hf ht₀ hq_pos hp hτ_cl hy hlam_grad
  obtain ⟨hval, hgrad, hweak⟩ :=
    closedLoop_asymptotics_of_lower_bound hf ht₀ hq_pos hpq_pos hC₁_pos hτ_cl hy hτ_lb
  refine ⟨hval, hgrad, ?_, hweak⟩
  have hsharp := closedLoopSDGrad_integrableOn_sharp hf ht₀ hq hp hτ_cl hy hlam_grad
  have hgrad_zero : Tendsto (fun t ↦ ‖gradient f (y t)‖) atTop (𝓝 0) :=
    hgrad.trans_tendsto (tendsto_rpow_neg_atTop hpq_pos)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hgrad_zero.eventually_le_const zero_lt_one)
  set T : ℝ := max t₀ T₀
  set e₁ : ℝ := p * q * (2 - 1 / q)
  set e₂_sharp : ℝ := 2 - (p - 1) / (p * q)
  set e₂_plus : ℝ := 2 + (p - 1) / (p * q)
  have he₂_sharp_pos : 0 < e₂_sharp := closedLoopSDGrad_sharp_exp_pos hp_pos hq_pos hq
  have he₂_le : e₂_sharp ≤ e₂_plus := by
    have hnn : 0 ≤ (p - 1) / (p * q) := div_nonneg (sub_nonneg.mpr hp) hpq_pos.le
    dsimp [e₂_sharp, e₂_plus]
    linarith
  have hcont : ContinuousOn (fun t ↦ t ^ e₁ * ‖gradient f (y t)‖ ^ e₂_plus) (Set.Ici t₀) :=
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ht₀ ht).ne').mul
      ((hf.continuous_gradient.comp_continuousOn hy.continuousOn).norm.rpow_const
        fun _ _ ↦ Or.inr (he₂_sharp_pos.le.trans he₂_le))
  refine integrableOn_Ici_of_continuousOn_congr_of_le (le_max_left t₀ T₀) hcont
    (fun _ _ ↦ rfl)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le ht₀ ht).le _)
      (Real.rpow_nonneg (norm_nonneg _) _))
    (hsharp.mono_set (Set.Ici_subset_Ici.mpr (le_max_left t₀ T₀))) fun t ht ↦ ?_
  have ht_ge_t₀ : t₀ ≤ t := (le_max_left t₀ T₀).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht_ge_t₀
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hT₀ t ((le_max_right t₀ T₀).trans ht))
      he₂_sharp_pos.le he₂_le)
    (Real.rpow_nonneg ht_pos.le _)

/-- Specialization of closed-loop gradient control at $q = 2$: establishes the sharp weighted
gradient integrability $\int_{t_0}^{+\infty} t^{3p} \|\nabla f(y(t))\|^{(3p+1)/(2p)}\,dt < +\infty$
and $\inf_{t_0 \le \sigma \le t} \|\nabla f(y(\sigma))\| = O(t^{-2p})$. -/
theorem closedLoopSDGrad_linJordan_q2 {f : H → ℝ} {t₀ p : ℝ} {lam τ : ℝ → ℝ} {y : ℝ → H}
    (hf : IsAdmissibleObjective f) (ht₀ : 0 < t₀) (hp : 1 ≤ p)
    (hτ_cl : IsClosedLoopTimeScale t₀ 2 lam τ)
    (hy : IsRescaledSteepestDescent f (fun t ↦ (τ t) ^ (1 / 2 : ℝ) * (lam t) ^ (1 / 2 : ℝ)) t₀ y)
    (hlam_grad : ∀ t ≥ t₀, (lam t) ^ p * ‖gradient f (y t)‖ ^ (p - 1) = 1) :
    IntegrableOn
        (fun t ↦ t ^ (3 * p) * ‖gradient f (y t)‖ ^ ((3 * p + 1) / (2 * p))) (Set.Ici t₀) ∧
      (fun t ↦ sInf ((fun σ ↦ ‖gradient f (y σ)‖) '' Set.Icc t₀ t)) =O[atTop]
        (fun t ↦ t ^ (-(2 * p))) := by
  have hy' : IsRescaledSteepestDescent f
      (fun t ↦ (τ t) ^ (((2 : ℝ) - 1) / 2) * (lam t) ^ (1 / (2 : ℝ))) t₀ y := by
    convert hy using 3
    norm_num
  have hsharp := closedLoopSDGrad_integrableOn_sharp hf ht₀ (by norm_num : (1 / 2 : ℝ) ≤ 2) hp
    hτ_cl hy' hlam_grad
  have hp_ne : p ≠ 0 := by linarith
  have hexp1 : p * 2 * (2 - 1 / (2 : ℝ)) = 3 * p := by ring
  have hexp2 : 2 - (p - 1) / (p * 2) = (3 * p + 1) / (2 * p) := by
    field_simp [hp_ne]
    ring
  have hint_eq :
      IntegrableOn (fun t ↦ t ^ (3 * p) * ‖gradient f (y t)‖ ^ ((3 * p + 1) / (2 * p)))
        (Set.Ici t₀) := by
    simpa only [hexp1, hexp2] using hsharp
  have hconv := closedLoopSDGrad_convergence hf ht₀ (by norm_num : (1 / 2 : ℝ) ≤ 2) hp
    hτ_cl hy' hlam_grad
  have hgrad_o : (fun t ↦ ‖gradient f (y t)‖) =o[atTop] (fun t ↦ t ^ (-(2 * p))) := by
    simpa only [show p * 2 = 2 * p by ring] using hconv.2.1
  obtain ⟨C, _, hC⟩ := hgrad_o.isBigO.exists_pos
  refine ⟨hint_eq, IsBigO.of_bound C ?_⟩
  filter_upwards [hC.bound, Filter.Ici_mem_atTop t₀] with t htC ht
  set S : Set ℝ := (fun σ ↦ ‖gradient f (y σ)‖) '' Set.Icc t₀ t
  have hbdd : BddBelow S := ⟨0, fun _ hx ↦ by obtain ⟨σ, _, rfl⟩ := hx; exact norm_nonneg _⟩
  have hmem : ‖gradient f (y t)‖ ∈ S := ⟨t, ⟨ht, le_rfl⟩, rfl⟩
  have hsInf_nn : 0 ≤ sInf S :=
    le_csInf ⟨‖gradient f (y t)‖, hmem⟩ fun _ hx ↦ by obtain ⟨σ, _, rfl⟩ := hx; exact norm_nonneg _
  have hsInf_le : sInf S ≤ ‖gradient f (y t)‖ := csInf_le hbdd hmem
  have hnorm_sInf : ‖sInf S‖ ≤ ‖‖gradient f (y t)‖‖ := by
    rw [Real.norm_of_nonneg hsInf_nn, norm_norm]
    exact hsInf_le
  exact hnorm_sInf.trans htC

end ClosedLoopGradientControl

end Papers.arxiv_2301_00701
