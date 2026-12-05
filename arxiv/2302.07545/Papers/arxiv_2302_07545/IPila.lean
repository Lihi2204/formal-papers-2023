/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Bonettini, Peter Ochs, Marco Prato,
   Simone Rebegoldi, "An abstract convergence framework with application to inertial inexact
   forward--backward methods", arXiv:2302.07545 (v1), https://arxiv.org/abs/2302.07545v1, DOI:
   https://doi.org/10.1007/s10589-022-00441-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2302_07545.InexactProximalBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Inertial Proximal Inexact Line-Search Merit Function, Descent Direction, and Armijo Backtracking

Formalizes $\Phi(x, s) = f(x) + \tfrac{1}{2}\|x - s\|^2$, directional derivative calculus,
inertial inexact search direction, and Armijo backtracking for `iPila` in Bonettini, Ochs, Prato,
and Rebegoldi, Comput. Optim. Appl. **84** (2023), 319--361 (`arXiv:2302.07545v1`), under standard
Lean axioms.

## Source correspondence (`arXiv:2302.07545v1`)
- `Section_applications_COAP.tex:233–250` (`\eqref{Phidef}`, `\eqref{nablaH0lip}`): `iPilaMerit`,
  `iPilaMeritSmooth`, `hasGradientAt_iPilaMeritSmooth`, `gradient_iPilaMeritSmooth`,
  `norm_gradient_iPilaMeritSmooth_sub_le`, `iPilaMeritSmooth_le_quadratic`.
- `Section_applications_COAP.tex:260–278` (`\eqref{xs1}`): `convexRightDeriv`,
  `iPilaMeritDirDeriv`, `tendsto_iPilaMerit_quotient_nhdsWithin_pos`, `iPilaMeritDirDeriv_sub_le`.
- `Section_applications_COAP.tex:319–328` (`\eqref{dk_xs}`–`\eqref{ds_xs}`) and
  `Section_convergence_COAP.tex:436–470` (, `\eqref{defDeltak}`,
  `\eqref{inedelta}`, `\eqref{eq:Delta_k_ineq}`): `iPilaDirX`, `iPilaDirS`, `iPilaDir`,
  `iPilaDelta`, `iPilaMeritDirDeriv_le_iPilaDelta`, `iPilaDelta_le_neg_norm_sq`,
  `iPilaMeritDirDeriv_lt_zero`, `exists_counterexample_iPila_dirDeriv_gamma_zero`.
- `Section_applications_COAP.tex:376–400` (`\eqref{ine_arm}`, ) and
  `Section_convergence_COAP.tex:503–560` (, `\eqref{eq:lemmaarm2}`,
  `\eqref{eq:cor1_xs}`): `iPilaDirConstC`, `iPilaDelta_le_neg_mul_norm_dir_sq`,
  `iPilaMerit_lineSearch_le`, `IsArmijoStep`, `armijoBacktrackStep`,
  `isArmijoStep_armijoBacktrackStep`, `iPilaLambdaMin`, `iPilaLambdaMin_le_armijoBacktrackStep`.

## Formalization Notes
In `Section_convergence_COAP.tex:437, 446` (, `arXiv:2302.07545v1`),
$\gamma_{\min} \ge 0$ is allowed while $\Phi'(x^{(k)}, s^{(k)}; d_x^{(k)}, d_s^{(k)}) < 0$ is
claimed whenever $\tilde{y}^{(k)} \ne x^{(k)}$ or $x^{(k)} \ne s^{(k)}$. At
$\gamma_{\min} = \gamma_k = 0$, $x^{(k)}$ stationary for $f$ with $s^{(k)} \ne x^{(k)}$ and
$\beta_k = 0$ gives $\tilde{y}^{(k)} = x^{(k)}$, $d^{(k)} = 0$, and $\Phi' = 0$
(`exists_counterexample_iPila_dirDeriv_gamma_zero`); $\gamma_{\min} > 0$
(`Section_applications_COAP.tex:405`) restores strict negativity (`iPilaMeritDirDeriv_lt_zero`).
-/
@[expose] public section
namespace Papers.arxiv_2302_07545
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace Gradient

section MeritAndSmoothPart
variable {H : Type*} [SeminormedAddCommGroup H]
/-- Merit potential $\Phi(x, s) = f(x) + \tfrac{1}{2}\|x - s\|^2$ on `WithLp 2 (H × H)`. -/
noncomputable def iPilaMerit (f₀ : H → ℝ) (f₁ : H → EReal) (z : WithLp 2 (H × H)) : EReal :=
  TauCeti.erealCompositeObj f₀ f₁ z.fst + ((1 / 2 * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal)
@[simp, grind =] theorem iPilaMerit_apply (f₀ : H → ℝ) (f₁ : H → EReal) (x s : H) :
    iPilaMerit f₀ f₁ (WithLp.toLp 2 (x, s)) =
      TauCeti.erealCompositeObj f₀ f₁ x + ((1 / 2 * ‖x - s‖ ^ 2 : ℝ) : EReal) := rfl
/-- Smooth component $\Phi_0(x, s) = f_0(x) + \tfrac{1}{2}\|x - s\|^2$ on `WithLp 2 (H × H)`. -/
noncomputable def iPilaMeritSmooth (f₀ : H → ℝ) (z : WithLp 2 (H × H)) : ℝ :=
  f₀ z.fst + 1 / 2 * ‖z.fst - z.snd‖ ^ 2
@[simp, grind =] theorem iPilaMeritSmooth_apply (f₀ : H → ℝ) (x s : H) :
    iPilaMeritSmooth f₀ (WithLp.toLp 2 (x, s)) = f₀ x + 1 / 2 * ‖x - s‖ ^ 2 := rfl
/-- Smooth-nonsmooth decomposition $\Phi(x, s) = \Phi_0(x, s) + f_1(x)$ in `EReal`. -/
theorem iPilaMerit_eq_smooth_add (f₀ : H → ℝ) (f₁ : H → EReal) (z : WithLp 2 (H × H)) :
    iPilaMerit f₀ f₁ z = (iPilaMeritSmooth f₀ z : EReal) + f₁ z.fst := by
  rw [iPilaMerit, iPilaMeritSmooth, TauCeti.erealCompositeObj_def]
  cases f₁ z.fst using EReal.rec with
  | bot => simp | top => rw [EReal.coe_add_top, EReal.top_add_coe, EReal.coe_add_top]
  | coe r => simp only [← EReal.coe_add]; congr 1; ring
/-- If `f₁` never takes `⊥`, then `iPilaMerit f₀ f₁` never takes `⊥`. -/
theorem iPilaMerit_ne_bot (f₀ : H → ℝ) {f₁ : H → EReal} (hbot : ∀ x, f₁ x ≠ ⊥)
    (z : WithLp 2 (H × H)) : iPilaMerit f₀ f₁ z ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨TauCeti.erealCompositeObj_ne_bot hbot z.fst, EReal.coe_ne_bot _⟩
/-- `iPilaMerit f₀ f₁ z ≠ ⊤` if and only if `z.fst ∈ effectiveDomain f₁`. -/
@[simp, grind =] theorem iPilaMerit_ne_top_iff {f₀ : H → ℝ} {f₁ : H → EReal}
    {z : WithLp 2 (H × H)} : iPilaMerit f₀ f₁ z ≠ ⊤ ↔ z.fst ∈ effectiveDomain f₁ := by
  rw [iPilaMerit, mem_effectiveDomain_iff]
  exact ⟨fun h ht ↦ h (by rw [TauCeti.erealCompositeObj_eq_top_iff.2 ht, EReal.top_add_coe]),
    fun hx ↦ EReal.add_ne_top (mt TauCeti.erealCompositeObj_eq_top_iff.1 hx) (EReal.coe_ne_top _)⟩
/-- Effective-domain characterization `z ∈ dom(Φ) ↔ z.fst ∈ dom(f₁)`. -/
theorem mem_effectiveDomain_iPilaMerit_iff {f₀ : H → ℝ} {f₁ : H → EReal} {z : WithLp 2 (H × H)} :
    z ∈ effectiveDomain (iPilaMerit f₀ f₁) ↔ z.fst ∈ effectiveDomain f₁ := iPilaMerit_ne_top_iff
/-- Real value of `iPilaMerit` when `z.fst ∈ effectiveDomain f₁` and `f₁ z.fst ≠ ⊥`. -/
theorem toReal_iPilaMerit (f₀ : H → ℝ) {f₁ : H → EReal} {z : WithLp 2 (H × H)}
    (hbot : f₁ z.fst ≠ ⊥) (hz : z.fst ∈ effectiveDomain f₁) :
    (iPilaMerit f₀ f₁ z).toReal = iPilaMeritSmooth f₀ z + (f₁ z.fst).toReal := by
  conv_lhs =>
    rw [iPilaMerit_eq_smooth_add, ← EReal.coe_toReal hz hbot, ← EReal.coe_add, EReal.toReal_coe]
/-- Lower boundedness of `iPilaMerit f₀ f₁` from `IsCompositeBoundedBelow f₀ f₁`. -/
theorem exists_lowerBound_iPilaMerit {f₀ : H → ℝ} {f₁ : H → EReal}
    (hbdd : IsCompositeBoundedBelow f₀ f₁) :
    ∃ M : ℝ, ∀ z : WithLp 2 (H × H), (M : EReal) ≤ iPilaMerit f₀ f₁ z :=
  let ⟨m, hm⟩ := hbdd
  ⟨m, fun z ↦ (hm z.fst).trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))⟩
end MeritAndSmoothPart

section MeritRegularityAndCalculus
/-- Properness of `iPilaMerit f₀ f₁` when `f₁` is proper closed convex. -/
theorem isProperPotential_iPilaMerit {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f₀ : H → ℝ) {f₁ : H → EReal} (hf₁ : IsProperClosedConvex f₁) :
    IsProperPotential (iPilaMerit f₀ f₁) :=
  let ⟨x₀, hx₀⟩ := hf₁.isProperPotential.exists_ne_top
  isProperPotential_iff.2 ⟨iPilaMerit_ne_bot f₀ hf₁.ne_bot,
    WithLp.toLp 2 (x₀, x₀), iPilaMerit_ne_top_iff.2 hx₀⟩
/-- Lower semicontinuity of `iPilaMerit f₀ f₁` on `WithLp 2 (H × H)`. -/
theorem lowerSemicontinuous_iPilaMerit {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) :
    LowerSemicontinuous (iPilaMerit f₀ f₁) := by
  have h1 := (lowerSemicontinuous_erealCompositeObj hf₁ hsm).comp (WithLp.continuous_fst 2 H H)
  have h2 : Continuous (fun z : WithLp 2 (H × H) ↦ ((1 / 2 * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.mul
      (((WithLp.continuous_fst 2 H H).sub (WithLp.continuous_snd 2 H H)).norm.pow 2))
  exact LowerSemicontinuous.add' h1 h2.lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H} {L : ℝ}
/-- Gradient of `iPilaMeritSmooth f₀` at any `z` where `f₀` is differentiable at `z.fst`. -/
theorem hasGradientAt_iPilaMeritSmooth {z : WithLp 2 (H × H)}
    (hf₀ : DifferentiableAt ℝ f₀ z.fst) : HasGradientAt (iPilaMeritSmooth f₀)
      (WithLp.toLp 2 (gradient f₀ z.fst + (z.fst - z.snd), z.snd - z.fst)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let fstL : WithLp 2 (H × H) →L[ℝ] H := WithLp.fstL 2 ℝ H H
  let diffL : WithLp 2 (H × H) →L[ℝ] H := fstL - WithLp.sndL 2 ℝ H H
  have h1 : HasFDerivAt (fun w : WithLp 2 (H × H) ↦ f₀ w.fst)
      ((InnerProductSpace.toDual ℝ H (gradient f₀ z.fst)).comp fstL) z :=
    hf₀.hasGradientAt.hasFDerivAt.comp z fstL.hasFDerivAt
  have hq : HasGradientAt (fun u : H ↦ (1 : ℝ) / 2 * ‖u‖ ^ 2)
      (z.fst - z.snd) (z.fst - z.snd) := by
    simpa [one_smul] using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (0 : ℝ) (z.fst - z.snd)
  have h2_comp : HasFDerivAt ((fun u : H ↦ (1 : ℝ) / 2 * ‖u‖ ^ 2) ∘ diffL)
      ((InnerProductSpace.toDual ℝ H (z.fst - z.snd)).comp diffL) z :=
    hq.hasFDerivAt.comp z diffL.hasFDerivAt
  have hsum : HasFDerivAt (iPilaMeritSmooth f₀)
      (((InnerProductSpace.toDual ℝ H (gradient f₀ z.fst)).comp fstL) +
        ((InnerProductSpace.toDual ℝ H (z.fst - z.snd)).comp diffL)) z := h1.add h2_comp
  convert hsum using 1; ext w
  change ⟪WithLp.toLp 2 (gradient f₀ z.fst + (z.fst - z.snd), z.snd - z.fst), w⟫ =
    ⟪gradient f₀ z.fst, w.fst⟫ + ⟪z.fst - z.snd, w.fst - w.snd⟫
  rw [WithLp.prod_inner_apply]
  change ⟪gradient f₀ z.fst + (z.fst - z.snd), w.fst⟫ + ⟪z.snd - z.fst, w.snd⟫ = _
  rw [inner_add_left, inner_sub_right, (by abel : z.snd - z.fst = -(z.fst - z.snd)),
    inner_neg_left]; ring
/-- Explicit gradient formula $\nabla \Phi_0(x, s) = (\nabla f_0(x) + x - s, s - x)$. -/
theorem gradient_iPilaMeritSmooth (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) {z : WithLp 2 (H × H)}
    (hz : z ∈ prodWithLp (effectiveDomain f₁) Set.univ) : gradient (iPilaMeritSmooth f₀) z =
      WithLp.toLp 2 (gradient f₀ z.fst + (z.fst - z.snd), z.snd - z.fst) :=
  (hasGradientAt_iPilaMeritSmooth
    ((hsm.contDiffAt_of_mem_effectiveDomain hz.1).differentiableAt one_ne_zero)).gradient
/-- `(L + 2)`-Lipschitz continuity of `gradient (iPilaMeritSmooth f₀)` on `dom(f₁) × H`. -/
theorem norm_gradient_iPilaMeritSmooth_sub_le (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L) {z z_bar : WithLp 2 (H × H)}
    (hz : z ∈ prodWithLp (effectiveDomain f₁) Set.univ)
    (hz_bar : z_bar ∈ prodWithLp (effectiveDomain f₁) Set.univ) :
    ‖gradient (iPilaMeritSmooth f₀) z - gradient (iPilaMeritSmooth f₀) z_bar‖ ≤
      (L + 2) * ‖z - z_bar‖ := by
  rw [gradient_iPilaMeritSmooth hsm hz, gradient_iPilaMeritSmooth hsm hz_bar]
  set dg : H := gradient f₀ z.fst - gradient f₀ z_bar.fst
  set dx : H := z.fst - z_bar.fst; set ds : H := z.snd - z_bar.snd
  have hdecomp : WithLp.toLp 2 (gradient f₀ z.fst + (z.fst - z.snd), z.snd - z.fst) -
      WithLp.toLp 2 (gradient f₀ z_bar.fst + (z_bar.fst - z_bar.snd), z_bar.snd - z_bar.fst) =
      WithLp.toLp 2 (dg, 0) + WithLp.toLp 2 (dx, ds) + WithLp.toLp 2 (-ds, -dx) := by
    apply WithLp.ofLp_injective 2; ext <;> dsimp [dg, dx, ds] <;> abel
  have hn1 : ‖(WithLp.toLp 2 (dg, (0 : H)) : WithLp 2 (H × H))‖ = ‖dg‖ := by
    rw [WithLp.prod_norm_eq_of_L2]; change Real.sqrt (‖dg‖ ^ 2 + ‖(0 : H)‖ ^ 2) = ‖dg‖
    rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg dg)]
  have hn2 : ‖(WithLp.toLp 2 (dx, ds) : WithLp 2 (H × H))‖ = ‖z - z_bar‖ := rfl
  have hn3 : ‖(WithLp.toLp 2 (-ds, -dx) : WithLp 2 (H × H))‖ = ‖z - z_bar‖ := by
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖-ds‖ ^ 2 + ‖-dx‖ ^ 2) = Real.sqrt (‖dx‖ ^ 2 + ‖ds‖ ^ 2)
    rw [norm_neg, norm_neg, add_comm]
  have hdx_le : ‖dx‖ ≤ ‖z - z_bar‖ := by
    rw [WithLp.prod_norm_eq_of_L2]; exact (Real.sqrt_sq (norm_nonneg dx)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  have hdg_le : ‖dg‖ ≤ L * ‖z - z_bar‖ :=
    (hlip.2 z.fst hz.1 z_bar.fst hz_bar.1).trans (mul_le_mul_of_nonneg_left hdx_le hlip.1.le)
  rw [hdecomp]
  have htri := (norm_add_le (WithLp.toLp 2 (dg, (0 : H)) + WithLp.toLp 2 (dx, ds))
    (WithLp.toLp 2 (-ds, -dx))).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [hn1, hn2, hn3] at htri; linarith
/-- Quadratic upper bound for `iPilaMeritSmooth f₀` with constant `L + 2` on `dom(f₁) × H`. -/
theorem iPilaMeritSmooth_le_quadratic (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    {z w : WithLp 2 (H × H)} (hz : z ∈ prodWithLp (effectiveDomain f₁) Set.univ)
    (hw : w ∈ prodWithLp (effectiveDomain f₁) Set.univ) : iPilaMeritSmooth f₀ w ≤
      iPilaMeritSmooth f₀ z + ⟪gradient (iPilaMeritSmooth f₀) z, w - z⟫ +
        (L + 2) / 2 * ‖w - z‖ ^ 2 := by
  have hdf₀ := descent_lemma_on_effectiveDomain hf₁ hsm hlip hz.1 hw.1
  set dx : H := w.fst - z.fst; set ds : H := w.snd - z.snd
  have hwz_sq : ‖w - z‖ ^ 2 = ‖dx‖ ^ 2 + ‖ds‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (w - z)
  have hL_le : L / 2 * ‖dx‖ ^ 2 ≤ L / 2 * ‖w - z‖ ^ 2 := mul_le_mul_of_nonneg_left
    (by rw [hwz_sq]; exact le_add_of_nonneg_right (sq_nonneg _)) (by linarith [hlip.1])
  have hquad_eq : 1 / 2 * ‖w.fst - w.snd‖ ^ 2 = 1 / 2 * ‖z.fst - z.snd‖ ^ 2 +
      ⟪z.fst - z.snd, dx⟫ + ⟪z.snd - z.fst, ds⟫ + 1 / 2 * ‖dx - ds‖ ^ 2 := by
    have hin : ⟪z.fst - z.snd, dx - ds⟫ = ⟪z.fst - z.snd, dx⟫ + ⟪z.snd - z.fst, ds⟫ := by
      rw [inner_sub_right, (by abel : z.snd - z.fst = -(z.fst - z.snd)), inner_neg_left]; ring
    rw [(by dsimp [dx, ds]; abel : w.fst - w.snd = (z.fst - z.snd) + (dx - ds)),
      norm_add_sq_real, hin]; ring
  have hpar : 1 / 2 * ‖dx - ds‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
    have hp := parallelogram_law_with_norm ℝ dx ds; rw [hwz_sq]; nlinarith [sq_nonneg ‖dx + ds‖]
  have hinner : ⟪gradient (iPilaMeritSmooth f₀) z, w - z⟫ =
      ⟪gradient f₀ z.fst + (z.fst - z.snd), dx⟫ + ⟪z.snd - z.fst, ds⟫ := by
    rw [gradient_iPilaMeritSmooth hsm hz, WithLp.prod_inner_apply]; rfl
  rw [iPilaMeritSmooth, iPilaMeritSmooth, hquad_eq, hinner, inner_add_left]; linarith
end MeritRegularityAndCalculus

section DirectionalDerivative
/-- One-sided right directional derivative $f_1'(x; d_x)$ in `EReal`. -/
noncomputable def convexRightDeriv {H : Type*} [Add H] [SMul ℝ H]
    (f₁ : H → EReal) (x d_x : H) : EReal := ⨅ t : {t : ℝ // 0 < t},
      ((t.val⁻¹ : ℝ) : EReal) * (f₁ (x + t.val • d_x) - ((f₁ x).toReal : EReal))
private lemma convex_quotient_monotone {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f₁ : H → EReal} (hf₁ : IsProperClosedConvex f₁) {x : H} (hx : x ∈ effectiveDomain f₁)
    (d_x : H) : Monotone (fun t : {t : ℝ // 0 < t} ↦
      ((t.val⁻¹ : ℝ) : EReal) * (f₁ (x + t.val • d_x) - ((f₁ x).toReal : EReal))) := by
  intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hle; change t₁ ≤ t₂ at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · dsimp only; by_cases htop₂ : f₁ (x + t₂ • d_x) = ⊤
    · rw [htop₂, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 ht₂)]; exact le_top
    · set θ : ℝ := t₁ / t₂
      have hθ_pos : 0 < θ := div_pos ht₁ ht₂; have hθ_lt1 : θ < 1 := (div_lt_one ht₂).2 hlt
      have hcomb : x + t₁ • d_x = (1 - θ) • x + θ • (x + t₂ • d_x) := by
        rw [smul_add, sub_smul, one_smul, smul_smul, div_mul_cancel₀ t₁ ht₂.ne']; abel
      have hepi := hcomb ▸ TauCeti.le_coe_of_convex_epigraph hf₁.convex_epigraph hx htop₂
        (by linarith : 0 ≤ 1 - θ) hθ_pos.le (by ring)
      have htop₁ : f₁ (x + t₁ • d_x) ≠ ⊤ := fun h1 ↦ EReal.coe_ne_top _ (top_le_iff.1 (h1 ▸ hepi))
      have h1_coe := EReal.coe_toReal htop₁ (hf₁.ne_bot _)
      have h2_coe := EReal.coe_toReal htop₂ (hf₁.ne_bot _)
      have hepi_r := EReal.coe_le_coe_iff.1 (h1_coe.trans_le hepi)
      rw [← h1_coe, ← h2_coe, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul,
        ← EReal.coe_mul, EReal.coe_le_coe_iff]
      have hmul := mul_le_mul_of_nonneg_left (by dsimp only [θ] at hepi_r; linarith :
        (f₁ (x + t₁ • d_x)).toReal - (f₁ x).toReal ≤
          (t₁ / t₂) * ((f₁ (x + t₂ • d_x)).toReal - (f₁ x).toReal)) (inv_pos.2 ht₁).le
      rwa [(by field_simp [ht₁.ne', ht₂.ne'] :
        t₁⁻¹ * ((t₁ / t₂) * ((f₁ (x + t₂ • d_x)).toReal - (f₁ x).toReal)) =
          t₂⁻¹ * ((f₁ (x + t₂ • d_x)).toReal - (f₁ x).toReal))] at hmul
/-- Existence of the right-hand difference-quotient limit of `f₁` at `x ∈ dom(f₁)` as `λ → 0⁺`. -/
theorem tendsto_convexRightDeriv_nhdsWithin_pos {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f₁ : H → EReal}
    (hf₁ : IsProperClosedConvex f₁) {x : H} (hx : x ∈ effectiveDomain f₁) (d_x : H) :
    Tendsto (fun lam : ℝ ↦ ((lam⁻¹ : ℝ) : EReal) * (f₁ (x + lam • d_x) - ((f₁ x).toReal : EReal)))
      (𝓝[>] 0) (𝓝 (convexRightDeriv f₁ x d_x)) := fun U hU ↦ by
  obtain ⟨⟨t₀, ht₀⟩, hm⟩ := Filter.mem_atBot_sets.1
    (tendsto_atBot_iInf (convex_quotient_monotone hf₁ hx d_x) hU)
  exact mem_nhdsWithin.2 ⟨Iio t₀, isOpen_Iio, ht₀, fun lam ⟨hlt, hp⟩ ↦ hm ⟨lam, hp⟩ hlt.le⟩
/-- Convex secant bound $f_1'(x; y - x) \le f_1(y) - f_1(x)$ for `y ∈ effectiveDomain f₁`. -/
theorem convexRightDeriv_sub_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f₁ : H → EReal} (hf₁ : IsProperClosedConvex f₁) (x : H) {y : H}
    (hy : y ∈ effectiveDomain f₁) :
    convexRightDeriv f₁ x (y - x) ≤ (((f₁ y).toReal - (f₁ x).toReal : ℝ) : EReal) := by
  rw [convexRightDeriv]; refine (iInf_le _ ⟨1, one_pos⟩).trans_eq ?_; dsimp only
  rw [inv_one, EReal.coe_one, one_mul, one_smul, add_sub_cancel]
  conv_lhs => arg 1; rw [← EReal.coe_toReal hy (hf₁.ne_bot y)]
  rw [← EReal.coe_sub]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
/-- Directional derivative $\Phi'(x, s; d_x, d_s)$ of `iPilaMerit f₀ f₁` in `EReal`. -/
noncomputable def iPilaMeritDirDeriv (f₀ : H → ℝ) (f₁ : H → EReal) (x s d_x d_s : H) : EReal :=
  convexRightDeriv f₁ x d_x + ((⟪gradient f₀ x + (x - s), d_x⟫ + ⟪s - x, d_s⟫ : ℝ) : EReal)
/-- **Existence of the directional derivative limit of `iPilaMerit` as `λ → 0⁺`**. -/
theorem tendsto_iPilaMerit_quotient_nhdsWithin_pos (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) {x : H} (s d_x d_s : H)
    (hx : x ∈ effectiveDomain f₁) : Tendsto (fun lam : ℝ ↦ ((lam⁻¹ : ℝ) : EReal) *
        (iPilaMerit f₀ f₁ (WithLp.toLp 2 (x + lam • d_x, s + lam • d_s)) -
          ((iPilaMerit f₀ f₁ (WithLp.toLp 2 (x, s))).toReal : EReal)))
      (𝓝[>] 0) (𝓝 (iPilaMeritDirDeriv f₀ f₁ x s d_x d_s)) := by
  let z₀ : WithLp 2 (H × H) := WithLp.toLp 2 (x, s)
  let d : WithLp 2 (H × H) := WithLp.toLp 2 (d_x, d_s)
  let L₂ : ℝ := ⟪gradient f₀ x + (x - s), d_x⟫ + ⟪s - x, d_s⟫
  have hgrad := hasGradientAt_iPilaMeritSmooth (z := z₀)
    ((hsm.contDiffAt_of_mem_effectiveDomain hx).differentiableAt one_ne_zero)
  have hline : HasDerivAt (fun lam : ℝ ↦ z₀ + lam • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z₀
  have hgrad0 : HasFDerivAt (iPilaMeritSmooth f₀)
      (InnerProductSpace.toDual ℝ (WithLp 2 (H × H))
        (WithLp.toLp 2 (gradient f₀ z₀.fst + (z₀.fst - z₀.snd), z₀.snd - z₀.fst)))
      (z₀ + (0 : ℝ) • d) := by simpa only [zero_smul, add_zero] using hgrad.hasFDerivAt
  have hderiv_sm : HasDerivAt (fun lam : ℝ ↦ iPilaMeritSmooth f₀ (z₀ + lam • d)) L₂ 0 := by
    have hc := hgrad0.comp_hasDerivAt 0 hline
    have heq : (InnerProductSpace.toDual ℝ (WithLp 2 (H × H))
        (WithLp.toLp 2 (gradient f₀ z₀.fst + (z₀.fst - z₀.snd), z₀.snd - z₀.fst))) d = L₂ := by
      rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]; rfl
    rwa [heq] at hc
  have hslope_sm : Tendsto (fun lam : ℝ ↦
      lam⁻¹ * (iPilaMeritSmooth f₀ (z₀ + lam • d) - iPilaMeritSmooth f₀ z₀))
      (𝓝[>] 0) (𝓝 L₂) := by
    simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.1 hderiv_sm).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hsum : Tendsto (fun lam : ℝ ↦
      ((lam⁻¹ : ℝ) : EReal) * (f₁ (x + lam • d_x) - ((f₁ x).toReal : EReal)) +
        ((lam⁻¹ * (iPilaMeritSmooth f₀ (z₀ + lam • d) - iPilaMeritSmooth f₀ z₀) : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (iPilaMeritDirDeriv f₀ f₁ x s d_x d_s)) := by
    rw [iPilaMeritDirDeriv]
    exact (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot L₂))
      (Or.inr (EReal.coe_ne_top L₂))).tendsto.comp
      ((tendsto_convexRightDeriv_nhdsWithin_pos hf₁ hx d_x).prodMk_nhds
        ((continuous_coe_real_ereal.tendsto L₂).comp hslope_sm))
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  have hlin_pt : WithLp.toLp 2 (x + lam • d_x, s + lam • d_s) = z₀ + lam • d :=
    WithLp.ofLp_injective 2 rfl
  rw [hlin_pt, toReal_iPilaMerit f₀ (z := z₀) (hf₁.ne_bot x) hx, iPilaMerit_eq_smooth_add]
  change _ = ((lam⁻¹ : ℝ) : EReal) *
    ((iPilaMeritSmooth f₀ (z₀ + lam • d) : EReal) + f₁ (x + lam • d_x) -
      ((iPilaMeritSmooth f₀ z₀ + (f₁ x).toReal : ℝ) : EReal))
  cases hu : f₁ (x + lam • d_x) using EReal.rec with
  | bot => exact False.elim (hf₁.ne_bot _ hu)
  | top =>
    rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 hlam), EReal.top_add_coe,
      EReal.coe_add_top, EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 hlam)]
  | coe r => simp only [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_mul]; congr 1; ring
/-- Upper bound on $\Phi'(x, s; y - x, d_s)$ for any `y ∈ effectiveDomain f₁` and arbitrary `d_s`.
-/
theorem iPilaMeritDirDeriv_sub_le (hf₁ : IsProperClosedConvex f₁) (x s : H) {y : H} (d_s : H)
    (hy : y ∈ effectiveDomain f₁) : iPilaMeritDirDeriv f₀ f₁ x s (y - x) d_s ≤
      (((f₁ y).toReal - (f₁ x).toReal + ⟪gradient f₀ x + (x - s), y - x⟫ +
        ⟪s - x, d_s⟫ : ℝ) : EReal) := by
  rw [iPilaMeritDirDeriv]
  exact (add_le_add_left (convexRightDeriv_sub_le hf₁ x hy) _).trans_eq
    (by simp only [← EReal.coe_add, add_assoc])
/-- Extended-real form of `iPilaMeritDirDeriv_sub_le` for `x, y ∈ effectiveDomain f₁`. -/
theorem iPilaMeritDirDeriv_sub_le_ereal (hf₁ : IsProperClosedConvex f₁) {x y : H} (s d_s : H)
    (hx : x ∈ effectiveDomain f₁) (hy : y ∈ effectiveDomain f₁) :
    iPilaMeritDirDeriv f₀ f₁ x s (y - x) d_s ≤
      f₁ y - f₁ x + ((⟪gradient f₀ x + (x - s), y - x⟫ + ⟪s - x, d_s⟫ : ℝ) : EReal) := by
  refine (iPilaMeritDirDeriv_sub_le hf₁ x s d_s hy).trans_eq ?_
  conv_rhs =>
    arg 1; rw [← EReal.coe_toReal hx (hf₁.ne_bot x), ← EReal.coe_toReal hy (hf₁.ne_bot y),
      ← EReal.coe_sub]
  rw [← EReal.coe_add, add_assoc]
end DirectionalDerivative

section SearchDirectionAndDescent
/-- Primal search-direction component $d_x = \tilde{y} - x$. -/
def iPilaDirX {H : Type*} [Sub H] (x y_tilde : H) : H := y_tilde - x
/-- Definitional unfolding of `iPilaDirX`. -/
theorem iPilaDirX_def {H : Type*} [Sub H] (x y_tilde : H) :
    iPilaDirX x y_tilde = y_tilde - x := rfl
/-- Auxiliary search-direction component
$d_s = (1 + \beta / \alpha)(\tilde{y} - x) + \gamma(x - s)$. -/
noncomputable def iPilaDirS {H : Type*} [Sub H] [Add H] [SMul ℝ H]
    (α β γ : ℝ) (x s y_tilde : H) : H := (1 + β / α) • (y_tilde - x) + γ • (x - s)
/-- Joint search direction $d = (d_x, d_s)$ in `WithLp 2 (H × H)`. -/
noncomputable def iPilaDir {H : Type*} [Sub H] [Add H] [SMul ℝ H]
    (α β γ : ℝ) (x s y_tilde : H) : WithLp 2 (H × H) :=
  WithLp.toLp 2 (iPilaDirX x y_tilde, iPilaDirS α β γ x s y_tilde)
@[simp, grind =] theorem iPilaDir_fst {H : Type*} [Sub H] [Add H] [SMul ℝ H]
    (α β γ : ℝ) (x s y_tilde : H) : (iPilaDir α β γ x s y_tilde).fst = iPilaDirX x y_tilde := rfl
@[simp, grind =] theorem iPilaDir_snd {H : Type*} [Sub H] [Add H] [SMul ℝ H]
    (α β γ : ℝ) (x s y_tilde : H) :
    (iPilaDir α β γ x s y_tilde).snd = iPilaDirS α β γ x s y_tilde := rfl

section HilbertDirection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f₀ : H → ℝ} {f₁ : H → EReal}
/-- Line-search reference quantity $\Delta = h(\tilde{y}; x, s) - \gamma \|x - s\|^2$. -/
noncomputable def iPilaDelta (f₀ : H → ℝ) (f₁ : H → EReal) (α β γ : ℝ) (x s y_tilde : H) : ℝ :=
  (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal - γ * ‖x - s‖ ^ 2
/-- Definitional unfolding of `iPilaDelta`. -/
theorem iPilaDelta_def (f₀ : H → ℝ) (f₁ : H → EReal) (α β γ : ℝ) (x s y_tilde : H) :
    iPilaDelta f₀ f₁ α β γ x s y_tilde =
      (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal - γ * ‖x - s‖ ^ 2 := rfl
/-- Linearized secant upper bound
$f_1(\tilde{y}) - f_1(x) + \langle \nabla \Phi_0(x, s), d \rangle \le \Delta$. -/
theorem iPila_linearized_bound_le_delta {α : ℝ} (β γ : ℝ) (hf₁ : IsProperClosedConvex f₁)
    (hα : 0 < α) (x s : H) {y_tilde : H} (hy_dom : y_tilde ∈ effectiveDomain f₁) :
    (f₁ y_tilde).toReal - (f₁ x).toReal + ⟪gradient f₀ x + (x - s), iPilaDirX x y_tilde⟫ +
        ⟪s - x, iPilaDirS α β γ x s y_tilde⟫ ≤ iPilaDelta f₀ f₁ α β γ x s y_tilde := by
  rw [iPilaDelta, toReal_inertialSubproblem f₀ α β x s (hf₁.ne_bot y_tilde) hy_dom,
    iPilaDirX, iPilaDirS]
  have hin1 : ⟪gradient f₀ x + (x - s), y_tilde - x⟫ =
      ⟪gradient f₀ x, y_tilde - x⟫ + ⟪x - s, y_tilde - x⟫ := inner_add_left _ _ _
  have hin2 : ⟪s - x, (1 + β / α) • (y_tilde - x) + γ • (x - s)⟫ =
      -(1 + β / α) * ⟪x - s, y_tilde - x⟫ - γ * ‖x - s‖ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      (by abel : s - x = -(x - s)), inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq]
    ring
  have hin3 : ⟪gradient f₀ x - (β / α) • (x - s), y_tilde - x⟫ =
      ⟪gradient f₀ x, y_tilde - x⟫ - (β / α) * ⟪x - s, y_tilde - x⟫ := by
    rw [inner_sub_left, real_inner_smul_left]
  have hquad_nn : 0 ≤ 1 / (2 * α) * ‖y_tilde - x‖ ^ 2 := by positivity
  linarith
/-- Directional derivative upper bound $\Phi'(x, s; d_x, d_s) \le \Delta$. -/
theorem iPilaMeritDirDeriv_le_iPilaDelta {α : ℝ} (β γ : ℝ) (hf₁ : IsProperClosedConvex f₁)
    (hα : 0 < α) (x s : H) {y_tilde : H} (hy_dom : y_tilde ∈ effectiveDomain f₁) :
    iPilaMeritDirDeriv f₀ f₁ x s (iPilaDirX x y_tilde) (iPilaDirS α β γ x s y_tilde) ≤
      (iPilaDelta f₀ f₁ α β γ x s y_tilde : EReal) :=
  (iPilaMeritDirDeriv_sub_le hf₁ x s _ hy_dom).trans
    (EReal.coe_le_coe_iff.2 (iPila_linearized_bound_le_delta β γ hf₁ hα x s hy_dom))
/-- Pointwise quadratic upper bound on `iPilaDelta`. -/
theorem iPilaDelta_le_neg_norm_sq_gamma {α α_max β γ τ : ℝ} (hf₁ : IsProperClosedConvex f₁)
    (hα : 0 < α) (hα_hi : α ≤ α_max) (hτ : 0 ≤ τ) {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) : iPilaDelta f₀ f₁ α β γ x s y_tilde ≤
      -(inexactTheta τ / (2 * α_max)) * ‖y_tilde - x‖ ^ 2 - γ * ‖x - s‖ ^ 2 := by
  have hd3 := inexact_dist_approx_sq_le hf₁ hα hτ hx hy
  have hmul := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (inexactTheta_pos hτ).le (by positivity) (by linarith :
      2 * α ≤ 2 * α_max)) (sq_nonneg ‖y_tilde - x‖)
  rw [iPilaDelta]; linarith
/-- Uniform quadratic upper bound on `iPilaDelta` for `γ_min ≤ γ`. -/
theorem iPilaDelta_le_neg_norm_sq {α α_max β γ γ_min τ : ℝ} (hf₁ : IsProperClosedConvex f₁)
    (hα : 0 < α) (hα_hi : α ≤ α_max) (hγ_lo : γ_min ≤ γ) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) : iPilaDelta f₀ f₁ α β γ x s y_tilde ≤
      -(inexactTheta τ / (2 * α_max)) * ‖y_tilde - x‖ ^ 2 - γ_min * ‖x - s‖ ^ 2 := by
  linarith [iPilaDelta_le_neg_norm_sq_gamma (γ := γ) hf₁ hα hα_hi hτ hx hy,
    mul_le_mul_of_nonneg_right hγ_lo (sq_nonneg ‖x - s‖)]
/-- Nonpositivity $\Delta \le 0$ for `0 ≤ γ`. -/
theorem iPilaDelta_nonpos {α β γ τ : ℝ} (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hτ : 0 ≤ τ) {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    iPilaDelta f₀ f₁ α β γ x s y_tilde ≤ 0 := by
  rw [iPilaDelta]
  linarith [toReal_inertialSubproblem_nonpos_of_isInexactInertialProx hf₁ hα hτ hx hy,
    mul_nonneg hγ (sq_nonneg ‖x - s‖)]
/-- Strict negativity $\Delta < 0$ when `0 < γ_min ≤ γ` and `y_tilde ≠ x ∨ x ≠ s`. -/
theorem iPilaDelta_lt_zero {α α_max β γ γ_min τ : ℝ} (hf₁ : IsProperClosedConvex f₁)
    (hα : 0 < α) (hα_hi : α ≤ α_max) (hγ_min : 0 < γ_min) (hγ_lo : γ_min ≤ γ) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) (hne : y_tilde ≠ x ∨ x ≠ s) :
    iPilaDelta f₀ f₁ α β γ x s y_tilde < 0 := by
  have hle := iPilaDelta_le_neg_norm_sq hf₁ hα hα_hi hγ_lo hτ hx hy
  have ha_pos : 0 < inexactTheta τ / (2 * α_max) := div_pos (inexactTheta_pos hτ) (by linarith)
  rcases hne with hyx | hxs
  · linarith [mul_pos ha_pos (sq_pos_of_pos (norm_sub_pos_iff.2 hyx)),
      mul_nonneg hγ_min.le (sq_nonneg ‖x - s‖)]
  · linarith [mul_nonneg ha_pos.le (sq_nonneg ‖y_tilde - x‖),
      mul_pos hγ_min (sq_pos_of_pos (norm_sub_pos_iff.2 hxs))]
/-- **Strict descent direction property**: $\Phi'(x, s; d_x, d_s) < 0$ for `0 < γ_min ≤ γ`. -/
theorem iPilaMeritDirDeriv_lt_zero {α α_max β γ γ_min τ : ℝ} (hf₁ : IsProperClosedConvex f₁)
    (hα : 0 < α) (hα_hi : α ≤ α_max) (hγ_min : 0 < γ_min) (hγ_lo : γ_min ≤ γ) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) (hne : y_tilde ≠ x ∨ x ≠ s) :
    iPilaMeritDirDeriv f₀ f₁ x s (iPilaDirX x y_tilde) (iPilaDirS α β γ x s y_tilde) < 0 :=
  (iPilaMeritDirDeriv_le_iPilaDelta β γ hf₁ hα x s hy.1).trans_lt
    (EReal.coe_lt_coe_iff.2 (iPilaDelta_lt_zero hf₁ hα hα_hi hγ_min hγ_lo hτ hx hy hne))
end HilbertDirection

/-- **Counterexample at $\gamma_{\min} = 0$**: on `H = ℝ` with $f_0(t) = \tfrac{1}{2}t^2$,
$f_1 \equiv 0$, $x = 0$, $s = 1$, $\alpha = \alpha_{\max} = 1$, $\beta = \gamma_{\min} = \gamma =
\tau = 0$, and $\tilde{y} = 0$, $x \ne s$ yet $\Phi'(x, s; d_x, d_s) = 0$. -/
theorem exists_counterexample_iPila_dirDeriv_gamma_zero :
    ∃ (f₀ : ℝ → ℝ) (f₁ : ℝ → EReal) (α α_max β γ γ_min τ x s y_tilde : ℝ),
      IsProperClosedConvex f₁ ∧ IsSmoothOnDomainClosure f₀ f₁ Set.univ ∧
        HasLipschitzGradOnDomain f₀ f₁ 1 ∧ IsCompositeBoundedBelow f₀ f₁ ∧
        0 < α ∧ α ≤ α_max ∧ 0 ≤ β ∧ 0 ≤ γ_min ∧ γ_min ≤ γ ∧ 0 ≤ τ ∧
        x ∈ effectiveDomain f₁ ∧ IsInexactInertialProx f₀ f₁ α β τ x s y_tilde ∧
        (y_tilde ≠ x ∨ x ≠ s) ∧
        iPilaMeritDirDeriv f₀ f₁ x s (iPilaDirX x y_tilde) (iPilaDirS α β γ x s y_tilde) = 0 := by
  let f₀ : ℝ → ℝ := fun t ↦ 1 / 2 * t ^ 2; let f₁ : ℝ → EReal := fun _ ↦ 0
  have hf₁ : IsProperClosedConvex f₁ :=
    ⟨isProperPotential_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩,
      lowerSemicontinuous_const, fun ⟨_, _⟩ hr₁ ⟨_, _⟩ hr₂ _ _ ha hb _ ↦
        EReal.coe_nonneg.2 (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.1 hr₁))
          (mul_nonneg hb (EReal.coe_nonneg.1 hr₂)))⟩
  have hsm : IsSmoothOnDomainClosure f₀ f₁ Set.univ :=
    ⟨isOpen_univ, subset_univ _, (contDiff_const.mul ((contDiff_id (𝕜 := ℝ)).pow 2)).contDiffOn⟩
  have hgrad : ∀ t : ℝ, gradient f₀ t = t := fun t ↦ by
    have heq : f₀ = fun y : ℝ ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by ext y; simp [f₀, Real.norm_eq_abs]
    rw [heq, TauCeti.gradient_mul_norm_sq_add, one_smul]
  have hlip : HasLipschitzGradOnDomain f₀ f₁ 1 :=
    ⟨one_pos, fun t₁ _ t₂ _ ↦ by rw [hgrad, hgrad, one_mul]⟩
  have hbdd : IsCompositeBoundedBelow f₀ f₁ := ⟨0, fun t ↦ by
    rw [TauCeti.erealCompositeObj_def, add_zero, EReal.coe_le_coe_iff]; dsimp [f₀]; positivity⟩
  have hy_exact : (0 : ℝ) = exactInertialProx f₀ f₁ 1 0 0 1 := by
    rw [eq_exactInertialProx_iff_mem_subdifferential_f₁ hf₁ one_pos, hgrad 0,
      TauCeti.mem_subdifferential_iff]; simp [f₁]
  have hy_inex : IsInexactInertialProx f₀ f₁ 1 0 0 0 1 0 := by
    have hex := isInexactInertialProx_exactInertialProx (f₀ := f₀) (β := 0) hf₁ one_pos le_rfl
      (x := (0 : ℝ)) (1 : ℝ) EReal.zero_ne_top
    rwa [← hy_exact] at hex
  have hcrd : convexRightDeriv f₁ 0 0 = 0 := by
    rw [convexRightDeriv]; simp_rw [fun t : {t : ℝ // 0 < t} ↦
      (by simp [f₁] : ((t.val⁻¹ : ℝ) : EReal) * (f₁ (0 + t.val • (0 : ℝ)) -
        ((f₁ 0).toReal : EReal)) = 0)]
    have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, one_pos⟩⟩; exact iInf_const
  have hdir0 : iPilaMeritDirDeriv f₀ f₁ 0 1 (iPilaDirX 0 0) (iPilaDirS 1 0 0 0 1 0) = 0 := by
    rw [iPilaMeritDirDeriv, iPilaDirX, iPilaDirS, sub_self, smul_zero, zero_smul,
      add_zero, inner_zero_right, inner_zero_right, add_zero, hcrd, EReal.coe_zero, add_zero]
  exact ⟨f₀, f₁, 1, 1, 0, 0, 0, 0, 0, 1, 0, hf₁, hsm, hlip, hbdd, one_pos, le_rfl, le_rfl,
    le_rfl, le_rfl, le_rfl, EReal.zero_ne_top, hy_inex, Or.inr zero_ne_one, hdir0⟩
end SearchDirectionAndDescent

section ArmijoBacktracking
section ArmijoDefs
variable {E : Type*} [SeminormedAddCommGroup E] [SMul ℝ E]
/-- Generalized Armijo condition $\Phi(x + \lambda d_x, s + \lambda d_s) \le \Phi(x, s) + \sigma
\lambda \Delta$. -/
def IsArmijoStep (f₀ : E → ℝ) (f₁ : E → EReal) (σ Δ : ℝ) (x s d_x d_s : E) (lam : ℝ) : Prop :=
  iPilaMerit f₀ f₁ (WithLp.toLp 2 (x + lam • d_x, s + lam • d_s)) ≤
    iPilaMerit f₀ f₁ (WithLp.toLp 2 (x, s)) + ((σ * lam * Δ : ℝ) : EReal)
@[simp, grind =] theorem isArmijoStep_iff {f₀ : E → ℝ} {f₁ : E → EReal} {σ Δ : ℝ}
    {x s d_x d_s : E} {lam : ℝ} : IsArmijoStep f₀ f₁ σ Δ x s d_x d_s lam ↔
      iPilaMerit f₀ f₁ (WithLp.toLp 2 (x + lam • d_x, s + lam • d_s)) ≤
        iPilaMerit f₀ f₁ (WithLp.toLp 2 (x, s)) + ((σ * lam * Δ : ℝ) : EReal) := Iff.rfl
/-- Accepted steplength $\lambda^+ = \delta_{\mathrm{ls}}^{m^*}$ from Armijo backtracking. -/
noncomputable def armijoBacktrackStep (f₀ : E → ℝ) (f₁ : E → EReal) (σ δ_ls Δ : ℝ)
    (x s d_x d_s : E) : ℝ :=
  @dite ℝ (∃ m : ℕ, IsArmijoStep f₀ f₁ σ Δ x s d_x d_s (δ_ls ^ m)) (Classical.propDecidable _)
    (fun h ↦ δ_ls ^ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 1)
/-- When an Armijo exponent exists, `armijoBacktrackStep` equals `δ_ls ^ Nat.find h`. -/
theorem armijoBacktrackStep_eq_pow_find {f₀ : E → ℝ} {f₁ : E → EReal} {σ δ_ls Δ : ℝ}
    {x s d_x d_s : E} (h : ∃ m : ℕ, IsArmijoStep f₀ f₁ σ Δ x s d_x d_s (δ_ls ^ m)) :
    armijoBacktrackStep f₀ f₁ σ δ_ls Δ x s d_x d_s =
      δ_ls ^ @Nat.find _ (Classical.decPred _) h := by
  dsimp only [armijoBacktrackStep]; cases Classical.propDecidable _ with
  | isFalse hnot => exact False.elim (hnot h) | isTrue _ => rfl
/-- For any `δ_ls ∈ Ioo (0 : ℝ) 1`, `armijoBacktrackStep` lies in `Ioc (0 : ℝ) 1`. -/
theorem armijoBacktrackStep_mem_Ioc (f₀ : E → ℝ) (f₁ : E → EReal) (σ : ℝ) {δ_ls : ℝ} (Δ : ℝ)
    (x s d_x d_s : E) (hδ : δ_ls ∈ Ioo (0 : ℝ) 1) :
    armijoBacktrackStep f₀ f₁ σ δ_ls Δ x s d_x d_s ∈ Ioc (0 : ℝ) 1 := by
  dsimp only [armijoBacktrackStep]; cases Classical.propDecidable _ with
  | isTrue _ => exact ⟨pow_pos hδ.1 _, pow_le_one₀ hδ.1.le hδ.2.le⟩
  | isFalse _ => exact ⟨one_pos, le_rfl⟩
end ArmijoDefs
/-- Search-direction norm comparison constant $C > 0$. -/
noncomputable def iPilaDirConstC (α_min α_max β_max γ_max τ : ℝ) : ℝ :=
  1 / max ((1 + (1 + β_max / α_min) ^ 2 + (1 + β_max / α_min) * γ_max) /
    (inexactTheta τ / (2 * α_max))) (γ_max + (1 + β_max / α_min))
/-- Strict positivity `0 < iPilaDirConstC α_min α_max β_max γ_max τ`. -/
theorem iPilaDirConstC_pos {α_min α_max β_max γ_max τ : ℝ}
    (hα_min : 0 < α_min) (hβ_max : 0 ≤ β_max) (hγ_max : 0 ≤ γ_max) :
    0 < iPilaDirConstC α_min α_max β_max γ_max τ :=
  one_div_pos.2 (lt_of_lt_of_le (by positivity : 0 < γ_max + (1 + β_max / α_min))
    (le_max_right _ _))
/-- Curvature-to-descent ratio $\rho_{\mathrm{ls}} = (L + 2) / (2 C)$ for Armijo backtracking. -/
noncomputable def iPilaLineSearchRho (L α_min α_max β_max γ_max τ : ℝ) : ℝ :=
  (L + 2) / (2 * iPilaDirConstC α_min α_max β_max γ_max τ)
/-- Strict positivity `0 < iPilaLineSearchRho L α_min α_max β_max γ_max τ`. -/
theorem iPilaLineSearchRho_pos {L α_min α_max β_max γ_max τ : ℝ}
    (hL : 0 < L) (hα_min : 0 < α_min) (hβ_max : 0 ≤ β_max) (hγ_max : 0 ≤ γ_max) :
    0 < iPilaLineSearchRho L α_min α_max β_max γ_max τ := by
  rw [iPilaLineSearchRho]
  have := iPilaDirConstC_pos (α_max := α_max) (τ := τ) hα_min hβ_max hγ_max; positivity
/-- Uniform positive lower bound $\lambda_{\min}$ on `armijoBacktrackStep`. -/
noncomputable def iPilaLambdaMin (L σ δ_ls α_min α_max β_max γ_max τ : ℝ) : ℝ :=
  min 1 (δ_ls * (1 - σ) / iPilaLineSearchRho L α_min α_max β_max γ_max τ)
/-- Strict positivity `0 < iPilaLambdaMin` for valid algorithm parameters. -/
theorem iPilaLambdaMin_pos {L σ δ_ls α_min α_max β_max γ_max τ : ℝ}
    (hL : 0 < L) (hσ : σ ∈ Ioo (0 : ℝ) 1) (hδ : δ_ls ∈ Ioo (0 : ℝ) 1)
    (hα_min : 0 < α_min) (hβ_max : 0 ≤ β_max) (hγ_max : 0 ≤ γ_max) :
    0 < iPilaLambdaMin L σ δ_ls α_min α_max β_max γ_max τ :=
  lt_min one_pos (div_pos (mul_pos hδ.1 (sub_pos.2 hσ.2))
    (iPilaLineSearchRho_pos hL hα_min hβ_max hγ_max))
/-- Upper bound `iPilaLambdaMin ≤ 1`. -/
theorem iPilaLambdaMin_le_one (L σ δ_ls α_min α_max β_max γ_max τ : ℝ) :
    iPilaLambdaMin L σ δ_ls α_min α_max β_max γ_max τ ≤ 1 := min_le_left _ _
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H} {L σ δ_ls α α_min α_max β β_max γ γ_max τ : ℝ}
/-- Quadratic direction-norm upper bound $\Delta \le -C \|d\|^2$. -/
theorem iPilaDelta_le_neg_mul_norm_dir_sq (hf₁ : IsProperClosedConvex f₁)
    (hα_min : 0 < α_min) (hα_lo : α_min ≤ α) (hα_hi : α ≤ α_max)
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ β_max) (hγ_lo : 0 ≤ γ) (hγ_hi : γ ≤ γ_max) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    iPilaDelta f₀ f₁ α β γ x s y_tilde ≤
      -iPilaDirConstC α_min α_max β_max γ_max τ * ‖iPilaDir α β γ x s y_tilde‖ ^ 2 := by
  have hα := lt_of_lt_of_le hα_min hα_lo; have hα_max := lt_of_lt_of_le hα hα_hi
  set a : ℝ := inexactTheta τ / (2 * α_max)
  have ha_pos : 0 < a := div_pos (inexactTheta_pos hτ) (by positivity)
  set δ_k : ℝ := 1 + β / α; set δ_bar : ℝ := 1 + β_max / α_min
  have hδ_nn : 0 ≤ δ_k := by dsimp [δ_k]; positivity
  have hδ_le : δ_k ≤ δ_bar := add_le_add_right
    ((div_le_div_of_nonneg_left hβ_lo hα_min hα_lo).trans
      (div_le_div_of_nonneg_right hβ_hi hα_min.le)) 1
  have hdir_sq : ‖iPilaDir α β γ x s y_tilde‖ ^ 2 ≤ (1 + δ_bar ^ 2 + δ_bar * γ_max) *
      ‖y_tilde - x‖ ^ 2 + γ * (γ_max + δ_bar) * ‖x - s‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, iPilaDir_fst, iPilaDir_snd, iPilaDirX, iPilaDirS,
      norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hδ_nn,
      Real.norm_of_nonneg hγ_lo, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]
    have hyoung : 2 * ⟪y_tilde - x, x - s⟫ ≤ ‖y_tilde - x‖ ^ 2 + ‖x - s‖ ^ 2 := by
      have hsub := norm_sub_sq_real (y_tilde - x) (x - s)
      nlinarith [sq_nonneg ‖(y_tilde - x) - (x - s)‖]
    have hm1 := mul_le_mul_of_nonneg_left hyoung (mul_nonneg hδ_nn hγ_lo)
    have hδ_sq : δ_k ^ 2 ≤ δ_bar ^ 2 := sq_le_sq' (by linarith) hδ_le
    have hδγ : δ_k * γ ≤ δ_bar * γ_max := mul_le_mul hδ_le hγ_hi hγ_lo (by linarith)
    have hγ_fac : γ ^ 2 + δ_k * γ ≤ γ * (γ_max + δ_bar) := by nlinarith [add_le_add hγ_hi hδ_le]
    nlinarith [sq_nonneg ‖y_tilde - x‖, sq_nonneg ‖x - s‖]
  set M : ℝ := max ((1 + δ_bar ^ 2 + δ_bar * γ_max) / a) (γ_max + δ_bar)
  have hβ_max := hβ_lo.trans hβ_hi; have hγ_max := hγ_lo.trans hγ_hi
  have hM_pos : 0 < M := lt_of_lt_of_le (by dsimp [δ_bar]; positivity) (le_max_right _ _)
  have hc1 : 1 + δ_bar ^ 2 + δ_bar * γ_max ≤ M * a := (div_le_iff₀ ha_pos).1 (le_max_left _ _)
  have hc2 : γ_max + δ_bar ≤ M := le_max_right _ _
  have hdir_M : ‖iPilaDir α β γ x s y_tilde‖ ^ 2 ≤
      M * (a * ‖y_tilde - x‖ ^ 2 + γ * ‖x - s‖ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖y_tilde - x‖),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 hγ_lo) (sq_nonneg ‖x - s‖)]
  have hmul_C := mul_le_mul_of_nonneg_left hdir_M (one_div_pos.2 hM_pos).le
  have hcancel : 1 / M * (M * (a * ‖y_tilde - x‖ ^ 2 + γ * ‖x - s‖ ^ 2)) =
      a * ‖y_tilde - x‖ ^ 2 + γ * ‖x - s‖ ^ 2 := by field_simp [hM_pos.ne']
  change iPilaDelta f₀ f₁ α β γ x s y_tilde ≤ -(1 / M) * ‖iPilaDir α β γ x s y_tilde‖ ^ 2
  have hdelta := iPilaDelta_le_neg_norm_sq_gamma (γ := γ) hf₁ hα hα_hi hτ hx hy
  dsimp only [a] at hcancel ⊢; linarith
/-- **Quadratic-Jensen line-search upper bound** on `[0, 1]`. -/
theorem iPilaMerit_lineSearch_le (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hα_min : 0 < α_min) (hα_lo : α_min ≤ α) (hα_hi : α ≤ α_max)
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ β_max) (hγ_lo : 0 ≤ γ) (hγ_hi : γ ≤ γ_max) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    iPilaMerit f₀ f₁ (WithLp.toLp 2 (x + lam • iPilaDirX x y_tilde,
        s + lam • iPilaDirS α β γ x s y_tilde)) ≤
      iPilaMerit f₀ f₁ (WithLp.toLp 2 (x, s)) +
        ((lam * (1 - iPilaLineSearchRho L α_min α_max β_max γ_max τ * lam) *
          iPilaDelta f₀ f₁ α β γ x s y_tilde : ℝ) : EReal) := by
  have hα := lt_of_lt_of_le hα_min hα_lo
  set d_x := iPilaDirX x y_tilde; set d_s := iPilaDirS α β γ x s y_tilde
  set d := iPilaDir α β γ x s y_tilde; set Δ := iPilaDelta f₀ f₁ α β γ x s y_tilde
  set C := iPilaDirConstC α_min α_max β_max γ_max τ
  set ρ_ls := iPilaLineSearchRho L α_min α_max β_max γ_max τ
  have hC_pos : 0 < C := iPilaDirConstC_pos hα_min (hβ_lo.trans hβ_hi) (hγ_lo.trans hγ_hi)
  have hcomb : x + lam • d_x = (1 - lam) • x + lam • y_tilde := by
    dsimp [d_x, iPilaDirX]; rw [sub_smul, one_smul, smul_sub]; abel
  have hjensen := hcomb ▸ TauCeti.le_coe_of_convex_epigraph hf₁.convex_epigraph hx hy.1
    (sub_nonneg.2 hlam.2) hlam.1 (by ring)
  have hx_lam_dom : x + lam • d_x ∈ effectiveDomain f₁ := fun htop ↦
    EReal.coe_ne_top _ (top_le_iff.1 (htop ▸ hjensen))
  let z : WithLp 2 (H × H) := WithLp.toLp 2 (x, s)
  let w : WithLp 2 (H × H) := WithLp.toLp 2 (x + lam • d_x, s + lam • d_s)
  have hw_sub : w - z = lam • d := by
    apply WithLp.ofLp_injective 2; ext <;> simp [w, z, d, d_x, d_s]
  have hquad := iPilaMeritSmooth_le_quadratic hf₁ hsm hlip (z := z) (w := w)
    ⟨hx, trivial⟩ ⟨hx_lam_dom, trivial⟩
  rw [hw_sub, inner_smul_right, norm_smul, Real.norm_of_nonneg hlam.1, mul_pow,
    gradient_iPilaMeritSmooth hsm (z := z) ⟨hx, trivial⟩, WithLp.prod_inner_apply] at hquad
  change iPilaMeritSmooth f₀ w ≤ iPilaMeritSmooth f₀ z +
    lam * (⟪gradient f₀ x + (x - s), d_x⟫ + ⟪s - x, d_s⟫) +
    (L + 2) / 2 * (lam ^ 2 * ‖d‖ ^ 2) at hquad
  have hdir_le : ‖d‖ ^ 2 ≤ (-Δ) / C := (le_div_iff₀' hC_pos).2 (by
    have := iPilaDelta_le_neg_mul_norm_dir_sq hf₁ hα_min hα_lo hα_hi hβ_lo hβ_hi hγ_lo hγ_hi hτ
      hx hy; dsimp only [C, d, Δ] at *; linarith)
  have hcurv : (L + 2) / 2 * (lam ^ 2 * ‖d‖ ^ 2) ≤ -(ρ_ls * lam ^ 2 * Δ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdir_le (sq_nonneg lam))
      (by linarith [hlip.1] : 0 ≤ (L + 2) / 2)).trans_eq
      (by dsimp only [ρ_ls]; rw [iPilaLineSearchRho]; dsimp only [C]; field_simp [hC_pos.ne'])
  have hlam_lin := mul_le_mul_of_nonneg_left
    (iPila_linearized_bound_le_delta (f₀ := f₀) β γ hf₁ hα x s hy.1) hlam.1
  have hjensen_r := EReal.coe_le_coe_iff.1
    ((EReal.coe_toReal hx_lam_dom (hf₁.ne_bot _)).trans_le hjensen)
  have hw_coe : iPilaMerit f₀ f₁ w =
      ((iPilaMeritSmooth f₀ w + (f₁ (x + lam • d_x)).toReal : ℝ) : EReal) := by
    rw [← EReal.coe_toReal (iPilaMerit_ne_top_iff.2 hx_lam_dom)
        (iPilaMerit_ne_bot f₀ hf₁.ne_bot w),
      toReal_iPilaMerit f₀ (z := w) (hf₁.ne_bot _) hx_lam_dom]; rfl
  have hz_coe : iPilaMerit f₀ f₁ z = ((iPilaMeritSmooth f₀ z + (f₁ x).toReal : ℝ) : EReal) := by
    rw [← EReal.coe_toReal (iPilaMerit_ne_top_iff.2 hx)
      (iPilaMerit_ne_bot f₀ hf₁.ne_bot z), toReal_iPilaMerit f₀ (z := z) (hf₁.ne_bot _) hx]; rfl
  change iPilaMerit f₀ f₁ w ≤ iPilaMerit f₀ f₁ z + ((lam * (1 - ρ_ls * lam) * Δ : ℝ) : EReal)
  rw [hw_coe, hz_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
/-- Every `lam ∈ Icc (0 : ℝ) 1` with `lam ≤ (1 - σ) / ρ_ls` fulfills `IsArmijoStep`. -/
theorem isArmijoStep_of_le_threshold (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hα_min : 0 < α_min) (hα_lo : α_min ≤ α) (hα_hi : α ≤ α_max)
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ β_max) (hγ_lo : 0 ≤ γ) (hγ_hi : γ ≤ γ_max) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (hthr : lam ≤ (1 - σ) / iPilaLineSearchRho L α_min α_max β_max γ_max τ) :
    IsArmijoStep f₀ f₁ σ (iPilaDelta f₀ f₁ α β γ x s y_tilde) x s
      (iPilaDirX x y_tilde) (iPilaDirS α β γ x s y_tilde) lam := by
  have h1 := (le_div_iff₀' (iPilaLineSearchRho_pos hlip.1 hα_min (hβ_lo.trans hβ_hi)
    (hγ_lo.trans hγ_hi))).1 hthr
  have hnn := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hlam.1)
    (iPilaDelta_nonpos hf₁ (lt_of_lt_of_le hα_min hα_lo) hγ_lo hτ hx hy)
  exact (iPilaMerit_lineSearch_le hf₁ hsm hlip hα_min hα_lo hα_hi hβ_lo hβ_hi hγ_lo hγ_hi hτ hx
    hy hlam).trans (add_le_add_right (EReal.coe_le_coe_iff.2 (by nlinarith)) _)
/-- **Finite termination of Armijo backtracking**: some `m : ℕ` satisfies `IsArmijoStep` at
`δ_ls ^ m`. -/
theorem exists_nat_isArmijoStep_pow (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hδ : δ_ls ∈ Ioo (0 : ℝ) 1)
    (hα_min : 0 < α_min) (hα_lo : α_min ≤ α) (hα_hi : α ≤ α_max)
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ β_max) (hγ_lo : 0 ≤ γ) (hγ_hi : γ ≤ γ_max) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    ∃ m : ℕ, IsArmijoStep f₀ f₁ σ (iPilaDelta f₀ f₁ α β γ x s y_tilde) x s
      (iPilaDirX x y_tilde) (iPilaDirS α β γ x s y_tilde) (δ_ls ^ m) := by
  have hthr_pos : 0 < (1 - σ) / iPilaLineSearchRho L α_min α_max β_max γ_max τ :=
    div_pos (sub_pos.2 hσ.2) (iPilaLineSearchRho_pos hlip.1 hα_min
      (hβ_lo.trans hβ_hi) (hγ_lo.trans hγ_hi))
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ.1.le hδ.2).eventually (Iio_mem_nhds hthr_pos))
  exact ⟨m, isArmijoStep_of_le_threshold hf₁ hsm hlip hα_min hα_lo hα_hi hβ_lo hβ_hi hγ_lo
    hγ_hi hτ hx hy ⟨pow_nonneg hδ.1.le m, pow_le_one₀ hδ.1.le hδ.2.le⟩ (hm m le_rfl).le⟩
/-- The accepted backtracking steplength `armijoBacktrackStep` satisfies `IsArmijoStep`. -/
theorem isArmijoStep_armijoBacktrackStep (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hδ : δ_ls ∈ Ioo (0 : ℝ) 1)
    (hα_min : 0 < α_min) (hα_lo : α_min ≤ α) (hα_hi : α ≤ α_max)
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ β_max) (hγ_lo : 0 ≤ γ) (hγ_hi : γ ≤ γ_max) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    IsArmijoStep f₀ f₁ σ (iPilaDelta f₀ f₁ α β γ x s y_tilde) x s
      (iPilaDirX x y_tilde) (iPilaDirS α β γ x s y_tilde)
      (armijoBacktrackStep f₀ f₁ σ δ_ls (iPilaDelta f₀ f₁ α β γ x s y_tilde) x s
        (iPilaDirX x y_tilde) (iPilaDirS α β γ x s y_tilde)) := by
  have hex := exists_nat_isArmijoStep_pow hf₁ hsm hlip hσ hδ hα_min hα_lo hα_hi hβ_lo hβ_hi
    hγ_lo hγ_hi hτ hx hy
  rw [armijoBacktrackStep_eq_pow_find hex]; exact @Nat.find_spec _ (Classical.decPred _) hex
/-- **Uniform lower and upper bounds**: `iPilaLambdaMin ≤ armijoBacktrackStep ≤ 1`. -/
theorem iPilaLambdaMin_le_armijoBacktrackStep (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hδ : δ_ls ∈ Ioo (0 : ℝ) 1)
    (hα_min : 0 < α_min) (hα_lo : α_min ≤ α) (hα_hi : α ≤ α_max)
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ β_max) (hγ_lo : 0 ≤ γ) (hγ_hi : γ ≤ γ_max) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    iPilaLambdaMin L σ δ_ls α_min α_max β_max γ_max τ ≤
        armijoBacktrackStep f₀ f₁ σ δ_ls (iPilaDelta f₀ f₁ α β γ x s y_tilde) x s
          (iPilaDirX x y_tilde) (iPilaDirS α β γ x s y_tilde) ∧
      armijoBacktrackStep f₀ f₁ σ δ_ls (iPilaDelta f₀ f₁ α β γ x s y_tilde) x s
        (iPilaDirX x y_tilde) (iPilaDirS α β γ x s y_tilde) ≤ 1 := by
  have hex := exists_nat_isArmijoStep_pow hf₁ hsm hlip hσ hδ hα_min hα_lo hα_hi hβ_lo hβ_hi
    hγ_lo hγ_hi hτ hx hy
  refine ⟨?_, (armijoBacktrackStep_mem_Ioc f₀ f₁ σ _ x s _ _ hδ).2⟩
  rw [armijoBacktrackStep_eq_pow_find hex, iPilaLambdaMin]
  cases hm : @Nat.find _ (Classical.decPred _) hex with
  | zero => rw [pow_zero]; exact min_le_left _ _
  | succ k =>
    have hnot := @Nat.find_min _ (Classical.decPred _) hex k (hm ▸ Nat.lt_succ_self k)
    have hgt : (1 - σ) / iPilaLineSearchRho L α_min α_max β_max γ_max τ < δ_ls ^ k := by
      by_contra hle
      exact hnot (isArmijoStep_of_le_threshold hf₁ hsm hlip hα_min hα_lo hα_hi hβ_lo hβ_hi
        hγ_lo hγ_hi hτ hx hy ⟨pow_nonneg hδ.1.le k, pow_le_one₀ hδ.1.le hδ.2.le⟩ (not_lt.1 hle))
    have hmul : δ_ls * (1 - σ) / iPilaLineSearchRho L α_min α_max β_max γ_max τ <
        δ_ls ^ (k + 1) := by
      rw [mul_div_assoc, pow_succ']; exact mul_lt_mul_of_pos_left hgt hδ.1
    exact (min_le_right _ _).trans hmul.le
end ArmijoBacktracking
end Papers.arxiv_2302_07545
