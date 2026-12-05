module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import Papers.arxiv_2302_04612.WillmoreGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inner Willmore Profile Identities and Wang's Chemical Potential

Order-by-order inner profile analysis of the diffuse Willmore $L^2$-gradient for the cell-blebbing
phase-field model (`arXiv:2302.04612v1`, Section 3.8, L3928–4463, and the order-$\varepsilon^0$
commutator identity used in Lemma 4.2.3, L6953–7064).

## Main declarations

* Orders $\varepsilon^{-3}$ and $\varepsilon^{-2}$: `chemPotCoeffNegOne_optimalProfile`,
  `willmoreCoeffNegThree_optimalProfile`, `hasDerivAt_extMeanCurv_scaledRay`,
  `hasDerivAt_second_extMeanCurv_scaledRay`, `willmore_order_negTwo_curvature_cancel`,
  `willmoreCoeffNegTwo_of_optimal`, `willmore_order_negTwo_scaledRay_decomp`,
  `erratum_willmore_order_negTwo_sign_counterexample`, `innerPhaseField_one_eq_zero`,
  `chemPotCoeffZero_of_optimal`.
* Order $\varepsilon^{-1}$, Wang's $\hat\mu_1$, and order $\varepsilon^0$: `willmoreOrderNegOneRay`,
  `normalDeriv_extMeanCurv_normalRay_second_isBigO`, `willmore_order_negOne_scaledRay_decomp`,
  `willmore_order_negOne_scaledRay_isBigO`, `willmore_order_negOne_ode_of_isBigO`,
  `neg_mul_wangProfile_eq`, `chemPotCoeffOne_wang_solves`,
  `chemPotCoeffOne_eq_wang_of_centered`, `willmore_order_zero_algebraic_identity`,
  `willmoreCoeffZero_of_optimal`.
* Umbilic and non-umbilic geometric witnesses: `willmore_sphere_umbilic_witness`,
  `willmore_nonumbilic_wang_witness`.

## Source correspondence

`main_arxive.tex` (`arXiv:2302.04612v1`), Section 3.8
(`\label{sec:Expanding the L2 gradient of the canham-helfrich energy}`, L3928–4463) and
Lemma 4.2.3 (L6953–7064): L3928–4194 (orders $\varepsilon^{-3}, \varepsilon^{-2}$ and
$\hat\varphi_1 = 0$), L4195–4463 (order $\varepsilon^{-1}$ and Wang's $\hat\mu_1$), and
L6953–7064 (order-$\varepsilon^0$ commutator identity).

## Formalization notes

1. **L4109/L4165**: inner sign flips from `-` (L4040) to `+ W''(φ₀) φ₁`; the true operator is
   `L (L φ₁)`. Witness: `erratum_willmore_order_negTwo_sign_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2302_04612

open Asymptotics Filter Set Topology
open scoped ContDiff InnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Private helpers -/

section PrivateHelpers

private lemma isBigO_pow_le_nhdsGT_zero {m n : ℕ} (hmn : m ≤ n) :
    (fun ε : ℝ ↦ ε ^ n) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ m) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 n),
    abs_of_pos (pow_pos hε.1 m)]
  exact pow_le_pow_of_le_one hε.1.le hε.2.le hmn

private lemma isBigO_mul_const {f g : ℝ → ℝ} {l : Filter ℝ} (h : f =O[l] g) (c : ℝ) :
    (fun x ↦ f x * c) =O[l] g :=
  (h.const_mul_left c).congr' (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl

private lemma eq_zero_of_const_isBigO_id {c : ℝ}
    (hc : (fun _ : ℝ ↦ c) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) : c = 0 :=
  tendsto_nhds_unique tendsto_const_nhds
    (hc.trans_tendsto (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds))

private lemma eventually_abs_mul_lt {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), |ε * z| < δ :=
  nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * z|) 0).eventually
    (gt_mem_nhds (by simpa using hδ)))

private lemma contDiffAt_gradient_of_contDiffAt {f : E3 → ℝ} {x : E3} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (gradient f) x :=
  ((InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.toContinuousLinearMap).contDiff.contDiffAt
    |>.comp x (hf.fderiv_right (m := n) le_rfl)

private lemma normalRay_seg_openTube {d : E3 → ℝ} {δ t : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) (ht : |t| < δ) :
    ∀ s ∈ uIcc 0 t, EuclideanGeometry.normalRay d y s ∈ EuclideanGeometry.openTube d δ :=
  EuclideanGeometry.normalRay_mem_openTube hcont hC2 heik
    (by simpa [EuclideanGeometry.mem_openTube_iff, EuclideanGeometry.mem_levelSet_iff.mp hy] using
      hδ)
    (by rw [EuclideanGeometry.mem_levelSet_iff.mp hy, zero_add]; exact ht)

private lemma hasDerivAt_normalRay_scaled (d : E3 → ℝ) (y : E3) (ε z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ EuclideanGeometry.normalRay d y (ε * s)) (ε • gradient d y) z := by
  rw [show (fun s : ℝ ↦ EuclideanGeometry.normalRay d y (ε * s)) =
      fun s ↦ y + (ε * s) • gradient d y from
    funext fun s ↦ EuclideanGeometry.normalRay_def d y (ε * s)]
  simpa using (((hasDerivAt_id' z).const_mul ε).smul_const (gradient d y)).const_add y

private lemma contDiffAt_extMeanCurv {d : E3 → ℝ} {δ : ℝ} {n : ℕ}
    (hcont : Continuous d) (hCn : ContDiffOn ℝ (n + 2) d (EuclideanGeometry.openTube d δ))
    {x : E3} (hx : x ∈ EuclideanGeometry.openTube d δ) :
    ContDiffAt ℝ n (PhaseField.extMeanCurv d) x := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  rw [show PhaseField.extMeanCurv d = fun w ↦ -(EuclideanGeometry.euclideanHessian d w).trace from
    funext (PhaseField.extMeanCurv_def d)]
  exact ((ContDiffOn.sum fun i _ ↦
    EuclideanGeometry.contDiffOn_euclideanHessian_apply hU hCn i i).neg _ hx).contDiffAt
    (hU.mem_nhds hx)

private lemma extMeanCurv_normalRay_isBigO_one {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) (z : ℝ) :
    (fun ε : ℝ ↦ PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hlin : (fun ε : ℝ ↦ PhaseField.extMeanCurv d y +
      ε * z * (PhaseField.extMeanCurv d y ^ 2 - 2 * PhaseField.extGaussCurv d y))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((by fun_prop : Continuous (fun ε : ℝ ↦ PhaseField.extMeanCurv d y +
        ε * z * (PhaseField.extMeanCurv d y ^ 2 - 2 * PhaseField.extGaussCurv d y))).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds |>.isBigO_one ℝ
  exact (((PhaseField.extMeanCurv_normalRay_isBigO hδ hcont hC2 heik hy z).trans
    (((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      |>.isBigO_one ℝ)).add hlin).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

private lemma normalDeriv_extMeanCurv_normalRay_isBigO_one {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) (z : ℝ) :
    (fun ε : ℝ ↦ ⟪gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * z)),
        gradient d (EuclideanGeometry.normalRay d y (ε * z))⟫_ℝ)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hc : (fun _ : ℝ ↦ PhaseField.extMeanCurv d y ^ 2 - 2 * PhaseField.extGaussCurv d y)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := tendsto_const_nhds.isBigO_one ℝ
  exact (((PhaseField.normalDeriv_extMeanCurv_normalRay_isBigO hδ hcont hC3 heik hy z).trans
    ((continuousAt_id : ContinuousAt (fun ε : ℝ ↦ ε) 0).tendsto.mono_left nhdsWithin_le_nhds
      |>.isBigO_one ℝ)).add hc).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

private lemma contDiff_two_diff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) :=
  ⟨hf.differentiable (by norm_num),
    (hf.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).deriv'.differentiable (by norm_num)⟩

private lemma contDiff_two_linearized {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) :
    ContDiff ℝ 2 (PhaseField.linearizedAllenCahnOp u) := by
  have h1 : ContDiff ℝ 3 (deriv u) := (hu.of_le (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)).deriv'
  have h2 : ContDiff ℝ 2 (deriv (deriv u)) :=
    (h1.of_le (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).deriv'
  rw [show PhaseField.linearizedAllenCahnOp u = fun s ↦ -deriv (deriv u) s +
      PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile s) * u s from
    funext (PhaseField.linearizedAllenCahnOp_def u)]
  exact h2.neg.add
    ((PhaseField.contDiff_doubleWellDeriv2.comp PhaseField.contDiff_optimalProfile).mul
      (hu.of_le (by norm_num)))

private lemma linearizedAllenCahnOp_const_mul {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) (c z : ℝ) :
    PhaseField.linearizedAllenCahnOp (fun s ↦ c * u s) z =
      c * PhaseField.linearizedAllenCahnOp u z := by
  have hd1 : deriv (fun s ↦ c * u s) = fun s ↦ c * deriv u s :=
    funext fun s ↦ ((hu s).hasDerivAt.const_mul c).deriv
  have hd2 : deriv (deriv (fun s ↦ c * u s)) z = c * deriv (deriv u) z := by
    rw [hd1]; exact ((hu' z).hasDerivAt.const_mul c).deriv
  rw [PhaseField.linearizedAllenCahnOp_def, PhaseField.linearizedAllenCahnOp_def, hd2]; ring

private lemma bdd_nonneg_of_continuous_tendsto {u : ℝ → ℝ} (hu : Continuous u)
    (htop : Tendsto u atTop (𝓝 0)) : ∃ M, ∀ z ≥ 0, |u z| ≤ M := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn (s := Icc 0 (max R 0)))
  refine ⟨max M₀ 1, fun z hz ↦ ?_⟩
  rcases le_total z (max R 0) with hle | hge
  · exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ z ⟨hz, hle⟩) (le_max_left _ _)
  · have hb := hR z (le_trans (le_max_left R 0) hge); rw [Real.dist_eq, sub_zero] at hb
    exact le_trans hb.le (le_max_right _ _)

end PrivateHelpers

/-! ### Section 1: Orders $\varepsilon^{-3}$ and $\varepsilon^{-2}$ (`L3928–4194`) -/

section OrdersNegThreeAndNegTwo

/-- `PhaseField.optimalProfile` annihilates `chemPotCoeffNegOne`. -/
@[simp, grind =]
theorem chemPotCoeffNegOne_optimalProfile (z : ℝ) :
    chemPotCoeffNegOne PhaseField.optimalProfile z = 0 := by
  rw [chemPotCoeffNegOne_def, funext PhaseField.deriv_optimalProfile,
    PhaseField.deriv_optimalProfileDeriv, PhaseField.optimalProfile_ode]; ring

/-- Order-$\varepsilon^{-3}$ Willmore identity (`L3932–3936`): `willmoreCoeffNegThree = 0`. -/
@[simp, grind =]
theorem willmoreCoeffNegThree_optimalProfile (z : ℝ) :
    willmoreCoeffNegThree PhaseField.optimalProfile
      (chemPotCoeffNegOne PhaseField.optimalProfile) z = 0 := by
  rw [willmoreCoeffNegThree_def, show chemPotCoeffNegOne PhaseField.optimalProfile = fun _ ↦ 0 from
    funext chemPotCoeffNegOne_optimalProfile]
  simp

/-- Exact first stretched-normal derivative of `extMeanCurv` along a scaled ray (`L4050–4068`). -/
theorem hasDerivAt_extMeanCurv_scaledRay {d : E3 → ℝ} {δ ε z : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) (hsmall : |ε * z| < δ) :
    HasDerivAt (fun s : ℝ ↦ PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * s)))
      (ε * ⟪gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * z)),
        gradient d (EuclideanGeometry.normalRay d y (ε * z))⟫_ℝ) z := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ) := hC3.of_le (by norm_num)
  have hseg := normalRay_seg_openTube hδ hcont hC2 heik hy hsmall
  have hH_diff := (contDiffAt_extMeanCurv (n := 1) hcont hC3
    (hseg _ right_mem_uIcc)).differentiableAt one_ne_zero
  have hH_fd : HasFDerivAt (PhaseField.extMeanCurv d)
      (innerSL ℝ (gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * z))))
      (EuclideanGeometry.normalRay d y (ε * z)) := by
    convert hasGradientAt_iff_hasFDerivAt.mp hH_diff.hasGradientAt using 1; ext v; rfl
  refine (hH_fd.comp_hasDerivAt z (hasDerivAt_normalRay_scaled d y ε z)).congr_deriv ?_
  rw [innerSL_apply_apply, real_inner_smul_right,
    EuclideanGeometry.gradient_normalRay_eq hU hC2 heik hseg]

/-- Exact second stretched-normal derivative of `extMeanCurv` along a scaled ray (`L4070–4094`). -/
theorem hasDerivAt_second_extMeanCurv_scaledRay {d : E3 → ℝ} {δ ε z : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC4 : ContDiffOn ℝ 4 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) (hsmall : |ε * z| < δ) :
    HasDerivAt
      (fun s : ℝ ↦ deriv
        (fun u : ℝ ↦ PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * u))) s)
      (ε ^ 2 * PhaseField.normalHessian (PhaseField.extMeanCurv d) d
        (EuclideanGeometry.normalRay d y (ε * z))) z := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ) := hC4.of_le (by norm_num)
  have hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ) := hC4.of_le (by norm_num)
  have hseg := normalRay_seg_openTube hδ hcont hC2 heik hy hsmall
  have hgradH_diff := (contDiffAt_gradient_of_contDiffAt (n := 1)
    (contDiffAt_extMeanCurv (n := 2) hcont hC4 (hseg _ right_mem_uIcc))).differentiableAt
    one_ne_zero
  have hev_s : (fun s : ℝ ↦ deriv
      (fun u : ℝ ↦ PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * u))) s)
      =ᶠ[𝓝 z] fun s : ℝ ↦ ε * ⟪gradient (PhaseField.extMeanCurv d)
        (EuclideanGeometry.normalRay d y (ε * s)), gradient d y⟫_ℝ := by
    filter_upwards [(by fun_prop : ContinuousAt (fun s : ℝ ↦ |ε * s|) z).eventually
      (gt_mem_nhds hsmall)] with s hs
    rw [(hasDerivAt_extMeanCurv_scaledRay hδ hcont hC3 heik hy hs).deriv,
      EuclideanGeometry.gradient_normalRay_eq hU hC2 heik
        (normalRay_seg_openTube hδ hcont hC2 heik hy hs)]
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * s)))
      (fderiv ℝ (gradient (PhaseField.extMeanCurv d)) (EuclideanGeometry.normalRay d y (ε * z))
        (ε • gradient d y)) z := by
    simpa [Function.comp_def] using
      hgradH_diff.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_normalRay_scaled d y ε z)
  refine (((hcomp.inner ℝ (hasDerivAt_const z (gradient d y))).const_mul ε).congr_of_eventuallyEq
    hev_s).congr_deriv ?_
  rw [inner_zero_right, zero_add, map_smul, real_inner_smul_left,
    EuclideanGeometry.fderiv_gradient_eq_matVecMul_euclideanHessian hgradH_diff,
    ← EuclideanGeometry.gradient_normalRay_eq hU hC2 heik hseg, PhaseField.normalHessian_def]; ring

/-- Order-$\varepsilon^{-2}$ curvature cancellation (`L4139–4158`):
$-(q' H)'' + (q' H) W''(q) = 0$. -/
theorem willmore_order_negTwo_curvature_cancel (H z : ℝ) :
    -deriv (deriv (fun s ↦ PhaseField.optimalProfileDeriv s * H)) z +
      (PhaseField.optimalProfileDeriv z * H) *
        PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile z) = 0 := by
  have hd1 : deriv (fun s ↦ PhaseField.optimalProfileDeriv s * H) =
      fun s ↦ PhaseField.optimalProfileDeriv2 s * H :=
    funext fun s ↦ ((PhaseField.hasDerivAt_optimalProfileDeriv s).mul_const H).deriv
  rw [hd1, ((PhaseField.hasDerivAt_optimalProfileDeriv2 z).mul_const H).deriv,
    PhaseField.optimalProfile_deriv_ode]; ring

/-- At constant `H` and `φ₀ = q`, `willmoreCoeffNegTwo` equals `L (L φ₁)` (`L3992–4188`). -/
theorem willmoreCoeffNegTwo_of_optimal {φ₁ : ℝ → ℝ} (H : ℝ) (hφ₁ : ContDiff ℝ 4 φ₁) (z : ℝ) :
    willmoreCoeffNegTwo PhaseField.optimalProfile φ₁
      (chemPotCoeffNegOne PhaseField.optimalProfile)
      (chemPotCoeffZero PhaseField.optimalProfile φ₁ H) H z =
      PhaseField.linearizedAllenCahnOp (PhaseField.linearizedAllenCahnOp φ₁) z := by
  obtain ⟨hL_d, hL'_d⟩ := contDiff_two_diff (contDiff_two_linearized hφ₁)
  have hμ0 : chemPotCoeffZero PhaseField.optimalProfile φ₁ H =
      fun s ↦ PhaseField.optimalProfileDeriv s * H + PhaseField.linearizedAllenCahnOp φ₁ s :=
    funext fun s ↦ by
      rw [chemPotCoeffZero_def, PhaseField.deriv_optimalProfile,
        PhaseField.linearizedAllenCahnOp_def]; ring
  have hd1 : deriv (chemPotCoeffZero PhaseField.optimalProfile φ₁ H) =
      fun s ↦ PhaseField.optimalProfileDeriv2 s * H +
        deriv (PhaseField.linearizedAllenCahnOp φ₁) s := by
    rw [hμ0]; exact funext fun s ↦ (((PhaseField.hasDerivAt_optimalProfileDeriv s).mul_const H)
      |>.fun_add (hL_d s).hasDerivAt).deriv
  have hd2 := (((PhaseField.hasDerivAt_optimalProfileDeriv2 z).mul_const H).fun_add
    (hL'_d z).hasDerivAt).deriv
  rw [willmoreCoeffNegTwo_def, show chemPotCoeffNegOne PhaseField.optimalProfile = fun _ ↦ 0 from
      funext chemPotCoeffNegOne_optimalProfile, deriv_const, zero_mul, zero_sub, zero_mul, zero_mul,
    add_zero, hd1, hd2, hμ0, PhaseField.linearizedAllenCahnOp_def,
    PhaseField.optimalProfile_deriv_ode]; ring

/-- Scaled-ray decomposition of the order-$\varepsilon^{-2}$ Willmore operator including normal
derivatives of $\hat H(y, z) = \bar H(y + \varepsilon z \nabla d(y))$ (`L3992–4094`). -/
theorem willmore_order_negTwo_scaledRay_decomp {d : E3 → ℝ} {δ ε z : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC4 : ContDiffOn ℝ 4 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) (hsmall : |ε * z| < δ)
    {φ₁ : ℝ → ℝ} (hφ₁ : ContDiff ℝ 4 φ₁) :
    -deriv (deriv (fun s : ℝ ↦ chemPotCoeffZero PhaseField.optimalProfile φ₁
          (PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * s))) s)) z +
        chemPotCoeffZero PhaseField.optimalProfile φ₁
          (PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z))) z *
          PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile z) =
      PhaseField.linearizedAllenCahnOp (PhaseField.linearizedAllenCahnOp φ₁) z -
        2 * ε * PhaseField.optimalProfileDeriv2 z *
          ⟪gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * z)),
            gradient d (EuclideanGeometry.normalRay d y (ε * z))⟫_ℝ -
        ε ^ 2 * PhaseField.optimalProfileDeriv z *
          PhaseField.normalHessian (PhaseField.extMeanCurv d) d
            (EuclideanGeometry.normalRay d y (ε * z)) := by
  have hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ) := hC4.of_le (by norm_num)
  obtain ⟨hL_d, hL'_d⟩ := contDiff_two_diff (contDiff_two_linearized hφ₁)
  set Hhat : ℝ → ℝ := fun s ↦ PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * s))
  have hH_d (s : ℝ) (hs : |ε * s| < δ) : HasDerivAt Hhat
      (ε * ⟪gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * s)),
        gradient d (EuclideanGeometry.normalRay d y (ε * s))⟫_ℝ) s :=
    hasDerivAt_extMeanCurv_scaledRay hδ hcont hC3 heik hy hs
  have hμ0 : (fun s : ℝ ↦ chemPotCoeffZero PhaseField.optimalProfile φ₁ (Hhat s) s) =
      fun s ↦ PhaseField.optimalProfileDeriv s * Hhat s + PhaseField.linearizedAllenCahnOp φ₁ s :=
    funext fun s ↦ by
      rw [chemPotCoeffZero_def, PhaseField.deriv_optimalProfile,
        PhaseField.linearizedAllenCahnOp_def]; ring
  have hd1_ev : deriv (fun s : ℝ ↦ chemPotCoeffZero PhaseField.optimalProfile φ₁ (Hhat s) s)
      =ᶠ[𝓝 z] fun s ↦ PhaseField.optimalProfileDeriv2 s * Hhat s +
          PhaseField.optimalProfileDeriv s * deriv Hhat s +
          deriv (PhaseField.linearizedAllenCahnOp φ₁) s := by
    rw [hμ0]
    filter_upwards [(by fun_prop : ContinuousAt (fun s : ℝ ↦ |ε * s|) z).eventually
      (gt_mem_nhds hsmall)] with s hs
    have hHs := hH_d s hs
    rw [(((PhaseField.hasDerivAt_optimalProfileDeriv s).fun_mul hHs).fun_add
      (hL_d s).hasDerivAt).deriv, hHs.deriv]
  have hHz := hH_d z hsmall
  have hd2 := (((PhaseField.hasDerivAt_optimalProfileDeriv2 z).fun_mul (hHz.deriv ▸ hHz)).fun_add
    ((PhaseField.hasDerivAt_optimalProfileDeriv z).fun_mul
      (hasDerivAt_second_extMeanCurv_scaledRay hδ hcont hC4 heik hy hsmall))).fun_add
    (hL'_d z).hasDerivAt
  rw [hd1_ev.deriv_eq, hd2.deriv, hHz.deriv, chemPotCoeffZero_def, PhaseField.deriv_optimalProfile,
    PhaseField.linearizedAllenCahnOp_def, PhaseField.linearizedAllenCahnOp_def,
    PhaseField.optimalProfile_deriv_ode]; ring

/-- Counterexample to the flipped sign `+ W''(q) φ₁` at L4109/L4165: `φ₁ = q'` satisfies
`L (L φ₁) = 0` everywhere, yet `(φ₁'' + W''(q) φ₁)'' - (φ₁'' - W''(q) φ₁) W''(q)` is `4 √2 ≠ 0`
at `z = 0`. -/
theorem erratum_willmore_order_negTwo_sign_counterexample :
    (∀ z, PhaseField.linearizedAllenCahnOp
        (PhaseField.linearizedAllenCahnOp PhaseField.optimalProfileDeriv) z = 0) ∧
      deriv (deriv (fun s ↦ deriv (deriv PhaseField.optimalProfileDeriv) s +
          PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile s) *
            PhaseField.optimalProfileDeriv s)) 0 -
        (deriv (deriv PhaseField.optimalProfileDeriv) 0 -
          PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile 0) *
            PhaseField.optimalProfileDeriv 0) *
          PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile 0) ≠ 0 := by
  refine ⟨PhaseField.optimalProfileDeriv_linearized_sharpness.2.2.1, ?_⟩
  let p := PhaseField.optimalProfile; let p1 := PhaseField.optimalProfileDeriv
  let p2 := PhaseField.optimalProfileDeriv2
  let W2 := PhaseField.doubleWellDeriv2; let W3 := PhaseField.doubleWellDeriv3
  have hq3 (s : ℝ) : deriv (deriv p1) s = W2 (p s) * p1 s := by
    rw [funext PhaseField.deriv_optimalProfileDeriv, PhaseField.deriv_optimalProfileDeriv2,
      PhaseField.optimalProfile_deriv_ode]
  have hW2 (s : ℝ) : HasDerivAt (fun t ↦ W2 (p t)) (W3 (p s) * p1 s) s :=
    (PhaseField.hasDerivAt_doubleWellDeriv2 (p s)).comp s (PhaseField.hasDerivAt_optimalProfile s)
  have hd1 : deriv (fun s ↦ deriv (deriv p1) s + W2 (p s) * p1 s) =
      fun s ↦ 2 * (W3 (p s) * p1 s ^ 2 + W2 (p s) * p2 s) := by
    rw [show (fun s ↦ deriv (deriv p1) s + W2 (p s) * p1 s) = fun s ↦ 2 * (W2 (p s) * p1 s)
      from funext fun s ↦ by rw [hq3 s]; ring]
    exact funext fun s ↦
      (((hW2 s).fun_mul (PhaseField.hasDerivAt_optimalProfileDeriv s)).const_mul 2).congr_deriv
        (by ring) |>.deriv
  have hW3 : HasDerivAt (fun t ↦ W3 (p t)) (PhaseField.doubleWellDeriv4 (p 0) * p1 0) 0 :=
    (PhaseField.hasDerivAt_doubleWellDeriv3 (p 0)).comp 0 (PhaseField.hasDerivAt_optimalProfile 0)
  have hd2 := ((hW3.fun_mul (by simpa [mul_assoc] using
    (PhaseField.hasDerivAt_optimalProfileDeriv 0).fun_pow 2)).fun_add
    ((hW2 0).fun_mul (PhaseField.hasDerivAt_optimalProfileDeriv2 0))).const_mul 2
  change deriv (deriv (fun s ↦ deriv (deriv p1) s + W2 (p s) * p1 s)) 0 - _ ≠ 0
  rw [hd1, hd2.deriv, hq3 0, sub_self, zero_mul, sub_zero, PhaseField.optimalProfile_deriv_ode]
  simp only [p, p1, W2, W3, PhaseField.optimalProfile_zero,
    PhaseField.optimalProfileDeriv_zero, PhaseField.optimalProfileDeriv2_zero,
    PhaseField.doubleWellDeriv2_def, PhaseField.doubleWellDeriv3_def,
    PhaseField.doubleWellDeriv4_def]
  norm_num
  positivity

/-- Uniqueness of `φ₁ = 0` from the order-$\varepsilon^{-2}$ equation, centering `φ₁ 0 = 0`, and
decay at `±∞` (`L4189–4194`). -/
theorem innerPhaseField_one_eq_zero {φ₁ : ℝ → ℝ} {H : ℝ} (hφ₁ : ContDiff ℝ 4 φ₁)
    (he2 : ∀ z, willmoreCoeffNegTwo PhaseField.optimalProfile φ₁
      (chemPotCoeffNegOne PhaseField.optimalProfile)
      (chemPotCoeffZero PhaseField.optimalProfile φ₁ H) H z = 0)
    (h0 : φ₁ 0 = 0) (htop : Tendsto φ₁ atTop (𝓝 0)) (hbot : Tendsto φ₁ atBot (𝓝 0))
    (z : ℝ) : φ₁ z = 0 :=
  PhaseField.eq_zero_of_iterated_linearized_eq_zero hφ₁
    (fun s ↦ by rw [← willmoreCoeffNegTwo_of_optimal H hφ₁ s, he2 s]) h0 htop hbot z

/-- Simplified `μ₀` formula once `φ₀ = q` and `φ₁ = 0` (`L4264–4268`). -/
@[simp, grind =]
theorem chemPotCoeffZero_of_optimal (H z : ℝ) :
    chemPotCoeffZero PhaseField.optimalProfile (fun _ ↦ 0) H z =
      PhaseField.optimalProfileDeriv z * H := by
  rw [chemPotCoeffZero_def, PhaseField.deriv_optimalProfile]; simp

end OrdersNegThreeAndNegTwo

/-! ### Section 2: Order $\varepsilon^{-1}$ (Wang's $\hat\mu_1$) and order $\varepsilon^0$ -/

section OrderNegOneAndZero

/-- Combined order-$\varepsilon^{-1}$ Willmore residual along `normalRay d y (ε * z)` after
passing `-2 q'' ⟨∇H̄, ∇d⟩` down from scale $\varepsilon^{-2}$ (`L4197–4224`). -/
noncomputable def willmoreOrderNegOneRay (d : E3 → ℝ) (y : E3) (μ₁ : ℝ → ℝ) (ε z : ℝ) : ℝ :=
  PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z)) *
      deriv (fun s : ℝ ↦ PhaseField.optimalProfileDeriv s *
        PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * s))) z -
    deriv (deriv μ₁) z + μ₁ z * PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile z) -
    2 * PhaseField.optimalProfileDeriv2 z *
      ⟪gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * z)),
        gradient d (EuclideanGeometry.normalRay d y (ε * z))⟫_ℝ

theorem willmoreOrderNegOneRay_def (d : E3 → ℝ) (y : E3) (μ₁ : ℝ → ℝ) (ε z : ℝ) :
    willmoreOrderNegOneRay d y μ₁ ε z =
      PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z)) *
          deriv (fun s : ℝ ↦ PhaseField.optimalProfileDeriv s *
            PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * s))) z -
        deriv (deriv μ₁) z + μ₁ z * PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile z) -
        2 * PhaseField.optimalProfileDeriv2 z *
          ⟪gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * z)),
            gradient d (EuclideanGeometry.normalRay d y (ε * z))⟫_ℝ := rfl

section TubeOrderNegOne

variable {d : E3 → ℝ} {δ : ℝ} {y : E3}

/-- Second-order small-$\varepsilon$ expansion of $\langle \nabla\bar H, \nabla d\rangle$ along a
normal ray (`L4272–4306`). -/
theorem normalDeriv_extMeanCurv_normalRay_second_isBigO (hδ : 0 < δ) (hcont : Continuous d)
    (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hy : y ∈ EuclideanGeometry.levelSet d 0) (z : ℝ) :
    (fun ε : ℝ ↦ ⟪gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * z)),
          gradient d (EuclideanGeometry.normalRay d y (ε * z))⟫_ℝ -
        ((PhaseField.extMeanCurv d y ^ 2 - 2 * PhaseField.extGaussCurv d y) +
          2 * ε * z * (PhaseField.extMeanCurv d y ^ 3 -
            3 * PhaseField.extMeanCurv d y * PhaseField.extGaussCurv d y)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  have hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ) := hC3.of_le (by norm_num)
  obtain ⟨κ₁, κ₂, hH0, hK0, hboth⟩ :=
    PhaseField.exists_principalCurvatures_extCurv_normalRay hδ hcont hC2 heik hy
  have hterm (κ : ℝ) :
      (fun ε : ℝ ↦ κ ^ 2 / (1 - ε * z * κ) ^ 2 - (κ ^ 2 + 2 * ε * z * κ ^ 3))
        =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
    have hhalf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ 1 - ε * z * κ ∧ |ε * z * κ| ≤ 1 := by
      have h1 := (by fun_prop : ContinuousAt (fun ε : ℝ ↦ 1 - ε * z * κ) 0).eventually
        (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1 - 0 * z * κ))
      have h2 := (by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * z * κ|) 0).eventually
        (gt_mem_nhds (by norm_num : |0 * z * κ| < (1 : ℝ)))
      exact ((h1.and h2).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
    refine isBigO_iff.mpr ⟨20 * |z| ^ 2 * |κ| ^ 4, ?_⟩
    filter_upwards [hhalf] with ε ⟨hε1, hε2⟩
    have hden : 0 < 1 - ε * z * κ := by linarith
    have halg : κ ^ 2 / (1 - ε * z * κ) ^ 2 - (κ ^ 2 + 2 * ε * z * κ ^ 3) =
        ε ^ 2 * (z ^ 2 * κ ^ 4 * (3 - 2 * (ε * z * κ)) / (1 - ε * z * κ) ^ 2) := by
      have hne : (1 - ε * z * κ) ^ 2 ≠ 0 := pow_ne_zero 2 hden.ne'
      rw [mul_div_assoc', sub_eq_iff_eq_add, div_eq_iff hne, add_mul, div_mul_cancel₀ _ hne]; ring
    rw [halg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_pow,
      abs_pow, abs_pow, abs_pow, abs_of_pos hden, mul_comm (|ε| ^ 2), div_eq_mul_inv]
    have hnum : |3 - 2 * (ε * z * κ)| ≤ 5 := by
      have := abs_sub (3 : ℝ) (2 * (ε * z * κ))
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      linarith
    have hinv : ((1 - ε * z * κ) ^ 2)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (pow_pos hden 2) (by norm_num : (0 : ℝ) < 4)]; nlinarith
    calc |z| ^ 2 * |κ| ^ 4 * |3 - 2 * (ε * z * κ)| * ((1 - ε * z * κ) ^ 2)⁻¹ * |ε| ^ 2
        ≤ |z| ^ 2 * |κ| ^ 4 * 5 * 4 * |ε| ^ 2 := by gcongr
      _ = 20 * |z| ^ 2 * |κ| ^ 4 * |ε| ^ 2 := by ring
  refine ((hterm κ₁).add (hterm κ₂)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_abs_mul_lt hδ z] with ε hε
  obtain ⟨-, -, hHε, hKε⟩ := hboth (ε * z) hε
  rw [PhaseField.inner_gradient_extMeanCurv_normal_eq_sq_sub_two_gauss hcont hC3 heik
      (normalRay_seg_openTube hδ hcont hC2 heik hy hε _ right_mem_uIcc),
    hHε, hKε, hH0, hK0, ← div_pow, ← div_pow]; ring

/-- Scaled-ray decomposition of `willmoreOrderNegOneRay` (`L4197–4263`). -/
theorem willmore_order_negOne_scaledRay_decomp {ε z : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hy : y ∈ EuclideanGeometry.levelSet d 0) (hsmall : |ε * z| < δ) (μ₁ : ℝ → ℝ) :
    willmoreOrderNegOneRay d y μ₁ ε z =
      PhaseField.linearizedAllenCahnOp μ₁ z +
        (PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z)) ^ 2 -
          2 * ⟪gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * z)),
            gradient d (EuclideanGeometry.normalRay d y (ε * z))⟫_ℝ) *
          PhaseField.optimalProfileDeriv2 z +
        ε * PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z)) *
          PhaseField.optimalProfileDeriv z *
          ⟪gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * z)),
            gradient d (EuclideanGeometry.normalRay d y (ε * z))⟫_ℝ := by
  have hprod := (PhaseField.hasDerivAt_optimalProfileDeriv z).fun_mul
    (hasDerivAt_extMeanCurv_scaledRay hδ hcont hC3 heik hy hsmall)
  rw [willmoreOrderNegOneRay_def, hprod.deriv, PhaseField.linearizedAllenCahnOp_def]; ring

/-- Small-$\varepsilon$ reduction of `willmoreOrderNegOneRay` (`L4269–4394`) to
`L μ₁ z - (H ^ 2 - 4 * K) * q''(z)` up to $O(\varepsilon)$. -/
theorem willmore_order_negOne_scaledRay_isBigO (hδ : 0 < δ) (hcont : Continuous d)
    (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hy : y ∈ EuclideanGeometry.levelSet d 0) (μ₁ : ℝ → ℝ) (z : ℝ) :
    (fun ε : ℝ ↦ willmoreOrderNegOneRay d y μ₁ ε z -
        (PhaseField.linearizedAllenCahnOp μ₁ z -
          (PhaseField.extMeanCurv d y ^ 2 - 4 * PhaseField.extGaussCurv d y) *
            PhaseField.optimalProfileDeriv2 z)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  have hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ) := hC3.of_le (by norm_num)
  have hlin : (fun ε : ℝ ↦ 2 * ε * z * PhaseField.extMeanCurv d y *
      (PhaseField.extMeanCurv d y ^ 2 - 2 * PhaseField.extGaussCurv d y))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    ((isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).const_mul_left
      (2 * z * PhaseField.extMeanCurv d y *
        (PhaseField.extMeanCurv d y ^ 2 - 2 * PhaseField.extGaussCurv d y))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have hHsq_O : (fun ε : ℝ ↦ PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z)) ^ 2
      - PhaseField.extMeanCurv d y ^ 2) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    ((((PhaseField.extMeanCurv_sq_normalRay_isBigO hδ hcont hC2 heik hy z).trans
      (isBigO_pow_le_nhdsGT_zero (by decide : 1 ≤ 2))).congr'
      EventuallyEq.rfl (Eventually.of_forall pow_one)).add hlin).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have hrem1 := isBigO_mul_const
    (hHsq_O.sub ((PhaseField.normalDeriv_extMeanCurv_normalRay_isBigO hδ hcont hC3 heik hy z)
      |>.const_mul_left 2)) (PhaseField.optimalProfileDeriv2 z)
  have hprod : (fun ε : ℝ ↦ PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z)) *
      ⟪gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * z)),
        gradient d (EuclideanGeometry.normalRay d y (ε * z))⟫_ℝ)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa [mul_one] using (extMeanCurv_normalRay_isBigO_one hδ hcont hC2 heik hy z).mul
      (normalDeriv_extMeanCurv_normalRay_isBigO_one hδ hcont hC3 heik hy z)
  have hrem2 : (fun ε : ℝ ↦
      ε * PhaseField.extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z)) *
        PhaseField.optimalProfileDeriv z *
        ⟪gradient (PhaseField.extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * z)),
          gradient d (EuclideanGeometry.normalRay d y (ε * z))⟫_ℝ) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    (((isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).mul hprod).const_mul_left
      (PhaseField.optimalProfileDeriv z)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) (Eventually.of_forall fun _ ↦ by ring)
  refine (hrem1.add hrem2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_abs_mul_lt hδ z] with ε hε
  rw [willmore_order_negOne_scaledRay_decomp hδ hcont hC3 heik hy hε μ₁]; ring

/-- Order-$\varepsilon^{-1}$ ODE (`L4350–4394`): $O(\varepsilon)$ vanishing of
`willmoreOrderNegOneRay` implies `L μ₁ z = (H ^ 2 - 4 * K) * q''(z)`. -/
theorem willmore_order_negOne_ode_of_isBigO (hδ : 0 < δ) (hcont : Continuous d)
    (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hy : y ∈ EuclideanGeometry.levelSet d 0) {μ₁ : ℝ → ℝ} {z : ℝ}
    (he1 : (fun ε : ℝ ↦ willmoreOrderNegOneRay d y μ₁ ε z) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    PhaseField.linearizedAllenCahnOp μ₁ z =
      (PhaseField.extMeanCurv d y ^ 2 - 4 * PhaseField.extGaussCurv d y) *
        PhaseField.optimalProfileDeriv2 z :=
  sub_eq_zero.mp (eq_zero_of_const_isBigO_id
    ((he1.sub (willmore_order_negOne_scaledRay_isBigO hδ hcont hC3 heik hy μ₁ z)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl))

end TubeOrderNegOne

/-- Explicit relation to Wang's formula (`L4450–4462`). -/
theorem neg_mul_wangProfile_eq (H K z : ℝ) :
    -(H ^ 2 - 4 * K) * PhaseField.wangProfile z =
      -((H ^ 2 - 4 * K) / 2) * z * PhaseField.optimalProfileDeriv z := by
  rw [PhaseField.wangProfile_def]; ring

/-- Existence for Wang's $\hat\mu_1$ (`L4395–4462`):
$\mu_1(z) = -(H^2 - 4K)\, w(z)$ solves `L μ₁ z = (H ^ 2 - 4 * K) * q''(z)`. -/
theorem chemPotCoeffOne_wang_solves (H K z : ℝ) :
    PhaseField.linearizedAllenCahnOp (fun s ↦ -(H ^ 2 - 4 * K) * PhaseField.wangProfile s) z =
      (H ^ 2 - 4 * K) * PhaseField.optimalProfileDeriv2 z := by
  obtain ⟨hw_d, hw'_d⟩ := contDiff_two_diff (PhaseField.contDiff_wangProfile (n := 2))
  rw [linearizedAllenCahnOp_const_mul hw_d hw'_d, PhaseField.linearizedAllenCahnOp_wangProfile]
  ring

/-- Centered uniqueness for Wang's $\hat\mu_1$ (`L4395–4462`): any twice-differentiable solution of
`L μ₁ = (H ^ 2 - 4 * K) * q''` with `μ₁ 0 = 0` bounded on `[0, ∞)` equals
`-(H ^ 2 - 4 * K) * PhaseField.wangProfile`. -/
theorem chemPotCoeffOne_eq_wang_of_centered {μ₁ : ℝ → ℝ} {H K : ℝ}
    (hμ₁ : Differentiable ℝ μ₁) (hμ₁' : Differentiable ℝ (deriv μ₁))
    (hode : ∀ z, PhaseField.linearizedAllenCahnOp μ₁ z =
      (H ^ 2 - 4 * K) * PhaseField.optimalProfileDeriv2 z)
    (h0 : μ₁ 0 = 0) (hbdd : ∃ M, ∀ z ≥ 0, |μ₁ z| ≤ M) (z : ℝ) :
    μ₁ z = -(H ^ 2 - 4 * K) * PhaseField.wangProfile z := by
  set c : ℝ := H ^ 2 - 4 * K
  set u : ℝ → ℝ := fun s ↦ μ₁ s + c * PhaseField.wangProfile s
  obtain ⟨hw_d, hw'_d⟩ := contDiff_two_diff (PhaseField.contDiff_wangProfile (n := 2))
  have hdu : deriv u = fun s ↦ deriv μ₁ s + c * deriv PhaseField.wangProfile s :=
    funext fun s ↦ ((hμ₁ s).hasDerivAt.fun_add ((hw_d s).hasDerivAt.const_mul c)).deriv
  have hLu : ∀ s, PhaseField.linearizedAllenCahnOp u s = 0 := fun s ↦ by
    have hd2 : deriv (deriv u) s =
        deriv (deriv μ₁) s + c * deriv (deriv PhaseField.wangProfile) s := by
      rw [hdu]; exact ((hμ₁' s).hasDerivAt.fun_add ((hw'_d s).hasDerivAt.const_mul c)).deriv
    have h1 := hode s; have h2 := PhaseField.linearizedAllenCahnOp_wangProfile s
    rw [PhaseField.linearizedAllenCahnOp_def] at h1 h2 ⊢
    rw [hd2, show -(deriv (deriv μ₁) s + c * deriv (deriv PhaseField.wangProfile) s) +
        PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile s) * u s =
      (-deriv (deriv μ₁) s + PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile s) * μ₁ s) +
        c * (-deriv (deriv PhaseField.wangProfile) s +
          PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile s) * PhaseField.wangProfile s) by
      dsimp only [u]; ring, h1, h2]; ring
  obtain ⟨M₁, hM₁⟩ := hbdd
  obtain ⟨M₂, hM₂⟩ := bdd_nonneg_of_continuous_tendsto
    (PhaseField.contDiff_wangProfile (n := 2)).continuous PhaseField.wangProfile_witness.2.2.2.1
  have huz := PhaseField.eq_zero_of_linearized_eq_zero_of_zero
    (fun s ↦ (hμ₁ s).fun_add ((hw_d s).const_mul c))
    (by rw [hdu]; exact fun s ↦ (hμ₁' s).fun_add ((hw'_d s).const_mul c))
    hLu (by simp [h0]) ⟨M₁ + |c| * M₂, fun s hs ↦ (abs_add_le _ _).trans (by
      rw [abs_mul]
      exact add_le_add (hM₁ s hs) (mul_le_mul_of_nonneg_left (hM₂ s hs) (abs_nonneg c)))⟩ z
  dsimp only [u, c] at huz; linarith

/-- Core order-$\varepsilon^0$ commutator identity (`L6953–7064`):
$-(\varphi_2' H - q)'' + (\varphi_2' H - q) W''(p) + (p' H) W'''(p) \varphi_2
= H (L\varphi_2)' + q'' - q W''(p)$. -/
theorem willmore_order_zero_algebraic_identity {φ₂ q : ℝ → ℝ} (H : ℝ)
    (hφ₂ : ContDiff ℝ 3 φ₂) (hq : ContDiff ℝ 2 q) (z : ℝ) :
    -deriv (deriv (fun s ↦ deriv φ₂ s * H - q s)) z +
        (deriv φ₂ z * H - q z) * PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile z) +
        (PhaseField.optimalProfileDeriv z * H) *
          PhaseField.doubleWellDeriv3 (PhaseField.optimalProfile z) * φ₂ z =
      H * deriv (PhaseField.linearizedAllenCahnOp φ₂) z +
        deriv (deriv q) z - q z * PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile z) := by
  obtain ⟨hφ₂'_d, hφ₂''_d⟩ := contDiff_two_diff
    ((hφ₂.of_le (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).deriv')
  obtain ⟨hq_d, hq'_d⟩ := contDiff_two_diff hq
  have hd1 : deriv (fun s ↦ deriv φ₂ s * H - q s) =
      fun s ↦ deriv (deriv φ₂) s * H - deriv q s :=
    funext fun s ↦ (((hφ₂'_d s).hasDerivAt.mul_const H).fun_sub (hq_d s).hasDerivAt).deriv
  have hd2 : deriv (deriv (fun s ↦ deriv φ₂ s * H - q s)) z =
      deriv (deriv (deriv φ₂)) z * H - deriv (deriv q) z := by
    rw [hd1]; exact (((hφ₂''_d z).hasDerivAt.mul_const H).fun_sub (hq'_d z).hasDerivAt).deriv
  have hL_deriv : deriv (PhaseField.linearizedAllenCahnOp φ₂) z =
      -deriv (deriv (deriv φ₂)) z +
        (PhaseField.doubleWellDeriv3 (PhaseField.optimalProfile z) *
          PhaseField.optimalProfileDeriv z * φ₂ z +
        PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile z) * deriv φ₂ z) := by
    rw [show PhaseField.linearizedAllenCahnOp φ₂ = fun s ↦ -deriv (deriv φ₂) s +
        PhaseField.doubleWellDeriv2 (PhaseField.optimalProfile s) * φ₂ s from
      funext (PhaseField.linearizedAllenCahnOp_def φ₂)]
    have hW2 := (PhaseField.hasDerivAt_doubleWellDeriv2 (PhaseField.optimalProfile z)).comp z
      (PhaseField.hasDerivAt_optimalProfile z)
    exact ((hφ₂''_d z).hasDerivAt.fun_neg.fun_add
      (hW2.fun_mul (hφ₂.differentiable (by norm_num) z).hasDerivAt)).deriv
  rw [hd2, hL_deriv]; ring

/-- Evaluation of `willmoreCoeffZero` at `φ₀ = q`, `φ₁ = 0`, `μ_{-1} = 0`, `μ₀ = q' H`,
`μ₁ = L φ₂`, and `μ₂ = φ₂' H - q` (`L6953–7100`), isolating the `q` terms as `-L q`. -/
theorem willmoreCoeffZero_of_optimal {φ₂ φ₃ q : ℝ → ℝ} (H lap0 : ℝ)
    (hφ₂ : ContDiff ℝ 3 φ₂) (hq : ContDiff ℝ 2 q) (z : ℝ) :
    willmoreCoeffZero PhaseField.optimalProfile (fun _ ↦ 0) φ₂ φ₃
      (fun _ ↦ 0) (fun s ↦ PhaseField.optimalProfileDeriv s * H)
      (PhaseField.linearizedAllenCahnOp φ₂) (fun s ↦ deriv φ₂ s * H - q s) H lap0 z =
      -lap0 + 2 * H * deriv (PhaseField.linearizedAllenCahnOp φ₂) z -
        PhaseField.linearizedAllenCahnOp q z := by
  have hid := willmore_order_zero_algebraic_identity H hφ₂ hq z
  rw [willmoreCoeffZero_def, PhaseField.linearizedAllenCahnOp_def q z]
  simp only [mul_zero, zero_pow two_ne_zero, zero_mul, add_zero]; linarith

end OrderNegOneAndZero

/-! ### Section 3: Non-vacuity and geometric witnesses -/

section Witnesses

/-- Umbilic sphere witness: on `sphereSignedDist R` (`R > 0`) at `‖y‖ = R`, `H² - 4K = 0`,
so Wang's profile vanishes identically while `μ₀ = q' * (-2 / R)` and `e_{-3} = 0`. -/
theorem willmore_sphere_umbilic_witness {R : ℝ} (hR : 0 < R) {y : E3} (hy : ‖y‖ = R) (z : ℝ) :
    PhaseField.extMeanCurv (EuclideanGeometry.sphereSignedDist R) y ^ 2 -
        4 * PhaseField.extGaussCurv (EuclideanGeometry.sphereSignedDist R) y = 0 ∧
      chemPotCoeffNegOne PhaseField.optimalProfile z = 0 ∧
      chemPotCoeffZero PhaseField.optimalProfile (fun _ ↦ 0)
        (PhaseField.extMeanCurv (EuclideanGeometry.sphereSignedDist R) y) z =
        PhaseField.optimalProfileDeriv z * (-2 / R) ∧
      -(PhaseField.extMeanCurv (EuclideanGeometry.sphereSignedDist R) y ^ 2 -
          4 * PhaseField.extGaussCurv (EuclideanGeometry.sphereSignedDist R) y) *
        PhaseField.wangProfile z = 0 := by
  have hne : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hy; linarith
  have hH : PhaseField.extMeanCurv (EuclideanGeometry.sphereSignedDist R) y = -2 / R := by
    rw [PhaseField.extMeanCurv_sphereSignedDist R hne, hy]
  have hK : PhaseField.extGaussCurv (EuclideanGeometry.sphereSignedDist R) y = 1 / R ^ 2 := by
    rw [PhaseField.extGaussCurv_sphereSignedDist R hne, hy]
  have humb : (-2 / R) ^ 2 - 4 * (1 / R ^ 2) = 0 := by field_simp [hR.ne']; ring
  refine ⟨by rw [hH, hK, humb], chemPotCoeffNegOne_optimalProfile z,
    by rw [chemPotCoeffZero_of_optimal, hH], by rw [hH, hK, humb, neg_zero, zero_mul]⟩

/-- Non-umbilic cylindrical witness (`H = 1`, `K = 0`, `H² - 4K = 1 ≠ 0`): Wang's profile
`μ₁(z) = -wangProfile z` is `C²`, centered, decaying at `±∞`, solves `L μ₁ = q''`, and is
strictly nonzero at `z = 1`. -/
theorem willmore_nonumbilic_wang_witness :
    let μ₁ : ℝ → ℝ := fun z ↦ -((1 : ℝ) ^ 2 - 4 * 0) * PhaseField.wangProfile z
    ContDiff ℝ 2 μ₁ ∧ μ₁ 0 = 0 ∧ Tendsto μ₁ atTop (𝓝 0) ∧ Tendsto μ₁ atBot (𝓝 0) ∧
      (∀ z, PhaseField.linearizedAllenCahnOp μ₁ z =
        ((1 : ℝ) ^ 2 - 4 * 0) * PhaseField.optimalProfileDeriv2 z) ∧ μ₁ 1 ≠ 0 := by
  dsimp only
  have hneg : (fun z : ℝ ↦ -((1 : ℝ) ^ 2 - 4 * 0) * PhaseField.wangProfile z) =
      fun z ↦ -PhaseField.wangProfile z := funext fun z ↦ by ring
  refine ⟨by rw [hneg]; exact (PhaseField.contDiff_wangProfile (n := 2)).neg, by simp,
    by rw [hneg]; simpa using PhaseField.wangProfile_witness.2.2.2.1.neg,
    by rw [hneg]; simpa using PhaseField.wangProfile_witness.2.2.2.2.neg,
    chemPotCoeffOne_wang_solves 1 0, ?_⟩
  rw [PhaseField.wangProfile_def]; nlinarith [PhaseField.optimalProfileDeriv_pos 1]

end Witnesses

end Papers.arxiv_2302_04612
