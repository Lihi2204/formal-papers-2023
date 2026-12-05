module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import PaperLib.Analysis.PDE.PhaseField.OptimalProfile
public import PaperLib.Analysis.PDE.PhaseField.TubularCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Multi-Scale Willmore $L^2$-Gradient Expansion and Energy Cascade

Energy-inequality scaling cascade and multi-scale asymptotic expansions of the diffuse chemical
potential and Willmore $L^2$-gradient for the cell-blebbing phase-field model
(`arXiv:2302.04612v1`, Section 3.6/3.8, L2933–3926).

## Main declarations

* Energy cascade and Poincaré–Wirtinger scaling: `half_sq_le_sq_add_three_sq`,
  `half_integral_willmore_sq_le`, `integral_sq_eq_integral_sub_average_sq_add`,
  `sqrt_integral_sq_sub_average_le`, `l2_sq_isBigO_of_poincare`,
  `l2_sq_isBigO_inv_sq_of_poincare`, `l2_sq_isLittleO_inv_of_poincare`,
  `laurent_sq_expansion_eq`, `erratum_laurent_sq_coeff_negTwo_counterexample`,
  `laurent_ae_eq_zero_negThree_negTwo`, `laurent_ae_eq_zero_negOne`.
* Multi-scale chemical-potential and Willmore $L^2$-gradient expansions: `chemPotCoeffNegOne`,
  `chemPotCoeffZero`, `chemPotCoeffOne`, `chemPotCoeffTwo`, `doubleWellDeriv_scaled_expansion`,
  `doubleWellDeriv2_scaled_expansion`, `erratum_doubleWellDeriv_taylor_counterexample`,
  `chemPot_expansion_isBigO`, `willmoreCoeffNegThree`, `willmoreCoeffNegTwo`,
  `willmoreCoeffNegOne`, `willmoreCoeffZero`.

## Source correspondence

`main_arxive.tex` (`arXiv:2302.04612v1`), Section 3.6/3.8
(`\label{sec:Expanding the L2 gradient of the canham-helfrich energy}`, L2933–3926):
L3065–3204 and L3306–3320 (Young isolation and Poincaré–Wirtinger scaling), L3206–3341 (Laurent
square cascade), and L3347–3926 (multi-scale chemical-potential and Willmore $L^2$-gradient
expansions).

## Formalization notes

1. **L3261**: $\varepsilon^{-2}$ coefficient of $(\sum_{k=-3}^1 \varepsilon^k e_k)^2$ is
   $e_{-1}^2 + 2 e_{-2} e_0 + 2 e_{-3} e_1$ (missing `2` on $e_{-2} e_0$; harmless once
   $e_{-2} = 0$). Witness: `erratum_laurent_sq_coeff_negTwo_counterexample`.
2. **L3451/L3615/L3812**: Taylor expansions of $W'$ and $W''$ omit `1 / 2` and `1 / 6` (writing
   `2` instead of `1` on $\varphi_1 \varphi_2$ at L3487/L3637/L3825; harmless once $\varphi_1 = 0$).
   Witness: `erratum_doubleWellDeriv_taylor_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2302_04612

open Asymptotics Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Private helpers -/

section PrivateHelpers

private lemma isBigO_rpow_le_nhdsGT_zero {p q : ℝ} (hpq : p ≤ q) :
    (fun ε : ℝ ↦ ε ^ q) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ p) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hε.1 q), abs_of_pos (Real.rpow_pos_of_pos hε.1 p)]
  exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le hpq

private lemma isBigO_pow_le_nhdsGT_zero {m n : ℕ} (hmn : m ≤ n) :
    (fun ε : ℝ ↦ ε ^ n) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ m) := by
  simpa [Real.rpow_natCast] using isBigO_rpow_le_nhdsGT_zero (Nat.cast_le.mpr hmn)

private lemma isBigO_mul_const {f g : ℝ → ℝ} {l : Filter ℝ} (h : f =O[l] g) (c : ℝ) :
    (fun x ↦ f x * c) =O[l] g :=
  (h.const_mul_left c).congr' (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl

private lemma tendsto_zero_of_isBigO_pow {f : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ k)) : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  hf.trans_tendsto (by
    simpa [zero_pow (by omega : k ≠ 0)] using
      ((continuous_pow k).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)

private lemma tendsto_pow_mul_isBigO {f : ℝ → ℝ} {k m : ℕ} (hk : 1 ≤ k + m)
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ m)) :
    Tendsto (fun ε : ℝ ↦ ε ^ k * f ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_zero_of_isBigO_pow hk (((isBigO_refl (fun ε : ℝ ↦ ε ^ k) _).mul hf).congr'
    EventuallyEq.rfl (Eventually.of_forall fun ε ↦ (pow_add ε k m).symm))

private lemma eventually_abs_mul_lt {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), |ε * z| < δ :=
  nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * z|) 0).eventually
    (gt_mem_nhds (by simpa using hδ)))

private lemma ae_eq_zero_of_sq_integral_le_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {B : ℝ → ℝ} (hf : Integrable (fun x ↦ f x ^ 2) μ)
    (hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ x, f x ^ 2 ∂μ ≤ B ε)
    (hB : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0)) : f =ᵐ[μ] 0 := by
  have hzero : ∫ x, f x ^ 2 ∂μ = 0 :=
    le_antisymm (ge_of_tendsto hB hle) (integral_nonneg fun x ↦ sq_nonneg (f x))
  exact ((integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x)) hf).mp hzero).mono
    fun _ hx ↦ sq_eq_zero_iff.mp hx

private lemma integral_sq_le_weighted_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} {f : α → ℝ} {c : Fin n → ℝ} {g : Fin n → α → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : ∀ i, Integrable (fun x ↦ g i x ^ 2) μ)
    (heq : ∀ᵐ x ∂μ, f x = ∑ i, c i * g i x) :
    ∫ x, f x ^ 2 ∂μ ≤ (n : ℝ) * ∑ i, c i ^ 2 * ∫ x, g i x ^ 2 ∂μ := by
  have hcg : ∀ i, Integrable (fun x ↦ (c i * g i x) ^ 2) μ := fun i ↦ by
    simpa [mul_pow] using (hg i).const_mul (c i ^ 2)
  have hle := integral_mono_ae hf ((integrable_finsetSum _ fun i _ ↦ hcg i).const_mul (n : ℝ))
    (heq.mono fun x hx ↦ by
      dsimp only; rw [hx]
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun i ↦ c i * g i x))
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hcg i] at hle
  refine hle.trans_eq (congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_))
  simp only [mul_pow, integral_const_mul]

private lemma contDiffAt_gradient_of_contDiffAt {f : E3 → ℝ} {x : E3} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (gradient f) x :=
  ((InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.toContinuousLinearMap).contDiff.contDiffAt
    |>.comp x (hf.fderiv_right (m := n) le_rfl)

private lemma euclideanDiv_congr_eventuallyEq {F G : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G) :
    EuclideanGeometry.euclideanDiv F x = EuclideanGeometry.euclideanDiv G x := by
  rw [EuclideanGeometry.euclideanDiv_def, EuclideanGeometry.euclideanDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ F y i) =ᶠ[𝓝 x] fun y ↦ G y i :=
    h.mono fun y hy ↦ congrArg (fun v : E3 ↦ v i) hy
  rw [hi.fderiv_eq]

private lemma euclideanLaplacian_fun_add {f g : E3 → ℝ} {x : E3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    PhaseField.euclideanLaplacian (fun y ↦ f y + g y) x =
      PhaseField.euclideanLaplacian f x + PhaseField.euclideanLaplacian g x := by
  have hgf := (contDiffAt_gradient_of_contDiffAt (n := 1) hf).differentiableAt one_ne_zero
  have hgg := (contDiffAt_gradient_of_contDiffAt (n := 1) hg).differentiableAt one_ne_zero
  have hev : gradient (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ gradient f y + gradient g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    change (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ (fun y ↦ f y + g y) y) = _
    rw [((hfy.differentiableAt (by norm_num)).hasFDerivAt.fun_add
      (hgy.differentiableAt (by norm_num)).hasFDerivAt).fderiv, map_add]; rfl
  rw [PhaseField.euclideanLaplacian_def, PhaseField.euclideanLaplacian_def,
    PhaseField.euclideanLaplacian_def, euclideanDiv_congr_eventuallyEq hev,
    EuclideanGeometry.euclideanDiv_def, EuclideanGeometry.euclideanDiv_def,
    EuclideanGeometry.euclideanDiv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfi : DifferentiableAt ℝ (fun y ↦ gradient f y i) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hgf
  have hgi : DifferentiableAt ℝ (fun y ↦ gradient g y i) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hgg
  change fderiv ℝ (fun y ↦ gradient f y i + gradient g y i) x _ = _
  rw [fderiv_fun_add hfi hgi, add_apply]

private lemma euclideanLaplacian_const_mul {f : E3 → ℝ} {x : E3} (c : ℝ)
    (hf : ContDiffAt ℝ 2 f x) :
    PhaseField.euclideanLaplacian (fun y ↦ c * f y) x = c * PhaseField.euclideanLaplacian f x := by
  have hgf := (contDiffAt_gradient_of_contDiffAt (n := 1) hf).differentiableAt one_ne_zero
  have hev : gradient (fun y ↦ c * f y) =ᶠ[𝓝 x] fun y ↦ c • gradient f y := by
    filter_upwards [hf.eventually (by simp)] with y hfy
    change (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ (fun y ↦ c * f y) y) = _
    rw [((hfy.differentiableAt (by norm_num)).hasFDerivAt.const_mul c).fderiv, map_smul]; rfl
  rw [PhaseField.euclideanLaplacian_def, PhaseField.euclideanLaplacian_def,
    euclideanDiv_congr_eventuallyEq hev, EuclideanGeometry.euclideanDiv_def,
    EuclideanGeometry.euclideanDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfi : DifferentiableAt ℝ (fun y ↦ gradient f y i) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hgf
  change fderiv ℝ (fun y ↦ c * gradient f y i) x _ = _
  rw [fderiv_const_mul hfi, smul_apply, smul_eq_mul]

private lemma euclideanLaplacian_lincomb5 {f₀ f₁ f₂ f₃ r : E3 → ℝ} {c₁ c₂ c₃ : ℝ} {x : E3}
    (h0 : ContDiffAt ℝ 2 f₀ x) (h1 : ContDiffAt ℝ 2 f₁ x) (h2 : ContDiffAt ℝ 2 f₂ x)
    (h3 : ContDiffAt ℝ 2 f₃ x) (hr : ContDiffAt ℝ 2 r x) :
    PhaseField.euclideanLaplacian
        (fun w ↦ f₀ w + c₁ * f₁ w + c₂ * f₂ w + c₃ * f₃ w + r w) x =
      PhaseField.euclideanLaplacian f₀ x + c₁ * PhaseField.euclideanLaplacian f₁ x +
        c₂ * PhaseField.euclideanLaplacian f₂ x + c₃ * PhaseField.euclideanLaplacian f₃ x +
        PhaseField.euclideanLaplacian r x := by
  have hm1 : ContDiffAt ℝ 2 (fun w ↦ c₁ * f₁ w) x := contDiffAt_const.mul h1
  have hm2 : ContDiffAt ℝ 2 (fun w ↦ c₂ * f₂ w) x := contDiffAt_const.mul h2
  have hm3 : ContDiffAt ℝ 2 (fun w ↦ c₃ * f₃ w) x := contDiffAt_const.mul h3
  have ha1 : ContDiffAt ℝ 2 (fun w ↦ f₀ w + c₁ * f₁ w) x := h0.add hm1
  have ha2 : ContDiffAt ℝ 2 (fun w ↦ f₀ w + c₁ * f₁ w + c₂ * f₂ w) x := ha1.add hm2
  have ha3 : ContDiffAt ℝ 2 (fun w ↦ f₀ w + c₁ * f₁ w + c₂ * f₂ w + c₃ * f₃ w) x := ha2.add hm3
  rw [euclideanLaplacian_fun_add ha3 hr, euclideanLaplacian_fun_add ha2 hm3,
    euclideanLaplacian_fun_add ha1 hm2, euclideanLaplacian_fun_add h0 hm1,
    euclideanLaplacian_const_mul c₁ h1, euclideanLaplacian_const_mul c₂ h2,
    euclideanLaplacian_const_mul c₃ h3]

private lemma contDiffAt_interfacialCoord {d : E3 → ℝ} {ε : ℝ} {x : E3}
    (hd3 : ContDiffAt ℝ 3 d x) : ContDiffAt ℝ 2 (PhaseField.interfacialCoord d ε) x := by
  have hP : ContDiffAt ℝ 2 (EuclideanGeometry.closestPointMap d) x := by
    rw [show EuclideanGeometry.closestPointMap d = fun w ↦ w - d w • gradient d w from
      funext (EuclideanGeometry.closestPointMap_def d)]
    exact contDiffAt_id.sub
      ((hd3.of_le (by norm_num)).smul (contDiffAt_gradient_of_contDiffAt (n := 2) hd3))
  rw [show PhaseField.interfacialCoord d ε =
      fun w ↦ (EuclideanGeometry.closestPointMap d w, d w / ε) from
    funext (PhaseField.interfacialCoord_def d ε)]
  exact hP.prodMk ((hd3.of_le (by norm_num)).div_const ε)

private lemma normalRay_interfacialCoord_spec {d : E3 → ℝ} {δ ε z : ℝ}
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) (hε : ε ≠ 0) (hsmall : |ε * z| < δ) :
    EuclideanGeometry.normalRay d y (ε * z) ∈ EuclideanGeometry.openTube d δ ∧
      d (EuclideanGeometry.normalRay d y (ε * z)) = ε * z ∧
      EuclideanGeometry.closestPointMap d (EuclideanGeometry.normalRay d y (ε * z)) = y ∧
      PhaseField.interfacialCoord d ε (EuclideanGeometry.normalRay d y (ε * z)) = (y, z) := by
  have hshift := EuclideanGeometry.levelShiftMap_eq_normalRay d (ε * z) y
  have hmem := EuclideanGeometry.levelShiftMap_mem_levelSet hcont hC2 heik hsmall hy
  have hd_eq : d (EuclideanGeometry.normalRay d y (ε * z)) = ε * z := by
    rw [← hshift]; exact EuclideanGeometry.mem_levelSet_iff.mp hmem
  have hcp : EuclideanGeometry.closestPointMap d (EuclideanGeometry.normalRay d y (ε * z)) = y := by
    rw [← hshift, EuclideanGeometry.closestPointMap_eq_levelRetractMap_of_mem_levelSet hmem,
      EuclideanGeometry.levelRetractMap_levelShiftMap hcont hC2 heik hsmall hy]
  refine ⟨by rw [EuclideanGeometry.mem_openTube_iff, hd_eq]; exact hsmall, hd_eq, hcp, ?_⟩
  ext <;> simp [hcp, hd_eq, mul_div_cancel_left₀ z hε]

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

private lemma surfaceLaplacian_comp_closestPointMap_isBigO_one {d : E3 → ℝ} {δ z : ℝ}
    (hδ : 0 < δ) (hcont : Continuous d) (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) {q : E3 × ℝ → ℝ}
    (hq : ContDiffAt ℝ 2 q (y, z)) :
    (fun ε : ℝ ↦ EuclideanGeometry.surfaceLaplacian d
        (fun w ↦ q (EuclideanGeometry.closestPointMap d w, z))
        (EuclideanGeometry.normalRay d y (ε * z))) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ) := hC3.of_le (by norm_num)
  have hy_tube : y ∈ EuclideanGeometry.openTube d δ := by
    simpa [EuclideanGeometry.mem_openTube_iff, EuclideanGeometry.mem_levelSet_iff.mp hy] using hδ
  have hd3 : ContDiffAt ℝ 3 d y := (hC3 y hy_tube).contDiffAt (hU.mem_nhds hy_tube)
  have hP_cd2 : ContDiffAt ℝ 2 (EuclideanGeometry.closestPointMap d) y := by
    rw [show EuclideanGeometry.closestPointMap d = fun w ↦ w - d w • gradient d w from
      funext (EuclideanGeometry.closestPointMap_def d)]
    exact contDiffAt_id.sub
      ((hd3.of_le (by norm_num)).smul (contDiffAt_gradient_of_contDiffAt (n := 2) hd3))
  have hcp0 := EuclideanGeometry.closestPointMap_of_mem_levelSet_zero hy
  set u : E3 → ℝ := fun w ↦ q (w, z)
  have hu_cd2 : ContDiffAt ℝ 2 u y := hq.comp y (contDiffAt_id.prodMk contDiffAt_const)
  set v : E3 → ℝ := fun w ↦ q (EuclideanGeometry.closestPointMap d w, z)
  have hv_cd2 : ContDiffAt ℝ 2 v y := (hcp0.symm ▸ hu_cd2).comp y hP_cd2
  have hdiv_cont : ContinuousAt (EuclideanGeometry.euclideanDiv (gradient v)) y := by
    have hci (i : Fin 3) : ContinuousAt
        (fun w ↦ fderiv ℝ (fun p ↦ gradient v p i) w (EuclideanSpace.single i 1)) y :=
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt.comp y
        (contDiffAt_gradient_of_contDiffAt (n := 1) hv_cd2)).fderiv_right (m := 0) le_rfl)
        |>.continuousAt.clm_apply continuousAt_const
    rw [show EuclideanGeometry.euclideanDiv (gradient v) = fun w ↦
        fderiv ℝ (fun p ↦ gradient v p 0) w (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun p ↦ gradient v p 1) w (EuclideanSpace.single 1 1) +
        fderiv ℝ (fun p ↦ gradient v p 2) w (EuclideanSpace.single 2 1) from
      funext fun w ↦ by rw [EuclideanGeometry.euclideanDiv_def, Fin.sum_univ_three]]
    exact ((hci 0).add (hci 1)).add (hci 2)
  have hev_eq : EuclideanGeometry.surfaceLaplacian d v =ᶠ[𝓝 y]
      EuclideanGeometry.euclideanDiv (gradient v) := by
    obtain ⟨V, hV_sub, hV_open, hyV⟩ := eventually_nhds_iff.mp
      (Filter.Eventually.and (hU.mem_nhds hy_tube) (hP_cd2.continuousAt.tendsto (by
        rw [hcp0]
        exact (hu_cd2.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num))))
    refine Filter.eventually_of_mem (hV_open.mem_nhds hyV) fun w hw ↦ ?_
    have htan : EuclideanGeometry.tangentialGrad d v =ᶠ[𝓝 w] gradient v := by
      filter_upwards [hV_open.mem_nhds hw] with p hp
      refine EuclideanGeometry.tangentialGrad_eq_gradient_of_inner_eq_zero ?_
      rw [show v = u ∘ EuclideanGeometry.closestPointMap d from rfl, real_inner_comm]
      exact EuclideanGeometry.inner_gradient_comp_closestPointMap_gradient_eq_zero hU hC2 heik
        (hV_sub p hp).1 (hV_sub p hp).2
    rw [EuclideanGeometry.surfaceLaplacian_def, euclideanDiv_congr_eventuallyEq htan]
  have hray_cont : ContinuousAt (fun ε : ℝ ↦ EuclideanGeometry.normalRay d y (ε * z)) 0 := by
    rw [show (fun ε : ℝ ↦ EuclideanGeometry.normalRay d y (ε * z)) =
        fun ε ↦ y + (ε * z) • gradient d y from
      funext fun ε ↦ EuclideanGeometry.normalRay_def d y (ε * z)]
    exact continuousAt_const.add ((continuousAt_id.mul continuousAt_const).smul continuousAt_const)
  exact (((hdiv_cont.congr hev_eq.symm).comp_of_eq hray_cont
    (by simp [EuclideanGeometry.normalRay_zero])).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ

private lemma poly_fourth_expansion_isBigO {u f : ℝ → ℝ} {r₀ r₁ r₂ r₃ c₀ c₁ c₂ c₃ : ℝ}
    (hu : (fun ε ↦ u ε - (r₀ + ε * r₁ + ε ^ 2 * r₂ + ε ^ 3 * r₃))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4))
    (hpoly : ∀ h, f (r₀ + h) = c₀ + c₁ * h + (1 / 2) * c₂ * h ^ 2 + (1 / 6) * c₃ * h ^ 3) :
    (fun ε ↦ f (u ε) - (c₀ + ε * (c₁ * r₁) + ε ^ 2 * (c₁ * r₂ + (1 / 2) * c₂ * r₁ ^ 2) +
        ε ^ 3 * (c₁ * r₃ + c₂ * r₁ * r₂ + (1 / 6) * c₃ * r₁ ^ 3)))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4) := by
  set rem : ℝ → ℝ := fun ε ↦ u ε - (r₀ + ε * r₁ + ε ^ 2 * r₂ + ε ^ 3 * r₃)
  have h_eq : ∀ ε, u ε - r₀ = r₁ * ε + r₂ * ε ^ 2 + (r₃ * ε ^ 3 + rem ε) := fun ε ↦ by
    dsimp only [rem]; ring
  have h1 : (fun ε : ℝ ↦ ε ^ 1) = fun ε ↦ ε := funext pow_one
  have ht3 : (fun ε ↦ r₃ * ε ^ 3 + rem ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) :=
    ((isBigO_refl _ _).const_mul_left r₃).add (hu.trans (isBigO_pow_le_nhdsGT_zero (by decide)))
  have ht2 : (fun ε ↦ r₂ * ε ^ 2 + (r₃ * ε ^ 3 + rem ε)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
    ((isBigO_refl _ _).const_mul_left r₂).add (ht3.trans (isBigO_pow_le_nhdsGT_zero (by decide)))
  have hh1 : (fun ε ↦ u ε - r₀) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
    (((isBigO_refl _ _).const_mul_left r₁).add
      (ht2.trans (h1 ▸ isBigO_pow_le_nhdsGT_zero (by decide)))).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [h_eq ε]; ring) EventuallyEq.rfl
  have hsq : (fun ε ↦ (u ε - r₀) ^ 2 - (ε ^ 2 * r₁ ^ 2 + ε ^ 3 * (2 * r₁ * r₂)))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4) :=
    (((((isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).const_mul_left (2 * r₁)).mul ht3).congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)).add
      ((ht2.mul ht2).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ by ring))).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [h_eq ε]; ring) EventuallyEq.rfl
  have hcube : (fun ε ↦ (u ε - r₀) ^ 3 - ε ^ 3 * r₁ ^ 3) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4) := by
    have hd : (fun ε ↦ u ε - r₀ - r₁ * ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
      ht2.congr' (Eventually.of_forall fun ε ↦ by dsimp only; rw [h_eq ε]; ring) EventuallyEq.rfl
    have he1 : (fun ε ↦ r₁ * ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := (isBigO_refl _ _).const_mul_left r₁
    have hq : (fun ε ↦ (u ε - r₀) ^ 2 + (u ε - r₀) * (r₁ * ε) + (r₁ * ε) ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
      (((hh1.mul hh1).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
          (Eventually.of_forall fun _ ↦ by ring)).add
        ((hh1.mul he1).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring))).add
        ((he1.mul he1).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
          (Eventually.of_forall fun _ ↦ by ring))
    exact (hd.mul hq).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      (Eventually.of_forall fun _ ↦ by ring)
  refine (((hu.const_mul_left c₁).add (hsq.const_mul_left ((1 / 2) * c₂))).add
    (hcube.const_mul_left ((1 / 6) * c₃))).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only; have h := hpoly (u ε - r₀); rw [add_sub_cancel] at h; rw [h]; ring

private lemma isBigO_mul_inv_pow {f : ℝ → ℝ} {k m : ℕ}
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (k + m))) :
    (fun ε : ℝ ↦ (ε⁻¹) ^ k * f ε) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ m) :=
  ((isBigO_refl (fun ε : ℝ ↦ (ε⁻¹) ^ k) (𝓝[>] (0 : ℝ))).mul hf).congr' EventuallyEq.rfl (by
    filter_upwards [self_mem_nhdsWithin] with ε (hpos : 0 < ε)
    rw [pow_add, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_pos hpos k).ne', one_mul])

end PrivateHelpers

/-! ### Section 1: Energy-inequality bound cascade (`L2939–3345`) -/

section EnergyCascade

/-- Sharp algebraic Young-inequality isolation (`L3145–3204`):
$a^2 / 2 \le (a + b)^2 + 3 b^2$. -/
theorem half_sq_le_sq_add_three_sq (a b : ℝ) : a ^ 2 / 2 ≤ (a + b) ^ 2 + 3 * b ^ 2 := by
  nlinarith [sq_nonneg (a + 2 * b), sq_nonneg b]

/-- Integral Young-inequality isolation on any subset `S` (`L3181–3204`). -/
theorem half_integral_willmore_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {w r : α → ℝ} (hw : IntegrableOn (fun x ↦ w x ^ 2) S μ)
    (hwr : IntegrableOn (fun x ↦ (w x + r x) ^ 2) S μ) (hr : IntegrableOn (fun x ↦ r x ^ 2) S μ) :
    (1 / 2 : ℝ) * ∫ x in S, w x ^ 2 ∂μ ≤ ∫ x in S, ((w x + r x) ^ 2 + 3 * r x ^ 2) ∂μ := by
  rw [← integral_const_mul]
  refine setIntegral_mono (hw.const_mul (1 / 2 : ℝ)) (hwr.add (hr.const_mul 3)) fun x ↦ ?_
  simpa [div_eq_inv_mul] using half_sq_le_sq_add_three_sq (w x) (r x)

/-- Exact $L^2$ orthogonal variance decomposition on a finite-measure subset `S`. -/
theorem integral_sq_eq_integral_sub_average_sq_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {u : α → ℝ} (hS : μ S ≠ ⊤)
    (hu : IntegrableOn u S μ) (hu2 : IntegrableOn (fun x ↦ u x ^ 2) S μ) :
    ∫ x in S, u x ^ 2 ∂μ =
      ∫ x in S, (u x - ⨍ y in S, u y ∂μ) ^ 2 ∂μ + μ.real S * (⨍ y in S, u y ∂μ) ^ 2 := by
  set a : ℝ := ⨍ y in S, u y ∂μ
  have hma : μ.real S * a = ∫ x in S, u x ∂μ := by
    by_cases h0 : μ S = 0
    · simp [Measure.real, h0, Measure.restrict_eq_zero.mpr h0]
    · have hmr : μ.real S ≠ 0 := by rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨h0, hS⟩
      rw [show a = (μ.real S)⁻¹ * ∫ x in S, u x ∂μ by
          dsimp only [a]; rw [setAverage_eq, smul_eq_mul],
        ← mul_assoc, mul_inv_cancel₀ hmr, one_mul]
  have h1 : IntegrableOn (fun x ↦ u x ^ 2 - (2 * a) * u x) S μ := hu2.sub (hu.const_mul (2 * a))
  rw [show (fun x ↦ (u x - a) ^ 2) = fun x ↦ (u x ^ 2 - (2 * a) * u x) + a ^ 2 from
      funext fun _ ↦ by ring,
    integral_add h1 (integrableOn_const hS), integral_sub hu2 (hu.const_mul (2 * a)),
    integral_const_mul, setIntegral_const, smul_eq_mul, ← hma]; ring

/-- Reverse-triangle inequality in $L^2(S, \mu)$ on a finite-measure subset `S` (`L3095–3115`). -/
theorem sqrt_integral_sq_sub_average_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {u : α → ℝ} (hS : μ S ≠ ⊤)
    (hu : IntegrableOn u S μ) (hu2 : IntegrableOn (fun x ↦ u x ^ 2) S μ) :
    Real.sqrt (∫ x in S, u x ^ 2 ∂μ) - Real.sqrt (μ.real S) * |⨍ y in S, u y ∂μ| ≤
      Real.sqrt (∫ x in S, (u x - ⨍ y in S, u y ∂μ) ^ 2 ∂μ) := by
  have hvar := integral_sq_eq_integral_sub_average_sq_add hS hu hu2
  set A := Real.sqrt (∫ x in S, u x ^ 2 ∂μ)
  set B := Real.sqrt (∫ x in S, (u x - ⨍ y in S, u y ∂μ) ^ 2 ∂μ)
  set C := Real.sqrt (μ.real S) * |⨍ y in S, u y ∂μ|
  have hA2 : A ^ 2 = ∫ x in S, u x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB2 : B ^ 2 = ∫ x in S, (u x - ⨍ y in S, u y ∂μ) ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hC2 : C ^ 2 = μ.real S * (⨍ y in S, u y ∂μ) ^ 2 := by
    dsimp only [C]
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ μ.real S from ENNReal.toReal_nonneg), sq_abs]
  have hC_nn : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hAC : C ≤ A := by nlinarith [sq_nonneg B, Real.sqrt_nonneg (∫ x in S, u x ^ 2 ∂μ)]
  nlinarith [sq_nonneg (A - B - C), Real.sqrt_nonneg (∫ x in S, (u x - ⨍ y in S, u y ∂μ) ^ 2 ∂μ)]

section PoincareScaling

variable {S : Set E3} {u : ℝ → E3 → ℝ} {C_P α : ℝ}

/-- General Poincaré–Wirtinger $L^2$ scaling bound on a finite-measure subset `S ⊆ ℝ³`
(`L3065–3144`): `‖u_ε‖_{L²(S)}^2 = O(ε ^ (min (-α) (2 * β)))`. -/
theorem l2_sq_isBigO_of_poincare {β : ℝ} (hS : volume S ≠ ⊤)
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (u ε) S volume)
    (hu2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun x ↦ u ε x ^ 2) S volume)
    (hPW : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.sqrt (∫ x in S, (u ε x - ⨍ y in S, u ε y) ^ 2) ≤
        C_P * Real.sqrt (∫ x in S, ‖gradient (u ε) x‖ ^ 2))
    (hgrad : (fun ε : ℝ ↦ ε ^ α * ∫ x in S, ‖gradient (u ε) x‖ ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (havg : (fun ε : ℝ ↦ ⨍ y in S, u ε y) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ β)) :
    (fun ε : ℝ ↦ ∫ x in S, u ε x ^ 2) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (min (-α) (2 * β))) := by
  have hgrad_inv : (fun ε : ℝ ↦ ∫ x in S, ‖gradient (u ε) x‖ ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-α)) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp hgrad
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with ε hε (hpos : 0 < ε)
    have hpow : 0 < ε ^ α := Real.rpow_pos_of_pos hpos α
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpow, norm_one, mul_one] at hε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos (-α)),
      Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ hpow]
    linarith [mul_comm (ε ^ α) |∫ x in S, ‖gradient (u ε) x‖ ^ 2|]
  have havg_sq : (fun ε : ℝ ↦ (⨍ y in S, u ε y) ^ 2) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (2 * β)) :=
    (havg.mul havg).congr' (Eventually.of_forall fun _ ↦ (sq _).symm) (by
      filter_upwards [self_mem_nhdsWithin] with ε (hpos : 0 < ε)
      rw [← Real.rpow_add hpos, two_mul])
  obtain ⟨M, hM⟩ := isBigO_iff.mp
    (((hgrad_inv.const_mul_left (C_P ^ 2)).trans
        (isBigO_rpow_le_nhdsGT_zero (min_le_left (-α) (2 * β)))).add
      ((havg_sq.const_mul_left (volume.real S)).trans
        (isBigO_rpow_le_nhdsGT_zero (min_le_right (-α) (2 * β)))))
  refine isBigO_iff.mpr ⟨M, ?_⟩
  filter_upwards [hM, hu, hu2, hPW] with ε hMε huε hu2ε hPWε
  have hvar := integral_sq_eq_integral_sub_average_sq_add hS huε hu2ε
  have hpw_sq : ∫ x in S, (u ε x - ⨍ y in S, u ε y) ^ 2 ≤
      C_P ^ 2 * ∫ x in S, ‖gradient (u ε) x‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hPWε 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
  have hrhs_nn : 0 ≤ C_P ^ 2 * (∫ x in S, ‖gradient (u ε) x‖ ^ 2) +
      volume.real S * (⨍ y in S, u ε y) ^ 2 :=
    add_nonneg (mul_nonneg (sq_nonneg C_P) (integral_nonneg fun x ↦ sq_nonneg ‖gradient (u ε) x‖))
      (mul_nonneg (show 0 ≤ volume.real S from ENNReal.toReal_nonneg) (sq_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [Real.norm_eq_abs, abs_of_nonneg hrhs_nn] at hMε; linarith

/-- Pass-1 Poincaré–Wirtinger scaling (`L3142`): `α ≤ 2` and `⨍_S u_ε = O(ε⁻¹)` yield
`∫_S u_ε^2 = O(ε⁻²)`. -/
theorem l2_sq_isBigO_inv_sq_of_poincare (hS : volume S ≠ ⊤) (hα : α ≤ 2)
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (u ε) S volume)
    (hu2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun x ↦ u ε x ^ 2) S volume)
    (hPW : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.sqrt (∫ x in S, (u ε x - ⨍ y in S, u ε y) ^ 2) ≤
        C_P * Real.sqrt (∫ x in S, ‖gradient (u ε) x‖ ^ 2))
    (hgrad : (fun ε : ℝ ↦ ε ^ α * ∫ x in S, ‖gradient (u ε) x‖ ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (havg : (fun ε : ℝ ↦ ⨍ y in S, u ε y) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹)) :
    (fun ε : ℝ ↦ ∫ x in S, u ε x ^ 2) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ (ε⁻¹) ^ 2) := by
  have hbound := l2_sq_isBigO_of_poincare hS hu hu2 hPW hgrad (havg.congr' EventuallyEq.rfl (by
    filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε); rw [Real.rpow_neg_one]))
  rw [min_eq_right (by linarith : 2 * (-1 : ℝ) ≤ -α)] at hbound
  refine hbound.congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hpos : 0 < ε)
  rw [show 2 * (-1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
    inv_pow]

/-- Pass-2 Poincaré–Wirtinger scaling (`L3319`): `α < 1` and `⨍_S u_ε = O(1)` yield
`∫_S u_ε^2 = o(ε⁻¹)`. -/
theorem l2_sq_isLittleO_inv_of_poincare (hS : volume S ≠ ⊤) (hα : α < 1)
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (u ε) S volume)
    (hu2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun x ↦ u ε x ^ 2) S volume)
    (hPW : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.sqrt (∫ x in S, (u ε x - ⨍ y in S, u ε y) ^ 2) ≤
        C_P * Real.sqrt (∫ x in S, ‖gradient (u ε) x‖ ^ 2))
    (hgrad : (fun ε : ℝ ↦ ε ^ α * ∫ x in S, ‖gradient (u ε) x‖ ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (havg : (fun ε : ℝ ↦ ⨍ y in S, u ε y) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ ∫ x in S, u ε x ^ 2) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) := by
  have hbound := l2_sq_isBigO_of_poincare hS hu hu2 hPW hgrad
    (havg.congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ (Real.rpow_zero _).symm))
  set γ : ℝ := min (-α) (2 * (0 : ℝ))
  have hγ : 0 < γ + 1 := by have : -1 < γ := lt_min (by linarith) (by norm_num); linarith
  refine hbound.trans_isLittleO (isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with ε (hpos : 0 < ε) h0
    exact absurd h0 (inv_ne_zero hpos.ne')) |>.mpr ?_)
  have hlim : Tendsto (fun ε : ℝ ↦ ε ^ (γ + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Real.zero_rpow hγ.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) (γ + 1) (Or.inr hγ.le)).tendsto.mono_left
        nhdsWithin_le_nhds
  exact hlim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε (hpos : 0 < ε)
    rw [div_inv_eq_mul, Real.rpow_add hpos, Real.rpow_one])

end PoincareScaling

/-- Exact square expansion of $\sum_{k=-3}^{1} \varepsilon^k e_k$ for $\varepsilon \ne 0$, with
$\varepsilon^{-2}$ coefficient $e_{-1}^2 + 2 e_{-2} e_0 + 2 e_{-3} e_1$ (`L3229–3274`). -/
theorem laurent_sq_expansion_eq (eNeg3 eNeg2 eNeg1 e0 e1 : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ((ε⁻¹) ^ 3 * eNeg3 + (ε⁻¹) ^ 2 * eNeg2 + ε⁻¹ * eNeg1 + e0 + ε * e1) ^ 2 =
      (ε⁻¹) ^ 6 * eNeg3 ^ 2 + (ε⁻¹) ^ 5 * (2 * eNeg3 * eNeg2) +
        (ε⁻¹) ^ 4 * (eNeg2 ^ 2 + 2 * eNeg3 * eNeg1) +
        (ε⁻¹) ^ 3 * (2 * eNeg3 * e0 + 2 * eNeg2 * eNeg1) +
        (ε⁻¹) ^ 2 * (eNeg1 ^ 2 + 2 * eNeg2 * e0 + 2 * eNeg3 * e1) +
        ε⁻¹ * (2 * eNeg2 * e1 + 2 * eNeg1 * e0) +
        (e0 ^ 2 + 2 * eNeg1 * e1) + ε * (2 * e0 * e1) + ε ^ 2 * e1 ^ 2 := by
  field_simp [hε]; ring

/-- Counterexample to the missing factor `2` on `e_{-2} e_0` at L3261. -/
theorem erratum_laurent_sq_coeff_negTwo_counterexample :
    ((0 : ℝ) ^ 2 + 2 * 1 * 1 + 2 * 0 * 0) ≠ ((0 : ℝ) ^ 2 + 1 * 1 + 2 * 0 * 0) ∧
      ∀ ε : ℝ, ε ≠ 0 →
        ((ε⁻¹) ^ 2 * 1 + 1) ^ 2 ≠ (ε⁻¹) ^ 4 * 1 ^ 2 + (ε⁻¹) ^ 2 * (1 * 1) + 1 ^ 2 := by
  refine ⟨by norm_num, fun ε hε h ↦ ?_⟩
  have hpos : (0 : ℝ) < (ε⁻¹) ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hε)
  linarith [show ((ε⁻¹) ^ 2 * 1 + 1) ^ 2 = (ε⁻¹) ^ 4 + 2 * (ε⁻¹) ^ 2 + 1 by ring]

section LaurentCascade

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E rem : ℝ → α → ℝ} {eNeg3 eNeg2 eNeg1 e0 : α → ℝ}

/-- Pass-1 Laurent cascade (`L3277–3305`): if
$\varepsilon \int E_\varepsilon^2 = O(\varepsilon^{-2})$, then $e_{-3} = 0$ and $e_{-2} = 0$
a.e. -/
theorem laurent_ae_eq_zero_negThree_negTwo
    (he3 : Integrable (fun x ↦ eNeg3 x ^ 2) μ) (he2 : Integrable (fun x ↦ eNeg2 x ^ 2) μ)
    (he1 : Integrable (fun x ↦ eNeg1 x ^ 2) μ) (he0 : Integrable (fun x ↦ e0 x ^ 2) μ)
    (hrem_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun x ↦ rem ε x ^ 2) μ)
    (hE_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun x ↦ E ε x ^ 2) μ)
    (hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ,
      E ε x = (ε⁻¹) ^ 3 * eNeg3 x + (ε⁻¹) ^ 2 * eNeg2 x + ε⁻¹ * eNeg1 x + e0 x + rem ε x)
    (hrem : (fun ε : ℝ ↦ ∫ x, rem ε x ^ 2 ∂μ) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hE : (fun ε : ℝ ↦ ε * ∫ x, E ε x ^ 2 ∂μ) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ (ε⁻¹) ^ 2)) :
    eNeg3 =ᵐ[μ] 0 ∧ eNeg2 =ᵐ[μ] 0 := by
  have hp : ∀ k : ℕ, 1 ≤ k → Tendsto (fun ε : ℝ ↦ ε ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    fun k hk ↦ tendsto_zero_of_isBigO_pow hk (isBigO_refl _ _)
  have hE4 : Tendsto (fun ε : ℝ ↦ ε ^ 4 * ∫ x, E ε x ^ 2 ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_of_isBigO_pow (k := 1) le_rfl
      (((isBigO_refl (fun ε : ℝ ↦ ε ^ 3) (𝓝[>] (0 : ℝ))).mul hE).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; ring) (by
          filter_upwards [self_mem_nhdsWithin] with ε (hpos : 0 < ε); field_simp [hpos.ne']))
  have hE6 : Tendsto (fun ε : ℝ ↦ ε ^ 6 * ∫ x, E ε x ^ 2 ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [mul_zero] using ((hp 2 (by decide)).mul hE4).congr fun _ ↦ by ring
  have he3_zero : eNeg3 =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_sq_integral_le_tendsto he3 (B := fun ε ↦
      5 * (ε ^ 6 * ∫ x, E ε x ^ 2 ∂μ + ε ^ 2 * ∫ x, eNeg2 x ^ 2 ∂μ +
        ε ^ 4 * ∫ x, eNeg1 x ^ 2 ∂μ + ε ^ 6 * ∫ x, e0 x ^ 2 ∂μ +
        ε ^ 6 * ∫ x, rem ε x ^ 2 ∂μ)) ?_ (by
      simpa [zero_mul, add_zero, mul_zero] using
        ((((hE6.add ((hp 2 (by decide)).mul_const _)).add ((hp 4 (by decide)).mul_const _)).add
          ((hp 6 (by decide)).mul_const _)).add
          (tendsto_pow_mul_isBigO (k := 6) (by decide) hrem)).const_mul 5)
    filter_upwards [self_mem_nhdsWithin, hrem_int, hE_int, hdecomp]
      with ε (hpos : 0 < ε) hri hEi hd
    have hle := integral_sq_le_weighted_sum he3
      (c := ![ε ^ 3, -ε, -(ε ^ 2), -(ε ^ 3), -(ε ^ 3)])
      (g := ![E ε, eNeg2, eNeg1, e0, rem ε])
      (fun i ↦ by fin_cases i <;> assumption) (hd.mono fun x hx ↦ by
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h1 := congrArg (fun t ↦ ε ^ 3 * t) hx; field_simp [hpos.ne'] at h1 ⊢; linarith)
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_sq, ← pow_mul] at hle
    exact hle.trans_eq (by norm_num)
  refine ⟨he3_zero, ae_eq_zero_of_sq_integral_le_tendsto he2 (B := fun ε ↦
    4 * (ε ^ 4 * ∫ x, E ε x ^ 2 ∂μ + ε ^ 2 * ∫ x, eNeg1 x ^ 2 ∂μ +
      ε ^ 4 * ∫ x, e0 x ^ 2 ∂μ + ε ^ 4 * ∫ x, rem ε x ^ 2 ∂μ)) ?_ (by
    simpa [zero_mul, add_zero, mul_zero] using
      (((hE4.add ((hp 2 (by decide)).mul_const _)).add ((hp 4 (by decide)).mul_const _)).add
        (tendsto_pow_mul_isBigO (k := 4) (by decide) hrem)).const_mul 4)⟩
  filter_upwards [self_mem_nhdsWithin, hrem_int, hE_int, hdecomp] with ε (hpos : 0 < ε) hri hEi hd
  have hle := integral_sq_le_weighted_sum he2 (c := ![ε ^ 2, -ε, -(ε ^ 2), -(ε ^ 2)])
    (g := ![E ε, eNeg1, e0, rem ε]) (fun i ↦ by fin_cases i <;> assumption) (by
      filter_upwards [hd, he3_zero] with x hx hx3
      have hx3' : eNeg3 x = 0 := hx3; rw [hx3', mul_zero, zero_add] at hx
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 := congrArg (fun t ↦ ε ^ 2 * t) hx; field_simp [hpos.ne'] at h1 ⊢; linarith)
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    neg_sq, ← pow_mul] at hle
  exact hle.trans_eq (by norm_num)

/-- Pass-2 Laurent cascade (`L3321–3341`): strengthening to
$\varepsilon \int E_\varepsilon^2 = o(\varepsilon^{-1})$ forces
$e_{-3} = e_{-2} = e_{-1} = 0$ a.e. -/
theorem laurent_ae_eq_zero_negOne
    (he3 : Integrable (fun x ↦ eNeg3 x ^ 2) μ) (he2 : Integrable (fun x ↦ eNeg2 x ^ 2) μ)
    (he1 : Integrable (fun x ↦ eNeg1 x ^ 2) μ) (he0 : Integrable (fun x ↦ e0 x ^ 2) μ)
    (hrem_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun x ↦ rem ε x ^ 2) μ)
    (hE_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun x ↦ E ε x ^ 2) μ)
    (hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ,
      E ε x = (ε⁻¹) ^ 3 * eNeg3 x + (ε⁻¹) ^ 2 * eNeg2 x + ε⁻¹ * eNeg1 x + e0 x + rem ε x)
    (hrem : (fun ε : ℝ ↦ ∫ x, rem ε x ^ 2 ∂μ) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hE : (fun ε : ℝ ↦ ε * ∫ x, E ε x ^ 2 ∂μ) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹)) :
    eNeg3 =ᵐ[μ] 0 ∧ eNeg2 =ᵐ[μ] 0 ∧ eNeg1 =ᵐ[μ] 0 := by
  have hinv : (fun ε : ℝ ↦ ε⁻¹) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ (ε⁻¹) ^ 2) :=
    (isBigO_rpow_le_nhdsGT_zero (p := (-2 : ℝ)) (q := (-1 : ℝ)) (by norm_num)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε _; rw [Real.rpow_neg_one])
      (by
        filter_upwards [self_mem_nhdsWithin] with ε (hpos : 0 < ε)
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
          inv_pow])
  obtain ⟨he3_zero, he2_zero⟩ := laurent_ae_eq_zero_negThree_negTwo he3 he2 he1 he0 hrem_int hE_int
    hdecomp hrem (hE.isBigO.trans hinv)
  have hE2 : Tendsto (fun ε : ℝ ↦ ε ^ 2 * ∫ x, E ε x ^ 2 ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hE.tendsto_div_nhds_zero.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε); rw [div_inv_eq_mul]; ring)
  have h2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_of_isBigO_pow (by decide) (isBigO_refl _ _)
  refine ⟨he3_zero, he2_zero, ae_eq_zero_of_sq_integral_le_tendsto he1 (B := fun ε ↦
    3 * (ε ^ 2 * ∫ x, E ε x ^ 2 ∂μ + ε ^ 2 * ∫ x, e0 x ^ 2 ∂μ +
      ε ^ 2 * ∫ x, rem ε x ^ 2 ∂μ)) ?_ (by
    simpa [zero_mul, add_zero, mul_zero] using
      ((hE2.add (h2.mul_const _)).add (tendsto_pow_mul_isBigO (k := 2) (by decide) hrem)).const_mul
        3)⟩
  filter_upwards [self_mem_nhdsWithin, hrem_int, hE_int, hdecomp] with ε (hpos : 0 < ε) hri hEi hd
  have hle := integral_sq_le_weighted_sum he1 (c := ![ε, -ε, -ε]) (g := ![E ε, e0, rem ε])
    (fun i ↦ by fin_cases i <;> assumption) (by
      filter_upwards [hd, he3_zero, he2_zero] with x hx hx3 hx2
      have hx3' : eNeg3 x = 0 := hx3; have hx2' : eNeg2 x = 0 := hx2
      rw [hx3', hx2', mul_zero, mul_zero, zero_add, zero_add] at hx
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 := congrArg (fun t ↦ ε * t) hx; field_simp [hpos.ne'] at h1 ⊢; linarith)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    neg_sq] at hle
  exact hle.trans_eq (by norm_num)

end LaurentCascade

end EnergyCascade

/-! ### Section 2: Multi-scale chemical-potential and Willmore expansions (`L3347–3926`) -/

section MultiScaleExpansions

/-- Order-$\varepsilon^{-1}$ chemical-potential coefficient: `μ_{-1}(z) = -φ₀''(z) + W'(φ₀(z))`. -/
noncomputable def chemPotCoeffNegOne (φ₀ : ℝ → ℝ) (z : ℝ) : ℝ :=
  -deriv (deriv φ₀) z + PhaseField.doubleWellDeriv (φ₀ z)
theorem chemPotCoeffNegOne_def (φ₀ : ℝ → ℝ) (z : ℝ) :
    chemPotCoeffNegOne φ₀ z = -deriv (deriv φ₀) z + PhaseField.doubleWellDeriv (φ₀ z) := rfl

/-- Order-$\varepsilon^0$ chemical-potential coefficient:
`μ₀(z) = φ₀'(z) H - φ₁''(z) + W''(φ₀(z)) φ₁(z)`. -/
noncomputable def chemPotCoeffZero (φ₀ φ₁ : ℝ → ℝ) (H : ℝ) (z : ℝ) : ℝ :=
  deriv φ₀ z * H - deriv (deriv φ₁) z + PhaseField.doubleWellDeriv2 (φ₀ z) * φ₁ z
theorem chemPotCoeffZero_def (φ₀ φ₁ : ℝ → ℝ) (H : ℝ) (z : ℝ) :
    chemPotCoeffZero φ₀ φ₁ H z =
      deriv φ₀ z * H - deriv (deriv φ₁) z + PhaseField.doubleWellDeriv2 (φ₀ z) * φ₁ z := rfl

/-- Order-$\varepsilon^1$ chemical-potential coefficient (exact `1 / 2` Taylor factor). -/
noncomputable def chemPotCoeffOne (φ₀ φ₁ φ₂ : ℝ → ℝ) (H lap₀ : ℝ) (z : ℝ) : ℝ :=
  -lap₀ + deriv φ₁ z * H - deriv (deriv φ₂) z + PhaseField.doubleWellDeriv2 (φ₀ z) * φ₂ z +
    (1 / 2) * PhaseField.doubleWellDeriv3 (φ₀ z) * (φ₁ z) ^ 2
theorem chemPotCoeffOne_def (φ₀ φ₁ φ₂ : ℝ → ℝ) (H lap₀ : ℝ) (z : ℝ) :
    chemPotCoeffOne φ₀ φ₁ φ₂ H lap₀ z =
      -lap₀ + deriv φ₁ z * H - deriv (deriv φ₂) z + PhaseField.doubleWellDeriv2 (φ₀ z) * φ₂ z +
        (1 / 2) * PhaseField.doubleWellDeriv3 (φ₀ z) * (φ₁ z) ^ 2 := rfl

/-- Order-$\varepsilon^2$ chemical-potential coefficient (exact `1` and `1 / 6` Taylor factors). -/
noncomputable def chemPotCoeffTwo (φ₀ φ₁ φ₂ φ₃ : ℝ → ℝ) (H lap₁ : ℝ) (z : ℝ) : ℝ :=
  -lap₁ + deriv φ₂ z * H - deriv (deriv φ₃) z + PhaseField.doubleWellDeriv2 (φ₀ z) * φ₃ z +
    PhaseField.doubleWellDeriv3 (φ₀ z) * φ₁ z * φ₂ z +
    (1 / 6) * PhaseField.doubleWellDeriv4 (φ₀ z) * (φ₁ z) ^ 3
theorem chemPotCoeffTwo_def (φ₀ φ₁ φ₂ φ₃ : ℝ → ℝ) (H lap₁ : ℝ) (z : ℝ) :
    chemPotCoeffTwo φ₀ φ₁ φ₂ φ₃ H lap₁ z =
      -lap₁ + deriv φ₂ z * H - deriv (deriv φ₃) z + PhaseField.doubleWellDeriv2 (φ₀ z) * φ₃ z +
        PhaseField.doubleWellDeriv3 (φ₀ z) * φ₁ z * φ₂ z +
        (1 / 6) * PhaseField.doubleWellDeriv4 (φ₀ z) * (φ₁ z) ^ 3 := rfl

/-- Exact fourth-order scaled Taylor expansion of $\varepsilon^{-1} W'(u(\varepsilon))$
(`L3431–3545`, corrected factors `1 / 2` and `1 / 6`). -/
theorem doubleWellDeriv_scaled_expansion {u : ℝ → ℝ} {r₀ r₁ r₂ r₃ : ℝ}
    (hu : (fun ε ↦ u ε - (r₀ + ε * r₁ + ε ^ 2 * r₂ + ε ^ 3 * r₃))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4)) :
    (fun ε ↦ ε⁻¹ * PhaseField.doubleWellDeriv (u ε) -
        (ε⁻¹ * PhaseField.doubleWellDeriv r₀ + PhaseField.doubleWellDeriv2 r₀ * r₁ +
          ε * (PhaseField.doubleWellDeriv2 r₀ * r₂ +
            (1 / 2) * PhaseField.doubleWellDeriv3 r₀ * r₁ ^ 2) +
          ε ^ 2 * (PhaseField.doubleWellDeriv2 r₀ * r₃ +
            PhaseField.doubleWellDeriv3 r₀ * r₁ * r₂ +
            (1 / 6) * PhaseField.doubleWellDeriv4 r₀ * r₁ ^ 3)))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
  have h4 := poly_fourth_expansion_isBigO (f := PhaseField.doubleWellDeriv)
    (c₀ := PhaseField.doubleWellDeriv r₀) (c₁ := PhaseField.doubleWellDeriv2 r₀)
    (c₂ := PhaseField.doubleWellDeriv3 r₀) (c₃ := PhaseField.doubleWellDeriv4 r₀)
    hu (PhaseField.doubleWellDeriv_add r₀)
  refine (isBigO_mul_inv_pow (k := 1) (m := 3) h4).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hpos : 0 < ε); field_simp [hpos.ne']

/-- Exact scaled Taylor expansion of $\varepsilon^{-2} W''(u(\varepsilon))$ (`L3791–3838`,
corrected factors `1 / 2`, `1`, and $W^{(5)} = 0$). -/
theorem doubleWellDeriv2_scaled_expansion {u : ℝ → ℝ} {r₀ r₁ r₂ r₃ : ℝ}
    (hu : (fun ε ↦ u ε - (r₀ + ε * r₁ + ε ^ 2 * r₂ + ε ^ 3 * r₃))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4)) :
    (fun ε ↦ (ε⁻¹) ^ 2 * PhaseField.doubleWellDeriv2 (u ε) -
        ((ε⁻¹) ^ 2 * PhaseField.doubleWellDeriv2 r₀ +
          ε⁻¹ * (PhaseField.doubleWellDeriv3 r₀ * r₁) +
          (PhaseField.doubleWellDeriv3 r₀ * r₂ +
            (1 / 2) * PhaseField.doubleWellDeriv4 r₀ * r₁ ^ 2) +
          ε * (PhaseField.doubleWellDeriv3 r₀ * r₃ +
            PhaseField.doubleWellDeriv4 r₀ * r₁ * r₂)))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have h4 := poly_fourth_expansion_isBigO (f := PhaseField.doubleWellDeriv2)
    (c₀ := PhaseField.doubleWellDeriv2 r₀) (c₁ := PhaseField.doubleWellDeriv3 r₀)
    (c₂ := PhaseField.doubleWellDeriv4 r₀) (c₃ := 0) hu fun h ↦ by
      rw [PhaseField.doubleWellDeriv2_add]; ring
  refine (isBigO_mul_inv_pow (k := 2) (m := 2) h4).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hpos : 0 < ε); field_simp [hpos.ne']; ring

/-- Counterexample to the unfactored Taylor sums for $W'$ (L3451/L3615) and $W''$ (L3812) at
`r₀ = 1 / 2 ∈ (-1, 1)` and `h = 1`. -/
theorem erratum_doubleWellDeriv_taylor_counterexample :
    PhaseField.doubleWellDeriv ((1 / 2 : ℝ) + 1) ≠
        PhaseField.doubleWellDeriv (1 / 2) + PhaseField.doubleWellDeriv2 (1 / 2) * 1 +
          PhaseField.doubleWellDeriv3 (1 / 2) * 1 ^ 2 +
          PhaseField.doubleWellDeriv4 (1 / 2) * 1 ^ 3 ∧
      PhaseField.doubleWellDeriv2 ((1 / 2 : ℝ) + 1) ≠
        PhaseField.doubleWellDeriv2 (1 / 2) + PhaseField.doubleWellDeriv3 (1 / 2) * 1 +
          PhaseField.doubleWellDeriv4 (1 / 2) * 1 ^ 2 ∧
      (1 / 2 : ℝ) * PhaseField.doubleWellDeriv3 (1 / 2) ≠ PhaseField.doubleWellDeriv3 (1 / 2) ∧
      (1 / 6 : ℝ) * PhaseField.doubleWellDeriv4 (1 / 2) ≠ PhaseField.doubleWellDeriv4 (1 / 2) := by
  rw [PhaseField.doubleWellDeriv_def, PhaseField.doubleWellDeriv_def,
    PhaseField.doubleWellDeriv2_def, PhaseField.doubleWellDeriv2_def,
    PhaseField.doubleWellDeriv3_def, PhaseField.doubleWellDeriv4_def]
  norm_num

/-- Multi-scale expansion of
$-\varepsilon \Delta\varphi_\varepsilon + \varepsilon^{-1} W'(\varphi_\varepsilon)$ along
`normalRay d y (ε * z)` on a $C^3$ eikonal open tube `openTube d δ` (`L3361–3647`). -/
theorem chemPot_expansion_isBigO {d : E3 → ℝ} {δ z : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0)
    {φ₀ φ₁ φ₂ φ₃ : E3 × ℝ → ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ (y, z)) (hφ₁ : ContDiffAt ℝ 2 φ₁ (y, z))
    (hφ₂ : ContDiffAt ℝ 2 φ₂ (y, z)) (hφ₃ : ContDiffAt ℝ 2 φ₃ (y, z))
    {rem : ℝ → E3 → ℝ}
    (hrem_cd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ContDiffAt ℝ 2 (rem ε) (EuclideanGeometry.normalRay d y (ε * z)))
    (hrem_val : (fun ε ↦ rem ε (EuclideanGeometry.normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4))
    (hrem_lap : (fun ε ↦ PhaseField.euclideanLaplacian (rem ε)
        (EuclideanGeometry.normalRay d y (ε * z))) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) :
    (fun ε : ℝ ↦
        let x := EuclideanGeometry.normalRay d y (ε * z)
        let φ : E3 → ℝ := fun w ↦
          φ₀ (PhaseField.interfacialCoord d ε w) + ε * φ₁ (PhaseField.interfacialCoord d ε w) +
            ε ^ 2 * φ₂ (PhaseField.interfacialCoord d ε w) +
            ε ^ 3 * φ₃ (PhaseField.interfacialCoord d ε w) + rem ε w
        let H := PhaseField.extMeanCurv d x
        let lap₀ := EuclideanGeometry.surfaceLaplacian d
          (fun w ↦ φ₀ (EuclideanGeometry.closestPointMap d w, z)) x
        let lap₁ := EuclideanGeometry.surfaceLaplacian d
          (fun w ↦ φ₁ (EuclideanGeometry.closestPointMap d w, z)) x
        (-ε * PhaseField.euclideanLaplacian φ x + ε⁻¹ * PhaseField.doubleWellDeriv (φ x)) -
          (ε⁻¹ * chemPotCoeffNegOne (fun s ↦ φ₀ (y, s)) z +
            chemPotCoeffZero (fun s ↦ φ₀ (y, s)) (fun s ↦ φ₁ (y, s)) H z +
            ε * chemPotCoeffOne (fun s ↦ φ₀ (y, s)) (fun s ↦ φ₁ (y, s)) (fun s ↦ φ₂ (y, s))
              H lap₀ z +
            ε ^ 2 * chemPotCoeffTwo (fun s ↦ φ₀ (y, s)) (fun s ↦ φ₁ (y, s)) (fun s ↦ φ₂ (y, s))
              (fun s ↦ φ₃ (y, s)) H lap₁ z))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ) := hC3.of_le (by norm_num)
  have hW := doubleWellDeriv_scaled_expansion
    (u := fun ε ↦
      let x := EuclideanGeometry.normalRay d y (ε * z)
      φ₀ (PhaseField.interfacialCoord d ε x) + ε * φ₁ (PhaseField.interfacialCoord d ε x) +
        ε ^ 2 * φ₂ (PhaseField.interfacialCoord d ε x) +
        ε ^ 3 * φ₃ (PhaseField.interfacialCoord d ε x) + rem ε x)
    (r₀ := φ₀ (y, z)) (r₁ := φ₁ (y, z)) (r₂ := φ₂ (y, z)) (r₃ := φ₃ (y, z))
    (hrem_val.congr' (by
      filter_upwards [self_mem_nhdsWithin, eventually_abs_mul_lt hδ z] with ε (hpos : 0 < ε) hs
      simp [(normalRay_interfacialCoord_spec hcont hC2 heik hy hpos.ne' hs).2.2.2])
      EventuallyEq.rfl)
  have ht1 : (fun ε : ℝ ↦ -(ε ^ 3 * EuclideanGeometry.surfaceLaplacian d
      (fun w ↦ φ₂ (EuclideanGeometry.closestPointMap d w, z))
      (EuclideanGeometry.normalRay d y (ε * z)))) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
    simpa [mul_one] using ((isBigO_refl (fun ε : ℝ ↦ ε ^ 3) (𝓝[>] (0 : ℝ))).mul
      (surfaceLaplacian_comp_closestPointMap_isBigO_one hδ hcont hC3 heik hy hφ₂)).neg_left
  have ht2 : (fun ε : ℝ ↦ ε ^ 3 * PhaseField.extMeanCurv d
      (EuclideanGeometry.normalRay d y (ε * z)) * deriv (fun s ↦ φ₃ (y, s)) z)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
    simpa [mul_one] using isBigO_mul_const
      ((isBigO_refl (fun ε : ℝ ↦ ε ^ 3) (𝓝[>] (0 : ℝ))).mul
        (extMeanCurv_normalRay_isBigO_one hδ hcont hC2 heik hy z)) (deriv (fun s ↦ φ₃ (y, s)) z)
  have ht3_aux : (fun ε : ℝ ↦ -(ε ^ 4 * EuclideanGeometry.surfaceLaplacian d
      (fun w ↦ φ₃ (EuclideanGeometry.closestPointMap d w, z))
      (EuclideanGeometry.normalRay d y (ε * z)))) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4) := by
    simpa [mul_one] using ((isBigO_refl (fun ε : ℝ ↦ ε ^ 4) (𝓝[>] (0 : ℝ))).mul
      (surfaceLaplacian_comp_closestPointMap_isBigO_one hδ hcont hC3 heik hy hφ₃)).neg_left
  have ht3 := ht3_aux.trans (isBigO_pow_le_nhdsGT_zero (by decide : 3 ≤ 4))
  have ht4 : (fun ε : ℝ ↦ -(ε * PhaseField.euclideanLaplacian (rem ε)
      (EuclideanGeometry.normalRay d y (ε * z)))) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) :=
    (((isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).mul hrem_lap).neg_left).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by ring)
  refine ((((ht1.add ht2).add ht3).add ht4).add hW).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, eventually_abs_mul_lt hδ z, hrem_cd]
    with ε (hpos : 0 < ε) hs hrem2
  have hspec := normalRay_interfacialCoord_spec hcont hC2 heik hy hpos.ne' hs
  set x := EuclideanGeometry.normalRay d y (ε * z)
  have hΦ2 := contDiffAt_interfacialCoord (ε := ε)
    ((hC3 x hspec.1).contDiffAt (hU.mem_nhds hspec.1))
  have hsplit := euclideanLaplacian_lincomb5 ((hspec.2.2.2.symm ▸ hφ₀).comp x hΦ2)
    ((hspec.2.2.2.symm ▸ hφ₁).comp x hΦ2) ((hspec.2.2.2.symm ▸ hφ₂).comp x hΦ2)
    ((hspec.2.2.2.symm ▸ hφ₃).comp x hΦ2) hrem2 (c₁ := ε) (c₂ := ε ^ 2) (c₃ := ε ^ 3)
  have hl {q : E3 × ℝ → ℝ} (hq : ContDiffAt ℝ 2 q (y, z)) :
      PhaseField.euclideanLaplacian (fun w ↦ q (PhaseField.interfacialCoord d ε w)) x =
        (ε⁻¹) ^ 2 * deriv (fun s ↦ deriv (fun u ↦ q (y, u)) s) z -
          ε⁻¹ * PhaseField.extMeanCurv d x * deriv (fun s ↦ q (y, s)) z +
          EuclideanGeometry.surfaceLaplacian d
            (fun w ↦ q (EuclideanGeometry.closestPointMap d w, z)) x := by
    have h := PhaseField.euclideanLaplacian_comp_interfacialCoord hcont hC3 heik hspec.1
      (hspec.2.2.2.symm ▸ hq)
    dsimp only [Function.comp_def] at h
    rwa [hspec.2.2.1, show d x / ε = z by rw [hspec.2.1, mul_div_cancel_left₀ z hpos.ne']] at h
  dsimp only [Function.comp_def] at hsplit
  dsimp only
  rw [hsplit, hl hφ₀, hl hφ₁, hl hφ₂, hl hφ₃, chemPotCoeffNegOne_def, chemPotCoeffZero_def,
    chemPotCoeffOne_def, chemPotCoeffTwo_def]
  field_simp [hpos.ne']; ring

/-- Order-$\varepsilon^{-3}$ Willmore $L^2$-gradient coefficient. -/
noncomputable def willmoreCoeffNegThree (φ₀ μNeg1 : ℝ → ℝ) (z : ℝ) : ℝ :=
  -deriv (deriv μNeg1) z + μNeg1 z * PhaseField.doubleWellDeriv2 (φ₀ z)
theorem willmoreCoeffNegThree_def (φ₀ μNeg1 : ℝ → ℝ) (z : ℝ) :
    willmoreCoeffNegThree φ₀ μNeg1 z =
      -deriv (deriv μNeg1) z + μNeg1 z * PhaseField.doubleWellDeriv2 (φ₀ z) := rfl

/-- Order-$\varepsilon^{-2}$ Willmore $L^2$-gradient coefficient. -/
noncomputable def willmoreCoeffNegTwo (φ₀ φ₁ μNeg1 μ0 : ℝ → ℝ) (H : ℝ) (z : ℝ) : ℝ :=
  deriv μNeg1 z * H - deriv (deriv μ0) z + μ0 z * PhaseField.doubleWellDeriv2 (φ₀ z) +
    μNeg1 z * PhaseField.doubleWellDeriv3 (φ₀ z) * φ₁ z
theorem willmoreCoeffNegTwo_def (φ₀ φ₁ μNeg1 μ0 : ℝ → ℝ) (H : ℝ) (z : ℝ) :
    willmoreCoeffNegTwo φ₀ φ₁ μNeg1 μ0 H z =
      deriv μNeg1 z * H - deriv (deriv μ0) z + μ0 z * PhaseField.doubleWellDeriv2 (φ₀ z) +
        μNeg1 z * PhaseField.doubleWellDeriv3 (φ₀ z) * φ₁ z := rfl

/-- Order-$\varepsilon^{-1}$ Willmore $L^2$-gradient coefficient (exact `1 / 2` factor). -/
noncomputable def willmoreCoeffNegOne (φ₀ φ₁ φ₂ μNeg1 μ0 μ1 : ℝ → ℝ)
    (H lapNeg1 : ℝ) (z : ℝ) : ℝ :=
  -lapNeg1 + deriv μ0 z * H - deriv (deriv μ1) z + μ1 z * PhaseField.doubleWellDeriv2 (φ₀ z) +
    μ0 z * PhaseField.doubleWellDeriv3 (φ₀ z) * φ₁ z +
    μNeg1 z * (PhaseField.doubleWellDeriv3 (φ₀ z) * φ₂ z +
      (1 / 2) * PhaseField.doubleWellDeriv4 (φ₀ z) * (φ₁ z) ^ 2)
theorem willmoreCoeffNegOne_def (φ₀ φ₁ φ₂ μNeg1 μ0 μ1 : ℝ → ℝ) (H lapNeg1 : ℝ) (z : ℝ) :
    willmoreCoeffNegOne φ₀ φ₁ φ₂ μNeg1 μ0 μ1 H lapNeg1 z =
      -lapNeg1 + deriv μ0 z * H - deriv (deriv μ1) z + μ1 z * PhaseField.doubleWellDeriv2 (φ₀ z) +
        μ0 z * PhaseField.doubleWellDeriv3 (φ₀ z) * φ₁ z +
        μNeg1 z * (PhaseField.doubleWellDeriv3 (φ₀ z) * φ₂ z +
          (1 / 2) * PhaseField.doubleWellDeriv4 (φ₀ z) * (φ₁ z) ^ 2) := rfl

/-- Order-$\varepsilon^0$ Willmore $L^2$-gradient coefficient (exact `1 / 2` and `1` factors,
with $W^{(5)} = 0$). -/
noncomputable def willmoreCoeffZero (φ₀ φ₁ φ₂ φ₃ μNeg1 μ0 μ1 μ2 : ℝ → ℝ)
    (H lap0 : ℝ) (z : ℝ) : ℝ :=
  -lap0 + deriv μ1 z * H - deriv (deriv μ2) z + μ2 z * PhaseField.doubleWellDeriv2 (φ₀ z) +
    μ1 z * PhaseField.doubleWellDeriv3 (φ₀ z) * φ₁ z +
    μ0 z * (PhaseField.doubleWellDeriv3 (φ₀ z) * φ₂ z +
      (1 / 2) * PhaseField.doubleWellDeriv4 (φ₀ z) * (φ₁ z) ^ 2) +
    μNeg1 z * (PhaseField.doubleWellDeriv3 (φ₀ z) * φ₃ z +
      PhaseField.doubleWellDeriv4 (φ₀ z) * φ₁ z * φ₂ z)
theorem willmoreCoeffZero_def (φ₀ φ₁ φ₂ φ₃ μNeg1 μ0 μ1 μ2 : ℝ → ℝ) (H lap0 : ℝ) (z : ℝ) :
    willmoreCoeffZero φ₀ φ₁ φ₂ φ₃ μNeg1 μ0 μ1 μ2 H lap0 z =
      -lap0 + deriv μ1 z * H - deriv (deriv μ2) z + μ2 z * PhaseField.doubleWellDeriv2 (φ₀ z) +
        μ1 z * PhaseField.doubleWellDeriv3 (φ₀ z) * φ₁ z +
        μ0 z * (PhaseField.doubleWellDeriv3 (φ₀ z) * φ₂ z +
          (1 / 2) * PhaseField.doubleWellDeriv4 (φ₀ z) * (φ₁ z) ^ 2) +
        μNeg1 z * (PhaseField.doubleWellDeriv3 (φ₀ z) * φ₃ z +
          PhaseField.doubleWellDeriv4 (φ₀ z) * φ₁ z * φ₂ z) := rfl

end MultiScaleExpansions

end Papers.arxiv_2302_04612
