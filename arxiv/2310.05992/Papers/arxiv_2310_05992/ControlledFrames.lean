module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Mohamed Rossafi, Choonkil
   Park, "Controlled finite continuous frames", arXiv:2310.05992 (v1),
   https://arxiv.org/abs/2310.05992. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2310_05992.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Structural Theory of Controlled Continuous Frames

Formalization of Propositions 2.2, 2.3, 2.4, 2.6, 2.8, 2.10, Theorems 2.5, 2.9, 2.11, and
Corollary 2.12 from Massit, Rossafi, and Park (*Controlled finite continuous frames*,
`arXiv:2310.05992v1`), including Loewner-order characterizations, spectral multipliers, and
functional-calculus powers.

## Main declarations

- `Papers.«arxiv-2310.05992».isContinuousBesselWithBound_comp_of_integrable_norm_sq` (Prop. 2.2):
  square-integrable norm of `V ∘ F` implies `V ∘ F` is a continuous Bessel family.
- `Papers.«arxiv-2310.05992».integrable_norm_comp_sq_of_isContinuousBessel` (Prop. 2.3):
  in finite dimension, any continuous Bessel family `F` has `∫ ‖V (F ς)‖ ^ 2 ∂μ < ∞`.
- `Papers.«arxiv-2310.05992».isControlledFrame_iff_isStrictlyPositive_controlledFrameOp`
  (Prop. 2.4): characterization of `V`-controlled frames via positivity and invertibility of
  `S_{VF}`.
- `Papers.«arxiv-2310.05992».isControlledFrame_of_isContinuousFrame_of_commute` (Thm. 2.5):
  a continuous frame `F` is `V`-controlled for any positive invertible `V` commuting with `S_F`.
- `Papers.«arxiv-2310.05992».isContinuousFrame_of_isControlledFrame`,
  `Papers.«arxiv-2310.05992».isContinuousFrameWithBounds_of_isControlledFrameWithBounds_of_commute`,
  `Papers.«arxiv-2310.05992».controlledFrameOp_eq_adjoint_controlled` (Prop. 2.6, repaired):
  every `V`-controlled frame is a continuous frame, with explicit bounds and symmetry when
  `V ∈ GL⁺(H)` commutes with `S_F`.
- `Papers.«arxiv-2310.05992».frameOp_eq_inv_comp_controlledFrameOp` (Prop. 2.8):
  `S_F = V⁻¹ ∘ S_{VF}` for any `V`-controlled continuous frame.
- `Papers.«arxiv-2310.05992».isPositive_of_isControlledFrame_of_isNormal` (Thm. 2.9):
  positivity of `V` when `S_{VF}` is normal and commutes with `V`.
- `Papers.«arxiv-2310.05992».isControlledFrame_spectralMultiplier_eigenvectorBasis` (Prop. 2.10):
  constructing `V`-controlled frames via positive eigenvalue multipliers of `S_F`.
- `Papers.«arxiv-2310.05992».posOpRpow`,
  `Papers.«arxiv-2310.05992».isControlledFrame_comp_of_commute`,
  `Papers.«arxiv-2310.05992».isControlledFrame_cfcRpow_comp_of_commute`,
  `Papers.«arxiv-2310.05992».isControlledFrame_frameOp_rpow_comp` (Thm. 2.11 & Cor. 2.12):
  operator invariance and real functional-calculus powers `L^k ∘ F` and `S_F^((β - 1)/2) ∘ F`.

## Source correspondence

From `main.tex` (`arXiv:2310.05992v1`):

- Proposition 2.2 (`\label{p0}`, lines 143–153):
  `isContinuousBesselWithBound_comp_of_integrable_norm_sq`.
- Proposition 2.3 (lines 157–168): `integrable_norm_comp_sq_of_isContinuousBessel`.
- Proposition 2.4 (`\label{p1}`, lines 173–211):
  `isControlledFrame_iff_isStrictlyPositive_controlledFrameOp`.
- Theorem 2.5 (`\label{t3.4}`, lines 213–228):
  `isControlledFrame_of_isContinuousFrame_of_commute`.
- Proposition 2.6 (lines 230–261): `isContinuousFrame_of_isControlledFrame`,
  `isContinuousFrameWithBounds_of_isControlledFrameWithBounds_of_commute`,
  `controlledFrameOp_eq_adjoint_controlled`.
- Proposition 2.8 (`\label{p9}`, lines 291–303): `frameOp_eq_inv_comp_controlledFrameOp`.
- Theorem 2.9 (lines 311–329): `isPositive_of_isControlledFrame_of_isNormal`,
  `isPositive_of_isControlledFrame_of_isSelfAdjoint`.
- Proposition 2.10 (lines 331–350): `isControlledFrame_spectralMultiplier_eigenvectorBasis`.
- Theorem 2.11 & Corollary 2.12 (lines 352–370): `posOpRpow`,
  `isControlledFrame_comp_of_commute`, `isControlledFrame_cfcRpow_comp_of_commute`,
  `isControlledFrame_frameOp_rpow_comp`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2310_05992

section BesselBounds

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace A]

/-- **Proposition 2.2 (`arXiv:2310.05992v1`)**: if `V ∘ F` is weakly measurable and
`ς ↦ ‖V (F ς)‖ ^ 2` is `μ`-integrable, then `V ∘ F` is a continuous Bessel family with bound
`∫ ς, ‖V (F ς)‖ ^ 2 ∂μ`. -/
theorem isContinuousBesselWithBound_comp_of_integrable_norm_sq {μ : Measure A}
    (V : H →L[𝕜] H) {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ (fun ς ↦ V (F ς)))
    (hint : Integrable (fun ς : A ↦ ‖V (F ς)‖ ^ 2) μ) :
    IsContinuousBesselWithBound 𝕜 μ (fun ς ↦ V (F ς)) (∫ ς : A, ‖V (F ς)‖ ^ 2 ∂μ) := by
  refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, fun f ↦ ?_⟩
  have hpt : ∀ ς : A, ‖⟪V (F ς), f⟫_𝕜‖ ^ 2 ≤ ‖V (F ς)‖ ^ 2 * ‖f‖ ^ 2 := fun ς ↦ by
    calc ‖⟪V (F ς), f⟫_𝕜‖ ^ 2 ≤ (‖V (F ς)‖ * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖V (F ς)‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
  have hint_f : Integrable (fun ς : A ↦ ‖⟪V (F ς), f⟫_𝕜‖ ^ 2) μ := by
    refine (hint.mul_const (‖f‖ ^ 2)).mono' ((hmeas f).norm.pow 2) (Eventually.of_forall fun ς ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ς
  refine ⟨hint_f, ?_⟩
  calc (∫ ς : A, ‖⟪V (F ς), f⟫_𝕜‖ ^ 2 ∂μ)
      ≤ ∫ ς : A, ‖V (F ς)‖ ^ 2 * ‖f‖ ^ 2 ∂μ :=
        integral_mono hint_f (hint.mul_const (‖f‖ ^ 2)) hpt
    _ = (∫ ς : A, ‖V (F ς)‖ ^ 2 ∂μ) * ‖f‖ ^ 2 := integral_mul_const _ _

/-- **Proposition 2.3 (`arXiv:2310.05992v1`)**: in a finite-dimensional inner product space `H`, if
`F` is a weakly measurable continuous `B`-Bessel family and `V : H →L[𝕜] H`, then
`ς ↦ ‖V (F ς)‖ ^ 2` is `μ`-integrable with integral at most `‖V‖ ^ 2 * B * Module.finrank 𝕜 H`.
-/
theorem integrable_norm_comp_sq_of_isContinuousBessel [FiniteDimensional 𝕜 H] [CompleteSpace H]
    {μ : Measure A} (V : H →L[𝕜] H) {F : A → H} {B : ℝ}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F)
    (hB : IsContinuousBesselWithBound 𝕜 μ F B) :
    Integrable (fun ς : A ↦ ‖V (F ς)‖ ^ 2) μ ∧
      (∫ ς : A, ‖V (F ς)‖ ^ 2 ∂μ) ≤ ‖V‖ ^ 2 * B * Module.finrank 𝕜 H := by
  let b := stdOrthonormalBasis 𝕜 H
  have hnormF : ∀ ς : A, ‖F ς‖ ^ 2 = ∑ i, ‖⟪F ς, b i⟫_𝕜‖ ^ 2 := fun ς ↦ by
    rw [← b.sum_sq_norm_inner_right (F ς)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_inner_symm]
  have hintF : Integrable (fun ς : A ↦ ‖F ς‖ ^ 2) μ := by
    have hsum : Integrable (fun ς : A ↦ ∑ i, ‖⟪F ς, b i⟫_𝕜‖ ^ 2) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hB.2 (b i)).1
    exact hsum.congr (Eventually.of_forall fun ς ↦ (hnormF ς).symm)
  have hleF : (∫ ς : A, ‖F ς‖ ^ 2 ∂μ) ≤ B * Module.finrank 𝕜 H := by
    have heq : (∫ ς : A, ‖F ς‖ ^ 2 ∂μ) = ∑ i, ∫ ς : A, ‖⟪F ς, b i⟫_𝕜‖ ^ 2 ∂μ := by
      simp_rw [hnormF]
      exact integral_finsetSum Finset.univ fun i _ ↦ (hB.2 (b i)).1
    rw [heq]
    calc (∑ i, ∫ ς : A, ‖⟪F ς, b i⟫_𝕜‖ ^ 2 ∂μ)
        ≤ ∑ i : Fin (Module.finrank 𝕜 H), B * ‖b i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ (hB.2 (b i)).2
      _ = ∑ _i : Fin (Module.finrank 𝕜 H), B := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [b.orthonormal.norm_eq_one i, one_pow, mul_one]
      _ = B * Module.finrank 𝕜 H := by simp [mul_comm]
  have hmeasV : AEStronglyMeasurable (fun ς : A ↦ ‖V (F ς)‖ ^ 2) μ := by
    have hnormV : (fun ς : A ↦ ‖V (F ς)‖ ^ 2) = fun ς ↦ ∑ i, ‖⟪V (F ς), b i⟫_𝕜‖ ^ 2 := by
      ext ς
      rw [← b.sum_sq_norm_inner_right (V (F ς))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_inner_symm]
    rw [hnormV]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((hmeas.comp_op V) (b i)).norm.pow 2
  have hptV : ∀ ς : A, ‖V (F ς)‖ ^ 2 ≤ ‖V‖ ^ 2 * ‖F ς‖ ^ 2 := fun ς ↦ by
    calc ‖V (F ς)‖ ^ 2 ≤ (‖V‖ * ‖F ς‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm (F ς)) 2
      _ = ‖V‖ ^ 2 * ‖F ς‖ ^ 2 := mul_pow _ _ 2
  have hintV : Integrable (fun ς : A ↦ ‖V (F ς)‖ ^ 2) μ := by
    refine (hintF.const_mul (‖V‖ ^ 2)).mono' hmeasV (Eventually.of_forall fun ς ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hptV ς
  refine ⟨hintV, ?_⟩
  calc (∫ ς : A, ‖V (F ς)‖ ^ 2 ∂μ)
      ≤ ∫ ς : A, ‖V‖ ^ 2 * ‖F ς‖ ^ 2 ∂μ :=
        integral_mono hintV (hintF.const_mul (‖V‖ ^ 2)) hptV
    _ = ‖V‖ ^ 2 * ∫ ς : A, ‖F ς‖ ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ ‖V‖ ^ 2 * (B * Module.finrank 𝕜 H) :=
        mul_le_mul_of_nonneg_left hleF (sq_nonneg _)
    _ = ‖V‖ ^ 2 * B * Module.finrank 𝕜 H := by ring

end BesselBounds

/-! ### Loewner Characterization and Core Controlled-Frame Theorems -/

section CoreTheorems

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace A] [Algebra ℝ (H →L[𝕜] H)]
  [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

omit [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
/-- Integrability of `ς ↦ ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜` for any weakly measurable continuous
Bessel family `F`. -/
theorem integrable_inner_mul_inner_controlled {μ : Measure A} (V : H →L[𝕜] H) {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F) (f : H) :
    Integrable (fun ς : A ↦ ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜) μ := by
  obtain ⟨B, hB⟩ := hbess
  have hm : AEStronglyMeasurable (fun ς : A ↦ ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜) μ := by
    have heq : (fun ς : A ↦ ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜) =
        fun ς ↦ starRingEnd 𝕜 ⟪F ς, f⟫_𝕜 * ⟪F ς, V.adjoint f⟫_𝕜 := by
      ext ς; rw [inner_conj_symm, ContinuousLinearMap.adjoint_inner_right]
    rw [heq]
    exact (continuous_star.comp_aestronglyMeasurable (hmeas f)).mul (hmeas (V.adjoint f))
  have hdom : Integrable (fun ς : A ↦ (1 / 2 : ℝ) *
      (‖⟪F ς, f⟫_𝕜‖ ^ 2 + ‖⟪F ς, V.adjoint f⟫_𝕜‖ ^ 2)) μ :=
    ((hB.2 f).1.add (hB.2 (V.adjoint f)).1).const_mul (1 / 2 : ℝ)
  refine hdom.mono' hm (Eventually.of_forall fun ς ↦ ?_)
  rw [norm_mul, norm_inner_symm f (F ς), ← ContinuousLinearMap.adjoint_inner_right]
  linarith [sq_nonneg (‖⟪F ς, f⟫_𝕜‖ - ‖⟪F ς, V.adjoint f⟫_𝕜‖)]

/-- Loewner interval characterization of `IsControlledFrameWithBounds` when `S_{VF}` is
self-adjoint. -/
theorem isControlledFrameWithBounds_iff_loewner {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ B₀ : ℝ} (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hsa : IsSelfAdjoint (controlledFrameOp 𝕜 μ V F)) :
    IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀ ↔
      IsUnit V ∧ 0 < A₀ ∧ A₀ ≤ B₀ ∧
        A₀ • (1 : H →L[𝕜] H) ≤ controlledFrameOp 𝕜 μ V F ∧
        controlledFrameOp 𝕜 μ V F ≤ B₀ • (1 : H →L[𝕜] H) := by
  rw [isControlledFrameWithBounds_iff,
    ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds hsa A₀ B₀,
    ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have him : ∀ f : H, RCLike.im ⟪controlledFrameOp 𝕜 μ V F f, f⟫_𝕜 = 0 := fun f ↦
    RCLike.conj_eq_iff_im.mp
      (by rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq])
  simp only [Submodule.mem_top, forall_true_left]
  simp_rw [← inner_controlledFrameOp_left V hmeas hbess, integrable_inner_mul_inner_controlled V
    hmeas hbess, him, true_and]
  exact forall_and

/-- **Proposition 2.4 (`arXiv:2310.05992v1`)**: for an invertible `V` and a weakly measurable
continuous Bessel family `F` with self-adjoint `S_{VF}`, `F` is a `V`-controlled continuous frame
if and only if `S_{VF}` is positive and invertible (`IsStrictlyPositive`). -/
theorem isControlledFrame_iff_isStrictlyPositive_controlledFrameOp {μ : Measure A} {V : H →L[𝕜] H}
    {F : A → H} (hV : IsUnit V) (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F)
    (hbess : IsContinuousBessel 𝕜 μ F) (hsa : IsSelfAdjoint (controlledFrameOp 𝕜 μ V F)) :
    IsControlledFrame 𝕜 μ V F ↔ IsStrictlyPositive (controlledFrameOp 𝕜 μ V F) := by
  refine ⟨fun ⟨A₀, B₀, hAB⟩ ↦ ?_, fun hsp ↦ ?_⟩
  · rw [isControlledFrameWithBounds_iff_loewner hmeas hbess hsa] at hAB
    exact ContinuousLinearMap.isStrictlyPositive_of_smul_one_le hsa hAB.2.1 hAB.2.2.2.1
  · set S := controlledFrameOp 𝕜 μ V F
    set A₀ : ℝ := (‖invSqrt S‖ ^ 2 + 1)⁻¹
    have hA₀ : 0 < A₀ := inv_pos.mpr (by positivity)
    have hcoerc : ∀ f : H, A₀ * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, S f⟫_𝕜 := fun f ↦ by
      have h1 : ‖f‖ ^ 2 ≤ (‖invSqrt S‖ ^ 2 + 1) * RCLike.re ⟪f, S f⟫_𝕜 := by
        have hsqrt_re : RCLike.re ⟪f, S f⟫_𝕜 = ‖CFC.sqrt S f‖ ^ 2 := by
          rw [inner_apply_eq_inner_cfcSqrt (𝕜 := 𝕜) hsp.nonneg, inner_self_eq_norm_sq]
        have hf_eq : invSqrt S (CFC.sqrt S f) = f := invSqrt_apply_cfcSqrt hsp f
        have hnorm : ‖f‖ ^ 2 ≤ ‖invSqrt S‖ ^ 2 * ‖CFC.sqrt S f‖ ^ 2 := by
          calc ‖f‖ ^ 2 = ‖invSqrt S (CFC.sqrt S f)‖ ^ 2 := by rw [hf_eq]
            _ ≤ (‖invSqrt S‖ * ‖CFC.sqrt S f‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ((invSqrt S).le_opNorm _) 2
            _ = ‖invSqrt S‖ ^ 2 * ‖CFC.sqrt S f‖ ^ 2 := mul_pow _ _ 2
        rw [hsqrt_re]
        nlinarith [sq_nonneg ‖CFC.sqrt S f‖]
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    refine ⟨A₀, max A₀ ‖S‖,
      (isControlledFrameWithBounds_iff_loewner hmeas hbess hsa).mpr
        ⟨hV, hA₀, le_max_left _ _, ?_, ?_⟩⟩
    · rw [ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn hsa,
        ContinuousLinearMap.lowerFormBoundOn_iff]
      intro f _
      rw [inner_re_symm]
      exact hcoerc f
    · exact (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hsp.nonneg
        (le_max_of_le_right (norm_nonneg _))).mp (le_max_right _ _)

/-- **Theorem 2.5 (`arXiv:2310.05992v1`)**: if `F` is a weakly measurable continuous frame and
`V ∈ GL⁺(H)` (`IsStrictlyPositive V`) commutes with `S_F`, then `F` is a `V`-controlled
continuous frame. -/
theorem isControlledFrame_of_isContinuousFrame_of_commute {μ : Measure A} {V : H →L[𝕜] H}
    {F : A → H} (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hF : IsContinuousFrame 𝕜 μ F)
    (hV : IsStrictlyPositive V) (hcomm : Commute V (contFrameOp 𝕜 μ F)) :
    IsControlledFrame 𝕜 μ V F := by
  have hbess : IsContinuousBessel 𝕜 μ F := by
    obtain ⟨a, b, hab⟩ := hF
    exact ⟨b, (hab.1.trans_le hab.2.1).le, fun f ↦ ⟨(hab.2.2 f).1, (hab.2.2 f).2.2⟩⟩
  have hS : IsStrictlyPositive (contFrameOp 𝕜 μ F) :=
    (isContinuousFrame_iff_isStrictlyPositive_contFrameOp hmeas).mp hF
  have hsa : IsSelfAdjoint (controlledFrameOp 𝕜 μ V F) := by
    rw [IsSelfAdjoint, controlledFrameOp_def, ← mul_def, star_mul,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      hV.nonneg.isSelfAdjoint.adjoint_eq, adjoint_contFrameOp, mul_def]
    exact hcomm.eq.symm
  refine
    (isControlledFrame_iff_isStrictlyPositive_controlledFrameOp hV.isUnit hmeas hbess hsa).mpr ?_
  have hcomm_sqrt : Commute (CFC.sqrt V) (contFrameOp 𝕜 μ F) := by
    rw [CFC.sqrt_eq_real_sqrt V hV.nonneg, cfcₙ_eq_cfc]
    exact Commute.cfc_real hcomm Real.sqrt
  have hnonneg : 0 ≤ controlledFrameOp 𝕜 μ V F := by
    have heq : controlledFrameOp 𝕜 μ V F =
        CFC.sqrt V * contFrameOp 𝕜 μ F * CFC.sqrt V := by
      conv_lhs =>
        rw [controlledFrameOp_def, ← mul_def, ← cfcSqrt_comp_cfcSqrt hV.nonneg,
          ← mul_def, mul_assoc, hcomm_sqrt.eq, ← mul_assoc]
    rw [heq]
    exact (ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_cfcSqrt V)).conjugate_nonneg
      hS.nonneg
  have hunit : IsUnit (controlledFrameOp 𝕜 μ V F) := hV.isUnit.mul hS.isUnit
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨hnonneg, hunit⟩

/-- **Proposition 2.6 (`arXiv:2310.05992v1`, Part 1 — frame property)**: if `F` is a weakly
measurable continuous Bessel family and a `V`-controlled continuous frame with invertible `V`, then
`F` is a continuous frame. -/
theorem isContinuousFrame_of_isControlledFrame {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hctrl : IsControlledFrame 𝕜 μ V F) :
    IsContinuousFrame 𝕜 μ F := by
  obtain ⟨A₀, B₀, hab⟩ := hctrl
  obtain ⟨u, huV⟩ := hab.isUnit
  let Vinv : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  rw [isContinuousFrame_iff_isUnit_contFrameOp hmeas]
  rcases subsingleton_or_nontrivial H with hH | hH
  · have hS1 : contFrameOp 𝕜 μ F = 1 := by ext x; exact Subsingleton.elim _ _
    rw [hS1]
    exact isUnit_one
  have hcoerc : ∀ f : H, A₀ * ‖f‖ ^ 2 ≤ ‖V‖ * (‖contFrameOp 𝕜 μ F f‖ * ‖f‖) := fun f ↦ by
    calc A₀ * ‖f‖ ^ 2
        ≤ RCLike.re (∫ ς, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) := hab.lower_le f
      _ = RCLike.re ⟪controlledFrameOp 𝕜 μ V F f, f⟫_𝕜 := by
          rw [inner_controlledFrameOp_left V hmeas hbess]
      _ ≤ ‖⟪controlledFrameOp 𝕜 μ V F f, f⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖V (contFrameOp 𝕜 μ F f)‖ * ‖f‖ := norm_inner_le_norm _ _
      _ ≤ (‖V‖ * ‖contFrameOp 𝕜 μ F f‖) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (V.le_opNorm _) (norm_nonneg _)
      _ = ‖V‖ * (‖contFrameOp 𝕜 μ F f‖ * ‖f‖) := by ring
  have hV_pos : 0 < ‖V‖ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hVx : V x ≠ 0 := by
      intro h0
      have : x = Vinv (V x) := by
        have hm : Vinv * V = 1 := by rw [← huV]; exact Units.inv_mul u
        exact (DFunLike.congr_fun hm x).symm
      rw [h0, map_zero] at this
      exact hx this
    exact norm_pos_iff.mpr fun hV0 ↦ hVx (by simp [hV0])
  have hbound_below : ∀ f : H, (A₀ / ‖V‖) * ‖f‖ ≤ ‖contFrameOp 𝕜 μ F f‖ := fun f ↦ by
    by_cases hf : f = 0
    · simp [hf]
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    have h1 : A₀ * ‖f‖ ≤ ‖V‖ * ‖contFrameOp 𝕜 μ F f‖ := by
      have h2 := hcoerc f
      have h3 : (A₀ * ‖f‖) * ‖f‖ ≤ (‖V‖ * ‖contFrameOp 𝕜 μ F f‖) * ‖f‖ := by linarith [sq ‖f‖]
      exact le_of_mul_le_mul_right h3 hf_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hV_pos, mul_comm ‖contFrameOp 𝕜 μ F f‖ ‖V‖]
    exact h1
  have hS_inj : Function.Injective (contFrameOp 𝕜 μ F) := by
    change Function.Injective (contFrameOp 𝕜 μ F : H →ₗ[𝕜] H)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 := hbound_below x
    change A₀ / ‖V‖ * ‖x‖ ≤ ‖(contFrameOp 𝕜 μ F : H →ₗ[𝕜] H) x‖ at h0
    rw [hx, norm_zero] at h0
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h0 (div_pos hab.lower_pos hV_pos))
  have hS_range : DenseRange (contFrameOp 𝕜 μ F) := by
    have hperp : (LinearMap.range (contFrameOp 𝕜 μ F : H →ₗ[𝕜] H)).orthogonal = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hinner0 : ⟪x, contFrameOp 𝕜 μ F x⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal' _ x).mp hx (contFrameOp 𝕜 μ F x) ⟨x, rfl⟩
      have hsqrt0 : CFC.sqrt (contFrameOp 𝕜 μ F) x = 0 := by
        apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
        rw [← inner_apply_eq_inner_cfcSqrt (𝕜 := 𝕜) (contFrameOp_nonneg μ F), hinner0]
      have hSx0 : (contFrameOp 𝕜 μ F : H →ₗ[𝕜] H) x = 0 := by
        have := congr_arg (fun y : H ↦ CFC.sqrt (contFrameOp 𝕜 μ F) y) hsqrt0
        rw [← ContinuousLinearMap.comp_apply, cfcSqrt_comp_cfcSqrt (contFrameOp_nonneg μ F),
          map_zero] at this
        exact this
      exact hS_inj (hSx0.trans (map_zero _).symm)
    rw [denseRange_iff_closure_range]
    have hcl : Submodule.topologicalClosure
        (LinearMap.range (contFrameOp 𝕜 μ F : H →ₗ[𝕜] H)) = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, hperp, Submodule.bot_orthogonal_eq_top]
    ext x
    simp only [Set.mem_univ, iff_true]
    exact (SetLike.ext_iff.mp hcl x).mpr trivial
  have hS_closed : IsClosed (Set.range (contFrameOp 𝕜 μ F)) := by
    have hanti : AntilipschitzWith (Real.toNNReal (‖V‖ / A₀))
        (contFrameOp 𝕜 μ F) := by
      rw [antilipschitzWith_iff_le_mul_dist]
      intro x y
      simp only [dist_eq_norm, ← map_sub,
        Real.coe_toNNReal _ (div_nonneg (norm_nonneg _) hab.lower_pos.le)]
      have h1 := hbound_below (x - y)
      rw [div_mul_eq_mul_div, div_le_iff₀ hV_pos] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hab.lower_pos]
      linarith
    exact hanti.isClosed_range (contFrameOp 𝕜 μ F).uniformContinuous
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hS_inj, Set.range_eq_univ.mp (hS_closed.closure_eq ▸ hS_range.closure_range)⟩

/-- **Proposition 2.6 (`arXiv:2310.05992v1`, Part 2 — explicit bounds under `V S_F = S_F V`)**:
when `V ∈ GL⁺(H)` commutes with `S_F` and `F` is a weakly measurable `V`-controlled
`(A₀, B₀)`-frame, `F` is a continuous frame with bounds `A₀ / ‖CFC.sqrt V‖ ^ 2` and
`B₀ * ‖invSqrt V‖ ^ 2`. -/
theorem isContinuousFrameWithBounds_of_isControlledFrameWithBounds_of_commute [Nontrivial H]
    {μ : Measure A} {V : H →L[𝕜] H} {F : A → H} {A₀ B₀ : ℝ}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hV : IsStrictlyPositive V) (hcomm : Commute V (contFrameOp 𝕜 μ F))
    (hctrl : IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀) :
    IsContinuousFrameWithBounds 𝕜 μ F (A₀ / ‖CFC.sqrt V‖ ^ 2) (B₀ * ‖invSqrt V‖ ^ 2) := by
  have hsqrt_pos : 0 < ‖CFC.sqrt V‖ ^ 2 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hne : CFC.sqrt V ≠ 0 := fun h0 ↦ hx (by
      have := invSqrt_apply_cfcSqrt hV x
      rw [h0] at this
      simp at this
      exact this.symm)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hinv_pos : 0 < ‖invSqrt V‖ ^ 2 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hne : invSqrt V ≠ 0 := fun h0 ↦ hx (by
      have := cfcSqrt_apply_invSqrt hV x
      rw [h0] at this
      simp at this
      exact this.symm)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hcomm_sqrt : Commute (CFC.sqrt V) (contFrameOp 𝕜 μ F) := by
    rw [CFC.sqrt_eq_real_sqrt V hV.nonneg, cfcₙ_eq_cfc]
    exact Commute.cfc_real hcomm Real.sqrt
  have hquad_SV : ∀ f : H,
      RCLike.re ⟪controlledFrameOp 𝕜 μ V F f, f⟫_𝕜 =
        RCLike.re ⟪contFrameOp 𝕜 μ F (CFC.sqrt V f), CFC.sqrt V f⟫_𝕜 := fun f ↦ by
    have heq : controlledFrameOp 𝕜 μ V F =
        CFC.sqrt V * (contFrameOp 𝕜 μ F * CFC.sqrt V) := by
      conv_lhs => rw [controlledFrameOp_def, ← mul_def, ← cfcSqrt_comp_cfcSqrt hV.nonneg]
      rw [← mul_def, mul_assoc, hcomm_sqrt.eq]
    rw [DFunLike.congr_fun heq f, mul_apply_eq_comp, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_right, adjoint_cfcSqrt V]
  have hquad_S : ∀ f : H,
      RCLike.re ⟪contFrameOp 𝕜 μ F f, f⟫_𝕜 =
        RCLike.re ⟪controlledFrameOp 𝕜 μ V F (invSqrt V f), invSqrt V f⟫_𝕜 := fun f ↦ by
    rw [hquad_SV (invSqrt V f), cfcSqrt_apply_invSqrt hV]
  have hlow : ∀ f : H, (A₀ / ‖CFC.sqrt V‖ ^ 2) * ‖f‖ ^ 2 ≤ ∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ := fun f ↦ by
    rw [← re_inner_contFrameOp_self hmeas hbess f]
    have h1 : A₀ * ‖f‖ ^ 2 ≤ ‖CFC.sqrt V‖ ^ 2 * RCLike.re ⟪contFrameOp 𝕜 μ F f, f⟫_𝕜 := by
      calc A₀ * ‖f‖ ^ 2
          ≤ RCLike.re (∫ ς, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) := hctrl.lower_le f
        _ = RCLike.re ⟪controlledFrameOp 𝕜 μ V F f, f⟫_𝕜 := by
            rw [inner_controlledFrameOp_left V hmeas hbess]
        _ = RCLike.re ⟪contFrameOp 𝕜 μ F (CFC.sqrt V f), CFC.sqrt V f⟫_𝕜 := hquad_SV f
        _ = RCLike.re ⟪CFC.sqrt V f, contFrameOp 𝕜 μ F (CFC.sqrt V f)⟫_𝕜 := by
            rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_contFrameOp]
        _ = ‖CFC.sqrt (contFrameOp 𝕜 μ F) (CFC.sqrt V f)‖ ^ 2 := by
            rw [inner_apply_eq_inner_cfcSqrt (contFrameOp_nonneg μ F), inner_self_eq_norm_sq]
        _ = ‖CFC.sqrt V (CFC.sqrt (contFrameOp 𝕜 μ F) f)‖ ^ 2 := by
            have hcomm2 : Commute (CFC.sqrt (contFrameOp 𝕜 μ F)) (CFC.sqrt V) := by
              rw [CFC.sqrt_eq_real_sqrt _ (contFrameOp_nonneg μ F), cfcₙ_eq_cfc]
              exact Commute.cfc_real hcomm_sqrt.symm Real.sqrt
            rw [← ContinuousLinearMap.comp_apply, ← mul_def, hcomm2.eq, mul_def,
              ContinuousLinearMap.comp_apply]
        _ ≤ (‖CFC.sqrt V‖ * ‖CFC.sqrt (contFrameOp 𝕜 μ F) f‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((CFC.sqrt V).le_opNorm _) 2
        _ = ‖CFC.sqrt V‖ ^ 2 * ‖CFC.sqrt (contFrameOp 𝕜 μ F) f‖ ^ 2 := mul_pow _ _ 2
        _ = ‖CFC.sqrt V‖ ^ 2 * RCLike.re ⟪f, contFrameOp 𝕜 μ F f⟫_𝕜 := by
            rw [inner_apply_eq_inner_cfcSqrt (contFrameOp_nonneg μ F), inner_self_eq_norm_sq]
        _ = ‖CFC.sqrt V‖ ^ 2 * RCLike.re ⟪contFrameOp 𝕜 μ F f, f⟫_𝕜 := by
            rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_contFrameOp]
    rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt_pos]
    linarith
  have hhi : ∀ f : H, (∫ ς, ‖⟪F ς, f⟫_𝕜‖ ^ 2 ∂μ) ≤ (B₀ * ‖invSqrt V‖ ^ 2) * ‖f‖ ^ 2 := fun f ↦ by
    rw [← re_inner_contFrameOp_self hmeas hbess f, hquad_S f]
    have h1 : RCLike.re ⟪controlledFrameOp 𝕜 μ V F (invSqrt V f), invSqrt V f⟫_𝕜 ≤
        B₀ * ‖invSqrt V f‖ ^ 2 := by
      rw [inner_controlledFrameOp_left V hmeas hbess]
      exact hctrl.le_upper (invSqrt V f)
    have h2 : ‖invSqrt V f‖ ^ 2 ≤ ‖invSqrt V‖ ^ 2 * ‖f‖ ^ 2 := by
      calc ‖invSqrt V f‖ ^ 2 ≤ (‖invSqrt V‖ * ‖f‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((invSqrt V).le_opNorm f) 2
        _ = ‖invSqrt V‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
    calc RCLike.re ⟪controlledFrameOp 𝕜 μ V F (invSqrt V f), invSqrt V f⟫_𝕜
        ≤ B₀ * ‖invSqrt V f‖ ^ 2 := h1
      _ ≤ B₀ * (‖invSqrt V‖ ^ 2 * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hctrl.upper_pos.le
      _ = (B₀ * ‖invSqrt V‖ ^ 2) * ‖f‖ ^ 2 := by ring
  have hle_ab : A₀ / ‖CFC.sqrt V‖ ^ 2 ≤ B₀ * ‖invSqrt V‖ ^ 2 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    exact le_of_mul_le_mul_right ((hlow x).trans (hhi x)) hx2
  obtain ⟨_, hB⟩ := hbess
  exact ⟨div_pos hctrl.lower_pos hsqrt_pos, hle_ab, fun f ↦ ⟨(hB.2 f).1, hlow f, hhi f⟩⟩

omit [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
/-- **Proposition 2.6 (`arXiv:2310.05992v1`, Part 3 — symmetric weak integral)**: when `V` is
self-adjoint and commutes with `S_F`,
`∫ ς, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), g⟫_𝕜 ∂μ = ∫ ς, ⟪f, V (F ς)⟫_𝕜 * ⟪F ς, g⟫_𝕜 ∂μ`. -/
theorem controlledFrameOp_eq_adjoint_controlled {μ : Measure A} (V : H →L[𝕜] H) {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hV : IsSelfAdjoint V) (hcomm : Commute V (contFrameOp 𝕜 μ F)) (f g : H) :
    (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), g⟫_𝕜 ∂μ) =
      ∫ ς : A, ⟪f, V (F ς)⟫_𝕜 * ⟪F ς, g⟫_𝕜 ∂μ := by
  rw [← inner_controlledFrameOp_left V hmeas hbess f g, controlledFrameOp_apply,
    ← ContinuousLinearMap.comp_apply, ← mul_def, hcomm.eq, mul_def,
    ContinuousLinearMap.comp_apply, inner_contFrameOp_left hmeas hbess (V f) g]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  dsimp only
  congr 1
  calc ⟪V f, F ς⟫_𝕜 = ⟪f, V.adjoint (F ς)⟫_𝕜 :=
        (ContinuousLinearMap.adjoint_inner_right V f (F ς)).symm
    _ = ⟪f, V (F ς)⟫_𝕜 := by rw [hV.adjoint_eq]

/-- **Proposition 2.8 (`arXiv:2310.05992v1`)**: if `F` is a weakly measurable continuous Bessel
family and a `V`-controlled continuous frame with invertible `V` (`u : (H →L[𝕜] H)ˣ`,
`(u : H →L[𝕜] H) = V`), then `F` is a continuous frame with frame operator
`S_F = V⁻¹ ∘ S_{VF}`. -/
theorem frameOp_eq_inv_comp_controlledFrameOp {μ : Measure A} (u : (H →L[𝕜] H)ˣ) {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hctrl : IsControlledFrame 𝕜 μ (u : H →L[𝕜] H) F) :
    IsContinuousFrame 𝕜 μ F ∧
      contFrameOp 𝕜 μ F = ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H).comp
        (controlledFrameOp 𝕜 μ (u : H →L[𝕜] H) F) := by
  refine ⟨isContinuousFrame_of_isControlledFrame hmeas hbess hctrl, ?_⟩
  rw [controlledFrameOp_def, ← ContinuousLinearMap.comp_assoc,
    ← mul_def ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H), Units.inv_mul]
  ext f
  simp

/-- **Theorem 2.9 (`arXiv:2310.05992v1`, self-adjoint case over general `RCLike 𝕜`)**: if `F` is a
`V`-controlled continuous frame, `V` is invertible, `S_{VF}` is self-adjoint, and `V` commutes
with `S_{VF}`, then `V` is positive (`0 ≤ V`). -/
theorem isPositive_of_isControlledFrame_of_isSelfAdjoint
    {μ : Measure A} (u : (H →L[𝕜] H)ˣ) {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hctrl : IsControlledFrame 𝕜 μ (u : H →L[𝕜] H) F)
    (hsa : IsSelfAdjoint (controlledFrameOp 𝕜 μ (u : H →L[𝕜] H) F))
    (hcomm : Commute (u : H →L[𝕜] H) (controlledFrameOp 𝕜 μ (u : H →L[𝕜] H) F)) :
    0 ≤ (u : H →L[𝕜] H) := by
  have hSV_sp : IsStrictlyPositive (controlledFrameOp 𝕜 μ (u : H →L[𝕜] H) F) :=
    (isControlledFrame_iff_isStrictlyPositive_controlledFrameOp u.isUnit hmeas hbess hsa).mp hctrl
  obtain ⟨hF, hS_eq⟩ := frameOp_eq_inv_comp_controlledFrameOp u hmeas hbess hctrl
  have hS_sp : IsStrictlyPositive (contFrameOp 𝕜 μ F) :=
    (isContinuousFrame_iff_isStrictlyPositive_contFrameOp hmeas).mp hF
  have hcomm_S : Commute (u : H →L[𝕜] H) (contFrameOp 𝕜 μ F) := by
    rw [hS_eq, ← mul_def]
    have hcomm_inv : Commute (u : H →L[𝕜] H) ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := by
      change (u : H →L[𝕜] H) * (u⁻¹ : (H →L[𝕜] H)ˣ) = (u⁻¹ : (H →L[𝕜] H)ˣ) * u
      rw [u.mul_inv, u.inv_mul]
    exact hcomm_inv.mul_right hcomm
  have hV_eq : (u : H →L[𝕜] H) =
      controlledFrameOp 𝕜 μ (u : H →L[𝕜] H) F * (invSqrt (contFrameOp 𝕜 μ F) *
        invSqrt (contFrameOp 𝕜 μ F)) := by
    rw [mul_def (invSqrt _), invSqrt_comp_invSqrt_eq_inv hS_sp, controlledFrameOp_def, ← mul_def,
      mul_assoc, Ring.mul_inverse_cancel _ hS_sp.isUnit, mul_one]
  have hcomm_invSqrt : Commute (invSqrt (contFrameOp 𝕜 μ F))
      (controlledFrameOp 𝕜 μ (u : H →L[𝕜] H) F) := by
    have h1 : Commute (invSqrt (contFrameOp 𝕜 μ F)) (u : H →L[𝕜] H) := by
      rw [invSqrt_def]
      exact Commute.cfc_real hcomm_S.symm (fun t ↦ (Real.sqrt t)⁻¹)
    have h2 : Commute (invSqrt (contFrameOp 𝕜 μ F)) (contFrameOp 𝕜 μ F) := by
      rw [invSqrt_def]
      exact Commute.cfc_real rfl (fun t ↦ (Real.sqrt t)⁻¹)
    rw [controlledFrameOp_def, ← mul_def]
    exact h1.mul_right h2
  have hV_conj : (u : H →L[𝕜] H) =
      invSqrt (contFrameOp 𝕜 μ F) *
        controlledFrameOp 𝕜 μ (u : H →L[𝕜] H) F * invSqrt (contFrameOp 𝕜 μ F) := by
    conv_lhs => rw [hV_eq]
    rw [← mul_assoc, ← hcomm_invSqrt.eq]
  rw [hV_conj]
  exact (ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_invSqrt _)).conjugate_nonneg
    hSV_sp.nonneg

/-- **Theorem 2.9 (`arXiv:2310.05992v1`, complex Hilbert space)**: over `ℂ`, if `F` is a
`V`-controlled continuous frame with invertible `V` and `V` commutes with `S_{VF}`, then `S_{VF}` is
automatically self-adjoint (hence normal) and `V` is positive (`0 ≤ V`). -/
theorem isPositive_of_isControlledFrame_of_isNormal [InnerProductSpace ℂ H]
    {μ : Measure A} (u : (H →L[ℂ] H)ˣ) {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily ℂ μ F) (hbess : IsContinuousBessel ℂ μ F)
    (hctrl : IsControlledFrame ℂ μ (u : H →L[ℂ] H) F)
    (_hnorm : IsStarNormal (controlledFrameOp ℂ μ (u : H →L[ℂ] H) F))
    (hcomm : Commute (u : H →L[ℂ] H) (controlledFrameOp ℂ μ (u : H →L[ℂ] H) F)) :
    0 ≤ (u : H →L[ℂ] H) := by
  obtain ⟨A₀, B₀, hab⟩ := hctrl
  have hsa : IsSelfAdjoint (controlledFrameOp ℂ μ (u : H →L[ℂ] H) F) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    refine (LinearMap.isSymmetric_iff_inner_map_self_real
      (controlledFrameOp ℂ μ (u : H →L[ℂ] H) F : H →ₗ[ℂ] H)).mpr fun f ↦ ?_
    have him : (⟪controlledFrameOp ℂ μ (u : H →L[ℂ] H) F f, f⟫_ℂ).im = 0 := by
      rw [inner_controlledFrameOp_left (u : H →L[ℂ] H) hmeas hbess]
      exact hab.im_eq_zero f
    exact Complex.conj_eq_iff_im.mpr him
  exact isPositive_of_isControlledFrame_of_isSelfAdjoint u hmeas hbess ⟨A₀, B₀, hab⟩ hsa hcomm

/-- **Proposition 2.10 (`arXiv:2310.05992v1`)**: if `F` is a weakly measurable continuous frame on
a finite-dimensional Hilbert space `H` (`finrank 𝕜 H = N`) and `e` is an orthonormal eigenbasis of
`S_F`, then for any positive multipliers `α : Fin N → ℝ` (`∀ k, 0 < α k`), `F` is a `V`-controlled
continuous frame for the spectral multiplier `V` defined by `V (e k) = (α k : 𝕜) • e k`. -/
theorem isControlledFrame_spectralMultiplier_eigenvectorBasis [FiniteDimensional 𝕜 H]
    {μ : Measure A} {F : A → H} {N : ℕ} (hN : Module.finrank 𝕜 H = N)
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hF : IsContinuousFrame 𝕜 μ F)
    (α : Fin N → ℝ) (hα : ∀ k, 0 < α k) :
    let e := (isSelfAdjoint_contFrameOp μ F).isSymmetric.eigenvectorBasis hN
    let V : H →L[𝕜] H := ∑ k : Fin N, ((α k : 𝕜) • (innerSL 𝕜 (e k))).smulRight (e k)
    IsControlledFrame 𝕜 μ V F := by
  intro e V
  have hVe : ∀ k : Fin N, V (e k) = (α k : 𝕜) • e k := fun k ↦ by
    dsimp [V]
    rw [sum_apply, Finset.sum_eq_single k]
    · have h1 : ⟪e k, e k⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]; simp
      simp only [smulRight_apply, smul_apply, innerSL_apply_apply, h1, smul_eq_mul, mul_one]
    · intro j _ hjk
      simp [e.orthonormal.2 hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hsaV : IsSelfAdjoint V := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    rw [← e.sum_repr x, ← e.sum_repr y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    change (starRingEnd 𝕜) (e.repr x j) * ⟪V (e j), e i⟫_𝕜 =
      (starRingEnd 𝕜) (e.repr x j) * ⟪e j, V (e i)⟫_𝕜
    rw [hVe i, hVe j, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    by_cases hij : i = j
    · subst hij; ring
    · simp [e.orthonormal.2 (Ne.symm hij)]
  have hcomm : Commute V (contFrameOp 𝕜 μ F) := by
    ext x
    rw [mul_def, mul_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← e.sum_repr x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heig : contFrameOp 𝕜 μ F (e k) =
        ((isSelfAdjoint_contFrameOp μ F).isSymmetric.eigenvalues hN k : 𝕜) • e k :=
      (isSelfAdjoint_contFrameOp μ F).isSymmetric.apply_eigenvectorBasis hN k
    rw [hVe k, map_smul, heig, map_smul, hVe k, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_right_comm]
  have hV_sp : IsStrictlyPositive V := by
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · have : Subsingleton H := Module.finrank_zero_iff.mp hN
      have hV1 : V = 1 := by ext x; exact Subsingleton.elim _ _
      rw [hV1]
      exact isStrictlyPositive_one
    · let a : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN0⟩⟩) α
      have ha : 0 < a := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hα k
      refine ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn hsaV ha ?_
      rw [ContinuousLinearMap.lowerFormBoundOn_iff]
      intro x _
      have hform : RCLike.re ⟪V x, x⟫_𝕜 = ∑ k : Fin N, α k * ‖e.repr x k‖ ^ 2 := by
        conv_lhs => rw [← e.sum_repr x]
        simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
          inner_smul_right]
        have hdiag : ∀ i : Fin N,
            (e.repr x).ofLp i * (∑ j : Fin N, starRingEnd 𝕜 ((e.repr x).ofLp j) *
              ⟪V (e j), e i⟫_𝕜) =
            ((α i * ‖(e.repr x).ofLp i‖ ^ 2 : ℝ) : 𝕜) := fun i ↦ by
          rw [Finset.sum_eq_single i]
          · have h1 : ⟪e i, e i⟫_𝕜 = 1 := by
              rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp
            rw [hVe i, inner_smul_left, RCLike.conj_ofReal, h1, mul_one, ← mul_assoc,
              mul_comm ((e.repr x).ofLp i), RCLike.conj_mul, mul_comm,
              RCLike.ofReal_mul, RCLike.ofReal_pow]
          · intro j _ hij
            rw [hVe j, inner_smul_left, e.orthonormal.2 hij, mul_zero, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiag i, RCLike.ofReal_re]
      rw [hform]
      have hnorm : ‖x‖ ^ 2 = ∑ k : Fin N, ‖e.repr x k‖ ^ 2 := by
        rw [← e.repr.norm_map x, EuclideanSpace.norm_sq_eq]
      rw [hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) (sq_nonneg _)
  exact isControlledFrame_of_isContinuousFrame_of_commute hmeas hF hV_sp hcomm

/-- Real continuous functional calculus power `L ^ k := cfc (fun t : ℝ ↦ t ^ k) L` for a bounded
operator `L : H →L[𝕜] H` and exponent `k : ℝ`. -/
noncomputable def posOpRpow (L : H →L[𝕜] H) (k : ℝ) : H →L[𝕜] H :=
  cfc (fun t : ℝ ↦ t ^ k) L

/-- Definitional equation for `posOpRpow`. -/
theorem posOpRpow_def (L : H →L[𝕜] H) (k : ℝ) :
    posOpRpow L k = cfc (fun t : ℝ ↦ t ^ k) L := rfl

/-- `posOpRpow L k` is self-adjoint. -/
theorem isSelfAdjoint_posOpRpow (L : H →L[𝕜] H) (k : ℝ) :
    IsSelfAdjoint (posOpRpow L k) := by
  rw [posOpRpow_def]
  exact cfc_predicate _ L

/-- `(posOpRpow L k).adjoint = posOpRpow L k`. -/
@[simp]
theorem adjoint_posOpRpow (L : H →L[𝕜] H) (k : ℝ) :
    (posOpRpow L k).adjoint = posOpRpow L k :=
  (isSelfAdjoint_posOpRpow L k).adjoint_eq

/-- If `L` commutes with `V`, then `posOpRpow L k` commutes with `V`. -/
theorem commute_posOpRpow {L V : H →L[𝕜] H} (hLV : Commute L V) (k : ℝ) :
    Commute (posOpRpow L k) V :=
  Commute.cfc_real hLV (fun t : ℝ ↦ t ^ k)

/-- Additivity of exponents `posOpRpow L a * posOpRpow L b = posOpRpow L (a + b)` for strictly
positive `L`. -/
theorem posOpRpow_mul_posOpRpow {L : H →L[𝕜] H} (hL : IsStrictlyPositive L) (a b : ℝ) :
    posOpRpow L a * posOpRpow L b = posOpRpow L (a + b) := by
  have hspec : ∀ t ∈ spectrum ℝ L, 0 < t :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos L hL.nonneg.isSelfAdjoint).mp hL
  have hca : ContinuousOn (fun t : ℝ ↦ t ^ a) (spectrum ℝ L) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hspec t ht).ne'
  have hcb : ContinuousOn (fun t : ℝ ↦ t ^ b) (spectrum ℝ L) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hspec t ht).ne'
  rw [posOpRpow_def, posOpRpow_def, posOpRpow_def, ← cfc_mul _ _ L hca hcb]
  exact cfc_congr fun t ht ↦ (Real.rpow_add (hspec t ht) a b).symm

/-- `posOpRpow L 0 = 1` for strictly positive `L`. -/
theorem posOpRpow_zero {L : H →L[𝕜] H} (hL : IsStrictlyPositive L) :
    posOpRpow L 0 = 1 := by
  rw [posOpRpow_def, ← cfc_one ℝ L]
  exact cfc_congr fun t _ ↦ Real.rpow_zero t

/-- `posOpRpow L 1 = L` for strictly positive `L`. -/
theorem posOpRpow_one {L : H →L[𝕜] H} (hL : IsStrictlyPositive L) :
    posOpRpow L 1 = L := by
  rw [posOpRpow_def]
  conv_rhs => rw [← cfc_id' ℝ L]
  exact cfc_congr fun t _ ↦ Real.rpow_one t

/-- For strictly positive `L` and any `k : ℝ`, `posOpRpow L k` is strictly positive. -/
theorem isStrictlyPositive_posOpRpow {L : H →L[𝕜] H} (hL : IsStrictlyPositive L) (k : ℝ) :
    IsStrictlyPositive (posOpRpow L k) := by
  have hspec : ∀ t ∈ spectrum ℝ L, 0 < t :=
    (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos L hL.nonneg.isSelfAdjoint).mp hL
  have hnonneg : 0 ≤ posOpRpow L k := by
    rw [posOpRpow_def]
    exact cfc_nonneg fun t ht ↦ Real.rpow_nonneg (hspec t ht).le k
  have hmul1 : posOpRpow L k * posOpRpow L (-k) = 1 := by
    rw [posOpRpow_mul_posOpRpow hL, add_neg_cancel, posOpRpow_zero hL]
  have hmul2 : posOpRpow L (-k) * posOpRpow L k = 1 := by
    rw [posOpRpow_mul_posOpRpow hL, neg_add_cancel, posOpRpow_zero hL]
  have hunit : IsUnit (posOpRpow L k) :=
    ⟨⟨posOpRpow L k, posOpRpow L (-k), hmul1, hmul2⟩, rfl⟩
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨hnonneg, hunit⟩

omit [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
/-- **Theorem 2.11 (`arXiv:2310.05992v1`, Part 1)**: if `F` is a weakly measurable continuous
Bessel family and a `V`-controlled continuous frame, and `L` is invertible (`uL : (H →L[𝕜] H)ˣ`)
and commutes with `V`, then `L ∘ F` is a `V`-controlled continuous frame with controlled frame
operator `S_{V(LF)} = L ∘L S_{VF} ∘L L.adjoint`. -/
theorem isControlledFrame_comp_of_commute {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hctrl : IsControlledFrame 𝕜 μ V F) (uL : (H →L[𝕜] H)ˣ)
    (hLV : Commute (uL : H →L[𝕜] H) V) :
    IsControlledFrame 𝕜 μ V (fun ς ↦ (uL : H →L[𝕜] H) (F ς)) ∧
      controlledFrameOp 𝕜 μ V (fun ς ↦ (uL : H →L[𝕜] H) (F ς)) =
        (uL : H →L[𝕜] H).comp
          ((controlledFrameOp 𝕜 μ V F).comp (uL : H →L[𝕜] H).adjoint) := by
  let L : H →L[𝕜] H := (uL : H →L[𝕜] H)
  let Linv : H →L[𝕜] H := ((uL⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  have hLV' : V * L = L * V := hLV.eq.symm
  have hS_eq : controlledFrameOp 𝕜 μ V (fun ς ↦ L (F ς)) =
      L.comp ((controlledFrameOp 𝕜 μ V F).comp L.adjoint) := by
    rw [controlledFrameOp_def, contFrameOp_comp_op hmeas hbess L, controlledFrameOp_def,
      ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, ← mul_def V L,
      hLV', mul_def]
    simp only [ContinuousLinearMap.comp_assoc]
  refine ⟨?_, hS_eq⟩
  obtain ⟨A₀, B₀, hab⟩ := hctrl
  obtain ⟨B, hB⟩ := hbess
  have hbessL : IsContinuousBessel 𝕜 μ (fun ς ↦ L (F ς)) := by
    refine ⟨B * ‖L‖ ^ 2, mul_nonneg hB.1 (sq_nonneg _), fun h ↦ ?_⟩
    have heq : (fun ς ↦ ‖⟪L (F ς), h⟫_𝕜‖ ^ 2) = fun ς ↦ ‖⟪F ς, L.adjoint h⟫_𝕜‖ ^ 2 := by
      ext ς; rw [← ContinuousLinearMap.adjoint_inner_right]
    rw [heq]
    refine ⟨(hB.2 (L.adjoint h)).1, (hB.2 (L.adjoint h)).2.trans ?_⟩
    have hnorm : ‖L.adjoint h‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖h‖ ^ 2 := by
      calc ‖L.adjoint h‖ ^ 2 ≤ (‖L.adjoint‖ * ‖h‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (L.adjoint.le_opNorm h) 2
        _ = ‖L‖ ^ 2 * ‖h‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, mul_pow]
    calc B * ‖L.adjoint h‖ ^ 2 ≤ B * (‖L‖ ^ 2 * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm hB.1
      _ = B * ‖L‖ ^ 2 * ‖h‖ ^ 2 := by ring
  by_cases hH : Nontrivial H
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hLinv_mul_L : Linv * L = 1 := by
      change (((uL⁻¹ * uL : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)) = 1
      rw [inv_mul_cancel, Units.val_one]
    have hL_mul_Linv : L * Linv = 1 := by
      change (((uL * uL⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)) = 1
      rw [mul_inv_cancel, Units.val_one]
    have hLinv_ne : Linv ≠ 0 := by
      intro h0
      have hx0 : x = 0 := by
        have := DFunLike.congr_fun hLinv_mul_L x
        rw [h0, zero_mul, zero_apply, one_apply_eq_self] at this
        exact this.symm
      exact hx hx0
    have hLinv_pos : 0 < ‖Linv‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hLinv_ne)
    have hL_pos : 0 < ‖L‖ ^ 2 := by
      have hL_ne : L ≠ 0 := fun h0 ↦ hx (by
        have := DFunLike.congr_fun hLinv_mul_L x
        rw [h0, mul_zero, zero_apply, one_apply_eq_self] at this
        exact this.symm)
      exact sq_pos_of_pos (norm_pos_iff.mpr hL_ne)
    have hle_ab : A₀ / ‖Linv‖ ^ 2 ≤ B₀ * ‖L‖ ^ 2 := by
      have h1 : (1 : ℝ) ≤ ‖Linv‖ * ‖L‖ := by
        have h1x : ‖x‖ ≤ ‖Linv‖ * (‖L‖ * ‖x‖) := by
          calc ‖x‖ = ‖(Linv * L) x‖ := by rw [hLinv_mul_L, one_apply_eq_self]
            _ ≤ ‖Linv‖ * ‖L x‖ := Linv.le_opNorm _
            _ ≤ ‖Linv‖ * (‖L‖ * ‖x‖) :=
                mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg _)
        have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        exact le_of_mul_le_mul_right (by linarith) hxpos
      have h1sq : (1 : ℝ) ≤ ‖Linv‖ ^ 2 * ‖L‖ ^ 2 := by
        have := pow_le_pow_left₀ zero_le_one h1 2
        linarith [mul_pow ‖Linv‖ ‖L‖ 2]
      rw [div_le_iff₀ hLinv_pos]
      calc A₀ = A₀ * 1 := (mul_one _).symm
        _ ≤ A₀ * (‖Linv‖ ^ 2 * ‖L‖ ^ 2) := mul_le_mul_of_nonneg_left h1sq hab.lower_pos.le
        _ ≤ B₀ * (‖Linv‖ ^ 2 * ‖L‖ ^ 2) := mul_le_mul_of_nonneg_right hab.le (by positivity)
        _ = B₀ * ‖L‖ ^ 2 * ‖Linv‖ ^ 2 := by ring
    refine ⟨A₀ / ‖Linv‖ ^ 2, B₀ * ‖L‖ ^ 2, hab.isUnit, div_pos hab.lower_pos hLinv_pos,
      hle_ab, fun f ↦ ?_⟩
    have hinnerL : (∫ ς : A, ⟪f, L (F ς)⟫_𝕜 * ⟪V (L (F ς)), f⟫_𝕜 ∂μ) =
        ∫ ς : A, ⟪L.adjoint f, F ς⟫_𝕜 * ⟪V (F ς), L.adjoint f⟫_𝕜 ∂μ := by
      calc (∫ ς : A, ⟪f, L (F ς)⟫_𝕜 * ⟪V (L (F ς)), f⟫_𝕜 ∂μ)
          = ⟪controlledFrameOp 𝕜 μ V (fun ς ↦ L (F ς)) f, f⟫_𝕜 :=
              (inner_controlledFrameOp_left V (hmeas.comp_op L) hbessL f f).symm
        _ = ⟪L ((controlledFrameOp 𝕜 μ V F) (L.adjoint f)), f⟫_𝕜 := by
              rw [hS_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        _ = ⟪(controlledFrameOp 𝕜 μ V F) (L.adjoint f), L.adjoint f⟫_𝕜 := by
              rw [← ContinuousLinearMap.adjoint_inner_right]
        _ = ∫ ς : A, ⟪L.adjoint f, F ς⟫_𝕜 * ⟪V (F ς), L.adjoint f⟫_𝕜 ∂μ :=
              inner_controlledFrameOp_left V hmeas ⟨B, hB⟩ (L.adjoint f) (L.adjoint f)
    refine ⟨integrable_inner_mul_inner_controlled V (hmeas.comp_op L) hbessL f, ?_, ?_, ?_⟩
    · change RCLike.im (∫ ς : A, ⟪f, L (F ς)⟫_𝕜 * ⟪V (L (F ς)), f⟫_𝕜 ∂μ) = 0
      rw [hinnerL]
      exact hab.im_eq_zero (L.adjoint f)
    · change (A₀ / ‖Linv‖ ^ 2) * ‖f‖ ^ 2 ≤
        RCLike.re (∫ ς : A, ⟪f, L (F ς)⟫_𝕜 * ⟪V (L (F ς)), f⟫_𝕜 ∂μ)
      rw [hinnerL]
      have hnormf : ‖f‖ ^ 2 ≤ ‖Linv‖ ^ 2 * ‖L.adjoint f‖ ^ 2 := by
        have hcomp : Linv.adjoint.comp L.adjoint = 1 := by
          rw [← ContinuousLinearMap.adjoint_comp, ← mul_def, hL_mul_Linv,
            ContinuousLinearMap.adjoint_one]
        have hf1 : ‖f‖ ≤ ‖Linv‖ * ‖L.adjoint f‖ := by
          calc ‖f‖ = ‖(Linv.adjoint.comp L.adjoint) f‖ := by rw [hcomp, one_apply_eq_self]
            _ ≤ ‖Linv.adjoint‖ * ‖L.adjoint f‖ := Linv.adjoint.le_opNorm _
            _ = ‖Linv‖ * ‖L.adjoint f‖ := by rw [LinearIsometryEquiv.norm_map]
        calc ‖f‖ ^ 2 ≤ (‖Linv‖ * ‖L.adjoint f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf1 2
          _ = ‖Linv‖ ^ 2 * ‖L.adjoint f‖ ^ 2 := mul_pow _ _ 2
      have hdiv : (A₀ / ‖Linv‖ ^ 2) * ‖f‖ ^ 2 ≤ A₀ * ‖L.adjoint f‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hLinv_pos]
        calc A₀ * ‖f‖ ^ 2 ≤ A₀ * (‖Linv‖ ^ 2 * ‖L.adjoint f‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hnormf hab.lower_pos.le
          _ = A₀ * ‖L.adjoint f‖ ^ 2 * ‖Linv‖ ^ 2 := by ring
      exact hdiv.trans (hab.lower_le (L.adjoint f))
    · change RCLike.re (∫ ς : A, ⟪f, L (F ς)⟫_𝕜 * ⟪V (L (F ς)), f⟫_𝕜 ∂μ) ≤
        B₀ * ‖L‖ ^ 2 * ‖f‖ ^ 2
      rw [hinnerL]
      have hnormLf : ‖L.adjoint f‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖f‖ ^ 2 := by
        calc ‖L.adjoint f‖ ^ 2 ≤ (‖L.adjoint‖ * ‖f‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (L.adjoint.le_opNorm f) 2
          _ = ‖L‖ ^ 2 * ‖f‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, mul_pow]
      calc RCLike.re (∫ ς, ⟪L.adjoint f, F ς⟫_𝕜 * ⟪V (F ς), L.adjoint f⟫_𝕜 ∂μ)
          ≤ B₀ * ‖L.adjoint f‖ ^ 2 := hab.le_upper (L.adjoint f)
        _ ≤ B₀ * (‖L‖ ^ 2 * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hnormLf hab.upper_pos.le
        _ = B₀ * ‖L‖ ^ 2 * ‖f‖ ^ 2 := by ring
  · rw [not_nontrivial_iff_subsingleton] at hH
    refine ⟨1, 1, hab.isUnit, zero_lt_one, le_rfl, fun f ↦ ?_⟩
    rw [Subsingleton.elim f 0]
    simp

/-- **Theorem 2.11 (`arXiv:2310.05992v1`, Part 2)**: for any strictly positive `L`
(`IsStrictlyPositive L`) commuting with `V` and any real exponent `k : ℝ`, `L^k ∘ F` is a
`V`-controlled continuous frame with controlled frame operator
`posOpRpow L k ∘L S_{VF} ∘L (posOpRpow L k).adjoint`. -/
theorem isControlledFrame_cfcRpow_comp_of_commute {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hctrl : IsControlledFrame 𝕜 μ V F) {L : H →L[𝕜] H} (hL : IsStrictlyPositive L)
    (hLV : Commute L V) (k : ℝ) :
    IsControlledFrame 𝕜 μ V (fun ς ↦ posOpRpow L k (F ς)) ∧
      controlledFrameOp 𝕜 μ V (fun ς ↦ posOpRpow L k (F ς)) =
        (posOpRpow L k).comp
          ((controlledFrameOp 𝕜 μ V F).comp (posOpRpow L k).adjoint) := by
  obtain ⟨u, hu⟩ := (isStrictlyPositive_posOpRpow hL k).isUnit
  have huV : Commute (u : H →L[𝕜] H) V := by
    rw [hu]
    exact commute_posOpRpow hLV k
  simpa only [hu] using isControlledFrame_comp_of_commute hmeas hbess hctrl u huV

/-- **Corollary 2.12 (`arXiv:2310.05992v1`)**: if `F` is a weakly measurable continuous Bessel
family and a `V`-controlled continuous frame such that `V` commutes with `S_F`, then for every
`β : ℝ`, `S_F ^ ((β - 1) / 2) ∘ F` is a `V`-controlled continuous frame with controlled frame
operator `V ∘L posOpRpow (contFrameOp 𝕜 μ F) β`. -/
theorem isControlledFrame_frameOp_rpow_comp {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hctrl : IsControlledFrame 𝕜 μ V F) (hcomm : Commute V (contFrameOp 𝕜 μ F)) (β : ℝ) :
    IsControlledFrame 𝕜 μ V (fun ς ↦ posOpRpow (contFrameOp 𝕜 μ F) ((β - 1) / 2) (F ς)) ∧
      controlledFrameOp 𝕜 μ V (fun ς ↦ posOpRpow (contFrameOp 𝕜 μ F) ((β - 1) / 2) (F ς)) =
        V.comp (posOpRpow (contFrameOp 𝕜 μ F) β) := by
  have hS_sp : IsStrictlyPositive (contFrameOp 𝕜 μ F) :=
    (isContinuousFrame_iff_isStrictlyPositive_contFrameOp hmeas).mp
      (isContinuousFrame_of_isControlledFrame hmeas hbess hctrl)
  obtain ⟨hctrl', hS'⟩ :=
    isControlledFrame_cfcRpow_comp_of_commute hmeas hbess hctrl hS_sp hcomm.symm ((β - 1) / 2)
  refine ⟨hctrl', ?_⟩
  set S := contFrameOp 𝕜 μ F
  set p := posOpRpow S ((β - 1) / 2)
  calc controlledFrameOp 𝕜 μ V (fun ς ↦ p (F ς))
      = p.comp ((controlledFrameOp 𝕜 μ V F).comp p.adjoint) := hS'
    _ = p * (V * S * p) := by
          rw [adjoint_posOpRpow, controlledFrameOp_def, ← mul_def, ← mul_def, ← mul_def]
    _ = (p * V) * (S * p) := by simp only [mul_assoc]
    _ = (V * p) * (S * p) := by rw [(commute_posOpRpow hcomm.symm ((β - 1) / 2)).eq]
    _ = V * (p * (posOpRpow S 1 * p)) := by
          rw [posOpRpow_one hS_sp]
          simp only [mul_assoc]
    _ = V * posOpRpow S (((β - 1) / 2) + (1 + ((β - 1) / 2))) := by
          rw [posOpRpow_mul_posOpRpow hS_sp, posOpRpow_mul_posOpRpow hS_sp]
    _ = V.comp (posOpRpow S β) := by
          rw [← mul_def]
          congr 2
          ring

end CoreTheorems

end Papers.arxiv_2310_05992
