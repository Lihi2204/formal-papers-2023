module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Roumaissae Eljazzar, Mohamed
   Rossafi, "Continuous biframes in Hilbert Spaces", arXiv:2312.06905,
   https://arxiv.org/abs/2312.06905. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2312_06905.OperatorCalculus

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Characterizations of Continuous Biframes, Orthonormal Orbits, and b-Riesz Bases

This module proves operator characterizations of continuous biframes and Parseval continuous
biframes built from Bessel sequences, frames, and Riesz bases (`Theorems 3.16`, `3.19`, `3.20`,
`Corollary 3.17`), characterizes orthonormal biframe orbits `[e]` and their uniqueness
(`Propositions 3.22` and `3.23`), and establishes the structure and duality theory of continuous
biframe-Riesz (`b`-Riesz) bases (`Theorem 3.25`, `Proposition 3.27`, `Theorem 3.28`, and
`Corollaries 3.29` and `3.30`).

## Main declarations

* `Papers.arxiv_2312_06905.bessel_isContinuousBiframe_iff` (`Theorem 3.16`).
* `Papers.arxiv_2312_06905.bessel_isParsevalContinuousBiframe_iff`,
  `Papers.arxiv_2312_06905.bessel_isParsevalContinuousBiframe_isDual` (`Corollary 3.17`).
* `Papers.arxiv_2312_06905.IsContinuousBiframe.isGDualContinuousFrame_of_isContinuousBessel`,
  `Papers.arxiv_2312_06905.frame_isContinuousBiframe_tfae` (`Theorem 3.19`).
* `Papers.arxiv_2312_06905.rieszBasis_isContinuousBiframe_iff`,
  `Papers.arxiv_2312_06905.IsRieszBasis.isRieszBasis_of_isContinuousBiframe` (`Theorem 3.20`).
* `Papers.arxiv_2312_06905.mem_biframeOrthonormalOrbit_iff`,
  `Papers.arxiv_2312_06905.hilbertBasis_eq_of_mem_biframeOrthonormalOrbit` (`Props. 3.22, 3.23`).
* `Papers.arxiv_2312_06905.isContinuousBiframeRieszBasis_iff`,
  `Papers.arxiv_2312_06905.HilbertBasis.isContinuousBiframeRieszBasis`,
  `Papers.arxiv_2312_06905.IsContinuousBiframeRieszBasis.isRieszBasis` (`Theorem 3.25`).
* `Papers.arxiv_2312_06905.isContinuousBiframe_of_mem_biframeOrthonormalOrbit` (`Prop. 3.27`).
* `Papers.arxiv_2312_06905.isContinuousBiframeRieszBasis_pair_iff`,
  `Papers.arxiv_2312_06905.isContinuousBiframeRieszBasis_parseval_iff` (`Thm. 3.28`, `Cor. 3.29`).
* `Papers.arxiv_2312_06905.IsContinuousBiframeRieszBasis`
  `.canonicalDual_isContinuousBiframeRieszBasis`,
  `Papers.arxiv_2312_06905.IsContinuousBiframeRieszBasis`
  `.isContinuousBiframeRieszBasis_of_isDual`,
  `Papers.arxiv_2312_06905.IsContinuousBiframeRieszBasis`
  `.isContinuousBiframeRieszBasis_of_isBiorthogonal` (`Corollary 3.30`).

## Source correspondence

* `main.tex` Section 3 (`Theorem 3.16`, `Corollary 3.17`, `Theorem 3.19`, `Theorem 3.20`,
  `Proposition 3.22` / `p2`, `Proposition 3.23`, `Theorem 3.25` / `t21`, `Proposition 3.27`,
  `Theorem 3.28`, `Corollary 3.29` / `c26`, `Corollary 3.30`).

## Formalization Notes

None in the statements formalized here; in the proof of `Theorem 3.19` (`main.tex:548`), the
intermediate formula for `Φ_ω` uses `Q = 𝒯_{Ξ,Φ}⁻¹` so `(𝒯_Ξ Q)⁻¹ = 𝒯_{Ξ,Φ} 𝒯_Ξ⁻¹` is strictly
positive even when `𝒯_{Ξ,Φ}` and `𝒯_Ξ` do not commute. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_06905

open MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace NNReal

section Helpers

variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma isWeaklyMeasurable_of_isContinuousBessel {μ : Measure Ω} {Ξ : Ω → H}
    (hΞ : IsContinuousBessel ℂ μ Ξ) : IsWeaklyMeasurable ℂ Ξ :=
  (isContinuousBessel_def.mp hΞ).1

omit [CompleteSpace H] in
private lemma hasBoundedBiframeForm_integrable {μ : Measure Ω} {Ξ Φ : Ω → H}
    (hb : HasBoundedBiframeForm ℂ μ Ξ Φ) (ξ η : H) :
    Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪Φ ω, η⟫_ℂ) μ :=
  ((hasBoundedBiframeForm_def.mp hb).choose_spec.2 ξ η).1

private lemma isStrictlyPositive_one : IsStrictlyPositive (1 : H →L[ℂ] H) :=
  IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩

private lemma isStrictlyPositive_inv {T : H →L[ℂ] H} (hT : IsStrictlyPositive T)
    (u : (H →L[ℂ] H)ˣ) (hu : (u : H →L[ℂ] H) = T) :
    IsStrictlyPositive (u.inv : H →L[ℂ] H) := by
  have hTpos : T.IsPositive := nonneg_iff_isPositive.mp hT.nonneg
  have hinv_pos : (u.inv : H →L[ℂ] H).IsPositive := by
    rw [ContinuousLinearMap.isPositive_def]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · have h1 : (u : H →L[ℂ] H) (u.inv x) = x := DFunLike.congr_fun u.mul_inv x
      have h2 : (u : H →L[ℂ] H) (u.inv y) = y := DFunLike.congr_fun u.mul_inv y
      change ⟪(u.inv : H →L[ℂ] H) x, y⟫_ℂ = ⟪x, (u.inv : H →L[ℂ] H) y⟫_ℂ
      calc ⟪(u.inv : H →L[ℂ] H) x, y⟫_ℂ
          = ⟪(u.inv : H →L[ℂ] H) x, T (u.inv y)⟫_ℂ := by rw [← hu, h2]
        _ = ⟪T.adjoint (u.inv x), u.inv y⟫_ℂ := (adjoint_inner_left T _ _).symm
        _ = ⟪T (u.inv x), u.inv y⟫_ℂ := by rw [hTpos.isSelfAdjoint.adjoint_eq]
        _ = ⟪x, (u.inv : H →L[ℂ] H) y⟫_ℂ := by rw [← hu, h1]
    · have h1 : (u : H →L[ℂ] H) (u.inv x) = x := DFunLike.congr_fun u.mul_inv x
      rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      calc 0 ≤ RCLike.re ⟪T (u.inv x), u.inv x⟫_ℂ := hTpos.2 (u.inv x)
        _ = RCLike.re ⟪x, (u.inv : H →L[ℂ] H) x⟫_ℂ := by rw [← hu, h1]
        _ = RCLike.re ⟪(u.inv : H →L[ℂ] H) x, x⟫_ℂ := by rw [← inner_conj_symm, RCLike.conj_re]
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨nonneg_iff_isPositive.mpr hinv_pos, u⁻¹.isUnit⟩

private noncomputable def unitAdjoint (u : (H →L[ℂ] H)ˣ) : (H →L[ℂ] H)ˣ where
  val := (u : H →L[ℂ] H).adjoint
  inv := (u.inv : H →L[ℂ] H).adjoint
  val_inv := by
    have h : (u.inv : H →L[ℂ] H) ∘L (u : H →L[ℂ] H) = 1 := u.inv_mul
    calc (u : H →L[ℂ] H).adjoint * (u.inv : H →L[ℂ] H).adjoint
        = ((u.inv : H →L[ℂ] H) ∘L (u : H →L[ℂ] H)).adjoint := (adjoint_comp _ _).symm
      _ = 1 := by rw [h, adjoint_one]
  inv_val := by
    have h : (u : H →L[ℂ] H) ∘L (u.inv : H →L[ℂ] H) = 1 := u.mul_inv
    calc (u.inv : H →L[ℂ] H).adjoint * (u : H →L[ℂ] H).adjoint
        = ((u : H →L[ℂ] H) ∘L (u.inv : H →L[ℂ] H)).adjoint := (adjoint_comp _ _).symm
      _ = 1 := by rw [h, adjoint_one]

omit [MeasurableSpace Ω] [CompleteSpace H] in
private lemma inner_mul_inner_self_eq (ξ x : H) :
    ⟪ξ, x⟫_ℂ * ⟪x, ξ⟫_ℂ = ((‖⟪ξ, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_conj_symm x ξ, RCLike.mul_conj]; norm_cast

omit [CompleteSpace H] in
private lemma isContinuousFrame_iff_isContinuousBiframe_self {μ : Measure Ω} {Ξ : Ω → H} :
    IsContinuousFrame ℂ μ Ξ ↔ IsContinuousBiframe ℂ μ Ξ Ξ := by
  rw [isContinuousFrame_def, isContinuousBiframe_def]
  constructor
  · rintro ⟨hm, C, D, hC, hD, h⟩
    refine ⟨hm, hm, C, D, hC, hD, fun ξ ↦ ?_⟩
    rcases h ξ with ⟨hint, hlow, hupp⟩
    have heq : (fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪Ξ ω, ξ⟫_ℂ) =
        fun ω ↦ ((‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := funext fun ω ↦ inner_mul_inner_self_eq ξ (Ξ ω)
    have hint' : Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪Ξ ω, ξ⟫_ℂ) μ := by
      rw [heq]; exact (RCLike.ofRealCLM (K := ℂ)).integrable_comp hint
    refine ⟨hint', ∫ ω, ‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2 ∂μ, ?_, hlow, hupp⟩
    rw [heq]; exact ((RCLike.ofRealCLM (K := ℂ)).integral_comp_comm hint).symm
  · rintro ⟨hm, _, C, D, hC, hD, h⟩
    refine ⟨hm, C, D, hC, hD, fun ξ ↦ ?_⟩
    rcases h ξ with ⟨hint, r, hr, hlow, hupp⟩
    have hint' : Integrable (fun ω ↦ ‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2) μ := by
      refine ((RCLike.reCLM (K := ℂ)).integrable_comp hint).congr
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [inner_mul_inner_self_eq, RCLike.reCLM_apply]
      exact RCLike.ofReal_re (K := ℂ) (‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2)
    have hr_eq : ((∫ ω, ‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) = (r : ℂ) := by
      change RCLike.ofRealCLM (K := ℂ) (∫ ω, ‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2 ∂μ) = _
      rw [← (RCLike.ofRealCLM (K := ℂ)).integral_comp_comm hint']
      have heq2 : (fun ω ↦ RCLike.ofRealCLM (K := ℂ) (‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2)) =
          fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪Ξ ω, ξ⟫_ℂ := funext fun ω ↦ (inner_mul_inner_self_eq ξ (Ξ ω)).symm
      rw [heq2, ← hr]
      rfl
    rw [RCLike.ofReal_injective hr_eq]
    exact ⟨hint', hlow, hupp⟩

private lemma biframeOperator_eq_one_iff_isParseval {μ : Measure Ω} {Ξ Φ : Ω → H}
    (hΞ : IsContinuousBessel ℂ μ Ξ) (hΦ : IsContinuousBessel ℂ μ Φ) :
    biframeOperator ℂ μ Ξ Φ = 1 ↔ IsParsevalContinuousBiframe ℂ μ Ξ Φ := by
  have hb := hasBoundedBiframeForm_of_isContinuousBessel hΞ hΦ
  rw [isParsevalContinuousBiframe_def]
  constructor
  · intro hop
    refine ⟨isWeaklyMeasurable_of_isContinuousBessel hΞ,
      isWeaklyMeasurable_of_isContinuousBessel hΦ, fun ξ ↦
      ⟨hasBoundedBiframeForm_integrable hb ξ ξ, ?_⟩⟩
    rw [← inner_biframeOperator_apply hb, hop, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  · rintro ⟨_, _, hp⟩
    refine ext fun ξ ↦ ?_
    have hall : ∀ z : H, ⟪biframeOperator ℂ μ Ξ Φ z, z⟫_ℂ = ⟪(1 : H →L[ℂ] H) z, z⟫_ℂ := fun z ↦ by
      rw [inner_biframeOperator_apply hb, ← (hp z).2, one_apply_eq_self,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    exact DFunLike.congr_fun ((ext_inner_map _ _).mp hall) ξ

private lemma inner_biframeOperator_self_eq_integral {μ : Measure Ω} {Φ : Ω → H}
    (hΦ : IsContinuousBessel ℂ μ Φ) (ξ : H) :
    ∫ ω, ‖⟪ξ, Φ ω⟫_ℂ‖ ^ 2 ∂μ = RCLike.re ⟪biframeOperator ℂ μ Φ Φ ξ, ξ⟫_ℂ := by
  have hbΦ := hasBoundedBiframeForm_of_isContinuousBessel hΦ hΦ
  have hint := ((isContinuousBessel_def.mp hΦ).2.choose_spec.2 ξ).1
  have hc : ((∫ ω, ‖⟪ξ, Φ ω⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) = ⟪biframeOperator ℂ μ Φ Φ ξ, ξ⟫_ℂ := by
    rw [inner_biframeOperator_apply hbΦ]
    change RCLike.ofRealCLM (K := ℂ) (∫ ω, ‖⟪ξ, Φ ω⟫_ℂ‖ ^ 2 ∂μ) = _
    rw [← (RCLike.ofRealCLM (K := ℂ)).integral_comp_comm hint]
    congr 1; exact funext fun ω ↦ (inner_mul_inner_self_eq ξ (Φ ω)).symm
  rw [← hc]
  exact (RCLike.ofReal_re (K := ℂ) (∫ ω, ‖⟪ξ, Φ ω⟫_ℂ‖ ^ 2 ∂μ)).symm

private lemma isContinuousBessel_comp_left {μ : Measure Ω} {Ξ : Ω → H}
    (hΞ : IsContinuousBessel ℂ μ Ξ) (A : H →L[ℂ] H) :
    IsContinuousBessel ℂ μ (fun ω ↦ A (Ξ ω)) := by
  rcases isContinuousBessel_def.mp hΞ with ⟨hm, D, hD, h⟩
  rw [isContinuousBessel_def, isWeaklyMeasurable_def]
  have heq : ∀ ξ : H, (fun ω ↦ ⟪ξ, A (Ξ ω)⟫_ℂ) = fun ω ↦ ⟪A.adjoint ξ, Ξ ω⟫_ℂ :=
    fun ξ ↦ funext fun ω ↦ (adjoint_inner_left A (Ξ ω) ξ).symm
  refine ⟨fun ξ ↦ ?_, D * (‖A.adjoint‖ ^ 2 + 1), by positivity, fun ξ ↦ ?_⟩
  · rw [heq ξ]; exact isWeaklyMeasurable_def.mp hm (A.adjoint ξ)
  · simp_rw [congrFun (heq ξ)]
    refine ⟨(h (A.adjoint ξ)).1, ?_⟩
    calc ∫ ω, ‖⟪A.adjoint ξ, Ξ ω⟫_ℂ‖ ^ 2 ∂μ
        ≤ D * ‖A.adjoint ξ‖ ^ 2 := (h (A.adjoint ξ)).2
      _ ≤ D * (‖A.adjoint‖ * ‖ξ‖) ^ 2 := by gcongr; exact le_opNorm A.adjoint ξ
      _ = D * ‖A.adjoint‖ ^ 2 * ‖ξ‖ ^ 2 := by ring
      _ ≤ D * (‖A.adjoint‖ ^ 2 + 1) * ‖ξ‖ ^ 2 := by gcongr; linarith

omit [CompleteSpace H] in
private lemma isContinuousBessel_add {μ : Measure Ω} {Ξ Φ : Ω → H}
    (hΞ : IsContinuousBessel ℂ μ Ξ) (hΦ : IsContinuousBessel ℂ μ Φ) :
    IsContinuousBessel ℂ μ (fun ω ↦ Ξ ω + Φ ω) := by
  rcases isContinuousBessel_def.mp hΞ with ⟨hmΞ, D₁, hD₁, h₁⟩
  rcases isContinuousBessel_def.mp hΦ with ⟨hmΦ, D₂, hD₂, h₂⟩
  rw [isContinuousBessel_def, isWeaklyMeasurable_def]
  refine ⟨fun ξ ↦ ?_, 2 * (D₁ + D₂), by positivity, fun ξ ↦ ?_⟩
  · have heq : (fun ω ↦ ⟪ξ, Ξ ω + Φ ω⟫_ℂ) = fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ + ⟪ξ, Φ ω⟫_ℂ :=
      funext fun ω ↦ inner_add_right ξ (Ξ ω) (Φ ω)
    rw [heq]; exact (isWeaklyMeasurable_def.mp hmΞ ξ).add (isWeaklyMeasurable_def.mp hmΦ ξ)
  · have hpoint : ∀ ω : Ω, ‖⟪ξ, Ξ ω + Φ ω⟫_ℂ‖ ^ 2 ≤
        2 * ‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2 + 2 * ‖⟪ξ, Φ ω⟫_ℂ‖ ^ 2 := fun ω ↦ by
      rw [inner_add_right]
      have hsq1 : ‖⟪ξ, Ξ ω⟫_ℂ + ⟪ξ, Φ ω⟫_ℂ‖ ^ 2 ≤ (‖⟪ξ, Ξ ω⟫_ℂ‖ + ‖⟪ξ, Φ ω⟫_ℂ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      have hsq2 : 0 ≤ (‖⟪ξ, Ξ ω⟫_ℂ‖ - ‖⟪ξ, Φ ω⟫_ℂ‖) ^ 2 := sq_nonneg _
      linarith
    have haes : AEStronglyMeasurable (fun ω ↦ ‖⟪ξ, Ξ ω + Φ ω⟫_ℂ‖ ^ 2) μ := by
      have heq : (fun ω ↦ ‖⟪ξ, Ξ ω + Φ ω⟫_ℂ‖ ^ 2) =
          fun ω ↦ ‖⟪ξ, Ξ ω⟫_ℂ + ⟪ξ, Φ ω⟫_ℂ‖ ^ 2 := funext fun ω ↦ by rw [inner_add_right]
      rw [heq]
      exact (((isWeaklyMeasurable_def.mp hmΞ ξ).add
        (isWeaklyMeasurable_def.mp hmΦ ξ)).norm.pow_const 2).aestronglyMeasurable
    have hrhs_int : Integrable (fun ω ↦ 2 * ‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2 + 2 * ‖⟪ξ, Φ ω⟫_ℂ‖ ^ 2) μ :=
      ((h₁ ξ).1.const_mul 2).add ((h₂ ξ).1.const_mul 2)
    have hint : Integrable (fun ω ↦ ‖⟪ξ, Ξ ω + Φ ω⟫_ℂ‖ ^ 2) μ :=
      Integrable.mono' hrhs_int haes (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpoint ω)
    refine ⟨hint, ?_⟩
    calc ∫ ω, ‖⟪ξ, Ξ ω + Φ ω⟫_ℂ‖ ^ 2 ∂μ
        ≤ ∫ ω, (2 * ‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2 + 2 * ‖⟪ξ, Φ ω⟫_ℂ‖ ^ 2) ∂μ :=
          integral_mono hint hrhs_int hpoint
      _ = 2 * ∫ ω, ‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2 ∂μ + 2 * ∫ ω, ‖⟪ξ, Φ ω⟫_ℂ‖ ^ 2 ∂μ := by
          rw [integral_add ((h₁ ξ).1.const_mul 2) ((h₂ ξ).1.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (D₁ * ‖ξ‖ ^ 2) + 2 * (D₂ * ‖ξ‖ ^ 2) := by
          have hb1 := (h₁ ξ).2; have hb2 := (h₂ ξ).2; linarith
      _ = 2 * (D₁ + D₂) * ‖ξ‖ ^ 2 := by ring

private lemma isContinuousBessel_of_eq_hilbertBasis_comp [Countable Ω]
    [MeasurableSingletonClass Ω] (e : HilbertBasis Ω ℂ H) (A : H →L[ℂ] H) {Ξ : Ω → H}
    (hΞ : ∀ ω : Ω, Ξ ω = A (e ω)) :
    IsContinuousBessel ℂ (Measure.count : Measure Ω) Ξ := by
  have hfun : Ξ = fun ω ↦ A (e ω) := funext hΞ
  rw [hfun]; exact isContinuousBessel_comp_left (HilbertBasis.isContinuousBessel_count e) A

omit [MeasurableSpace Ω] [CompleteSpace H] in
private lemma hilbertBasis_inner_self (e : HilbertBasis Ω ℂ H) (k : Ω) :
    ⟪e k, e k⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]; simp

omit [MeasurableSpace Ω] [CompleteSpace H] in
private lemma hilbertBasis_inner_ne (e : HilbertBasis Ω ℂ H) {k ω : Ω} (h : ω ≠ k) :
    ⟪e k, e ω⟫_ℂ = 0 :=
  e.orthonormal.2 (Ne.symm h)

omit [MeasurableSpace Ω] in
private lemma inner_unitInv_hilbertBasis_eq (e : HilbertBasis Ω ℂ H)
    {U : H →L[ℂ] H} (u : (H →L[ℂ] H)ˣ) (hu : (u : H →L[ℂ] H) = U.adjoint) (k ω : Ω) :
    ⟪u.inv (e k), U (e ω)⟫_ℂ = ⟪e k, e ω⟫_ℂ := by
  rw [← adjoint_inner_left, ← hu]
  exact congrArg (⟪·, e ω⟫_ℂ) (DFunLike.congr_fun u.mul_inv (e k))

private lemma biframeOperator_hilbertBasis_apply [Countable Ω] [MeasurableSingletonClass Ω]
    (e : HilbertBasis Ω ℂ H) {Ξ : Ω → H}
    (hb : HasBoundedBiframeForm ℂ (Measure.count : Measure Ω) e Ξ) (k : Ω) :
    biframeOperator ℂ (Measure.count : Measure Ω) e Ξ (e k) = Ξ k := by
  refine ext_inner_right ℂ fun η ↦ ?_
  rw [inner_biframeOperator_apply hb,
    integral_countable (hasBoundedBiframeForm_integrable hb (e k) η)]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [tsum_eq_single k]
  · rw [hilbertBasis_inner_self e k, one_mul]
  · intro ω hωk; rw [hilbertBasis_inner_ne e hωk, zero_mul]

private lemma biframeOperator_hilbertBasis_unitInv_apply [Countable Ω]
    [MeasurableSingletonClass Ω] (e : HilbertBasis Ω ℂ H) {U : H →L[ℂ] H}
    (uU_adj : (H →L[ℂ] H)ˣ) (huU_adj : (uU_adj : H →L[ℂ] H) = U.adjoint)
    {Ξ Φ : Ω → H} (hΞ : ∀ ω : Ω, Ξ ω = U (e ω))
    (hb : HasBoundedBiframeForm ℂ (Measure.count : Measure Ω) Ξ Φ) (k : Ω) :
    biframeOperator ℂ (Measure.count : Measure Ω) Ξ Φ (uU_adj.inv (e k)) = Φ k := by
  refine ext_inner_right ℂ fun η ↦ ?_
  rw [inner_biframeOperator_apply hb,
    integral_countable (hasBoundedBiframeForm_integrable hb (uU_adj.inv (e k)) η)]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [tsum_eq_single k]
  · have hinner : ⟪uU_adj.inv (e k), Ξ k⟫_ℂ = 1 := by
      rw [hΞ k]
      exact (inner_unitInv_hilbertBasis_eq e uU_adj huU_adj k k).trans
        (hilbertBasis_inner_self e k)
    rw [hinner, one_mul]
  · intro ω hωk
    have hinner : ⟪uU_adj.inv (e k), Ξ ω⟫_ℂ = 0 := by
      rw [hΞ ω]
      exact (inner_unitInv_hilbertBasis_eq e uU_adj huU_adj k ω).trans
        (hilbertBasis_inner_ne e hωk)
    rw [hinner, zero_mul]

private lemma biframeOperator_eq_of_eq_hilbertBasis_comp [Countable Ω]
    [MeasurableSingletonClass Ω] (e : HilbertBasis Ω ℂ H) (S U : H →L[ℂ] H) {Ξ Φ : Ω → H}
    (hΞ : ∀ ω : Ω, Ξ ω = S (e ω)) (hΦ : ∀ ω : Ω, Φ ω = U (e ω)) :
    biframeOperator ℂ (Measure.count : Measure Ω) Ξ Φ = U ∘L S.adjoint := by
  have hfun : biframeOperator ℂ (Measure.count : Measure Ω) Ξ Φ =
      biframeOperator ℂ (Measure.count : Measure Ω) (fun ω ↦ S (e ω)) (fun ω ↦ U (e ω)) := by
    congr 1 <;> exact funext ‹_›
  have he := HilbertBasis.isContinuousBessel_count e
  rw [hfun, biframeOperator_comp_left_right (hasBoundedBiframeForm_of_isContinuousBessel he he) S U,
    biframeOperator_hilbertBasis_eq_one e]
  rfl

private lemma biframeOperator_hilbertBasis_comp_right [Countable Ω]
    [MeasurableSingletonClass Ω] (e : HilbertBasis Ω ℂ H) (U : H →L[ℂ] H) {Ξ : Ω → H}
    (hΞ : ∀ ω : Ω, Ξ ω = U (e ω)) :
    biframeOperator ℂ (Measure.count : Measure Ω) e Ξ = U := by
  have h1 : biframeOperator ℂ (Measure.count : Measure Ω) e Ξ =
      biframeOperator ℂ (Measure.count : Measure Ω) (fun ω ↦ (1 : H →L[ℂ] H) (e ω)) Ξ := rfl
  rw [h1, biframeOperator_eq_of_eq_hilbertBasis_comp e (1 : H →L[ℂ] H) U (fun _ ↦ rfl) hΞ,
    adjoint_one]
  rfl

private lemma isContinuousBiframe_of_hilbertBasis_comp [Countable Ω]
    [MeasurableSingletonClass Ω] (e : HilbertBasis Ω ℂ H) (S U : H →L[ℂ] H) {Ξ Φ : Ω → H}
    (hΞ : ∀ ω : Ω, Ξ ω = S (e ω)) (hΦ : ∀ ω : Ω, Φ ω = U (e ω))
    (hpos : IsStrictlyPositive (U ∘L S.adjoint)) :
    IsContinuousBiframe ℂ (Measure.count : Measure Ω) Ξ Φ := by
  have hΞb := isContinuousBessel_of_eq_hilbertBasis_comp e S hΞ
  have hΦb := isContinuousBessel_of_eq_hilbertBasis_comp e U hΦ
  refine isContinuousBiframe_of_isStrictlyPositive_biframeOperator
    (isWeaklyMeasurable_of_isContinuousBessel hΞb)
    (isWeaklyMeasurable_of_isContinuousBessel hΦb)
    (hasBoundedBiframeForm_of_isContinuousBessel hΞb hΦb) ?_
  rwa [biframeOperator_eq_of_eq_hilbertBasis_comp e S U hΞ hΦ]

end Helpers

section BesselAndFrameCharacterizations

variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 3.16**: Two continuous Bessel sequences `Ξ, Φ : Ω → H` with respect to counting
measure form a continuous biframe if and only if `Ξ ω = (Q ^ c ∘L W) (e ω)` and
`Φ ω = (Q ^ d ∘L S) (e ω)` for some strictly positive operator `Q`, bounded operators `S, W`
with `S ∘L W.adjoint = 1`, and an orthonormal basis `e : HilbertBasis Ω ℂ H`, where `c + d = 1`. -/
theorem bessel_isContinuousBiframe_iff [Countable Ω] [MeasurableSingletonClass Ω]
    (e : HilbertBasis Ω ℂ H) {Ξ Φ : Ω → H}
    (hΞ : IsContinuousBessel ℂ (Measure.count : Measure Ω) Ξ)
    (hΦ : IsContinuousBessel ℂ (Measure.count : Measure Ω) Φ)
    {c d : ℝ} (hcd : c + d = 1) :
    IsContinuousBiframe ℂ (Measure.count : Measure Ω) Ξ Φ ↔
      ∃ (Q : H →L[ℂ] H) (S W : H →L[ℂ] H),
        IsStrictlyPositive Q ∧
        S ∘L W.adjoint = 1 ∧
        (∀ ω : Ω, Ξ ω = (CFC.rpow Q c ∘L W) (e ω)) ∧
        (∀ ω : Ω, Φ ω = (CFC.rpow Q d ∘L S) (e ω)) := by
  have he := HilbertBasis.isContinuousBessel_count e
  set TΞ := biframeOperator ℂ (Measure.count : Measure Ω) e Ξ
  set TΦ := biframeOperator ℂ (Measure.count : Measure Ω) e Φ
  have hΞeq : ∀ ω : Ω, Ξ ω = TΞ (e ω) := fun ω ↦
    (biframeOperator_hilbertBasis_apply e
      (hasBoundedBiframeForm_of_isContinuousBessel he hΞ) ω).symm
  have hΦeq : ∀ ω : Ω, Φ ω = TΦ (e ω) := fun ω ↦
    (biframeOperator_hilbertBasis_apply e
      (hasBoundedBiframeForm_of_isContinuousBessel he hΦ) ω).symm
  have hTop : biframeOperator ℂ (Measure.count : Measure Ω) Ξ Φ = TΦ ∘L 1 ∘L TΞ.adjoint := by
    rw [biframeOperator_eq_of_eq_hilbertBasis_comp e TΞ TΦ hΞeq hΦeq]; rfl
  constructor
  · intro hbif
    set Q := biframeOperator ℂ (Measure.count : Measure Ω) Ξ Φ
    have hQ : IsStrictlyPositive Q := hbif.isStrictlyPositive_biframeOperator
    obtain ⟨S, W, hSW, hTΞ, hTΦ⟩ :=
      (musazadeh_factorization_iff isStrictlyPositive_one hQ hcd
        (by norm_num : (0 : ℝ) + 1 = 1)).mp hTop
    have hr0 : CFC.rpow (1 : H →L[ℂ] H) (-0) = 1 := by
      rw [neg_zero]; exact CFC.rpow_zero _ zero_le_one
    have hrm1 : CFC.rpow (1 : H →L[ℂ] H) (-1) = 1 := by
      have hadd := CFC.rpow_add (isUnit_one (M := H →L[ℂ] H)) (x := (1 : ℝ)) (y := (-1 : ℝ))
      rw [add_neg_cancel, CFC.rpow_zero _ zero_le_one, CFC.rpow_one _ zero_le_one, one_mul] at hadd
      exact hadd.symm
    rw [hr0] at hTΞ
    rw [hrm1] at hTΦ
    refine ⟨Q, S, W, hQ, hSW, fun ω ↦ ?_, fun ω ↦ ?_⟩
    · rw [hΞeq ω, hTΞ]; rfl
    · rw [hΦeq ω, hTΦ]; rfl
  · rintro ⟨Q, S, W, hQ, hSW, hΞf, hΦf⟩
    have hadj : (CFC.rpow Q c).adjoint = CFC.rpow Q c := by
      rw [← star_eq_adjoint]; exact (nonneg_iff_isPositive.mp CFC.rpow_nonneg).isSelfAdjoint.star_eq
    refine isContinuousBiframe_of_hilbertBasis_comp e (CFC.rpow Q c ∘L W) (CFC.rpow Q d ∘L S)
      hΞf hΦf ?_
    rw [adjoint_comp, hadj]
    have hprod : (CFC.rpow Q d ∘L S) ∘L (W.adjoint ∘L CFC.rpow Q c) = Q := by
      calc (CFC.rpow Q d ∘L S) ∘L (W.adjoint ∘L CFC.rpow Q c)
          = CFC.rpow Q d ∘L (S ∘L W.adjoint) ∘L CFC.rpow Q c := by simp only [comp_assoc]
        _ = CFC.rpow Q d ∘L CFC.rpow Q c := by rw [hSW]; rfl
        _ = CFC.rpow Q (d + c) := (CFC.rpow_add hQ.isUnit).symm
        _ = CFC.rpow Q 1 := by rw [add_comm, hcd]
        _ = Q := CFC.rpow_one Q hQ.nonneg
    rwa [hprod]

/-- **Corollary 3.17 (Part 1)**: Two continuous Bessel sequences `Ξ, Φ : Ω → H` with respect to
counting measure form a Parseval continuous biframe if and only if `Ξ ω = W (e ω)` and
`Φ ω = S (e ω)` for some `S, W : H →L[ℂ] H` with `S ∘L W.adjoint = 1`. -/
theorem bessel_isParsevalContinuousBiframe_iff [Countable Ω] [MeasurableSingletonClass Ω]
    (e : HilbertBasis Ω ℂ H) {Ξ Φ : Ω → H}
    (hΞ : IsContinuousBessel ℂ (Measure.count : Measure Ω) Ξ)
    (hΦ : IsContinuousBessel ℂ (Measure.count : Measure Ω) Φ) :
    IsParsevalContinuousBiframe ℂ (Measure.count : Measure Ω) Ξ Φ ↔
      ∃ S W : H →L[ℂ] H,
        S ∘L W.adjoint = 1 ∧
        (∀ ω : Ω, Ξ ω = W (e ω)) ∧
        (∀ ω : Ω, Φ ω = S (e ω)) := by
  have he := HilbertBasis.isContinuousBessel_count e
  set TΞ := biframeOperator ℂ (Measure.count : Measure Ω) e Ξ
  set TΦ := biframeOperator ℂ (Measure.count : Measure Ω) e Φ
  have hΞeq : ∀ ω : Ω, Ξ ω = TΞ (e ω) := fun ω ↦
    (biframeOperator_hilbertBasis_apply e
      (hasBoundedBiframeForm_of_isContinuousBessel he hΞ) ω).symm
  have hΦeq : ∀ ω : Ω, Φ ω = TΦ (e ω) := fun ω ↦
    (biframeOperator_hilbertBasis_apply e
      (hasBoundedBiframeForm_of_isContinuousBessel he hΦ) ω).symm
  rw [← biframeOperator_eq_one_iff_isParseval hΞ hΦ]
  constructor
  · intro hop
    rw [biframeOperator_eq_of_eq_hilbertBasis_comp e TΞ TΦ hΞeq hΦeq] at hop
    exact ⟨TΦ, TΞ, hop, hΞeq, hΦeq⟩
  · rintro ⟨S, W, hSW, hΞf, hΦf⟩
    rw [biframeOperator_eq_of_eq_hilbertBasis_comp e W S hΞf hΦf]; exact hSW

/-- **Corollary 3.17 (Part 2)**: Any two continuous Bessel sequences forming a Parseval
continuous biframe are dual continuous frames. -/
theorem bessel_isParsevalContinuousBiframe_isDual {μ : Measure Ω} {Ξ Φ : Ω → H}
    (hΞ : IsContinuousBessel ℂ μ Ξ) (hΦ : IsContinuousBessel ℂ μ Φ)
    (hp : IsParsevalContinuousBiframe ℂ μ Ξ Φ) :
    IsDualContinuousFrame ℂ μ Ξ Φ :=
  isDualContinuousFrame_iff_biframeOperator_eq_one.mpr
    ⟨hΞ, hΦ, (biframeOperator_eq_one_iff_isParseval hΞ hΦ).mpr hp⟩

/-- Every continuous Bessel pair `(Ξ, Φ)` forming a continuous biframe makes `Ξ` a `g`-dual
continuous frame of `Φ` (`Definition 3.18` / `Theorem 3.19`). -/
theorem IsContinuousBiframe.isGDualContinuousFrame_of_isContinuousBessel
    {μ : Measure Ω} {Ξ Φ : Ω → H}
    (hΞ : IsContinuousBessel ℂ μ Ξ) (hΦ : IsContinuousBessel ℂ μ Φ)
    (hbif : IsContinuousBiframe ℂ μ Ξ Φ) :
    IsGDualContinuousFrame ℂ μ Φ Ξ := by
  have hb := hasBoundedBiframeForm_of_isContinuousBessel hΞ hΦ
  obtain ⟨u, hu⟩ := hbif.isStrictlyPositive_biframeOperator.isUnit
  rw [isGDualContinuousFrame_def]
  refine ⟨hΦ, hΞ, (u.inv : H →L[ℂ] H), u⁻¹.isUnit, fun ξ η ↦ ?_⟩
  rw [← _root_.Papers.arxiv_2312_06905.inner_biframeOperator_apply hb]
  have hcancel : biframeOperator ℂ μ Ξ Φ (u.inv ξ) = ξ := by
    rw [← hu]; exact DFunLike.congr_fun u.mul_inv ξ
  rw [hcancel]

/-- **Theorem 3.19**: For a continuous frame `Ξ : Ω → H` with frame operator
`TΞ = biframeOperator ℂ μ Ξ Ξ`, the following conditions on `Φ : Ω → H` are equivalent:
(i) `Φ` is a continuous Bessel sequence and `(Ξ, Φ)` is a continuous biframe;
(ii) `Φ ω = (TΞ ∘L Q)⁻¹ (Ξ ω) + η ω - biframeOperator ℂ μ Ξ η (TΞ⁻¹ (Ξ ω))` for some continuous
Bessel sequence `η` and strictly positive operator `Q`;
(iii) `Φ` is a continuous frame and `(Ξ, Φ)` is a continuous biframe. -/
theorem frame_isContinuousBiframe_tfae {μ : Measure Ω} {Ξ : Ω → H}
    (hΞ : IsContinuousFrame ℂ μ Ξ) (Φ : Ω → H) :
    [ IsContinuousBessel ℂ μ Φ ∧ IsContinuousBiframe ℂ μ Ξ Φ,
      ∃ (η : Ω → H) (Q : H →L[ℂ] H) (uΞ uQ : (H →L[ℂ] H)ˣ),
        IsContinuousBessel ℂ μ η ∧
        IsStrictlyPositive Q ∧
        (uΞ : H →L[ℂ] H) = biframeOperator ℂ μ Ξ Ξ ∧
        (uQ : H →L[ℂ] H) = biframeOperator ℂ μ Ξ Ξ ∘L Q ∧
        ∀ ω : Ω, Φ ω = uQ.inv (Ξ ω) + η ω - biframeOperator ℂ μ Ξ η (uΞ.inv (Ξ ω)),
      IsContinuousFrame ℂ μ Φ ∧ IsContinuousBiframe ℂ μ Ξ Φ ].TFAE := by
  have hΞb : IsContinuousBessel ℂ μ Ξ := hΞ.isContinuousBessel
  have hTΞ_sp : IsStrictlyPositive (biframeOperator ℂ μ Ξ Ξ) :=
    (isContinuousFrame_iff_isContinuousBiframe_self.mp hΞ).isStrictlyPositive_biframeOperator
  tfae_have 1 → 2 := by
    rintro ⟨hΦb, hbif⟩
    have hT_sp : IsStrictlyPositive (biframeOperator ℂ μ Ξ Φ) :=
      hbif.isStrictlyPositive_biframeOperator
    let uΞ : (H →L[ℂ] H)ˣ := hTΞ_sp.isUnit.unit
    let uT : (H →L[ℂ] H)ˣ := hT_sp.isUnit.unit
    let uQ : (H →L[ℂ] H)ˣ := uΞ * uT⁻¹
    refine ⟨Φ, (uT.inv : H →L[ℂ] H), uΞ, uQ, hΦb,
      isStrictlyPositive_inv hT_sp uT rfl, rfl, rfl, fun ω ↦ ?_⟩
    have huQ_inv : uQ.inv (Ξ ω) = biframeOperator ℂ μ Ξ Φ (uΞ.inv (Ξ ω)) := rfl
    rw [huQ_inv, add_sub_cancel_left]
  tfae_have 2 → 3 := by
    rintro ⟨η, Q, uΞ, uQ, hη, hQ, huΞ, huQ, hΦeq⟩
    let B : H →L[ℂ] H := biframeOperator ℂ μ Ξ η
    let A : H →L[ℂ] H := (uQ.inv : H →L[ℂ] H) - B ∘L (uΞ.inv : H →L[ℂ] H)
    have hΦA : Φ = fun ω ↦ A (Ξ ω) + η ω := funext fun ω ↦ by
      rw [hΦeq ω, sub_apply, comp_apply, sub_eq_add_neg, add_assoc, add_comm (η ω), ← add_assoc,
        ← sub_eq_add_neg]
    have hΦb : IsContinuousBessel ℂ μ Φ := by
      rw [hΦA]; exact isContinuousBessel_add (isContinuousBessel_comp_left hΞb A) hη
    have hbΞΞ := hasBoundedBiframeForm_of_isContinuousBessel hΞb hΞb
    have hbΞη := hasBoundedBiframeForm_of_isContinuousBessel hΞb hη
    have hbΞΦ := hasBoundedBiframeForm_of_isContinuousBessel hΞb hΦb
    have hTop_eq : biframeOperator ℂ μ Ξ Φ = A ∘L biframeOperator ℂ μ Ξ Ξ + B := by
      refine ext fun ξ ↦ ext_inner_right ℂ fun ζ ↦ ?_
      have hterm1 : ∫ ω, ⟪ξ, Ξ ω⟫_ℂ * ⟪A (Ξ ω), ζ⟫_ℂ ∂μ =
          ⟪A (biframeOperator ℂ μ Ξ Ξ ξ), ζ⟫_ℂ := by
        have hcomp := biframeOperator_comp_left_right hbΞΞ 1 A
        have hm : biframeOperator ℂ μ Ξ Ξ ∘L (1 : H →L[ℂ] H) = biframeOperator ℂ μ Ξ Ξ := mul_one _
        rw [adjoint_one, hm] at hcomp
        have h1eq : (fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪A (Ξ ω), ζ⟫_ℂ) =
            fun ω ↦ ⟪ξ, (1 : H →L[ℂ] H) (Ξ ω)⟫_ℂ * ⟪A (Ξ ω), ζ⟫_ℂ := rfl
        rw [h1eq, ← inner_biframeOperator_apply (hbΞΞ.comp_left_right 1 A), hcomp, comp_apply]
      have hsplit : (fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪Φ ω, ζ⟫_ℂ) =
          fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪A (Ξ ω), ζ⟫_ℂ + ⟪ξ, Ξ ω⟫_ℂ * ⟪η ω, ζ⟫_ℂ :=
        funext fun ω ↦ by rw [hΦA, inner_add_left, mul_add]
      have hintA : Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪A (Ξ ω), ζ⟫_ℂ) μ :=
        hasBoundedBiframeForm_integrable (hbΞΞ.comp_left_right 1 A) ξ ζ
      calc ⟪biframeOperator ℂ μ Ξ Φ ξ, ζ⟫_ℂ
          = ∫ ω, ⟪ξ, Ξ ω⟫_ℂ * ⟪Φ ω, ζ⟫_ℂ ∂μ := inner_biframeOperator_apply hbΞΦ ξ ζ
        _ = ∫ ω, ⟪ξ, Ξ ω⟫_ℂ * ⟪A (Ξ ω), ζ⟫_ℂ ∂μ + ∫ ω, ⟪ξ, Ξ ω⟫_ℂ * ⟪η ω, ζ⟫_ℂ ∂μ := by
            rw [hsplit, integral_add hintA (hasBoundedBiframeForm_integrable hbΞη ξ ζ)]
        _ = ⟪(A ∘L biframeOperator ℂ μ Ξ Ξ + B) ξ, ζ⟫_ℂ := by
            rw [hterm1, ← inner_biframeOperator_apply hbΞη, add_apply, comp_apply, inner_add_left]
    let vQ : (H →L[ℂ] H)ˣ := hQ.isUnit.unit
    have huQ_eq : uQ = uΞ * vQ := Units.ext (by rw [Units.val_mul, huΞ, huQ]; rfl)
    have huQ_inv_eq : (uQ.inv : H →L[ℂ] H) = (vQ.inv : H →L[ℂ] H) ∘L (uΞ.inv : H →L[ℂ] H) :=
      congrArg Units.val (huQ_eq ▸ mul_inv_rev uΞ vQ)
    have hTop_vQ : biframeOperator ℂ μ Ξ Φ = (vQ.inv : H →L[ℂ] H) := by
      rw [hTop_eq, ← huΞ]
      dsimp only [A]
      rw [huQ_inv_eq]
      ext ξ
      simp only [add_apply, sub_apply, comp_apply]
      have h1 : uΞ.inv ((uΞ : H →L[ℂ] H) ξ) = ξ := DFunLike.congr_fun uΞ.inv_mul ξ
      rw [h1, sub_add_cancel]
    have hbif : IsContinuousBiframe ℂ μ Ξ Φ := by
      refine isContinuousBiframe_of_isStrictlyPositive_biframeOperator
        (isWeaklyMeasurable_of_isContinuousBessel hΞb)
        (isWeaklyMeasurable_of_isContinuousBessel hΦb) hbΞΦ ?_
      rw [hTop_vQ]; exact isStrictlyPositive_inv hQ vQ rfl
    have hΦ_frame : IsContinuousFrame ℂ μ Φ := by
      rcases isContinuousBessel_def.mp hΞb with ⟨_, DΞ, hDΞ, hΞbound⟩
      let TΦ := biframeOperator ℂ μ Φ Φ
      let t : ℝ := (DΞ * ‖Q‖ ^ 2 + 1)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr (by positivity)
      rcases isContinuousBessel_def.mp hΦb with ⟨hmΦ, DΦ, hDΦ, hΦbound⟩
      rw [isContinuousFrame_def]
      refine ⟨hmΦ, t, DΦ, ht_pos, hDΦ, fun ξ ↦ ⟨(hΦbound ξ).1, ?_, (hΦbound ξ).2⟩⟩
      rw [inner_biframeOperator_self_eq_integral hΦb ξ]
      have hdiag : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ∫ ω, ⟪Q ξ, Ξ ω⟫_ℂ * ⟪Φ ω, ξ⟫_ℂ ∂μ := by
        rw [← inner_biframeOperator_apply hbΞΦ, hTop_vQ]
        have hcancel : (vQ.inv : H →L[ℂ] H) (Q ξ) = ξ := DFunLike.congr_fun vQ.inv_mul ξ
        rw [hcancel, inner_self_eq_norm_sq_to_K]
        norm_cast
      have hmod : ‖ξ‖ ^ 2 ≤ ∫ ω, ‖⟪Q ξ, Ξ ω⟫_ℂ * ⟪Φ ω, ξ⟫_ℂ‖ ∂μ := by
        have hre_diag : ‖ξ‖ ^ 2 = RCLike.re (∫ ω, ⟪Q ξ, Ξ ω⟫_ℂ * ⟪Φ ω, ξ⟫_ℂ ∂μ) := by
          rw [← hdiag]; exact (RCLike.ofReal_re (K := ℂ) (‖ξ‖ ^ 2)).symm
        calc ‖ξ‖ ^ 2 = RCLike.re (∫ ω, ⟪Q ξ, Ξ ω⟫_ℂ * ⟪Φ ω, ξ⟫_ℂ ∂μ) := hre_diag
          _ ≤ ‖∫ ω, ⟪Q ξ, Ξ ω⟫_ℂ * ⟪Φ ω, ξ⟫_ℂ ∂μ‖ := RCLike.re_le_norm _
          _ ≤ ∫ ω, ‖⟪Q ξ, Ξ ω⟫_ℂ * ⟪Φ ω, ξ⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
      have hint_1 : Integrable (fun ω ↦ ‖⟪Q ξ, Ξ ω⟫_ℂ‖ ^ 2) μ := (hΞbound (Q ξ)).1
      have hint_2 : Integrable (fun ω ↦ ‖⟪Φ ω, ξ⟫_ℂ‖ ^ 2) μ := by
        have heq2 : (fun ω ↦ ‖⟪Φ ω, ξ⟫_ℂ‖ ^ 2) = fun ω ↦ ‖⟪ξ, Φ ω⟫_ℂ‖ ^ 2 :=
          funext fun ω ↦ by rw [norm_inner_symm]
        rw [heq2]; exact (hΦbound ξ).1
      have hpoint : ∀ ω : Ω, ‖⟪Q ξ, Ξ ω⟫_ℂ * ⟪Φ ω, ξ⟫_ℂ‖ ≤
          (t / 2) * ‖⟪Q ξ, Ξ ω⟫_ℂ‖ ^ 2 + (1 / (2 * t)) * ‖⟪Φ ω, ξ⟫_ℂ‖ ^ 2 := fun ω ↦ by
        rw [norm_mul]
        have hsq : 0 ≤ (t * ‖⟪Q ξ, Ξ ω⟫_ℂ‖ - ‖⟪Φ ω, ξ⟫_ℂ‖) ^ 2 := sq_nonneg _
        have hlin : 2 * t * (‖⟪Q ξ, Ξ ω⟫_ℂ‖ * ‖⟪Φ ω, ξ⟫_ℂ‖) ≤
            t ^ 2 * ‖⟪Q ξ, Ξ ω⟫_ℂ‖ ^ 2 + ‖⟪Φ ω, ξ⟫_ℂ‖ ^ 2 := by nlinarith
        have hdiv := div_le_div_of_nonneg_right hlin (by positivity : 0 ≤ 2 * t)
        have h1 : 2 * t * (‖⟪Q ξ, Ξ ω⟫_ℂ‖ * ‖⟪Φ ω, ξ⟫_ℂ‖) / (2 * t) =
            ‖⟪Q ξ, Ξ ω⟫_ℂ‖ * ‖⟪Φ ω, ξ⟫_ℂ‖ := mul_div_cancel_left₀ _ (by positivity)
        have h2 : (t ^ 2 * ‖⟪Q ξ, Ξ ω⟫_ℂ‖ ^ 2 + ‖⟪Φ ω, ξ⟫_ℂ‖ ^ 2) / (2 * t) =
            (t / 2) * ‖⟪Q ξ, Ξ ω⟫_ℂ‖ ^ 2 + (1 / (2 * t)) * ‖⟪Φ ω, ξ⟫_ℂ‖ ^ 2 := by field_simp
        linarith
      have hI1 : ∫ ω, ‖⟪Q ξ, Ξ ω⟫_ℂ‖ ^ 2 ∂μ ≤ DΞ * ‖Q‖ ^ 2 * ‖ξ‖ ^ 2 := by
        calc ∫ ω, ‖⟪Q ξ, Ξ ω⟫_ℂ‖ ^ 2 ∂μ
            ≤ DΞ * ‖Q ξ‖ ^ 2 := (hΞbound (Q ξ)).2
          _ ≤ DΞ * (‖Q‖ * ‖ξ‖) ^ 2 := by gcongr; exact le_opNorm Q ξ
          _ = DΞ * ‖Q‖ ^ 2 * ‖ξ‖ ^ 2 := by ring
      have hI2 : ∫ ω, ‖⟪Φ ω, ξ⟫_ℂ‖ ^ 2 ∂μ = RCLike.re ⟪TΦ ξ, ξ⟫_ℂ := by
        have heq2 : (fun ω ↦ ‖⟪Φ ω, ξ⟫_ℂ‖ ^ 2) = fun ω ↦ ‖⟪ξ, Φ ω⟫_ℂ‖ ^ 2 :=
          funext fun ω ↦ by rw [norm_inner_symm]
        rw [heq2]; exact inner_biframeOperator_self_eq_integral hΦb ξ
      have hcomb : ‖ξ‖ ^ 2 ≤
          (t / 2) * (DΞ * ‖Q‖ ^ 2 * ‖ξ‖ ^ 2) + (1 / (2 * t)) * RCLike.re ⟪TΦ ξ, ξ⟫_ℂ := by
        calc ‖ξ‖ ^ 2 ≤ ∫ ω, ‖⟪Q ξ, Ξ ω⟫_ℂ * ⟪Φ ω, ξ⟫_ℂ‖ ∂μ := hmod
          _ ≤ ∫ ω, ((t / 2) * ‖⟪Q ξ, Ξ ω⟫_ℂ‖ ^ 2 +
                (1 / (2 * t)) * ‖⟪Φ ω, ξ⟫_ℂ‖ ^ 2) ∂μ :=
              integral_mono (hasBoundedBiframeForm_integrable hbΞΦ (Q ξ) ξ).norm
                ((hint_1.const_mul _).add (hint_2.const_mul _)) hpoint
          _ = (t / 2) * ∫ ω, ‖⟪Q ξ, Ξ ω⟫_ℂ‖ ^ 2 ∂μ +
                (1 / (2 * t)) * ∫ ω, ‖⟪Φ ω, ξ⟫_ℂ‖ ^ 2 ∂μ := by
              rw [integral_add (hint_1.const_mul _) (hint_2.const_mul _),
                integral_const_mul, integral_const_mul]
          _ ≤ (t / 2) * (DΞ * ‖Q‖ ^ 2 * ‖ξ‖ ^ 2) +
                (1 / (2 * t)) * RCLike.re ⟪TΦ ξ, ξ⟫_ℂ := by rw [hI2]; gcongr
      have ht_bound : t * (DΞ * ‖Q‖ ^ 2) ≤ 1 := by
        dsimp only [t]; rw [inv_mul_le_iff₀ (by positivity)]; linarith
      have hhalf : (t / 2) * (DΞ * ‖Q‖ ^ 2 * ‖ξ‖ ^ 2) ≤ (1 / 2) * ‖ξ‖ ^ 2 := by
        have : (t / 2) * (DΞ * ‖Q‖ ^ 2 * ‖ξ‖ ^ 2) =
            ((t * (DΞ * ‖Q‖ ^ 2)) / 2) * ‖ξ‖ ^ 2 := by ring
        rw [this]; gcongr
      have hmul2t := mul_le_mul_of_nonneg_left (show (1 / 2) * ‖ξ‖ ^ 2 ≤
          (1 / (2 * t)) * RCLike.re ⟪TΦ ξ, ξ⟫_ℂ by linarith) (by positivity : 0 ≤ 2 * t)
      have hl : 2 * t * ((1 / 2) * ‖ξ‖ ^ 2) = t * ‖ξ‖ ^ 2 := by ring
      have hr : 2 * t * ((1 / (2 * t)) * RCLike.re ⟪TΦ ξ, ξ⟫_ℂ) = RCLike.re ⟪TΦ ξ, ξ⟫_ℂ := by
        field_simp
      rw [hl, hr] at hmul2t
      exact hmul2t
    exact ⟨hΦ_frame, hbif⟩
  tfae_have 3 → 1 := fun ⟨hΦf, hbif⟩ ↦ ⟨hΦf.isContinuousBessel, hbif⟩
  tfae_finish

end BesselAndFrameCharacterizations

section RieszAndOrbitCharacterizations

variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 3.20 (Part 1)**: When `Ξ : Ω → H` is a Riesz basis with respect to counting measure,
`(Ξ, Φ)` forms a continuous biframe if and only if `Φ ω = (TΞ ∘L Q)⁻¹ (Ξ ω)` for a strictly
positive operator `Q`. -/
theorem rieszBasis_isContinuousBiframe_iff [Countable Ω] [MeasurableSingletonClass Ω]
    {Ξ : Ω → H} (hΞ : IsRieszBasis ℂ Ξ) (Φ : Ω → H) :
    IsContinuousBiframe ℂ (Measure.count : Measure Ω) Ξ Φ ↔
      ∃ (Q : H →L[ℂ] H) (uQ : (H →L[ℂ] H)ˣ),
        IsStrictlyPositive Q ∧
        (uQ : H →L[ℂ] H) = biframeOperator ℂ (Measure.count : Measure Ω) Ξ Ξ ∘L Q ∧
        ∀ ω : Ω, Φ ω = uQ.inv (Ξ ω) := by
  rcases Papers.arxiv_2312_06905.isRieszBasis_def.mp hΞ with ⟨U, e, hU, hΞeq⟩
  let uU : (H →L[ℂ] H)ˣ := hU.unit
  let uU_adj : (H →L[ℂ] H)ˣ := unitAdjoint uU
  let uTΞ : (H →L[ℂ] H)ˣ := uU * uU_adj
  have hTΞ_eq : biframeOperator ℂ (Measure.count : Measure Ω) Ξ Ξ = (uTΞ : H →L[ℂ] H) := by
    rw [biframeOperator_eq_of_eq_hilbertBasis_comp e U U hΞeq hΞeq]; rfl
  constructor
  · intro hbif
    set T := biframeOperator ℂ (Measure.count : Measure Ω) Ξ Φ
    have hT : IsStrictlyPositive T := hbif.isStrictlyPositive_biframeOperator
    let uT : (H →L[ℂ] H)ˣ := hT.isUnit.unit
    let uQ : (H →L[ℂ] H)ˣ := uTΞ * uT⁻¹
    refine ⟨(uT.inv : H →L[ℂ] H), uQ, isStrictlyPositive_inv hT uT rfl,
      by rw [hTΞ_eq]; rfl, fun k ↦ ?_⟩
    have hinv : uQ⁻¹ = uT * (uU_adj⁻¹ * uU⁻¹) := by
      calc uQ⁻¹ = (uTΞ * uT⁻¹)⁻¹ := rfl
        _ = uT * (uU * uU_adj)⁻¹ := mul_inv_rev uTΞ uT⁻¹
        _ = uT * (uU_adj⁻¹ * uU⁻¹) := by rw [mul_inv_rev uU uU_adj]
    have h1 : (uQ.inv : H →L[ℂ] H) (Ξ k) =
        (uT : H →L[ℂ] H) ((uU_adj.inv : H →L[ℂ] H)
          ((uU.inv : H →L[ℂ] H) ((uU : H →L[ℂ] H) (e k)))) := by
      rw [hΞeq k]
      exact DFunLike.congr_fun (congrArg Units.val hinv) ((uU : H →L[ℂ] H) (e k))
    have hcancel : (uU.inv : H →L[ℂ] H) ((uU : H →L[ℂ] H) (e k)) = e k :=
      DFunLike.congr_fun uU.inv_mul (e k)
    have huQ_inv : uQ.inv (Ξ k) = T (uU_adj.inv (e k)) := by rw [h1, hcancel]; rfl
    rw [huQ_inv]
    exact (biframeOperator_hilbertBasis_unitInv_apply e uU_adj rfl hΞeq
      hbif.hasBoundedBiframeForm k).symm
  · rintro ⟨Q, uQ, hQ, huQ, hΦeq⟩
    let uA : (H →L[ℂ] H)ˣ := uQ⁻¹ * uU
    have hΦA : ∀ ω : Ω, Φ ω = (uA : H →L[ℂ] H) (e ω) := fun ω ↦ by rw [hΦeq ω, hΞeq ω]; rfl
    let vQ : (H →L[ℂ] H)ˣ := hQ.isUnit.unit
    have huQ_eq : uQ = uTΞ * vQ := Units.ext (by rw [Units.val_mul, ← hTΞ_eq, huQ]; rfl)
    refine isContinuousBiframe_of_hilbertBasis_comp e U (uA : H →L[ℂ] H) hΞeq hΦA ?_
    have hcomp : (uA : H →L[ℂ] H) ∘L U.adjoint = ((uQ⁻¹ * uTΞ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by
      ext x; rfl
    rw [hcomp, huQ_eq]
    have hinv : (uTΞ * vQ)⁻¹ * uTΞ = vQ⁻¹ := by rw [mul_inv_rev, inv_mul_cancel_right]
    rw [congrArg Units.val hinv]
    exact isStrictlyPositive_inv hQ vQ rfl

/-- **Theorem 3.20 (Part 2)**: If `Ξ : Ω → H` is a Riesz basis and `(Ξ, Φ)` is a continuous
biframe with respect to counting measure, then `Φ` is also a Riesz basis. -/
theorem IsRieszBasis.isRieszBasis_of_isContinuousBiframe [Countable Ω]
    [MeasurableSingletonClass Ω] {Ξ Φ : Ω → H}
    (hΞ : IsRieszBasis ℂ Ξ) (hbif : IsContinuousBiframe ℂ (Measure.count : Measure Ω) Ξ Φ) :
    IsRieszBasis ℂ Φ := by
  obtain ⟨Q, uQ, _, _, hΦeq⟩ := (rieszBasis_isContinuousBiframe_iff hΞ Φ).mp hbif
  rcases Papers.arxiv_2312_06905.isRieszBasis_def.mp hΞ with ⟨U, e, hU, hΞeq⟩
  let uA : (H →L[ℂ] H)ˣ := uQ⁻¹ * hU.unit
  rw [Papers.arxiv_2312_06905.isRieszBasis_def]
  refine ⟨(uA : H →L[ℂ] H), e, uA.isUnit, fun ω ↦ ?_⟩
  rw [hΦeq ω, hΞeq ω]; rfl

/-- **Proposition 3.22 (`p2`)**: For an orthonormal basis `e : HilbertBasis Ω ℂ H`, a family
`Ξ : Ω → H` belongs to the orthonormal biframe orbit `[e]` if and only if `Ξ ω = U (e ω)` for
some strictly positive operator `U : H →L[ℂ] H`. -/
theorem mem_biframeOrthonormalOrbit_iff [Countable Ω] [MeasurableSingletonClass Ω]
    (e : HilbertBasis Ω ℂ H) (Ξ : Ω → H) :
    Ξ ∈ biframeOrthonormalOrbit ℂ e ↔
      ∃ U : H →L[ℂ] H, IsStrictlyPositive U ∧ ∀ ω : Ω, Ξ ω = U (e ω) := by
  rw [mem_biframeOrthonormalOrbit_def]
  constructor
  · intro hbif
    exact ⟨biframeOperator ℂ (Measure.count : Measure Ω) e Ξ,
      hbif.isStrictlyPositive_biframeOperator, fun ω ↦
        (biframeOperator_hilbertBasis_apply e hbif.hasBoundedBiframeForm ω).symm⟩
  · rintro ⟨U, hU, hΞeq⟩
    refine isContinuousBiframe_of_hilbertBasis_comp e 1 U (fun _ ↦ rfl) hΞeq ?_
    rw [adjoint_one]; exact hU

/-- **Proposition 3.23**: The orthonormal biframe orbits `[e]` and `[δ]` of distinct orthonormal
bases are disjoint: if `Ξ ∈ [e]` and `Ξ ∈ [δ]`, then `e ω = δ ω` for every `ω : Ω`. -/
theorem hilbertBasis_eq_of_mem_biframeOrthonormalOrbit [Countable Ω] [MeasurableSingletonClass Ω]
    {e δ : HilbertBasis Ω ℂ H} {Ξ : Ω → H}
    (he : Ξ ∈ biframeOrthonormalOrbit ℂ e) (hδ : Ξ ∈ biframeOrthonormalOrbit ℂ δ) :
    ∀ ω : Ω, e ω = δ ω := by
  obtain ⟨U, hU, hΞU⟩ := (mem_biframeOrthonormalOrbit_iff e Ξ).mp he
  obtain ⟨V, hV, hΞV⟩ := (mem_biframeOrthonormalOrbit_iff δ Ξ).mp hδ
  have hadjU : U.adjoint = U := (nonneg_iff_isPositive.mp hU.nonneg).isSelfAdjoint.adjoint_eq
  have hadjV : V.adjoint = V := (nonneg_iff_isPositive.mp hV.nonneg).isSelfAdjoint.adjoint_eq
  have hsq_eq : U ^ 2 = V ^ 2 := by
    have h1 : biframeOperator ℂ (Measure.count : Measure Ω) Ξ Ξ = U ^ 2 := by
      rw [biframeOperator_eq_of_eq_hilbertBasis_comp e U U hΞU hΞU, hadjU, sq]; rfl
    have h2 : biframeOperator ℂ (Measure.count : Measure Ω) Ξ Ξ = V ^ 2 := by
      rw [biframeOperator_eq_of_eq_hilbertBasis_comp δ V V hΞV hΞV, hadjV, sq]; rfl
    rw [← h1, ← h2]
  have hUV : U = V := by
    rw [← CFC.sqrt_sq U hU.nonneg, ← CFC.sqrt_sq V hV.nonneg, hsq_eq]
  obtain ⟨uU, huU⟩ := hU.isUnit
  intro ω
  have heq : U (e ω) = U (δ ω) := by rw [← hΞU ω, hΞV ω, hUV]
  calc e ω = uU.inv (U (e ω)) := by rw [← huU]; exact (DFunLike.congr_fun uU.inv_mul (e ω)).symm
    _ = uU.inv (U (δ ω)) := by rw [heq]
    _ = δ ω := by rw [← huU]; exact DFunLike.congr_fun uU.inv_mul (δ ω)

end RieszAndOrbitCharacterizations

section BiframeRieszBases

variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 3.25 (`t21`)**: A family `Ξ : Ω → H` is a continuous biframe-Riesz (`b`-Riesz)
basis if and only if there exist an orthonormal basis `e : HilbertBasis Ω ℂ H` and a strictly
positive operator `U : H →L[ℂ] H` such that `Ξ ω = U (e ω)` for all `ω : Ω`. -/
theorem isContinuousBiframeRieszBasis_iff [Countable Ω] [MeasurableSingletonClass Ω]
    (Ξ : Ω → H) :
    IsContinuousBiframeRieszBasis ℂ Ξ ↔
      ∃ (e : HilbertBasis Ω ℂ H) (U : H →L[ℂ] H),
        IsStrictlyPositive U ∧ ∀ ω : Ω, Ξ ω = U (e ω) := by
  rw [isContinuousBiframeRieszBasis_def]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e, (mem_biframeOrthonormalOrbit_iff e Ξ).mp he⟩,
    fun ⟨e, U, hU, hΞeq⟩ ↦ ⟨e, (mem_biframeOrthonormalOrbit_iff e Ξ).mpr ⟨U, hU, hΞeq⟩⟩⟩

/-- **Remark after Theorem 3.25**: Every orthonormal basis `e : HilbertBasis Ω ℂ H` is a
continuous biframe-Riesz basis. -/
theorem HilbertBasis.isContinuousBiframeRieszBasis [Countable Ω] [MeasurableSingletonClass Ω]
    (e : HilbertBasis Ω ℂ H) :
    IsContinuousBiframeRieszBasis ℂ e :=
  (isContinuousBiframeRieszBasis_iff e).mpr ⟨e, 1, isStrictlyPositive_one, fun _ ↦ rfl⟩

/-- **Remark after Theorem 3.25**: Every continuous biframe-Riesz basis is a Riesz basis. -/
theorem IsContinuousBiframeRieszBasis.isRieszBasis [Countable Ω] [MeasurableSingletonClass Ω]
    {Ξ : Ω → H} (h : IsContinuousBiframeRieszBasis ℂ Ξ) :
    IsRieszBasis ℂ Ξ := by
  obtain ⟨e, U, hU, hΞeq⟩ := (isContinuousBiframeRieszBasis_iff Ξ).mp h
  rw [Papers.arxiv_2312_06905.isRieszBasis_def]
  exact ⟨U, e, hU.isUnit, hΞeq⟩

/-- **Proposition 3.27**: If `Ξ = U ∘ e` and `Φ = V ∘ e` lie in the orthonormal biframe orbit
`[e]` and `V ∘L U` is positive, then `(Ξ, Φ)` forms a continuous biframe with respect to
counting measure. -/
theorem isContinuousBiframe_of_mem_biframeOrthonormalOrbit [Countable Ω]
    [MeasurableSingletonClass Ω] (e : HilbertBasis Ω ℂ H) {U V : H →L[ℂ] H} {Ξ Φ : Ω → H}
    (hΞeq : ∀ ω : Ω, Ξ ω = U (e ω)) (hΦeq : ∀ ω : Ω, Φ ω = V (e ω))
    (hΞ : Ξ ∈ biframeOrthonormalOrbit ℂ e) (hΦ : Φ ∈ biframeOrthonormalOrbit ℂ e)
    (hVU : (V ∘L U).IsPositive) :
    IsContinuousBiframe ℂ (Measure.count : Measure Ω) Ξ Φ := by
  obtain ⟨U', hU', hΞU'⟩ := (mem_biframeOrthonormalOrbit_iff e Ξ).mp hΞ
  obtain ⟨V', hV', hΦV'⟩ := (mem_biframeOrthonormalOrbit_iff e Φ).mp hΦ
  have hU_eq : U = U' := by
    rw [← biframeOperator_hilbertBasis_comp_right e U hΞeq,
      ← biframeOperator_hilbertBasis_comp_right e U' hΞU']
  have hV_eq : V = V' := by
    rw [← biframeOperator_hilbertBasis_comp_right e V hΦeq,
      ← biframeOperator_hilbertBasis_comp_right e V' hΦV']
  have hU : IsStrictlyPositive U := hU_eq ▸ hU'
  have hV : IsStrictlyPositive V := hV_eq ▸ hV'
  have hadjU : U.adjoint = U := (nonneg_iff_isPositive.mp hU.nonneg).isSelfAdjoint.adjoint_eq
  refine isContinuousBiframe_of_hilbertBasis_comp e U V hΞeq hΦeq ?_
  rw [hadjU]
  exact IsStrictlyPositive.iff_of_unital.mpr
    ⟨nonneg_iff_isPositive.mpr hVU, hV.isUnit.mul hU.isUnit⟩

/-- **Theorem 3.28**: When `Ξ : Ω → H` is a continuous biframe-Riesz basis, `(Ξ, Φ)` forms a
continuous biframe with respect to counting measure if and only if there exist an orthonormal
basis `e : HilbertBasis Ω ℂ H` and strictly positive operators `U, V : H →L[ℂ] H` such that
`Ξ ω = U (e ω)` and `Φ ω = (V ∘L U⁻¹) (e ω)` for all `ω : Ω`. -/
theorem isContinuousBiframeRieszBasis_pair_iff [Countable Ω] [MeasurableSingletonClass Ω]
    {Ξ : Ω → H} (hΞ : IsContinuousBiframeRieszBasis ℂ Ξ) (Φ : Ω → H) :
    IsContinuousBiframe ℂ (Measure.count : Measure Ω) Ξ Φ ↔
      ∃ (e : HilbertBasis Ω ℂ H) (U V : H →L[ℂ] H) (uU : (H →L[ℂ] H)ˣ),
        IsStrictlyPositive U ∧
        IsStrictlyPositive V ∧
        (uU : H →L[ℂ] H) = U ∧
        (∀ ω : Ω, Ξ ω = U (e ω)) ∧
        (∀ ω : Ω, Φ ω = (V ∘L uU.inv) (e ω)) := by
  constructor
  · intro hbif
    obtain ⟨e, U, hU, hΞeq⟩ := (isContinuousBiframeRieszBasis_iff Ξ).mp hΞ
    let uU : (H →L[ℂ] H)ˣ := hU.isUnit.unit
    set V := biframeOperator ℂ (Measure.count : Measure Ω) Ξ Φ
    have hV : IsStrictlyPositive V := hbif.isStrictlyPositive_biframeOperator
    have hadjU : U.adjoint = U := (nonneg_iff_isPositive.mp hU.nonneg).isSelfAdjoint.adjoint_eq
    refine ⟨e, U, V, uU, hU, hV, rfl, hΞeq, fun k ↦ ?_⟩
    rw [comp_apply]
    exact (biframeOperator_hilbertBasis_unitInv_apply e uU hadjU.symm hΞeq
      hbif.hasBoundedBiframeForm k).symm
  · rintro ⟨e, U, V, uU, hU, hV, huU, hΞeq, hΦeq⟩
    have hadjU : U.adjoint = U := (nonneg_iff_isPositive.mp hU.nonneg).isSelfAdjoint.adjoint_eq
    refine isContinuousBiframe_of_hilbertBasis_comp e U (V ∘L uU.inv) hΞeq hΦeq ?_
    rw [hadjU, ← huU]
    have hcomp : (V ∘L uU.inv) ∘L (uU : H →L[ℂ] H) = V := by
      ext x; simp only [comp_apply]; exact congrArg V (DFunLike.congr_fun uU.inv_mul x)
    rwa [hcomp]

/-- **Corollary 3.29 (`c26`)**: When `Ξ : Ω → H` is a continuous biframe-Riesz basis, `(Ξ, Φ)`
forms a Parseval continuous biframe with respect to counting measure if and only if
`Ξ ω = U (e ω)` and `Φ ω = U⁻¹ (e ω)` for some orthonormal basis `e` and strictly positive
operator `U`. -/
theorem isContinuousBiframeRieszBasis_parseval_iff [Countable Ω] [MeasurableSingletonClass Ω]
    {Ξ : Ω → H} (hΞ : IsContinuousBiframeRieszBasis ℂ Ξ) (Φ : Ω → H) :
    IsParsevalContinuousBiframe ℂ (Measure.count : Measure Ω) Ξ Φ ↔
      ∃ (e : HilbertBasis Ω ℂ H) (U : H →L[ℂ] H) (uU : (H →L[ℂ] H)ˣ),
        IsStrictlyPositive U ∧
        (uU : H →L[ℂ] H) = U ∧
        (∀ ω : Ω, Ξ ω = U (e ω)) ∧
        (∀ ω : Ω, Φ ω = uU.inv (e ω)) := by
  constructor
  · intro hp
    obtain ⟨e, U, V, uU, hU, _, huU, hΞeq, hΦeq⟩ :=
      (isContinuousBiframeRieszBasis_pair_iff hΞ Φ).mp hp.isContinuousBiframe
    have hΞb := isContinuousBessel_of_eq_hilbertBasis_comp e U hΞeq
    have hΦb := isContinuousBessel_of_eq_hilbertBasis_comp e (V ∘L uU.inv) hΦeq
    have hadjU : U.adjoint = U := (nonneg_iff_isPositive.mp hU.nonneg).isSelfAdjoint.adjoint_eq
    have hTopV : biframeOperator ℂ (Measure.count : Measure Ω) Ξ Φ = V := by
      rw [biframeOperator_eq_of_eq_hilbertBasis_comp e U (V ∘L uU.inv) hΞeq hΦeq, hadjU, ← huU]
      ext x; simp only [comp_apply]; exact congrArg V (DFunLike.congr_fun uU.inv_mul x)
    have hV1 : V = 1 := hTopV ▸ (biframeOperator_eq_one_iff_isParseval hΞb hΦb).mpr hp
    refine ⟨e, U, uU, hU, huU, hΞeq, fun ω ↦ ?_⟩
    simp [hΦeq ω, hV1]
  · rintro ⟨e, U, uU, hU, huU, hΞeq, hΦeq⟩
    have hΞb := isContinuousBessel_of_eq_hilbertBasis_comp e U hΞeq
    have hΦb := isContinuousBessel_of_eq_hilbertBasis_comp e (uU.inv : H →L[ℂ] H) hΦeq
    have hadjU : U.adjoint = U := (nonneg_iff_isPositive.mp hU.nonneg).isSelfAdjoint.adjoint_eq
    have hTop1 : biframeOperator ℂ (Measure.count : Measure Ω) Ξ Φ = 1 := by
      rw [biframeOperator_eq_of_eq_hilbertBasis_comp e U (uU.inv : H →L[ℂ] H) hΞeq hΦeq,
        hadjU, ← huU]
      exact uU.inv_mul
    exact (biframeOperator_eq_one_iff_isParseval hΞb hΦb).mp hTop1

/-- **Corollary 3.30 (Part 1)**: The canonical dual `fun ω ↦ TΞ⁻¹ (Ξ ω)` of a continuous
biframe-Riesz basis `Ξ` is again a continuous biframe-Riesz basis. -/
theorem IsContinuousBiframeRieszBasis.canonicalDual_isContinuousBiframeRieszBasis
    [Countable Ω] [MeasurableSingletonClass Ω] {Ξ : Ω → H}
    (hΞ : IsContinuousBiframeRieszBasis ℂ Ξ) (uT : (H →L[ℂ] H)ˣ)
    (huT : (uT : H →L[ℂ] H) = biframeOperator ℂ (Measure.count : Measure Ω) Ξ Ξ) :
    IsContinuousBiframeRieszBasis ℂ (fun ω ↦ uT.inv (Ξ ω)) := by
  obtain ⟨e, U, hU, hΞeq⟩ := (isContinuousBiframeRieszBasis_iff Ξ).mp hΞ
  let uU : (H →L[ℂ] H)ˣ := hU.isUnit.unit
  have hadjU : U.adjoint = U := (nonneg_iff_isPositive.mp hU.nonneg).isSelfAdjoint.adjoint_eq
  have hTop : biframeOperator ℂ (Measure.count : Measure Ω) Ξ Ξ =
      ((uU * uU : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by
    rw [biframeOperator_eq_of_eq_hilbertBasis_comp e U U hΞeq hΞeq, hadjU]; rfl
  have huT_eq : uT = uU * uU := Units.ext (huT.trans hTop)
  have huT_inv : ((uT⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) =
      (uU.inv : H →L[ℂ] H) ∘L (uU.inv : H →L[ℂ] H) := by
    rw [huT_eq, mul_inv_rev]; rfl
  refine (isContinuousBiframeRieszBasis_iff (fun ω ↦ uT.inv (Ξ ω))).mpr
    ⟨e, (uU.inv : H →L[ℂ] H), isStrictlyPositive_inv hU uU rfl, fun ω ↦ ?_⟩
  change ((uT⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) (Ξ ω) = uU.inv (e ω)
  rw [hΞeq ω, huT_inv, comp_apply]
  exact congrArg (uU.inv : H →L[ℂ] H) (DFunLike.congr_fun uU.inv_mul (e ω))

/-- **Corollary 3.30 (Part 2)**: Any dual continuous frame `Φ` of a continuous biframe-Riesz
basis `Ξ` with respect to counting measure is itself a continuous biframe-Riesz basis. -/
theorem IsContinuousBiframeRieszBasis.isContinuousBiframeRieszBasis_of_isDual
    [Countable Ω] [MeasurableSingletonClass Ω] {Ξ Φ : Ω → H}
    (hΞ : IsContinuousBiframeRieszBasis ℂ Ξ)
    (hdual : IsDualContinuousFrame ℂ (Measure.count : Measure Ω) Ξ Φ) :
    IsContinuousBiframeRieszBasis ℂ Φ := by
  obtain ⟨_, hΦb, hop⟩ := isDualContinuousFrame_iff_biframeOperator_eq_one.mp hdual
  obtain ⟨e, U, hU, hΞeq⟩ := (isContinuousBiframeRieszBasis_iff Ξ).mp hΞ
  let uU : (H →L[ℂ] H)ˣ := hU.isUnit.unit
  have hadjU : U.adjoint = U := (nonneg_iff_isPositive.mp hU.nonneg).isSelfAdjoint.adjoint_eq
  set TΦ := biframeOperator ℂ (Measure.count : Measure Ω) e Φ
  have hΦeq : ∀ ω : Ω, Φ ω = TΦ (e ω) := fun ω ↦
    (biframeOperator_hilbertBasis_apply e
      (hasBoundedBiframeForm_of_isContinuousBessel
        (HilbertBasis.isContinuousBessel_count e) hΦb) ω).symm
  have hcomp1 : TΦ ∘L U = 1 := by
    rw [biframeOperator_eq_of_eq_hilbertBasis_comp e U TΦ hΞeq hΦeq, hadjU] at hop
    exact hop
  have hmul : (uU : H →L[ℂ] H) ∘L (uU.inv : H →L[ℂ] H) = 1 := uU.mul_inv
  have hTΦ_eq : TΦ = (uU.inv : H →L[ℂ] H) := by
    calc TΦ = TΦ ∘L 1 := (mul_one TΦ).symm
      _ = TΦ ∘L ((uU : H →L[ℂ] H) ∘L (uU.inv : H →L[ℂ] H)) := by rw [hmul]
      _ = (TΦ ∘L U) ∘L (uU.inv : H →L[ℂ] H) := by rw [← comp_assoc]; rfl
      _ = (uU.inv : H →L[ℂ] H) := by rw [hcomp1]; exact one_mul _
  refine (isContinuousBiframeRieszBasis_iff Φ).mpr
    ⟨e, (uU.inv : H →L[ℂ] H), isStrictlyPositive_inv hU uU rfl, fun ω ↦ ?_⟩
  rw [hΦeq ω, hTΦ_eq]

/-- **Corollary 3.30 (Part 3)**: Any continuous Bessel family `Φ` biorthogonal to a continuous
biframe-Riesz basis `Ξ` is a dual continuous frame of `Ξ` and hence a continuous biframe-Riesz
basis. -/
theorem IsContinuousBiframeRieszBasis.isContinuousBiframeRieszBasis_of_isBiorthogonal
    [Countable Ω] [MeasurableSingletonClass Ω] [DecidableEq Ω] {Ξ Φ : Ω → H}
    (hΞ : IsContinuousBiframeRieszBasis ℂ Ξ)
    (hΦ : IsContinuousBessel ℂ (Measure.count : Measure Ω) Φ)
    (hbio : IsBiorthogonal ℂ Ξ Φ) :
    IsContinuousBiframeRieszBasis ℂ Φ := by
  obtain ⟨e, U, hU, hΞeq⟩ := (isContinuousBiframeRieszBasis_iff Ξ).mp hΞ
  let uU : (H →L[ℂ] H)ˣ := hU.isUnit.unit
  have hadjU : U.adjoint = U := (nonneg_iff_isPositive.mp hU.nonneg).isSelfAdjoint.adjoint_eq
  have hbio' := isBiorthogonal_def.mp hbio
  have hΦeq : ∀ j : Ω, Φ j = uU.inv (e j) := fun j ↦ by
    have hsum : U (Φ j) = ∑' i : Ω, ⟪e i, U (Φ j)⟫_ℂ • e i := by
      have hs := (e.hasSum_repr (U (Φ j))).tsum_eq.symm
      simpa only [HilbertBasis.repr_apply_apply] using hs
    have hsingle : U (Φ j) = e j := by
      rw [hsum, tsum_eq_single j]
      · have hjj : ⟪e j, U (Φ j)⟫_ℂ = 1 := by
          rw [← adjoint_inner_left, hadjU, ← hΞeq j, hbio' j j]; simp
        rw [hjj, one_smul]
      · intro i hij
        have hij0 : ⟪e i, U (Φ j)⟫_ℂ = 0 := by
          rw [← adjoint_inner_left, hadjU, ← hΞeq i, hbio' i j,
            ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        rw [hij0, zero_smul]
    calc Φ j = uU.inv (U (Φ j)) := (DFunLike.congr_fun uU.inv_mul (Φ j)).symm
      _ = uU.inv (e j) := by rw [hsingle]
  have hΞb := isContinuousBessel_of_eq_hilbertBasis_comp e U hΞeq
  have hTop1 : biframeOperator ℂ (Measure.count : Measure Ω) Ξ Φ = 1 := by
    rw [biframeOperator_eq_of_eq_hilbertBasis_comp e U (uU.inv : H →L[ℂ] H) hΞeq hΦeq, hadjU]
    exact uU.inv_mul
  exact hΞ.isContinuousBiframeRieszBasis_of_isDual
    (isDualContinuousFrame_iff_biframeOperator_eq_one.mpr ⟨hΞb, hΦ, hTop1⟩)

end BiframeRieszBases

end Papers.arxiv_2312_06905
