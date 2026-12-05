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

public import «Papers».arxiv_2310_05992.ControlledFrames

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# V-Gramian Operators, Parseval Controlled Frames, Trace Identities, and Duality

Formalization of Definition 2.13, Lemma 2.15, Theorems 2.14, 2.16, 2.20, 2.25, Propositions 2.18,
2.19, 2.21, 2.22, 2.26, Corollary 2.17, Remark 2.23, and Example 2.24 from Massit, Rossafi, and
Park (*Controlled finite continuous frames*, `arXiv:2310.05992v1`).

## Main declarations

- `Papers.«arxiv-2310.05992».controlledGramOp`,
  `Papers.«arxiv-2310.05992».controlledGramKernel`,
  `Papers.«arxiv-2310.05992».isUnitary_iff_controlledGramKernel_eq` (Def. 2.13 & Thm. 2.14):
  `V`-Gramian operator and unitary invariance of the `V`-Gramian kernel.
- `Papers.«arxiv-2310.05992».integral_norm_comp_sq_eq_of_isParseval` (Lem. 2.15):
  invariance of `∫ ‖K (G ς)‖ ^ 2 ∂μ` across continuous Parseval frames `G`.
- `Papers.«arxiv-2310.05992».isParsevalControlledFrame_iff_isParsevalContinuousFrame_cfcSqrt`,
  `Papers.«arxiv-2310.05992».integral_norm_cfcSqrt_sub_sq_eq`,
  `Papers.«arxiv-2310.05992».le_integral_norm_cfcSqrt_sub_sq`,
  `Papers.«arxiv-2310.05992».integral_norm_cfcSqrt_sub_sq_eq_iff` (Thm. 2.16 & Cor. 2.17,
  repaired): closest Parseval `V`-controlled continuous frame approximation.
- `Papers.«arxiv-2310.05992».integral_inner_controlled_self_eq_trace`,
  `Papers.«arxiv-2310.05992».integral_inner_controlled_self_eq_finrank` (Prop. 2.18, repaired):
  trace identity `∫ ⟪F ς, V (F ς)⟫_𝕜 ∂μ = Tr(S_{VF}) = finrank 𝕜 H` (in the Parseval case).
- `Papers.«arxiv-2310.05992».isControlledFrame_orthProj_comp`,
  `Papers.«arxiv-2310.05992».isParsevalControlledFrame_orthProj_comp` (Prop. 2.19):
  preservation of `V`-controlled frames under commuting orthogonal projections.
- `Papers.«arxiv-2310.05992».controlledOp_eq_smul_inv_of_isTightControlledFrame` (Thm. 2.20):
  characterization `V = α • S_F⁻¹` for `α`-tight `V`-controlled frames.
- `Papers.«arxiv-2310.05992».trace_controlledFrameOp_le` (Prop. 2.21):
  trace bound `Re Tr(S_{VF}) ≤ Re Tr(V) * ∫ ‖F ς‖ ^ 2 ∂μ` for positive `V`.
- `Papers.«arxiv-2310.05992».trace_eq_integral_inner_controlled` (Prop. 2.22):
  operator trace representation `Tr(G) = ∫ ⟪F ς, G (V (F ς))⟫_𝕜 ∂μ` via a Parseval
  `V`-controlled frame.
- `Papers.«arxiv-2310.05992».isParsevalControlledFrame_smul_inv_of_isTight` (Rem. 2.23),
  `Papers.«arxiv-2310.05992».example_equivalence_const_frame` (Ex. 2.24),
  `Papers.«arxiv-2310.05992».exists_dual_and_equivalent_of_isControlledFrame` (Thm. 2.25),
  `Papers.«arxiv-2310.05992».isParsevalControlledFrame_of_isDual_of_equivalent` (Prop. 2.26):
  scaling to Parseval controlled frames, equivalence examples, and dual-frame characterization.

## Source correspondence

From `main.tex` (`arXiv:2310.05992v1`):

- Definition 2.13 & Theorem 2.14 (lines 375–421): `controlledGramOp`, `controlledGramKernel`,
  `isUnitary_iff_controlledGramKernel_eq`.
- Lemma 2.15 (`\label{l.12}`, lines 429–433): `integral_norm_comp_sq_eq_of_isParseval`.
- Theorem 2.16 (`\label{t}`, lines 436–460) & Corollary 2.17 (lines 462–480):
  `integral_norm_cfcSqrt_sub_sq_eq`, `le_integral_norm_cfcSqrt_sub_sq`,
  `integral_norm_cfcSqrt_sub_sq_eq_iff`.
- Proposition 2.18 (lines 483–502): `integral_inner_controlled_self_eq_trace`,
  `integral_inner_controlled_self_eq_finrank`.
- Proposition 2.19 (lines 509–538): `isControlledFrame_orthProj_comp`,
  `isParsevalControlledFrame_orthProj_comp`.
- Theorem 2.20 (lines 543–550): `controlledOp_eq_smul_inv_of_isTightControlledFrame`.
- Proposition 2.21 (lines 565–578): `trace_controlledFrameOp_le`.
- Proposition 2.22 (lines 580–596): `trace_eq_integral_inner_controlled`.
- Remark 2.23, Example 2.24, Theorem 2.25, Proposition 2.26 (lines 598–660):
  `isParsevalControlledFrame_smul_inv_of_isTight`, `example_equivalence_const_frame`,
  `exists_dual_and_equivalent_of_isControlledFrame`,
  `isParsevalControlledFrame_of_isDual_of_equivalent`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2310_05992

section Gramian

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace A]

variable (𝕜) in
/-- **Definition 2.13 (`arXiv:2310.05992v1`)**: the **`V`-Gramian operator**
`G_{VF} := T_F^* ∘ T_{VF}` acting on the direct-integral `L²` space of `(A, μ)`. -/
noncomputable def controlledGramOp (μ : Measure A) (V : H →L[𝕜] H) (F : A → H) :
    FiberDirectIntegralL2 (isMeasurableFiberSeq_const_field (𝕜 := 𝕜) (A := A)) μ →L[𝕜]
      FiberDirectIntegralL2 (isMeasurableFiberSeq_const_field (𝕜 := 𝕜) (A := A)) μ :=
  (contGAnalysisCLM isMeasurableFiberSeq_const_field μ (scalarGFamily 𝕜 F)).comp
    (contGSynthesisCLM isMeasurableFiberSeq_const_field μ
      (scalarGFamily 𝕜 fun ς ↦ V (F ς)))

variable (𝕜) in
/-- **Definition 2.13 (`arXiv:2310.05992v1`)**: the **`V`-Gramian kernel**
`G_{VF}(α, β) = ⟪V (F β), F α⟫_𝕜`. -/
def controlledGramKernel (V : H →L[𝕜] H) (F : A → H) (α β : A) : 𝕜 :=
  ⟪V (F β), F α⟫_𝕜

omit [CompleteSpace H] [MeasurableSpace A] in
variable (𝕜) in
/-- Definitional equation for `controlledGramKernel`. -/
theorem controlledGramKernel_def (V : H →L[𝕜] H) (F : A → H) (α β : A) :
    controlledGramKernel 𝕜 V F α β = ⟪V (F β), F α⟫_𝕜 := rfl

/-- **Theorem 2.14 (`arXiv:2310.05992v1`)**: in a finite-dimensional Hilbert space, if `F` is a
weakly measurable continuous Bessel family and a `V`-controlled continuous frame and `T : H →L[𝕜] H`
commutes with `V`, then `T` is unitary (`T ∈ unitary (H →L[𝕜] H)`) if and only if the `V`-Gramian
kernel of `T ∘ F` equals that of `F`. -/
theorem isUnitary_iff_controlledGramKernel_eq [FiniteDimensional 𝕜 H]
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hctrl : IsControlledFrame 𝕜 μ V F) {T : H →L[𝕜] H} (hTV : Commute T V) :
    T ∈ unitary (H →L[𝕜] H) ↔
      controlledGramKernel 𝕜 V (fun ς ↦ T (F ς)) = controlledGramKernel 𝕜 V F := by
  have hF : IsContinuousFrame 𝕜 μ F :=
    isContinuousFrame_of_isControlledFrame hmeas hbess hctrl
  have hS_sp : IsStrictlyPositive (contFrameOp 𝕜 μ F) :=
    (isContinuousFrame_iff_isStrictlyPositive_contFrameOp hmeas).mp hF
  have hS_inj : Function.Injective (contFrameOp 𝕜 μ F) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hS_sp.isUnit).1
  have horth_zero : ∀ y : H, (∀ α : A, ⟪y, F α⟫_𝕜 = 0) → y = 0 := by
    intro y hy
    have hinner : ⟪contFrameOp 𝕜 μ F y, y⟫_𝕜 = 0 := by
      rw [inner_contFrameOp_left hmeas hbess y y]
      simp [hy]
    have hsqrt : CFC.sqrt (contFrameOp 𝕜 μ F) y = 0 := by
      apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
      rw [← inner_apply_eq_inner_cfcSqrt (𝕜 := 𝕜) (contFrameOp_nonneg μ F), ← inner_conj_symm,
        hinner, map_zero]
    have hSy : contFrameOp 𝕜 μ F y = 0 := by
      have := congr_arg (fun w : H ↦ CFC.sqrt (contFrameOp 𝕜 μ F) w) hsqrt
      rw [← ContinuousLinearMap.comp_apply, cfcSqrt_comp_cfcSqrt (contFrameOp_nonneg μ F),
        map_zero] at this
      exact this
    exact hS_inj (hSy.trans (map_zero _).symm)
  refine ⟨fun hT ↦ ?_, fun hker ↦ ?_⟩
  · ext α β
    simp only [controlledGramKernel_def]
    have hTV' : V (T (F β)) = T (V (F β)) :=
      (DFunLike.congr_fun hTV.eq (F β)).symm
    rw [hTV', ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
      ← mul_def, ← ContinuousLinearMap.star_eq_adjoint, hT.1, one_apply_eq_self]
  · have hstep1 : ∀ β : A, ((T.adjoint * T - 1) * V) (F β) = 0 := by
      intro β
      apply horth_zero
      intro α
      have hαβ := congr_fun (congr_fun hker α) β
      simp only [controlledGramKernel_def] at hαβ
      have hTV' : V (T (F β)) = T (V (F β)) :=
        (DFunLike.congr_fun hTV.eq (F β)).symm
      rw [hTV', ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
        ← mul_def] at hαβ
      rw [sub_mul, sub_apply, one_mul, mul_apply_eq_comp, inner_sub_left, hαβ, sub_self]
    have hstep2 : ((T.adjoint * T - 1) * V).adjoint = 0 := by
      ext z
      rw [zero_apply]
      apply horth_zero
      intro β
      rw [ContinuousLinearMap.adjoint_inner_left, hstep1 β, inner_zero_right]
    have hstep3 : (T.adjoint * T - 1) * V = 0 := by
      have := congr_arg ContinuousLinearMap.adjoint hstep2
      simpa using this
    obtain ⟨uV, huV⟩ := hctrl.isUnit
    have hTT1 : T.adjoint * T = 1 := by
      have hmul : ((T.adjoint * T - 1) * (uV : H →L[𝕜] H)) *
          ((uV⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) = 0 := by
        rw [huV, hstep3, zero_mul]
      rw [mul_assoc, uV.mul_inv, mul_one, sub_eq_zero] at hmul
      exact hmul
    have hTT2 : T * T.adjoint = 1 := by
      have hinj : Function.Injective T.toLinearMap := by
        intro x y hxy
        have h1 := congr_arg T.adjoint hxy
        change (T.adjoint * T) x = (T.adjoint * T) y at h1
        rw [hTT1, one_apply_eq_self, one_apply_eq_self] at h1
        exact h1
      have hsurj : Function.Surjective T.toLinearMap :=
        LinearMap.injective_iff_surjective.mp hinj
      ext x
      obtain ⟨y, hy⟩ := hsurj x
      change T (T.adjoint x) = x
      rw [← hy]
      have h1 : (T.adjoint * T) y = y := by rw [hTT1, one_apply_eq_self]
      change T ((T.adjoint * T) y) = T y
      rw [h1]
    exact ⟨hTT1, hTT2⟩

end Gramian

/-! ### Closest Parseval Controlled Frame and Trace Identities -/

section ParsevalAndTrace

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace A]

/-- **Lemma 2.15 (`arXiv:2310.05992v1`)**: in a finite-dimensional Hilbert space, if `G` and `L`
are weakly measurable continuous Parseval frames and `K : H →L[𝕜] H`, then
`∫ ς, ‖K (G ς)‖ ^ 2 ∂μ = ∫ ς, ‖K (L ς)‖ ^ 2 ∂μ`. -/
theorem integral_norm_comp_sq_eq_of_isParseval [FiniteDimensional 𝕜 H]
    {μ : Measure A} {G L : A → H}
    (hG_meas : IsWeaklyMeasurableFamily 𝕜 μ G) (hG : IsParsevalContinuousFrame 𝕜 μ G)
    (hL_meas : IsWeaklyMeasurableFamily 𝕜 μ L) (hL : IsParsevalContinuousFrame 𝕜 μ L)
    (K : H →L[𝕜] H) :
    (∫ ς : A, ‖K (G ς)‖ ^ 2 ∂μ) = ∫ ς : A, ‖K (L ς)‖ ^ 2 ∂μ := by
  let b := stdOrthonormalBasis 𝕜 H
  have hformula : ∀ {F : A → H}, IsWeaklyMeasurableFamily 𝕜 μ F →
      IsParsevalContinuousFrame 𝕜 μ F →
      (∫ ς : A, ‖K (F ς)‖ ^ 2 ∂μ) = ∑ i, ‖K.adjoint (b i)‖ ^ 2 := by
    intro F hF_meas hF
    have hpt : ∀ ς : A, ‖K (F ς)‖ ^ 2 = ∑ i, ‖⟪F ς, K.adjoint (b i)⟫_𝕜‖ ^ 2 := fun ς ↦ by
      rw [← b.sum_sq_norm_inner_right (K (F ς))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_inner_symm, ContinuousLinearMap.adjoint_inner_right]
    have hint : ∀ i, Integrable (fun ς : A ↦ ‖⟪F ς, K.adjoint (b i)⟫_𝕜‖ ^ 2) μ := fun i ↦
      (hF.2.2 (K.adjoint (b i))).1
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlo := (hF.2.2 (K.adjoint (b i))).2.1
    have hhi := (hF.2.2 (K.adjoint (b i))).2.2
    rw [one_mul] at hlo hhi
    exact le_antisymm hhi hlo
  rw [hformula hG_meas hG, hformula hL_meas hL]

/-- A weakly measurable Bessel family `G` is a Parseval `V`-controlled frame (for `V ∈ GL⁺(H)`)
if and only if `ς ↦ CFC.sqrt V (G ς)` is a continuous Parseval frame. -/
theorem isParsevalControlledFrame_iff_isParsevalContinuousFrame_cfcSqrt
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {μ : Measure A} {V : H →L[𝕜] H} (hV : IsStrictlyPositive V) {G : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ G) (hbess : IsContinuousBessel 𝕜 μ G)
    (hsa : IsSelfAdjoint (controlledFrameOp 𝕜 μ V G)) :
    IsParsevalControlledFrame 𝕜 μ V G ↔
      IsParsevalContinuousFrame 𝕜 μ (fun ς ↦ CFC.sqrt V (G ς)) := by
  obtain ⟨B, hB⟩ := hbess
  have hcomm : Commute V (contFrameOp 𝕜 μ G) := by
    have hadj : (controlledFrameOp 𝕜 μ V G).adjoint = controlledFrameOp 𝕜 μ V G := hsa.adjoint_eq
    rw [controlledFrameOp_def, ← mul_def, ← ContinuousLinearMap.star_eq_adjoint, star_mul,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      adjoint_contFrameOp, hV.nonneg.isSelfAdjoint.adjoint_eq] at hadj
    exact hadj.symm
  have hcomm_sqrt : Commute (CFC.sqrt V) (contFrameOp 𝕜 μ G) := by
    rw [CFC.sqrt_eq_cfc]
    exact Commute.cfc_nnreal hcomm NNReal.sqrt
  have hbess' : IsContinuousBessel 𝕜 μ (fun ς ↦ CFC.sqrt V (G ς)) := by
    refine ⟨B * ‖CFC.sqrt V‖ ^ 2, mul_nonneg hB.1 (sq_nonneg _), fun h ↦ ?_⟩
    have heq : (fun ς ↦ ‖⟪CFC.sqrt V (G ς), h⟫_𝕜‖ ^ 2) =
        fun ς ↦ ‖⟪G ς, CFC.sqrt V h⟫_𝕜‖ ^ 2 := by
      ext ς
      conv_rhs => rw [← adjoint_cfcSqrt V, ContinuousLinearMap.adjoint_inner_right]
    rw [heq]
    refine ⟨(hB.2 (CFC.sqrt V h)).1, (hB.2 (CFC.sqrt V h)).2.trans ?_⟩
    have hnorm : ‖CFC.sqrt V h‖ ^ 2 ≤ ‖CFC.sqrt V‖ ^ 2 * ‖h‖ ^ 2 := by
      calc ‖CFC.sqrt V h‖ ^ 2 ≤ (‖CFC.sqrt V‖ * ‖h‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((CFC.sqrt V).le_opNorm h) 2
        _ = ‖CFC.sqrt V‖ ^ 2 * ‖h‖ ^ 2 := mul_pow _ _ 2
    calc B * ‖CFC.sqrt V h‖ ^ 2 ≤ B * (‖CFC.sqrt V‖ ^ 2 * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm hB.1
      _ = B * ‖CFC.sqrt V‖ ^ 2 * ‖h‖ ^ 2 := by ring
  have hint_eq : ∀ f : H,
      (∫ ς : A, ⟪f, G ς⟫_𝕜 * ⟪V (G ς), f⟫_𝕜 ∂μ) =
        ((∫ ς : A, ‖⟪CFC.sqrt V (G ς), f⟫_𝕜‖ ^ 2 ∂μ : ℝ) : 𝕜) := fun f ↦ by
    have h1 : (∫ ς : A, ⟪f, G ς⟫_𝕜 * ⟪V (G ς), f⟫_𝕜 ∂μ) =
        ⟪controlledFrameOp 𝕜 μ V G f, f⟫_𝕜 :=
      (inner_controlledFrameOp_left V hmeas ⟨B, hB⟩ f f).symm
    have h2 : ⟪controlledFrameOp 𝕜 μ V G f, f⟫_𝕜 =
        ⟪contFrameOp 𝕜 μ (fun ς ↦ CFC.sqrt V (G ς)) f, f⟫_𝕜 := by
      rw [controlledFrameOp_def, contFrameOp_comp_op hmeas ⟨B, hB⟩ (CFC.sqrt V),
        adjoint_cfcSqrt, ← ContinuousLinearMap.comp_assoc, ← mul_def (CFC.sqrt V),
        ← mul_def (CFC.sqrt V * contFrameOp 𝕜 μ G), hcomm_sqrt.eq, mul_assoc,
        mul_def (CFC.sqrt V), cfcSqrt_comp_cfcSqrt hV.nonneg, ← hcomm.eq, mul_def]
    have h3 : ⟪contFrameOp 𝕜 μ (fun ς ↦ CFC.sqrt V (G ς)) f, f⟫_𝕜 =
        ((∫ ς : A, ‖⟪CFC.sqrt V (G ς), f⟫_𝕜‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
      apply RCLike.ext
      · rw [RCLike.ofReal_re]
        exact re_inner_contFrameOp_self (hmeas.comp_op (CFC.sqrt V)) hbess' f
      · rw [RCLike.ofReal_im]
        exact RCLike.conj_eq_iff_im.mp
          (by rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, adjoint_contFrameOp])
    rw [h1, h2, h3]
  rw [isParsevalControlledFrame_iff, isControlledFrameWithBounds_iff,
    isParsevalContinuousFrame_iff, isContinuousFrameWithBounds_iff]
  simp only [hV.isUnit, zero_lt_one, le_rfl, true_and, one_mul,
    integrable_inner_mul_inner_controlled V hmeas ⟨B, hB⟩, hint_eq, RCLike.ofReal_im,
    RCLike.ofReal_re]
  refine ⟨fun h f ↦ ⟨(hbess'.choose_spec.2 f).1, (h f).1, (h f).2⟩,
    fun h f ↦ ⟨(h f).2.1, (h f).2.2⟩⟩

/-- **Theorem 2.16 (`arXiv:2310.05992v1`, repaired)**: for `V ∈ GL⁺(H)`, a weakly measurable
continuous frame `F`, and a weakly measurable Parseval `V`-controlled frame `G` with self-adjoint
`S_{VG}` on a finite-dimensional Hilbert space `H`, setting `F' ς = CFC.sqrt V (F ς)`,
`G' ς = CFC.sqrt V (G ς)`, and `S' = contFrameOp 𝕜 μ F'`:
`∫ ς, ‖CFC.sqrt V (G ς - F ς)‖ ^ 2 ∂μ = ∫ ς, ‖invSqrt S' (F' ς) - F' ς‖ ^ 2 ∂μ +`
`∫ ς, ‖posOpRpow S' (1 / 4) (G' ς) - posOpRpow S' (-1 / 4) (F' ς)‖ ^ 2 ∂μ`. -/
theorem integral_norm_cfcSqrt_sub_sq_eq [FiniteDimensional 𝕜 H]
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {μ : Measure A} {V : H →L[𝕜] H} (hV : IsStrictlyPositive V) {F G : A → H}
    (hF_meas : IsWeaklyMeasurableFamily 𝕜 μ F) (hF : IsContinuousFrame 𝕜 μ F)
    (hG_meas : IsWeaklyMeasurableFamily 𝕜 μ G) (hG_bess : IsContinuousBessel 𝕜 μ G)
    (hsa : IsSelfAdjoint (controlledFrameOp 𝕜 μ V G))
    (hG : IsParsevalControlledFrame 𝕜 μ V G) :
    let F' : A → H := fun ς ↦ CFC.sqrt V (F ς)
    let G' : A → H := fun ς ↦ CFC.sqrt V (G ς)
    let S' : H →L[𝕜] H := contFrameOp 𝕜 μ F'
    (∫ ς : A, ‖CFC.sqrt V (G ς - F ς)‖ ^ 2 ∂μ) =
      (∫ ς : A, ‖invSqrt S' (F' ς) - F' ς‖ ^ 2 ∂μ) +
        ∫ ς : A, ‖posOpRpow S' (1 / 4) (G' ς) - posOpRpow S' (-1 / 4) (F' ς)‖ ^ 2 ∂μ := by
  intro F' G' S'
  obtain ⟨aF, bF, habF⟩ := hF
  have hbF_nn : 0 ≤ bF := (habF.1.trans_le habF.2.1).le
  have hF_bess : IsContinuousBessel 𝕜 μ F := ⟨bF, hbF_nn, fun f ↦
    ⟨(habF.2.2 f).1, (habF.2.2 f).2.2⟩⟩
  have hG'_pars : IsParsevalContinuousFrame 𝕜 μ G' :=
    (isParsevalControlledFrame_iff_isParsevalContinuousFrame_cfcSqrt hV hG_meas hG_bess hsa).mp hG
  have hG'_bess : IsContinuousBessel 𝕜 μ G' :=
    ⟨1, zero_le_one, fun f ↦ ⟨(hG'_pars.2.2 f).1, (hG'_pars.2.2 f).2.2⟩⟩
  have hF'_bess : IsContinuousBessel 𝕜 μ F' := by
    refine ⟨bF * ‖CFC.sqrt V‖ ^ 2, mul_nonneg hbF_nn (sq_nonneg _), fun f ↦ ?_⟩
    have heq : (fun ς ↦ ‖⟪F' ς, f⟫_𝕜‖ ^ 2) = fun ς ↦ ‖⟪F ς, CFC.sqrt V f⟫_𝕜‖ ^ 2 := by
      ext ς
      conv_rhs => rw [← adjoint_cfcSqrt V, ContinuousLinearMap.adjoint_inner_right]
    rw [heq]
    refine ⟨(habF.2.2 (CFC.sqrt V f)).1, (habF.2.2 (CFC.sqrt V f)).2.2.trans ?_⟩
    have hnorm : ‖CFC.sqrt V f‖ ^ 2 ≤ ‖CFC.sqrt V‖ ^ 2 * ‖f‖ ^ 2 := by
      calc ‖CFC.sqrt V f‖ ^ 2 ≤ (‖CFC.sqrt V‖ * ‖f‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((CFC.sqrt V).le_opNorm f) 2
        _ = ‖CFC.sqrt V‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
    calc bF * ‖CFC.sqrt V f‖ ^ 2 ≤ bF * (‖CFC.sqrt V‖ ^ 2 * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm hbF_nn
      _ = bF * ‖CFC.sqrt V‖ ^ 2 * ‖f‖ ^ 2 := by ring
  have hS'_sp : IsStrictlyPositive S' := by
    have hS_sp := (isContinuousFrame_iff_isStrictlyPositive_contFrameOp hF_meas).mp ⟨aF, bF, habF⟩
    have hS'_eq : S' = CFC.sqrt V * (contFrameOp 𝕜 μ F * CFC.sqrt V) := by
      dsimp [S', F']
      rw [contFrameOp_comp_op hF_meas hF_bess (CFC.sqrt V), adjoint_cfcSqrt, mul_def, mul_def]
    rw [hS'_eq]
    have hunit : IsUnit (CFC.sqrt V * (contFrameOp 𝕜 μ F * CFC.sqrt V)) :=
      (isUnit_cfcSqrt hV).mul (hS_sp.isUnit.mul (isUnit_cfcSqrt hV))
    exact IsStrictlyPositive.iff_of_unital.mpr
      ⟨(ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_cfcSqrt V)).conjugate_nonneg
        hS_sp.nonneg, hunit⟩
  let L' : A → H := fun ς ↦ invSqrt S' (F' ς)
  have hL'_pars : IsParsevalContinuousFrame 𝕜 μ L' := by
    have hSL' : contFrameOp 𝕜 μ L' = 1 := by
      dsimp [L']
      rw [contFrameOp_comp_op (hF_meas.comp_op _) hF'_bess (invSqrt S'), adjoint_invSqrt,
        invSqrt_comp_self_comp_invSqrt hS'_sp]
    have hL'_bess : IsContinuousBessel 𝕜 μ L' := by
      obtain ⟨B', hB'⟩ := hF'_bess
      refine ⟨B' * ‖invSqrt S'‖ ^ 2, mul_nonneg hB'.1 (sq_nonneg _), fun f ↦ ?_⟩
      have heq : (fun ς ↦ ‖⟪L' ς, f⟫_𝕜‖ ^ 2) = fun ς ↦ ‖⟪F' ς, invSqrt S' f⟫_𝕜‖ ^ 2 := by
        ext ς; dsimp [L']
        conv_rhs => rw [← adjoint_invSqrt S', ContinuousLinearMap.adjoint_inner_right]
      rw [heq]
      refine ⟨(hB'.2 (invSqrt S' f)).1, (hB'.2 (invSqrt S' f)).2.trans ?_⟩
      have hnorm : ‖invSqrt S' f‖ ^ 2 ≤ ‖invSqrt S'‖ ^ 2 * ‖f‖ ^ 2 := by
        calc ‖invSqrt S' f‖ ^ 2 ≤ (‖invSqrt S'‖ * ‖f‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((invSqrt S').le_opNorm f) 2
          _ = ‖invSqrt S'‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
      calc B' * ‖invSqrt S' f‖ ^ 2 ≤ B' * (‖invSqrt S'‖ ^ 2 * ‖f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm hB'.1
        _ = B' * ‖invSqrt S'‖ ^ 2 * ‖f‖ ^ 2 := by ring
    refine ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩
    have hint := (hL'_bess.choose_spec.2 f).1
    have heq : (∫ ς, ‖⟪L' ς, f⟫_𝕜‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
      rw [← re_inner_contFrameOp_self ((hF_meas.comp_op _).comp_op _) hL'_bess f, hSL',
        one_apply_eq_self, inner_self_eq_norm_sq]
    rw [one_mul, heq]
    exact ⟨hint, le_rfl, le_rfl⟩
  -- Key Lemma 2.15 equalities:
  have hlem1 : (∫ ς : A, ‖G' ς‖ ^ 2 ∂μ) = ∫ ς : A, ‖L' ς‖ ^ 2 ∂μ := by
    have h1 := integral_norm_comp_sq_eq_of_isParseval (hG_meas.comp_op _) hG'_pars
      ((hF_meas.comp_op _).comp_op _) hL'_pars (1 : H →L[𝕜] H)
    simpa only [one_apply_eq_self] using h1
  have hlem2 : (∫ ς : A, ‖posOpRpow S' (1 / 4) (G' ς)‖ ^ 2 ∂μ) =
      ∫ ς : A, ‖posOpRpow S' (-1 / 4) (F' ς)‖ ^ 2 ∂μ := by
    have h1 := integral_norm_comp_sq_eq_of_isParseval (hG_meas.comp_op _) hG'_pars
      ((hF_meas.comp_op _).comp_op _) hL'_pars (posOpRpow S' (1 / 4))
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
    dsimp [L']
    have hinv_eq : invSqrt S' = posOpRpow S' (-1 / 2) := by
      rw [invSqrt_def, posOpRpow_def]
      have hspec : ∀ t ∈ spectrum ℝ S', 0 < t :=
        (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos S'
          hS'_sp.nonneg.isSelfAdjoint).mp hS'_sp
      refine cfc_congr fun t ht ↦ ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hspec t ht).le]
      norm_num
    rw [hinv_eq, ← ContinuousLinearMap.comp_apply, ← mul_def, posOpRpow_mul_posOpRpow hS'_sp]
    congr 3
    norm_num
  -- Expand norm squared using `‖x - y‖^2 = ‖x‖^2 - 2 Re ⟪x, y⟫ + ‖y‖^2` and compare integrals:
  have hint_G' : Integrable (fun ς : A ↦ ‖G' ς‖ ^ 2) μ :=
    (integrable_norm_comp_sq_of_isContinuousBessel (1 : H →L[𝕜] H)
      (hG_meas.comp_op _) hG'_bess.choose_spec).1.congr
      (Eventually.of_forall fun _ ↦ by dsimp [G']; simp)
  have hint_F' : Integrable (fun ς : A ↦ ‖F' ς‖ ^ 2) μ :=
    (integrable_norm_comp_sq_of_isContinuousBessel (1 : H →L[𝕜] H)
      (hF_meas.comp_op _) hF'_bess.choose_spec).1.congr
      (Eventually.of_forall fun _ ↦ by dsimp [F']; simp)
  have hint_L' : Integrable (fun ς : A ↦ ‖L' ς‖ ^ 2) μ :=
    (integrable_norm_comp_sq_of_isContinuousBessel (invSqrt S')
      (hF_meas.comp_op _) hF'_bess.choose_spec).1
  have hint_S14G' : Integrable (fun ς : A ↦ ‖posOpRpow S' (1 / 4) (G' ς)‖ ^ 2) μ :=
    (integrable_norm_comp_sq_of_isContinuousBessel (posOpRpow S' (1 / 4))
      (hG_meas.comp_op _) hG'_bess.choose_spec).1
  have hint_Sm14F' : Integrable (fun ς : A ↦ ‖posOpRpow S' (-1 / 4) (F' ς)‖ ^ 2) μ :=
    (integrable_norm_comp_sq_of_isContinuousBessel (posOpRpow S' (-1 / 4))
      (hF_meas.comp_op _) hF'_bess.choose_spec).1
  -- Helper for integrability of `ς ↦ RCLike.re ⟪u ς, v ς⟫_𝕜` from square-integrability
  have hint_re_inner : ∀ {u v : A → H},
      IsWeaklyMeasurableFamily 𝕜 μ u → IsWeaklyMeasurableFamily 𝕜 μ v →
      Integrable (fun ς : A ↦ ‖u ς‖ ^ 2) μ → Integrable (fun ς : A ↦ ‖v ς‖ ^ 2) μ →
      Integrable (fun ς : A ↦ RCLike.re ⟪u ς, v ς⟫_𝕜) μ := by
    intro u v hu hv hiu hiv
    let b := stdOrthonormalBasis 𝕜 H
    have hm : AEStronglyMeasurable (fun ς : A ↦ RCLike.re ⟪u ς, v ς⟫_𝕜) μ := by
      have heq : (fun ς : A ↦ RCLike.re ⟪u ς, v ς⟫_𝕜) =
          fun ς ↦ RCLike.re (∑ i, ⟪u ς, b i⟫_𝕜 * starRingEnd 𝕜 ⟪v ς, b i⟫_𝕜) := by
        ext ς
        congr 1
        rw [← b.sum_inner_mul_inner (u ς) (v ς)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        exact (inner_conj_symm (𝕜 := 𝕜) (b i) (v ς)).symm
      rw [heq]
      exact RCLike.continuous_re.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (hu (b i)).mul (continuous_star.comp_aestronglyMeasurable (hv (b i))))
    refine ((hiu.add hiv).const_mul (1 / 2 : ℝ)).mono' hm (Eventually.of_forall fun ς ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have habs : |RCLike.re ⟪u ς, v ς⟫_𝕜| ≤ ‖u ς‖ * ‖v ς‖ :=
      (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    linarith [sq_nonneg (‖u ς‖ - ‖v ς‖)]
  have hint_GF : Integrable (fun ς : A ↦ RCLike.re ⟪G' ς, F' ς⟫_𝕜) μ :=
    hint_re_inner (hG_meas.comp_op _) (hF_meas.comp_op _) hint_G' hint_F'
  have hint_LF : Integrable (fun ς : A ↦ RCLike.re ⟪L' ς, F' ς⟫_𝕜) μ :=
    hint_re_inner ((hF_meas.comp_op _).comp_op _) (hF_meas.comp_op _) hint_L' hint_F'
  have hnorm_sub_sq : ∀ x y : H, ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * RCLike.re ⟪x, y⟫_𝕜 + ‖y‖ ^ 2 := by
    intro x y
    rw [norm_sub_sq (𝕜 := 𝕜)]
  have hLHS : (∫ ς : A, ‖CFC.sqrt V (G ς - F ς)‖ ^ 2 ∂μ) =
      (∫ ς : A, ‖G' ς‖ ^ 2 ∂μ) - 2 * (∫ ς : A, RCLike.re ⟪G' ς, F' ς⟫_𝕜 ∂μ) +
        ∫ ς : A, ‖F' ς‖ ^ 2 ∂μ := by
    have heq : (fun ς : A ↦ ‖CFC.sqrt V (G ς - F ς)‖ ^ 2) =
        fun ς : A ↦ (‖G' ς‖ ^ 2 - 2 * RCLike.re ⟪G' ς, F' ς⟫_𝕜) + ‖F' ς‖ ^ 2 := by
      ext ς; dsimp [G', F']; rw [map_sub, hnorm_sub_sq]
    have hint_sub1 : Integrable (fun ς : A ↦ ‖G' ς‖ ^ 2 - 2 * RCLike.re ⟪G' ς, F' ς⟫_𝕜) μ :=
      hint_G'.sub (hint_GF.const_mul 2)
    rw [heq, integral_add hint_sub1 hint_F',
      integral_sub hint_G' (hint_GF.const_mul 2), integral_const_mul]
  have hRHS1 : (∫ ς : A, ‖L' ς - F' ς‖ ^ 2 ∂μ) =
      (∫ ς : A, ‖L' ς‖ ^ 2 ∂μ) - 2 * (∫ ς : A, RCLike.re ⟪L' ς, F' ς⟫_𝕜 ∂μ) +
        ∫ ς : A, ‖F' ς‖ ^ 2 ∂μ := by
    have heq : (fun ς : A ↦ ‖L' ς - F' ς‖ ^ 2) =
        fun ς : A ↦ (‖L' ς‖ ^ 2 - 2 * RCLike.re ⟪L' ς, F' ς⟫_𝕜) + ‖F' ς‖ ^ 2 := by
      ext ς; rw [hnorm_sub_sq]
    have hint_sub : Integrable (fun ς : A ↦ ‖L' ς‖ ^ 2 - 2 * RCLike.re ⟪L' ς, F' ς⟫_𝕜) μ :=
      hint_L'.sub (hint_LF.const_mul 2)
    rw [heq, integral_add hint_sub hint_F',
      integral_sub hint_L' (hint_LF.const_mul 2), integral_const_mul]
  have hRHS2 : (∫ ς : A, ‖posOpRpow S' (1 / 4) (G' ς) - posOpRpow S' (-1 / 4) (F' ς)‖ ^ 2 ∂μ) =
      (∫ ς : A, ‖posOpRpow S' (1 / 4) (G' ς)‖ ^ 2 ∂μ) -
        2 * (∫ ς : A, RCLike.re ⟪G' ς, F' ς⟫_𝕜 ∂μ) +
        ∫ ς : A, ‖posOpRpow S' (-1 / 4) (F' ς)‖ ^ 2 ∂μ := by
    have hinner_eq : ∀ ς : A,
        RCLike.re ⟪posOpRpow S' (1 / 4) (G' ς), posOpRpow S' (-1 / 4) (F' ς)⟫_𝕜 =
          RCLike.re ⟪G' ς, F' ς⟫_𝕜 := fun ς ↦ by
      congr 1
      rw [← adjoint_posOpRpow S' (1 / 4), ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.comp_apply, ← mul_def, posOpRpow_mul_posOpRpow hS'_sp]
      have h0 : (1 / 4 : ℝ) + -1 / 4 = 0 := by norm_num
      rw [h0, posOpRpow_zero hS'_sp, one_apply_eq_self]
    have heq : (fun ς : A ↦
        ‖posOpRpow S' (1 / 4) (G' ς) - posOpRpow S' (-1 / 4) (F' ς)‖ ^ 2) =
        fun ς : A ↦ (‖posOpRpow S' (1 / 4) (G' ς)‖ ^ 2 - 2 * RCLike.re ⟪G' ς, F' ς⟫_𝕜) +
          ‖posOpRpow S' (-1 / 4) (F' ς)‖ ^ 2 := by
      ext ς; rw [hnorm_sub_sq, hinner_eq]
    have hint_sub2 : Integrable (fun ς : A ↦
        ‖posOpRpow S' (1 / 4) (G' ς)‖ ^ 2 - 2 * RCLike.re ⟪G' ς, F' ς⟫_𝕜) μ :=
      hint_S14G'.sub (hint_GF.const_mul 2)
    rw [heq, integral_add hint_sub2 hint_Sm14F',
      integral_sub hint_S14G' (hint_GF.const_mul 2), integral_const_mul]
  -- Finally, `∫ Re ⟪L' ς, F' ς⟫_𝕜 ∂μ = ∫ ‖posOpRpow S' (-1 / 4) (F' ς)‖ ^ 2 ∂μ`:
  have hcross : (∫ ς : A, RCLike.re ⟪L' ς, F' ς⟫_𝕜 ∂μ) =
      ∫ ς : A, ‖posOpRpow S' (-1 / 4) (F' ς)‖ ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
    dsimp [L']
    have hinv_eq : invSqrt S' = posOpRpow S' (-1 / 4) * posOpRpow S' (-1 / 4) := by
      rw [posOpRpow_mul_posOpRpow hS'_sp, invSqrt_def, posOpRpow_def]
      have hspec : ∀ t ∈ spectrum ℝ S', 0 < t :=
        (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos S'
          hS'_sp.nonneg.isSelfAdjoint).mp hS'_sp
      refine cfc_congr fun t ht ↦ ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hspec t ht).le]
      norm_num
    rw [hinv_eq, mul_apply_eq_comp, ← adjoint_posOpRpow S' (-1 / 4),
      ContinuousLinearMap.adjoint_inner_left, adjoint_posOpRpow S' (-1 / 4), inner_self_eq_norm_sq]
  change (∫ ς : A, ‖CFC.sqrt V (G ς - F ς)‖ ^ 2 ∂μ) =
    (∫ ς : A, ‖L' ς - F' ς‖ ^ 2 ∂μ) +
      ∫ ς : A, ‖posOpRpow S' (1 / 4) (G' ς) - posOpRpow S' (-1 / 4) (F' ς)‖ ^ 2 ∂μ
  rw [hLHS, hRHS1, hRHS2, hlem1, hlem2, hcross]
  ring

/-- **Corollary 2.17 (`arXiv:2310.05992v1`, repaired, Part 1 — lower bound)**: under the
hypotheses of Theorem 2.16,
`∫ ς, ‖invSqrt S' (F' ς) - F' ς‖ ^ 2 ∂μ ≤ ∫ ς, ‖CFC.sqrt V (G ς - F ς)‖ ^ 2 ∂μ`. -/
theorem le_integral_norm_cfcSqrt_sub_sq [FiniteDimensional 𝕜 H]
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {μ : Measure A} {V : H →L[𝕜] H} (hV : IsStrictlyPositive V) {F G : A → H}
    (hF_meas : IsWeaklyMeasurableFamily 𝕜 μ F) (hF : IsContinuousFrame 𝕜 μ F)
    (hG_meas : IsWeaklyMeasurableFamily 𝕜 μ G) (hG_bess : IsContinuousBessel 𝕜 μ G)
    (hsa : IsSelfAdjoint (controlledFrameOp 𝕜 μ V G))
    (hG : IsParsevalControlledFrame 𝕜 μ V G) :
    let F' : A → H := fun ς ↦ CFC.sqrt V (F ς)
    let S' : H →L[𝕜] H := contFrameOp 𝕜 μ F'
    (∫ ς : A, ‖invSqrt S' (F' ς) - F' ς‖ ^ 2 ∂μ) ≤
      ∫ ς : A, ‖CFC.sqrt V (G ς - F ς)‖ ^ 2 ∂μ := by
  intro F' S'
  rw [integral_norm_cfcSqrt_sub_sq_eq hV hF_meas hF hG_meas hG_bess hsa hG]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Corollary 2.17 (`arXiv:2310.05992v1`, repaired, Part 2 — equality characterization)**:
equality holds in `le_integral_norm_cfcSqrt_sub_sq` if and only if
`G ς = invSqrt V (invSqrt S' (CFC.sqrt V (F ς)))` for `μ`-almost every `ς`. -/
theorem integral_norm_cfcSqrt_sub_sq_eq_iff [FiniteDimensional 𝕜 H]
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {μ : Measure A} {V : H →L[𝕜] H} (hV : IsStrictlyPositive V) {F G : A → H}
    (hF_meas : IsWeaklyMeasurableFamily 𝕜 μ F) (hF : IsContinuousFrame 𝕜 μ F)
    (hG_meas : IsWeaklyMeasurableFamily 𝕜 μ G) (hG_bess : IsContinuousBessel 𝕜 μ G)
    (hsa : IsSelfAdjoint (controlledFrameOp 𝕜 μ V G))
    (hG : IsParsevalControlledFrame 𝕜 μ V G) :
    let F' : A → H := fun ς ↦ CFC.sqrt V (F ς)
    let S' : H →L[𝕜] H := contFrameOp 𝕜 μ F'
    ((∫ ς : A, ‖CFC.sqrt V (G ς - F ς)‖ ^ 2 ∂μ) =
        ∫ ς : A, ‖invSqrt S' (F' ς) - F' ς‖ ^ 2 ∂μ) ↔
      ∀ᵐ ς : A ∂μ, G ς = invSqrt V (invSqrt S' (F' ς)) := by
  intro F' S'
  obtain ⟨aF, bF, habF⟩ := hF
  have hbF_nn : 0 ≤ bF := (habF.1.trans_le habF.2.1).le
  have hF_bess : IsContinuousBessel 𝕜 μ F := ⟨bF, hbF_nn, fun f ↦
    ⟨(habF.2.2 f).1, (habF.2.2 f).2.2⟩⟩
  have hG'_pars : IsParsevalContinuousFrame 𝕜 μ (fun ς ↦ CFC.sqrt V (G ς)) :=
    (isParsevalControlledFrame_iff_isParsevalContinuousFrame_cfcSqrt hV hG_meas hG_bess hsa).mp hG
  have hG'_bess : IsContinuousBessel 𝕜 μ (fun ς ↦ CFC.sqrt V (G ς)) :=
    ⟨1, zero_le_one, fun f ↦ ⟨(hG'_pars.2.2 f).1, (hG'_pars.2.2 f).2.2⟩⟩
  have hF'_bess : IsContinuousBessel 𝕜 μ F' := by
    refine ⟨bF * ‖CFC.sqrt V‖ ^ 2, mul_nonneg hbF_nn (sq_nonneg _), fun f ↦ ?_⟩
    have heq : (fun ς ↦ ‖⟪F' ς, f⟫_𝕜‖ ^ 2) = fun ς ↦ ‖⟪F ς, CFC.sqrt V f⟫_𝕜‖ ^ 2 := by
      ext ς
      conv_rhs => rw [← adjoint_cfcSqrt V, ContinuousLinearMap.adjoint_inner_right]
    rw [heq]
    refine ⟨(habF.2.2 (CFC.sqrt V f)).1, (habF.2.2 (CFC.sqrt V f)).2.2.trans ?_⟩
    have hnorm : ‖CFC.sqrt V f‖ ^ 2 ≤ ‖CFC.sqrt V‖ ^ 2 * ‖f‖ ^ 2 := by
      calc ‖CFC.sqrt V f‖ ^ 2 ≤ (‖CFC.sqrt V‖ * ‖f‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((CFC.sqrt V).le_opNorm f) 2
        _ = ‖CFC.sqrt V‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
    calc bF * ‖CFC.sqrt V f‖ ^ 2 ≤ bF * (‖CFC.sqrt V‖ ^ 2 * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm hbF_nn
      _ = bF * ‖CFC.sqrt V‖ ^ 2 * ‖f‖ ^ 2 := by ring
  have hS'_sp : IsStrictlyPositive S' := by
    have hS_sp := (isContinuousFrame_iff_isStrictlyPositive_contFrameOp hF_meas).mp ⟨aF, bF, habF⟩
    have hS'_eq : S' = CFC.sqrt V * (contFrameOp 𝕜 μ F * CFC.sqrt V) := by
      dsimp [S', F']
      rw [contFrameOp_comp_op hF_meas hF_bess (CFC.sqrt V), adjoint_cfcSqrt, mul_def, mul_def]
    rw [hS'_eq]
    exact IsStrictlyPositive.iff_of_unital.mpr
      ⟨(ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_cfcSqrt V)).conjugate_nonneg
          hS_sp.nonneg,
        (isUnit_cfcSqrt hV).mul (hS_sp.isUnit.mul (isUnit_cfcSqrt hV))⟩
  let D : A → H := fun ς ↦
    posOpRpow S' (1 / 4) (CFC.sqrt V (G ς)) - posOpRpow S' (-1 / 4) (F' ς)
  have hint_D : Integrable (fun ς : A ↦ ‖D ς‖ ^ 2) μ := by
    have hD_meas : IsWeaklyMeasurableFamily 𝕜 μ D := fun f ↦ by
      have heq : (fun ς ↦ ⟪D ς, f⟫_𝕜) =
          (fun ς ↦ ⟪posOpRpow S' (1 / 4) (CFC.sqrt V (G ς)), f⟫_𝕜) -
            (fun ς ↦ ⟪posOpRpow S' (-1 / 4) (F' ς), f⟫_𝕜) := by
        ext ς; simp only [Pi.sub_apply, D, inner_sub_left]
      rw [heq]
      exact (((hG_meas.comp_op (CFC.sqrt V)).comp_op (posOpRpow S' (1 / 4))) f).sub
        (((hF_meas.comp_op (CFC.sqrt V)).comp_op (posOpRpow S' (-1 / 4))) f)
    have h1 := (integrable_norm_comp_sq_of_isContinuousBessel (posOpRpow S' (1 / 4))
      (hG_meas.comp_op _) hG'_bess.choose_spec).1
    have h2 := (integrable_norm_comp_sq_of_isContinuousBessel (posOpRpow S' (-1 / 4))
      (hF_meas.comp_op _) hF'_bess.choose_spec).1
    let b := stdOrthonormalBasis 𝕜 H
    have hm : AEStronglyMeasurable (fun ς : A ↦ ‖D ς‖ ^ 2) μ := by
      have heq : (fun ς : A ↦ ‖D ς‖ ^ 2) = fun ς ↦ ∑ i, ‖⟪D ς, b i⟫_𝕜‖ ^ 2 := by
        ext ς
        rw [← b.sum_sq_norm_inner_right (D ς)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_inner_symm]
      rw [heq]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hD_meas (b i)).norm.pow 2
    refine ((h1.add h2).const_mul 2).mono' hm (Eventually.of_forall fun ς ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
      (posOpRpow S' (1 / 4) (CFC.sqrt V (G ς))) (posOpRpow S' (-1 / 4) (F' ς))) 2
    dsimp only [D, F'] at htri ⊢
    linarith [sq_nonneg (‖posOpRpow S' (1 / 4) (CFC.sqrt V (G ς))‖ -
      ‖posOpRpow S' (-1 / 4) ((CFC.sqrt V) (F ς))‖)]
  rw [integral_norm_cfcSqrt_sub_sq_eq hV hF_meas ⟨aF, bF, habF⟩ hG_meas hG_bess hsa hG,
    add_eq_left, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_D]
  refine ⟨fun hae ↦ hae.mono fun ς h0 ↦ ?_, fun hae ↦ hae.mono fun ς hGς ↦ ?_⟩
  · have hD0 : D ς = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have heq1 : posOpRpow S' (1 / 4) (CFC.sqrt V (G ς)) = posOpRpow S' (-1 / 4) (F' ς) :=
      sub_eq_zero.mp hD0
    have heq2 : CFC.sqrt V (G ς) = invSqrt S' (F' ς) := by
      have hact := congr_arg (posOpRpow S' (-1 / 4)) heq1
      have h0' : (-1 / 4 : ℝ) + 1 / 4 = 0 := by norm_num
      rw [← ContinuousLinearMap.comp_apply, ← mul_def, posOpRpow_mul_posOpRpow hS'_sp,
        h0', posOpRpow_zero hS'_sp, one_apply_eq_self,
        ← ContinuousLinearMap.comp_apply, ← mul_def, posOpRpow_mul_posOpRpow hS'_sp] at hact
      have hinv_eq : invSqrt S' = posOpRpow S' (-1 / 4 + -1 / 4) := by
        rw [invSqrt_def, posOpRpow_def]
        have hspec : ∀ t ∈ spectrum ℝ S', 0 < t :=
          (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos S'
            hS'_sp.nonneg.isSelfAdjoint).mp hS'_sp
        refine cfc_congr fun t ht ↦ ?_
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hspec t ht).le]
        norm_num
      rwa [← hinv_eq] at hact
    have hactV := congr_arg (invSqrt V) heq2
    simpa [invSqrt_apply_cfcSqrt hV] using hactV
  · dsimp [D]
    rw [hGς, cfcSqrt_apply_invSqrt hV]
    have hinv_eq : invSqrt S' = posOpRpow S' (-1 / 4) * posOpRpow S' (-1 / 4) := by
      rw [posOpRpow_mul_posOpRpow hS'_sp, invSqrt_def, posOpRpow_def]
      have hspec : ∀ t ∈ spectrum ℝ S', 0 < t :=
        (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos S'
          hS'_sp.nonneg.isSelfAdjoint).mp hS'_sp
      refine cfc_congr fun t ht ↦ ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hspec t ht).le]
      norm_num
    rw [hinv_eq, mul_apply_eq_comp, ← ContinuousLinearMap.comp_apply, ← mul_def,
      posOpRpow_mul_posOpRpow hS'_sp]
    have h14 : (1 / 4 : ℝ) + -1 / 4 = 0 := by norm_num
    rw [h14, posOpRpow_zero hS'_sp, one_apply_eq_self, sub_self, norm_zero, sq, mul_zero]

/-- **Proposition 2.18 (`arXiv:2310.05992v1`, repaired, Part 1 — general trace identity)**: in a
finite-dimensional Hilbert space, for any weakly measurable continuous Bessel family `F` and
`V : H →L[𝕜] H`,
`∫ ς, ⟪F ς, V (F ς)⟫_𝕜 ∂μ = LinearMap.trace 𝕜 H (controlledFrameOp 𝕜 μ V F).toLinearMap`. -/
theorem integral_inner_controlled_self_eq_trace [FiniteDimensional 𝕜 H]
    {μ : Measure A} (V : H →L[𝕜] H) {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F) :
    (∫ ς : A, ⟪F ς, V (F ς)⟫_𝕜 ∂μ) =
      LinearMap.trace 𝕜 H (controlledFrameOp 𝕜 μ V F).toLinearMap := by
  let b := stdOrthonormalBasis 𝕜 H
  rw [ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b]
  have hint_i : ∀ i, Integrable (fun ς : A ↦ ⟪b i, F ς⟫_𝕜 * ⟪V (F ς), b i⟫_𝕜) μ := fun i ↦
    integrable_inner_mul_inner_controlled V hmeas hbess (b i)
  have hpt : ∀ ς : A, ⟪F ς, V (F ς)⟫_𝕜 = ∑ i, ⟪F ς, b i⟫_𝕜 * ⟪b i, V (F ς)⟫_𝕜 := fun ς ↦
    (b.sum_inner_mul_inner (F ς) (V (F ς))).symm
  have hterm : ∀ i, ⟪b i, controlledFrameOp 𝕜 μ V F (b i)⟫_𝕜 =
      ∫ ς : A, ⟪F ς, b i⟫_𝕜 * ⟪b i, V (F ς)⟫_𝕜 ∂μ := fun i ↦ by
    rw [(inner_conj_symm (b i) (controlledFrameOp 𝕜 μ V F (b i))).symm,
      inner_controlledFrameOp_left V hmeas hbess (b i) (b i), ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
    dsimp only
    rw [map_mul, inner_conj_symm (F ς) (b i), inner_conj_symm (b i) (V (F ς))]
  have hint_conj : ∀ i, Integrable (fun ς : A ↦ ⟪F ς, b i⟫_𝕜 * ⟪b i, V (F ς)⟫_𝕜) μ := fun i ↦ by
    have h1 := (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.integrable_comp (hint_i i)
    refine h1.congr (Eventually.of_forall fun ς ↦ ?_)
    dsimp only
    rw [ContinuousLinearEquiv.coe_coe, RCLike.conjCLE_apply, map_mul,
      inner_conj_symm (F ς) (b i), inner_conj_symm (b i) (V (F ς))]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_conj i]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  dsimp only
  rw [hpt ς]

/-- **Proposition 2.18 (`arXiv:2310.05992v1`, repaired, Part 2 — Parseval trace identity)**: when
`F` is a Parseval `V`-controlled continuous frame with self-adjoint `S_{VF}` on a finite-dimensional
Hilbert space, `∫ ς, ⟪F ς, V (F ς)⟫_𝕜 ∂μ = (Module.finrank 𝕜 H : 𝕜)`. -/
theorem integral_inner_controlled_self_eq_finrank [FiniteDimensional 𝕜 H]
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hsa : IsSelfAdjoint (controlledFrameOp 𝕜 μ V F))
    (hparseval : IsParsevalControlledFrame 𝕜 μ V F) :
    (∫ ς : A, ⟪F ς, V (F ς)⟫_𝕜 ∂μ) = (Module.finrank 𝕜 H : 𝕜) := by
  rw [integral_inner_controlled_self_eq_trace V hmeas hbess]
  have hS1 : controlledFrameOp 𝕜 μ V F = 1 := by
    have hloew := (isControlledFrameWithBounds_iff_loewner hmeas hbess hsa).mp hparseval
    rw [one_smul] at hloew
    exact le_antisymm hloew.2.2.2.2 hloew.2.2.2.1
  rw [hS1]
  simp

/-- **Proposition 2.19 (`arXiv:2310.05992v1`)**: if `E` is a closed subspace of `H` whose
orthogonal projection `U = E.orthogonalProjection` commutes with `V` (so `V` restricts to an
invertible operator `V_E : E →L[𝕜] E`), and `F` is a `V`-controlled `(A₀, B₀)`-frame for `H`,
then `ς ↦ U (F ς)` is a `V_E`-controlled `(A₀, B₀)`-frame for `E` (and Parseval when
`A₀ = B₀ = 1`). -/
theorem isControlledFrame_orthProj_comp {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    {A₀ B₀ : ℝ} (hctrl : IsControlledFrameWithBounds 𝕜 μ V F A₀ B₀)
    (E : Submodule 𝕜 H) [E.HasOrthogonalProjection]
    (hcomm : Commute V E.starProjection) :
    let U := E.orthogonalProjectionOnto
    let VE : E →L[𝕜] E := U.comp (V.comp E.subtypeL)
    IsControlledFrameWithBounds 𝕜 μ VE (fun ς ↦ U (F ς)) A₀ B₀ := by
  intro U VE
  let P : H →L[𝕜] H := E.starProjection
  have hP_sa : IsSelfAdjoint P :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr E.starProjection_isSymmetric
  have hP_sub : ∀ x : E, P (E.subtypeL x) = E.subtypeL x := fun x ↦
    E.starProjection_eq_self_iff.mpr x.2
  have hVE_sub : ∀ x : E, E.subtypeL (VE x) = V (E.subtypeL x) := fun x ↦ by
    change E.starProjection (V (E.subtypeL x)) = V (E.subtypeL x)
    rw [← ContinuousLinearMap.comp_apply, ← mul_def, ← hcomm.eq, mul_def,
      ContinuousLinearMap.comp_apply]
    exact congr_arg V (hP_sub x)
  obtain ⟨uV, huV⟩ := hctrl.isUnit
  let Vinv : H →L[𝕜] H := ((uV⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  let VEinv : E →L[𝕜] E := U.comp (Vinv.comp E.subtypeL)
  have hcomm_inv : Commute Vinv P := by
    have h1 : Vinv * (V * P) * Vinv = Vinv * (P * V) * Vinv := by rw [hcomm.eq]
    have hVinvV : Vinv * V = 1 := by dsimp [Vinv]; rw [← huV, Units.inv_mul]
    have hVVinv : V * Vinv = 1 := by dsimp [Vinv]; rw [← huV, Units.mul_inv]
    calc Vinv * P = Vinv * P * (V * Vinv) := by rw [hVVinv, mul_one]
      _ = Vinv * (P * V) * Vinv := by simp only [mul_assoc]
      _ = Vinv * (V * P) * Vinv := h1.symm
      _ = (Vinv * V) * P * Vinv := by simp only [mul_assoc]
      _ = P * Vinv := by rw [hVinvV, one_mul]
  have hVEinv_sub : ∀ x : E, E.subtypeL (VEinv x) = Vinv (E.subtypeL x) := fun x ↦ by
    change E.starProjection (Vinv (E.subtypeL x)) = Vinv (E.subtypeL x)
    rw [← ContinuousLinearMap.comp_apply, ← mul_def, ← hcomm_inv.eq, mul_def,
      ContinuousLinearMap.comp_apply]
    exact congr_arg Vinv (hP_sub x)
  have hVE_unit : IsUnit VE := by
    refine ⟨⟨VE, VEinv, ?_, ?_⟩, rfl⟩
    · ext x
      change E.subtypeL ((VE * VEinv) x) = E.subtypeL x
      rw [mul_apply_eq_comp, hVE_sub, hVEinv_sub, ← ContinuousLinearMap.comp_apply, ← mul_def]
      dsimp [Vinv]
      rw [← huV, Units.mul_inv, one_apply_eq_self]
    · ext x
      change E.subtypeL ((VEinv * VE) x) = E.subtypeL x
      rw [mul_apply_eq_comp, hVEinv_sub, hVE_sub, ← ContinuousLinearMap.comp_apply, ← mul_def]
      dsimp [Vinv]
      rw [← huV, Units.inv_mul, one_apply_eq_self]
  refine ⟨hVE_unit, hctrl.lower_pos, hctrl.le, fun x ↦ ?_⟩
  have hpt : ∀ ς : A, ⟪x, U (F ς)⟫_𝕜 * ⟪VE (U (F ς)), x⟫_𝕜 =
      ⟪E.subtypeL x, F ς⟫_𝕜 * ⟪V (F ς), E.subtypeL x⟫_𝕜 := fun ς ↦ by
    have h1 : ⟪x, U (F ς)⟫_𝕜 = ⟪E.subtypeL x, F ς⟫_𝕜 := by
      have horth : ⟪F ς - E.starProjection (F ς), (x : H)⟫_𝕜 = 0 :=
        E.starProjection_inner_eq_zero (F ς) x x.2
      rw [inner_sub_left, sub_eq_zero] at horth
      calc ⟪x, U (F ς)⟫_𝕜 = ⟪(x : H), E.starProjection (F ς)⟫_𝕜 := rfl
        _ = starRingEnd 𝕜 ⟪E.starProjection (F ς), (x : H)⟫_𝕜 := (inner_conj_symm _ _).symm
        _ = starRingEnd 𝕜 ⟪F ς, (x : H)⟫_𝕜 := by rw [horth]
        _ = ⟪(x : H), F ς⟫_𝕜 := inner_conj_symm _ _
    have h2 : ⟪VE (U (F ς)), x⟫_𝕜 = ⟪V (F ς), E.subtypeL x⟫_𝕜 := by
      calc ⟪VE (U (F ς)), x⟫_𝕜
          = ⟪E.subtypeL (VE (U (F ς))), E.subtypeL x⟫_𝕜 := rfl
        _ = ⟪V (P (F ς)), E.subtypeL x⟫_𝕜 := by rw [hVE_sub]; rfl
        _ = ⟪P (V (F ς)), E.subtypeL x⟫_𝕜 := by
            rw [← ContinuousLinearMap.comp_apply, ← mul_def, hcomm.eq, mul_def,
              ContinuousLinearMap.comp_apply]
        _ = ⟪V (F ς), P.adjoint (E.subtypeL x)⟫_𝕜 :=
            (ContinuousLinearMap.adjoint_inner_right P _ _).symm
        _ = ⟪V (F ς), E.subtypeL x⟫_𝕜 := by rw [hP_sa.adjoint_eq, hP_sub x]
    rw [h1, h2]
  have hnorm : ‖E.subtypeL x‖ ^ 2 = ‖x‖ ^ 2 := rfl
  simp_rw [hpt]
  refine ⟨hctrl.integrable (E.subtypeL x), hctrl.im_eq_zero (E.subtypeL x), ?_, ?_⟩
  · rw [← hnorm]; exact hctrl.lower_le (E.subtypeL x)
  · rw [← hnorm]; exact hctrl.le_upper (E.subtypeL x)

/-- **Proposition 2.19 (`arXiv:2310.05992v1`, Parseval specialization)**: orthogonal projection
commuting with `V` sends any Parseval `V`-controlled frame to a Parseval `V_E`-controlled frame. -/
theorem isParsevalControlledFrame_orthProj_comp {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    (hctrl : IsParsevalControlledFrame 𝕜 μ V F)
    (E : Submodule 𝕜 H) [E.HasOrthogonalProjection]
    (hcomm : Commute V E.starProjection) :
    IsParsevalControlledFrame 𝕜 μ (E.orthogonalProjectionOnto.comp (V.comp E.subtypeL))
      (fun ς ↦ E.orthogonalProjectionOnto (F ς)) :=
  isControlledFrame_orthProj_comp hctrl E hcomm

/-- **Theorem 2.20 (`arXiv:2310.05992v1`)**: if `F` is a weakly measurable continuous Bessel
family and an `α`-tight `V`-controlled continuous frame with self-adjoint `S_{VF}`, then
`S_{VF} = (α : 𝕜) • 1` and `V = (α : 𝕜) • Ring.inverse (contFrameOp 𝕜 μ F)`. -/
theorem controlledOp_eq_smul_inv_of_isTightControlledFrame [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {μ : Measure A} {V : H →L[𝕜] H} {F : A → H} {α : ℝ}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hsa : IsSelfAdjoint (controlledFrameOp 𝕜 μ V F))
    (htight : IsTightControlledFrameWithBound 𝕜 μ V F α) :
    controlledFrameOp 𝕜 μ V F = (α : 𝕜) • (1 : H →L[𝕜] H) ∧
      V = (α : 𝕜) • Ring.inverse (contFrameOp 𝕜 μ F) := by
  have hloew := (isControlledFrameWithBounds_iff_loewner hmeas hbess hsa).mp htight
  have hSV : controlledFrameOp 𝕜 μ V F = α • (1 : H →L[𝕜] H) :=
    le_antisymm hloew.2.2.2.2 hloew.2.2.2.1
  have hSV' : controlledFrameOp 𝕜 μ V F = (α : 𝕜) • (1 : H →L[𝕜] H) := by
    rw [hSV, ← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (H →L[𝕜] H),
      Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]
  refine ⟨hSV', ?_⟩
  have hF : IsContinuousFrame 𝕜 μ F :=
    isContinuousFrame_of_isControlledFrame hmeas hbess htight.isControlledFrame
  have hS_unit : IsUnit (contFrameOp 𝕜 μ F) :=
    (isContinuousFrame_iff_isUnit_contFrameOp hmeas).mp hF
  calc V = V * (contFrameOp 𝕜 μ F * Ring.inverse (contFrameOp 𝕜 μ F)) := by
        rw [Ring.mul_inverse_cancel _ hS_unit, mul_one]
    _ = (V * contFrameOp 𝕜 μ F) * Ring.inverse (contFrameOp 𝕜 μ F) := (mul_assoc _ _ _).symm
    _ = controlledFrameOp 𝕜 μ V F * Ring.inverse (contFrameOp 𝕜 μ F) := rfl
    _ = ((α : 𝕜) • (1 : H →L[𝕜] H)) * Ring.inverse (contFrameOp 𝕜 μ F) := by rw [hSV']
    _ = (α : 𝕜) • Ring.inverse (contFrameOp 𝕜 μ F) := by rw [smul_mul_assoc, one_mul]

/-- **Proposition 2.21 (`arXiv:2310.05992v1`)**: in a finite-dimensional Hilbert space, if `F` is
a weakly measurable continuous Bessel family and `0 ≤ V` (`IsPositive V`), then
`RCLike.re (LinearMap.trace 𝕜 H (controlledFrameOp 𝕜 μ V F).toLinearMap) ≤`
`RCLike.re (LinearMap.trace 𝕜 H V.toLinearMap) * ∫ ς, ‖F ς‖ ^ 2 ∂μ`. -/
theorem trace_controlledFrameOp_le [FiniteDimensional 𝕜 H]
    {μ : Measure A} {V : H →L[𝕜] H} (hV : 0 ≤ V) {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F) :
    RCLike.re (LinearMap.trace 𝕜 H (controlledFrameOp 𝕜 μ V F).toLinearMap) ≤
      RCLike.re (LinearMap.trace 𝕜 H V.toLinearMap) * ∫ ς : A, ‖F ς‖ ^ 2 ∂μ := by
  let hsym := (isSelfAdjoint_contFrameOp (𝕜 := 𝕜) μ F).isSymmetric
  let e := hsym.eigenvectorBasis (rfl : Module.finrank 𝕜 H = _)
  let β := hsym.eigenvalues (rfl : Module.finrank 𝕜 H = _)
  have heig_S : ∀ k, contFrameOp 𝕜 μ F (e k) = (β k : 𝕜) • e k := fun k ↦
    hsym.apply_eigenvectorBasis rfl k
  have hβ_nn : ∀ k, 0 ≤ β k := fun k ↦ by
    have heig : RCLike.re ⟪contFrameOp 𝕜 μ F (e k), e k⟫_𝕜 = β k := by
      rw [heig_S k, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
        inner_self_eq_norm_sq, e.orthonormal.norm_eq_one k, one_pow, mul_one]
    rw [← heig]
    exact (RCLike.nonneg_iff.mp ((isPositive_contFrameOp (𝕜 := 𝕜) μ F).inner_nonneg_left (e k))).1
  have hV_nn : ∀ k, 0 ≤ RCLike.re ⟪V (e k), e k⟫_𝕜 := fun k ↦
    (RCLike.nonneg_iff.mp ((ContinuousLinearMap.nonneg_iff_isPositive.mp hV).inner_nonneg_left
      (e k))).1
  have htr_SV : RCLike.re (LinearMap.trace 𝕜 H (controlledFrameOp 𝕜 μ V F).toLinearMap) =
      ∑ k, β k * RCLike.re ⟪V (e k), e k⟫_𝕜 := by
    rw [ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _ e, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [controlledFrameOp_apply, heig_S k, map_smul, inner_smul_right, RCLike.re_ofReal_mul,
      inner_re_symm (V (e k)) (e k)]
  have htr_V : RCLike.re (LinearMap.trace 𝕜 H V.toLinearMap) =
      ∑ k, RCLike.re ⟪V (e k), e k⟫_𝕜 := by
    rw [ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _ e, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_re_symm (V (e k)) (e k)]
  have htr_S : (∫ ς : A, ‖F ς‖ ^ 2 ∂μ) = ∑ k, β k := by
    have hpt : ∀ ς : A, ‖F ς‖ ^ 2 = ∑ k, ‖⟪F ς, e k⟫_𝕜‖ ^ 2 := fun ς ↦ by
      rw [← e.sum_sq_norm_inner_right (F ς)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_inner_symm]
    have hint : ∀ k, Integrable (fun ς : A ↦ ‖⟪F ς, e k⟫_𝕜‖ ^ 2) μ := fun k ↦
      (hbess.choose_spec.2 (e k)).1
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← re_inner_contFrameOp_self hmeas hbess (e k), heig_S k, inner_smul_left,
      RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
      e.orthonormal.norm_eq_one k, one_pow, mul_one]
  rw [htr_SV, htr_V, htr_S, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_comm (∑ j, RCLike.re ⟪V (e j), e j⟫_𝕜) (β k)]
  refine mul_le_mul_of_nonneg_left ?_ (hβ_nn k)
  exact Finset.single_le_sum (fun j _ ↦ hV_nn j) (Finset.mem_univ k)

/-- **Proposition 2.22 (`arXiv:2310.05992v1`)**: in a finite-dimensional Hilbert space, if `F` is
a weakly measurable continuous Bessel family and a Parseval `V`-controlled continuous frame with
self-adjoint `S_{VF}`, then for every `G : H →L[𝕜] H`,
`LinearMap.trace 𝕜 H G.toLinearMap = ∫ ς, ⟪F ς, G (V (F ς))⟫_𝕜 ∂μ`. -/
theorem trace_eq_integral_inner_controlled [FiniteDimensional 𝕜 H]
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hsa : IsSelfAdjoint (controlledFrameOp 𝕜 μ V F))
    (hparseval : IsParsevalControlledFrame 𝕜 μ V F) (G : H →L[𝕜] H) :
    LinearMap.trace 𝕜 H G.toLinearMap = ∫ ς : A, ⟪F ς, G (V (F ς))⟫_𝕜 ∂μ := by
  have hSV1 : controlledFrameOp 𝕜 μ V F = 1 :=
    (controlledOp_eq_smul_inv_of_isTightControlledFrame hmeas hbess hsa hparseval).1.trans (by simp)
  let b := stdOrthonormalBasis 𝕜 H
  rw [ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis _ b]
  have hint_i : ∀ i, Integrable (fun ς : A ↦ ⟪G.adjoint (F ς), b i⟫_𝕜 * ⟪b i, V (F ς)⟫_𝕜) μ :=
    fun i ↦ by
      have hm : AEStronglyMeasurable
          (fun ς : A ↦ ⟪G.adjoint (F ς), b i⟫_𝕜 * ⟪b i, V (F ς)⟫_𝕜) μ := by
        have heq : (fun ς : A ↦ ⟪G.adjoint (F ς), b i⟫_𝕜 * ⟪b i, V (F ς)⟫_𝕜) =
            fun ς ↦ ⟪F ς, G (b i)⟫_𝕜 * starRingEnd 𝕜 ⟪F ς, V.adjoint (b i)⟫_𝕜 := by
          ext ς
          rw [ContinuousLinearMap.adjoint_inner_left (A := G),
            (inner_conj_symm (b i) (V (F ς))).symm,
            ← ContinuousLinearMap.adjoint_inner_right (A := V)]
        rw [heq]
        exact (hmeas (G (b i))).mul
          (continuous_star.comp_aestronglyMeasurable (hmeas (V.adjoint (b i))))
      have h1 : Integrable (fun ς : A ↦ ‖⟪F ς, G (b i)⟫_𝕜‖ ^ 2) μ :=
        (hbess.choose_spec.2 (G (b i))).1
      have h2 : Integrable (fun ς : A ↦ ‖⟪F ς, V.adjoint (b i)⟫_𝕜‖ ^ 2) μ :=
        (hbess.choose_spec.2 (V.adjoint (b i))).1
      refine ((h1.add h2).const_mul (1 / 2 : ℝ)).mono' hm (Eventually.of_forall fun ς ↦ ?_)
      simp only [Pi.add_apply, norm_mul,
        ContinuousLinearMap.adjoint_inner_left (A := G),
        norm_inner_symm (b i) (V (F ς)),
        ← ContinuousLinearMap.adjoint_inner_right (A := V)]
      linarith [sq_nonneg (‖⟪F ς, G (b i)⟫_𝕜‖ - ‖⟪F ς, V.adjoint (b i)⟫_𝕜‖)]
  have hterm : ∀ i, ⟪b i, G (b i)⟫_𝕜 =
      ∫ ς : A, ⟪G.adjoint (F ς), b i⟫_𝕜 * ⟪b i, V (F ς)⟫_𝕜 ∂μ := fun i ↦ by
    have h1 : ⟪G (b i), b i⟫_𝕜 = ⟪controlledFrameOp 𝕜 μ V F (G (b i)), b i⟫_𝕜 := by
      rw [hSV1, one_apply_eq_self]
    rw [(inner_conj_symm (b i) (G (b i))).symm, h1,
      inner_controlledFrameOp_left V hmeas hbess, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
    dsimp only
    rw [map_mul, inner_conj_symm (F ς) (G (b i)), inner_conj_symm (b i) (V (F ς)),
      ← ContinuousLinearMap.adjoint_inner_left (A := G)]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
  dsimp only
  rw [b.sum_inner_mul_inner (G.adjoint (F ς)) (V (F ς)),
    ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace H] in
/-- **Remark 2.23 (`arXiv:2310.05992v1`)**: every `α`-tight `V`-controlled continuous frame is a
Parseval `(α⁻¹ : 𝕜) • V`-controlled continuous frame. -/
theorem isParsevalControlledFrame_smul_inv_of_isTight {μ : Measure A} {V : H →L[𝕜] H}
    {F : A → H} {α : ℝ} (htight : IsTightControlledFrameWithBound 𝕜 μ V F α) :
    IsParsevalControlledFrame 𝕜 μ ((α⁻¹ : 𝕜) • V) F := by
  have hα : α ≠ 0 := htight.lower_pos.ne'
  obtain ⟨u, hu⟩ := htight.isUnit
  have hunit : IsUnit ((α⁻¹ : 𝕜) • V) := by
    have hαk : (α : 𝕜) ≠ 0 := by exact_mod_cast hα
    refine ⟨⟨(α⁻¹ : 𝕜) • V, (α : 𝕜) • ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H), ?_, ?_⟩, rfl⟩
    · ext x
      rw [mul_apply_eq_comp, smul_apply, smul_apply, map_smul, smul_smul,
        inv_mul_cancel₀ hαk, one_smul, ← hu, ← mul_apply_eq_comp, Units.mul_inv,
        one_apply_eq_self]
    · ext x
      rw [mul_apply_eq_comp, smul_apply, smul_apply, map_smul, smul_smul,
        mul_inv_cancel₀ hαk, one_smul, ← hu, ← mul_apply_eq_comp, Units.inv_mul,
        one_apply_eq_self]
  refine ⟨hunit, zero_lt_one, le_rfl, fun f ↦ ?_⟩
  have hpt : (fun ς : A ↦ ⟪f, F ς⟫_𝕜 * ⟪((α⁻¹ : 𝕜) • V) (F ς), f⟫_𝕜) =
      fun ς ↦ (α⁻¹ : 𝕜) * (⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜) := by
    ext ς
    rw [smul_apply, inner_smul_left, map_inv₀, RCLike.conj_ofReal]
    ring
  rw [hpt, integral_const_mul, htight.integral_eq f]
  have heq : (α⁻¹ : 𝕜) * ((α * ‖f‖ ^ 2 : ℝ) : 𝕜) = ((1 * ‖f‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_mul, ← mul_assoc, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ hα, RCLike.ofReal_one, one_mul, one_mul]
  rw [heq, RCLike.ofReal_im, RCLike.ofReal_re]
  exact ⟨(htight.integrable f).const_mul _, rfl, le_rfl, le_rfl⟩

omit [CompleteSpace H] in
/-- **Example 2.24 (`arXiv:2310.05992v1`)**: on any Hilbert space `H` over `[0, 1]` with
restricted Lebesgue measure, the constant-operator families `F ς = (1 / 3 : 𝕜) • x` and
`G ς = (1 / 2 : 𝕜) • x` satisfy `∫ ς in Icc 0 1, ‖F ς‖ ^ 2 = (1 / 9) * ‖x‖ ^ 2`,
`∫ ς in Icc 0 1, ‖G ς‖ ^ 2 = (1 / 4) * ‖x‖ ^ 2`, and `G ς = ((3 / 2 : 𝕜) • 1) (F ς)`. -/
theorem example_equivalence_const_frame (x : H) :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let F : ℝ → H := fun _ ↦ ((1 / 3 : ℝ) : 𝕜) • x
    let G : ℝ → H := fun _ ↦ ((1 / 2 : ℝ) : 𝕜) • x
    let P : H →L[𝕜] H := ((3 / 2 : ℝ) : 𝕜) • (1 : H →L[𝕜] H)
    (∫ ς : ℝ, ‖F ς‖ ^ 2 ∂μ) = (1 / 9 : ℝ) * ‖x‖ ^ 2 ∧
      (∫ ς : ℝ, ‖G ς‖ ^ 2 ∂μ) = (1 / 4 : ℝ) * ‖x‖ ^ 2 ∧
      IsUnit P ∧ ∀ ς : ℝ, G ς = P (F ς) := by
  intro μ F G P
  have hvol : μ.real univ = 1 := by
    simp [μ, Measure.real, Real.volume_Icc]
  have hF_int : (∫ ς : ℝ, ‖F ς‖ ^ 2 ∂μ) = (1 / 9 : ℝ) * ‖x‖ ^ 2 := by
    dsimp [F]
    rw [integral_const, hvol, one_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by norm_num),
      mul_pow]
    norm_num
  have hG_int : (∫ ς : ℝ, ‖G ς‖ ^ 2 ∂μ) = (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
    dsimp [G]
    rw [integral_const, hvol, one_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by norm_num),
      mul_pow]
    norm_num
  have hP_unit : IsUnit P := by
    refine ⟨⟨P, ((2 / 3 : ℝ) : 𝕜) • (1 : H →L[𝕜] H), ?_, ?_⟩, rfl⟩
    · ext y; simp [P, smul_smul]
    · ext y; simp [P, smul_smul]
  refine ⟨hF_int, hG_int, hP_unit, fun _ ↦ ?_⟩
  simp only [F, G, P, smul_apply, one_apply_eq_self, smul_smul]
  push_cast
  norm_num

/-- **Theorem 2.25 (`arXiv:2310.05992v1`)**: every weakly measurable continuous Bessel
`V`-controlled continuous frame `F` admits a dual continuous frame `G` that is equivalent to `F`,
namely `G ς = (Ring.inverse S_{VF} ∘ V) (F ς)`. -/
theorem exists_dual_and_equivalent_of_isControlledFrame [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {μ : Measure A} {V : H →L[𝕜] H} {F : A → H}
    (hmeas : IsWeaklyMeasurableFamily 𝕜 μ F) (hbess : IsContinuousBessel 𝕜 μ F)
    (hsa : IsSelfAdjoint (controlledFrameOp 𝕜 μ V F))
    (hctrl : IsControlledFrame 𝕜 μ V F) :
    ∃ G : A → H, IsDualContinuousFrame 𝕜 μ F G ∧ AreEquivalentFamilies 𝕜 F G := by
  have hSV_sp : IsStrictlyPositive (controlledFrameOp 𝕜 μ V F) :=
    (isControlledFrame_iff_isStrictlyPositive_controlledFrameOp
      hctrl.isUnit hmeas hbess hsa).mp hctrl
  let P : H →L[𝕜] H := (Ring.inverse (controlledFrameOp 𝕜 μ V F)).comp V
  let G : A → H := fun ς ↦ P (F ς)
  have hP_unit : IsUnit P := hSV_sp.isUnit.ringInverse.mul hctrl.isUnit
  have hG_meas : IsWeaklyMeasurableFamily 𝕜 μ G := hmeas.comp_op P
  obtain ⟨B, hB⟩ := hbess
  have hG_bess : IsContinuousBessel 𝕜 μ G := by
    refine ⟨B * ‖P‖ ^ 2, mul_nonneg hB.1 (sq_nonneg _), fun f ↦ ?_⟩
    have heq : (fun ς ↦ ‖⟪G ς, f⟫_𝕜‖ ^ 2) = fun ς ↦ ‖⟪F ς, P.adjoint f⟫_𝕜‖ ^ 2 := by
      ext ς; dsimp [G]; rw [← ContinuousLinearMap.adjoint_inner_right]
    rw [heq]
    refine ⟨(hB.2 (P.adjoint f)).1, (hB.2 (P.adjoint f)).2.trans ?_⟩
    have hnorm : ‖P.adjoint f‖ ^ 2 ≤ ‖P‖ ^ 2 * ‖f‖ ^ 2 := by
      calc ‖P.adjoint f‖ ^ 2 ≤ (‖P.adjoint‖ * ‖f‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (P.adjoint.le_opNorm f) 2
        _ = ‖P‖ ^ 2 * ‖f‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, mul_pow]
    calc B * ‖P.adjoint f‖ ^ 2 ≤ B * (‖P‖ ^ 2 * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm hB.1
      _ = B * ‖P‖ ^ 2 * ‖f‖ ^ 2 := by ring
  refine ⟨G, ⟨hmeas, ⟨B, hB⟩, hG_meas, hG_bess, fun f g ↦ ?_⟩, ⟨P, hP_unit, fun _ ↦ rfl⟩⟩
  have hPG : ∀ ς : A, G ς = Ring.inverse (controlledFrameOp 𝕜 μ V F) (V (F ς)) := fun _ ↦ rfl
  have h1 : (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪G ς, g⟫_𝕜 ∂μ) =
      ⟪Ring.inverse (controlledFrameOp 𝕜 μ V F) (controlledFrameOp 𝕜 μ V F f), g⟫_𝕜 := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      inner_controlledFrameOp_left V hmeas ⟨B, hB⟩ f _]
    refine integral_congr_ae (Eventually.of_forall fun ς ↦ ?_)
    dsimp only
    rw [hPG ς, ContinuousLinearMap.adjoint_inner_right]
  rw [h1, ← ContinuousLinearMap.comp_apply, ← mul_def,
    Ring.inverse_mul_cancel _ hSV_sp.isUnit, one_apply_eq_self]

/-- **Proposition 2.26 (`arXiv:2310.05992v1`)**: if `G` is a dual continuous frame of `F` and
`G ς = V (F ς)` for an invertible `V : H →L[𝕜] H`, then `F` is a Parseval `V`-controlled
continuous frame. -/
theorem isParsevalControlledFrame_of_isDual_of_equivalent {μ : Measure A} {V : H →L[𝕜] H}
    (hV : IsUnit V) {F G : A → H} (hdual : IsDualContinuousFrame 𝕜 μ F G)
    (heq : ∀ ς : A, G ς = V (F ς)) :
    IsParsevalControlledFrame 𝕜 μ V F := by
  obtain ⟨hmeas, hbess, _, _, hrec⟩ := hdual
  refine ⟨hV, zero_lt_one, le_rfl, fun f ↦ ?_⟩
  have hint_eq : (∫ ς : A, ⟪f, F ς⟫_𝕜 * ⟪V (F ς), f⟫_𝕜 ∂μ) = ⟪f, f⟫_𝕜 := by
    simp_rw [← heq]
    exact (hrec f f).symm
  refine ⟨integrable_inner_mul_inner_controlled V hmeas hbess f, ?_, ?_, ?_⟩
  · rw [hint_eq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_im]
  · rw [hint_eq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re, one_mul]
  · rw [hint_eq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re, one_mul]

end ParsevalAndTrace

end Papers.arxiv_2310_05992
