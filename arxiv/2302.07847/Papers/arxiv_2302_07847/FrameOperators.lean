/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila,
"Controlled *-K-operator frame for End_A^*(H)", arXiv:2302.07847,
https://arxiv.org/abs/2302.07847. Original paper copyright (c) 2023 Hatim Labrigui, Mohamed
Rossafi, Abdeslam Touri, and Nadia Assila, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2302_07847.Defs
public import PaperLib.Analysis.HilbertCStarModule.L2
import PaperLib.Analysis.HilbertCStarModule.Surjectivity

/-!
# Controlled Analysis, Synthesis, and Frame Operators (`arXiv:2302.07847`)

This module formalizes the analysis operator $T_{(C,C')}$, synthesis operator $T_{(C,C')}^*$,
and positive self-adjoint frame operator $S_{(C,C')}$ introduced in Section 2 of Hatim Labrigui,
Mohamed Rossafi, Abdeslam Touri, and Nadia Assila, *Controlled $\ast$-K-operator frame for
$End_\mathcal{A}^\ast(\mathcal{H})$* (`arXiv:2302.07847`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2302_07847.controlledAnalysisOp`: the analysis operator $T_{(C,C')}$.
* `Papers.arxiv_2302_07847.controlledSynthesisOp`,
  `Papers.arxiv_2302_07847.hasSum_controlledSynthesisOp`: the adjoint synthesis operator
  $T_{(C,C')}^*$ and its unconditional series expansion.
* `Papers.arxiv_2302_07847.controlledFrameOp`,
  `Papers.arxiv_2302_07847.controlledFrameOp_nonneg`,
  `Papers.arxiv_2302_07847.controlledFrameOp_isSelfAdjoint`,
  `Papers.arxiv_2302_07847.hasSum_controlledFrameOp`: the controlled frame operator
  $S_{(C,C')} = T_{(C,C')}^* T_{(C,C')}$, its positivity, self-adjointness, and series expansion.

## Source correspondence

* Section 2, $T_{(C,C')}$, $T_{(C,C')}^*$, $S_{(C,C')}$ — `controlledAnalysisOp`,
  `controlledSynthesisOp`, `controlledFrameOp`, `controlledFrameOp_nonneg`,
  `controlledFrameOp_isSelfAdjoint`, `hasSum_controlledFrameOp`.

## Formalization Notes

In `main.tex` line 342, $S_{(C,C')}$ is written
$T_{(C,C')} T_{(C,C')}^* x = \sum_{i \in I} C' T_i^* T_i C x$; the sum is
$T_{(C,C')}^* T_{(C,C')} x$ (`controlledAnalysisOp.symm.comp controlledAnalysisOp`).
-/

public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace
open Filter Topology

namespace Papers.arxiv_2302_07847

open CStarModule

section FrameOperators

variable {A H I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]

/-- Auxiliary Bessel, inner-product, and norm bounds for the `CFC.sqrt (C * C')`-weighted
family `i ↦ T i * CFC.sqrt (C * C')`. -/
lemma cfcSqrt_bessel_data (C C' : AdjointableEnd A H) (T : I → AdjointableEnd A H)
    (B_bd : A) (hB : IsControlledStarBesselWith C C' T B_bd) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C') :
    let W := CFC.sqrt (C * C')
    (∀ (i : I) (x y : H), ⟪(T i * W) x, (T i * W) y⟫_A = ⟪T i (C x), T i (C' y)⟫_A) ∧
    (∀ (i : I) (x : H), ((T i * W).adjoint) ((T i * W) x) = C' ((T i).adjoint (T i (C x)))) ∧
    (∀ x : H, Summable fun i : I ↦ ⟪(T i * W) x, (T i * W) x⟫_A) ∧
    (∀ x : H, ‖∑' i : I, ⟪(T i * W) x, (T i * W) x⟫_A‖ ≤ ‖B_bd‖ ^ 2 * ‖x‖ ^ 2) := by
  intro W
  have hC := hB.1
  have hC' := hB.2.1
  have hCC'_nn : 0 ≤ C * C' :=
    AdjointableEnd.mul_nonneg_of_commute hC.nonneg hC'.nonneg hCC'
  have hW_sa : IsSelfAdjoint W := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (C * C'))
  have hW_sq : W * W = C * C' := CFC.sqrt_mul_sqrt_self (C * C') hCC'_nn
  have hW_comm : ∀ i : I, W * ((T i).symm * T i) = ((T i).symm * T i) * W := fun i ↦
    (AdjointableEnd.commute_cfcSqrt_of_commute (hcommT i) (hcommT' i)).eq
  have hop_eq1 : ∀ i : I, W * ((T i).symm * T i) * W = C * ((T i).symm * T i) * C' := fun i ↦
    calc W * ((T i).symm * T i) * W = ((T i).symm * T i) * W * W := by rw [hW_comm i]
      _ = ((T i).symm * T i) * (W * W) := mul_assoc _ _ _
      _ = ((T i).symm * T i) * (C * C') := by rw [hW_sq]
      _ = (((T i).symm * T i) * C) * C' := (mul_assoc _ _ _).symm
      _ = C * ((T i).symm * T i) * C' := by rw [← hcommT i]
  have hop_eq2 : ∀ i : I, W * ((T i).symm * T i) * W = C' * ((T i).symm * T i) * C := fun i ↦
    calc W * ((T i).symm * T i) * W = ((T i).symm * T i) * W * W := by rw [hW_comm i]
      _ = ((T i).symm * T i) * (W * W) := mul_assoc _ _ _
      _ = ((T i).symm * T i) * (C * C') := by rw [hW_sq]
      _ = ((T i).symm * T i) * (C' * C) := by rw [hCC']
      _ = (((T i).symm * T i) * C') * C := (mul_assoc _ _ _).symm
      _ = C' * ((T i).symm * T i) * C := by rw [← hcommT' i]
  have hinner : ∀ (i : I) (x y : H),
      ⟪(T i * W) x, (T i * W) y⟫_A = ⟪T i (C x), T i (C' y)⟫_A := by
    intro i x y
    calc ⟪(T i * W) x, (T i * W) y⟫_A
        = ⟪W x, (T i).adjoint (T i (W y))⟫_A := (T i).inner_map_left (W x) (T i (W y))
      _ = ⟪x, W.adjoint (((T i).symm * T i) (W y))⟫_A := by
            rw [W.inner_map_left]; rfl
      _ = ⟪x, (W * ((T i).symm * T i) * W) y⟫_A := by
            rw [← AdjointableMap.symm_apply, ← AdjointableMap.star_def, hW_sa.star_eq]; rfl
      _ = ⟪x, (C * ((T i).symm * T i) * C') y⟫_A := by rw [hop_eq1 i]
      _ = ⟪C.adjoint x, ((T i).symm * T i) (C' y)⟫_A := C.inner_map_right x _
      _ = ⟪C x, ((T i).symm * T i) (C' y)⟫_A := by rw [hC.adjoint_apply]
      _ = ⟪T i (C x), T i (C' y)⟫_A := by
            rw [AdjointableMap.mul_apply, AdjointableMap.symm_apply, ← (T i).inner_map_left]
  have hterm : ∀ (i : I) (x : H),
      ((T i * W).adjoint) ((T i * W) x) = C' ((T i).adjoint (T i (C x))) := by
    intro i x
    have hlhs : ((T i * W).adjoint) ((T i * W) x) = (W * ((T i).symm * T i) * W) x := by
      have h1 : (T i * W).symm = W.symm * (T i).symm := AdjointableMap.symm_comp (T i) W
      rw [← AdjointableMap.symm_apply]
      change ((T i * W).symm * (T i * W)) x = (W * ((T i).symm * T i) * W) x
      rw [h1, ← AdjointableMap.star_def W, hW_sa.star_eq]
      simp only [mul_assoc]
    rw [hlhs, hop_eq2 i]
    rfl
  refine ⟨hinner, hterm, ?_, ?_⟩
  · intro x
    simp_rw [hinner]
    exact hB.2.2.2.1 x
  · intro x
    simp_rw [hinner]
    have hle := hB.2.2.2.2 x
    have hts_nn : 0 ≤ ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A := by
      have hrew : (fun i : I ↦ ⟪T i (C x), T i (C' x)⟫_A) =
          fun i : I ↦ ⟪(T i * W) x, (T i * W) x⟫_A := funext fun i ↦ (hinner i x x).symm
      rw [hrew]
      have hsumW : Summable fun i : I ↦ ⟪(T i * W) x, (T i * W) x⟫_A := by
        simp_rw [hinner]
        exact hB.2.2.2.1 x
      exact CStarAlgebra.isClosed_nonneg.mem_of_tendsto hsumW.hasSum
        (Eventually.of_forall fun s ↦ Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg (A := A))
    have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hts_nn
    have hbd_norm : ‖B_bd * ⟪x, x⟫_A * star B_bd‖ ≤ ‖B_bd‖ ^ 2 * ‖x‖ ^ 2 := by
      calc ‖B_bd * ⟪x, x⟫_A * star B_bd‖
          ≤ ‖B_bd * ⟪x, x⟫_A‖ * ‖star B_bd‖ := norm_mul_le _ _
        _ ≤ (‖B_bd‖ * ‖⟪x, x⟫_A‖) * ‖B_bd‖ := by
              rw [norm_star]
              gcongr
              exact norm_mul_le _ _
        _ = ‖B_bd‖ ^ 2 * ‖x‖ ^ 2 := by rw [← CStarModule.norm_sq_eq A (x := x)]; ring
    exact hnorm.trans hbd_norm

/-- The analysis operator `T_{(C,C')} : AdjointableMap A H (L2 I A H)` of a `(C, C')`-controlled
Bessel `*`-operator sequence satisfying `C * C' = C' * C` and `C, C'` commuting with
`(T i).symm * T i`. -/
@[expose] noncomputable def controlledAnalysisOp (C C' : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) (hB : IsControlledStarBessel C C' T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C') :
    AdjointableMap A H (L2 I A H) :=
  let B_bd := hB.choose
  have hB_with : IsControlledStarBesselWith C C' T B_bd := hB.choose_spec
  let data := cfcSqrt_bessel_data C C' T B_bd hB_with hCC' hcommT hcommT'
  L2.ofBessel (fun i : I ↦ T i * CFC.sqrt (C * C')) ‖B_bd‖ (norm_nonneg B_bd)
    data.2.2.1 data.2.2.2

@[simp, grind =]
lemma controlledAnalysisOp_apply (C C' : AdjointableEnd A H) (T : I → AdjointableEnd A H)
    (hB : IsControlledStarBessel C C' T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C')
    (x : H) (i : I) :
    controlledAnalysisOp C C' T hB hCC' hcommT hcommT' x i = T i (CFC.sqrt (C * C') x) := rfl

/-- The synthesis operator `T^*_{(C,C')} : AdjointableMap A (L2 I A H) H`, the adjoint of
`controlledAnalysisOp`. -/
@[expose] noncomputable def controlledSynthesisOp (C C' : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) (hB : IsControlledStarBessel C C' T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C') :
    AdjointableMap A (L2 I A H) H :=
  (controlledAnalysisOp C C' T hB hCC' hcommT hcommT').symm

lemma controlledSynthesisOp_def (C C' : AdjointableEnd A H) (T : I → AdjointableEnd A H)
    (hB : IsControlledStarBessel C C' T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C') :
    controlledSynthesisOp C C' T hB hCC' hcommT hcommT' =
      (controlledAnalysisOp C C' T hB hCC' hcommT hcommT').symm :=
  rfl

/-- Unconditional series expansion of the synthesis operator
`T^*_{(C,C')} y = ∑' i, (C * C')^{1/2} (T i)^* (y i)`. -/
theorem hasSum_controlledSynthesisOp (C C' : AdjointableEnd A H) (T : I → AdjointableEnd A H)
    (hB : IsControlledStarBessel C C' T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C') (y : L2 I A H) :
    HasSum (fun i : I ↦ (T i * CFC.sqrt (C * C')).adjoint (y i))
      (controlledSynthesisOp C C' T hB hCC' hcommT hcommT' y) := by
  rw [controlledSynthesisOp_def]
  dsimp only [controlledAnalysisOp]
  exact L2.hasSum_ofBessel_adjoint (fun i : I ↦ T i * CFC.sqrt (C * C')) ‖hB.choose‖
    (norm_nonneg hB.choose)
    (cfcSqrt_bessel_data C C' T hB.choose hB.choose_spec hCC' hcommT hcommT').2.2.1
    (cfcSqrt_bessel_data C C' T hB.choose hB.choose_spec hCC' hcommT hcommT').2.2.2 y

/-- The controlled frame operator `S_{(C,C')} := T^*_{(C,C')} ∘ T_{(C,C')} : AdjointableEnd A H`. -/
@[expose] noncomputable def controlledFrameOp (C C' : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) (hB : IsControlledStarBessel C C' T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C') :
    AdjointableEnd A H :=
  (controlledAnalysisOp C C' T hB hCC' hcommT hcommT').symm.comp
    (controlledAnalysisOp C C' T hB hCC' hcommT hcommT')

lemma controlledFrameOp_def (C C' : AdjointableEnd A H) (T : I → AdjointableEnd A H)
    (hB : IsControlledStarBessel C C' T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C') :
    controlledFrameOp C C' T hB hCC' hcommT hcommT' =
      (controlledAnalysisOp C C' T hB hCC' hcommT hcommT').symm.comp
        (controlledAnalysisOp C C' T hB hCC' hcommT hcommT') :=
  rfl

/-- `S_{(C,C')}` is positive in `AdjointableEnd A H`. -/
theorem controlledFrameOp_nonneg (C C' : AdjointableEnd A H) (T : I → AdjointableEnd A H)
    (hB : IsControlledStarBessel C C' T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C') :
    0 ≤ controlledFrameOp C C' T hB hCC' hcommT hcommT' := by
  rw [AdjointableEnd.nonneg_iff_forall_inner_self_nonneg]
  intro x
  rw [controlledFrameOp_def, AdjointableMap.inner_symm_comp_self]
  exact inner_self_nonneg

/-- `S_{(C,C')}` is self-adjoint in `AdjointableEnd A H`. -/
theorem controlledFrameOp_isSelfAdjoint (C C' : AdjointableEnd A H) (T : I → AdjointableEnd A H)
    (hB : IsControlledStarBessel C C' T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C') :
    IsSelfAdjoint (controlledFrameOp C C' T hB hCC' hcommT hcommT') :=
  IsSelfAdjoint.of_nonneg (controlledFrameOp_nonneg C C' T hB hCC' hcommT hcommT')

/-- Unconditional series expansion `HasSum (fun i ↦ C' ((T i)^* (T i (C x)))) (S_{(C,C')} x)`. -/
theorem hasSum_controlledFrameOp (C C' : AdjointableEnd A H) (T : I → AdjointableEnd A H)
    (hB : IsControlledStarBessel C C' T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C') (x : H) :
    HasSum (fun i : I ↦ C' ((T i).adjoint (T i (C x))))
      (controlledFrameOp C C' T hB hCC' hcommT hcommT' x) := by
  rw [controlledFrameOp_def]
  dsimp only [controlledAnalysisOp]
  have hs := L2.hasSum_ofBessel_comp_adjoint (fun i : I ↦ T i * CFC.sqrt (C * C')) ‖hB.choose‖
    (norm_nonneg hB.choose)
    (cfcSqrt_bessel_data C C' T hB.choose hB.choose_spec hCC' hcommT hcommT').2.2.1
    (cfcSqrt_bessel_data C C' T hB.choose hB.choose_spec hCC' hcommT hcommT').2.2.2 x
  have hterm := (cfcSqrt_bessel_data C C' T hB.choose hB.choose_spec hCC' hcommT hcommT').2.1
  simpa only [hterm] using hs

/-- Sesquilinear representation `⟪S_{(C,C')} x, y⟫_A = ∑' i, ⟪T i (C x), T i (C' y)⟫_A`. -/
theorem inner_controlledFrameOp_eq_tsum (C C' : AdjointableEnd A H) (T : I → AdjointableEnd A H)
    (hB : IsControlledStarBessel C C' T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C') (x y : H) :
    ⟪controlledFrameOp C C' T hB hCC' hcommT hcommT' x, y⟫_A =
      ∑' i : I, ⟪T i (C x), T i (C' y)⟫_A := by
  let T_op := controlledAnalysisOp C C' T hB hCC' hcommT hcommT'
  have hlhs : ⟪controlledFrameOp C C' T hB hCC' hcommT hcommT' x, y⟫_A = ⟪T_op x, T_op y⟫_A := by
    change ⟪(T_op.symm.comp T_op) x, y⟫_A = ⟪T_op x, T_op y⟫_A
    rw [AdjointableMap.comp_apply, AdjointableMap.symm_apply, ← T_op.inner_map_right]
  rw [hlhs, L2.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  have hinner := (cfcSqrt_bessel_data C C' T hB.choose hB.choose_spec hCC' hcommT hcommT').1
  simpa only [T_op, controlledAnalysisOp_apply, AdjointableMap.mul_apply] using hinner i x y

/-- Quadratic form representation `⟪x, S_{(C,C')} x⟫_A = ∑' i, ⟪T i (C x), T i (C' x)⟫_A`. -/
theorem inner_self_controlledFrameOp_eq_tsum (C C' : AdjointableEnd A H)
    (T : I → AdjointableEnd A H) (hB : IsControlledStarBessel C C' T) (hCC' : C * C' = C' * C)
    (hcommT : ∀ i : I, C * ((T i).symm * T i) = ((T i).symm * T i) * C)
    (hcommT' : ∀ i : I, C' * ((T i).symm * T i) = ((T i).symm * T i) * C') (x : H) :
    ⟪x, controlledFrameOp C C' T hB hCC' hcommT hcommT' x⟫_A =
      ∑' i : I, ⟪T i (C x), T i (C' x)⟫_A := by
  have hsa := controlledFrameOp_isSelfAdjoint C C' T hB hCC' hcommT hcommT'
  have hlhs : ⟪x, controlledFrameOp C C' T hB hCC' hcommT hcommT' x⟫_A =
      ⟪controlledFrameOp C C' T hB hCC' hcommT hcommT' x, x⟫_A := by
    calc ⟪x, controlledFrameOp C C' T hB hCC' hcommT hcommT' x⟫_A
        = ⟪(controlledFrameOp C C' T hB hCC' hcommT hcommT').adjoint x, x⟫_A :=
            AdjointableMap.inner_map_right _ x x
      _ = ⟪controlledFrameOp C C' T hB hCC' hcommT hcommT' x, x⟫_A := by
            rw [← AdjointableMap.symm_apply, ← AdjointableMap.star_def, hsa.star_eq]
  rw [hlhs]
  exact inner_controlledFrameOp_eq_tsum C C' T hB hCC' hcommT hcommT' x x

end FrameOperators

end Papers.arxiv_2302_07847
