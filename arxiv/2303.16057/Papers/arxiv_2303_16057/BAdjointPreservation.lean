module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaimae Mezzat, Samir Kabbaj, Abdelkarim
   Bourouihia, "$K$-$b$-frames for Hilbert spaces and the $b$-adjoint operator",
   arXiv:2303.16057, https://arxiv.org/abs/2303.16057. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Papers.arxiv_2303_16057.BAdjointExamples
public import Papers.arxiv_2303_16057.Stability
import Mathlib.Analysis.PSeries

/-!
# Preservation of $b$-Frames and $K$-$b$-Frames Under $b$-Adjoint Operators

This module formalizes the frame-preservation theory for operators admitting a $b$-adjoint in
Chaimae Mezzat, Samir Kabbaj, and Abdelkarim Bourouihia, *"$K$-$b$-frames for Hilbert spaces and
the $b$-adjoint operator"* (`arXiv:2303.16057v1`), under standard Lean axioms.

## Main declarations

* **Preservation of $b$-frames under $b$-adjoints**:
  `IsBFrameWithBounds.isKBFrameWithBounds_adjoint_of_isBAdjointOn`,
  `IsBFrameWithBounds.isKBFrame_adjoint_of_isBAdjointOn`,
  `IsBFrameWithBounds.isKBFrameWithBounds_adjoint_of_isBAdjoint`,
  `IsBFrame.isKBFrame_adjoint_of_isBAdjoint`,
  `IsBOrthonormalBasis.isKBFrame_bAdjointOn_of_isBBessel`,
  `IsBOrthonormalBasis.isKBFrame_bAdjointOn_of_summable`, and counterexample
  `exists_isBFrame_bAdjoint_upper_lt_lower`.
* **Closed-range $b$-adjoints and Moore–Penrose lower bounds**:
  `IsBFrameWithBounds.isKBFrameOnWithBounds_ker_orthogonal_of_isBAdjointOn`,
  `IsBFrameWithBounds.isKBFrameOnWithBounds_range_of_isSelfAdjoint_isBAdjointOn`,
  `IsBFrameWithBounds.isBFrameWithBounds_of_injective_closedRange_isBAdjointOn`,
  `IsBFrameWithBounds.isBFrameWithBounds_of_injective_closedRange_isBAdjoint`, and counterexamples
  `exists_isBFrame_closedRange_bAdjoint_not_isBFrameOn_range` and
  `exists_isBFrame_bAdjoint_not_lower_bound_without_A`.
* **Preservation of $K$-$b$-frames under $b$-adjoints**:
  `IsKBFrameWithBounds.comp_adjoint_of_isBAdjointOn`,
  `IsKBFrameWithBounds.isKBFrame_comp_adjoint_of_isBAdjointOn`,
  `IsKBFrameWithBounds.comp_adjoint_of_isBAdjoint`,
  `IsKBFrame.isKBFrame_comp_adjoint_of_isBAdjoint`,
  `IsKBFrameWithBounds.isKBFrame_bAdjointOn_of_isBBessel`,
  `IsKBFrameWithBounds.isKBFrame_bAdjointOn_of_summable`, and infinite-dimensional joint witness
  `exists_infiniteDimensional_kbFrame_bAdjoint_joint_witness`.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2303_16057

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- Exact frame bounds for `fun i ↦ (U ⟨x i, hx_mem i⟩ : B)` when `x : ι → B` is an
`(A, B₀)`-$b$-frame supported in `X ≤ B`, `V : Z →L[𝕜] Z` is a $b$-adjoint of `U : X →L[𝕜] X` on
`X`, and `A ≤ B₀ * ‖V‖ ^ 2`. -/
theorem IsBFrameWithBounds.isKBFrameWithBounds_adjoint_of_isBAdjointOn
    {b : H →L[𝕜] B →L[𝕜] Z} {X : Submodule 𝕜 B} {U : X →L[𝕜] X} {V : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ}
    (hx : IsBFrameWithBounds b x A B₀) (hx_mem : ∀ i : ι, x i ∈ X)
    (hV : IsBAdjointOn b X U V) (hle : A ≤ B₀ * ‖V‖ ^ 2) :
    IsKBFrameWithBounds b V.adjoint (fun i ↦ (U ⟨x i, hx_mem i⟩ : B)) A (B₀ * ‖V‖ ^ 2) := by
  obtain ⟨hA_pos, hAB_le, hbound⟩ := isBFrameWithBounds_iff.mp hx
  refine isKBFrameWithBounds_iff.mpr ⟨hA_pos, hle, fun z ↦ ?_⟩
  have hterm : (fun i : ι ↦ ‖bDual b z (U ⟨x i, hx_mem i⟩ : B)‖ ^ 2) =
      fun i : ι ↦ ‖bDual b (V z) (x i)‖ ^ 2 := by
    ext i; rw [← isBAdjointOn_iff.mp hV ⟨x i, hx_mem i⟩ z]
  rw [hterm, adjoint_adjoint]
  obtain ⟨hsumm, hlow, hupp⟩ := hbound (V z)
  refine ⟨hsumm, hlow, hupp.trans ?_⟩
  have hVz : ‖V z‖ ≤ ‖V‖ * ‖z‖ := V.le_opNorm z
  calc
    B₀ * ‖V z‖ ^ 2 ≤ B₀ * (‖V‖ * ‖z‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hVz 2) (hA_pos.trans_le hAB_le).le
    _ = B₀ * ‖V‖ ^ 2 * ‖z‖ ^ 2 := by ring

/-- Unconditional upper frame bound `max A (B₀ * ‖V‖ ^ 2)` for `fun i ↦ (U ⟨x i, hx_mem i⟩ : B)`
for any `(A, B₀)`-$b$-frame `x` supported in `X` and any $b$-adjoint `V` of `U : X →L[𝕜] X`,
including when `0 ≤ ‖V‖ < √(A / B₀)`. -/
theorem IsBFrameWithBounds.isKBFrame_adjoint_of_isBAdjointOn
    {b : H →L[𝕜] B →L[𝕜] Z} {X : Submodule 𝕜 B} {U : X →L[𝕜] X} {V : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ}
    (hx : IsBFrameWithBounds b x A B₀) (hx_mem : ∀ i : ι, x i ∈ X)
    (hV : IsBAdjointOn b X U V) :
    IsKBFrameWithBounds b V.adjoint (fun i ↦ (U ⟨x i, hx_mem i⟩ : B))
      A (max A (B₀ * ‖V‖ ^ 2)) := by
  obtain ⟨hA_pos, hAB_le, hbound⟩ := isBFrameWithBounds_iff.mp hx
  refine isKBFrameWithBounds_iff.mpr ⟨hA_pos, le_max_left _ _, fun z ↦ ?_⟩
  have hterm : (fun i : ι ↦ ‖bDual b z (U ⟨x i, hx_mem i⟩ : B)‖ ^ 2) =
      fun i : ι ↦ ‖bDual b (V z) (x i)‖ ^ 2 := by
    ext i; rw [← isBAdjointOn_iff.mp hV ⟨x i, hx_mem i⟩ z]
  rw [hterm, adjoint_adjoint]
  obtain ⟨hsumm, hlow, hupp⟩ := hbound (V z)
  refine ⟨hsumm, hlow, hupp.trans ?_⟩
  have hVz : ‖V z‖ ≤ ‖V‖ * ‖z‖ := V.le_opNorm z
  calc
    B₀ * ‖V z‖ ^ 2 ≤ B₀ * (‖V‖ * ‖z‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hVz 2) (hA_pos.trans_le hAB_le).le
    _ = B₀ * ‖V‖ ^ 2 * ‖z‖ ^ 2 := by ring
    _ ≤ max A (B₀ * ‖V‖ ^ 2) * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private def liftTopCLM (U : B →L[𝕜] B) : (⊤ : Submodule 𝕜 B) →L[𝕜] (⊤ : Submodule 𝕜 B) where
  toLinearMap :=
    { toFun := fun u ↦ ⟨U u.1, Submodule.mem_top⟩
      map_add' := fun u v ↦ Subtype.ext (U.map_add u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (U.map_smul c u.1) }
  cont := (U.continuous.comp continuous_subtype_val).subtype_mk _

private lemma isBAdjointOn_liftTopCLM {b : H →L[𝕜] B →L[𝕜] Z} {U : B →L[𝕜] B} {V : Z →L[𝕜] Z}
    (hV : IsBAdjoint b U V) : IsBAdjointOn b ⊤ (liftTopCLM U) V :=
  isBAdjointOn_iff.mpr fun u z ↦ isBAdjoint_iff.mp hV u.1 z

/-- Global `IsBAdjoint` specialization with exact bounds `(A, B₀ * ‖V‖ ^ 2)` when
`A ≤ B₀ * ‖V‖ ^ 2`. -/
theorem IsBFrameWithBounds.isKBFrameWithBounds_adjoint_of_isBAdjoint
    {b : H →L[𝕜] B →L[𝕜] Z} {U : B →L[𝕜] B} {V : Z →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ}
    (hx : IsBFrameWithBounds b x A B₀) (hV : IsBAdjoint b U V) (hle : A ≤ B₀ * ‖V‖ ^ 2) :
    IsKBFrameWithBounds b V.adjoint (fun i ↦ U (x i)) A (B₀ * ‖V‖ ^ 2) := by
  simpa [liftTopCLM] using hx.isKBFrameWithBounds_adjoint_of_isBAdjointOn
    (fun _ ↦ Submodule.mem_top) (isBAdjointOn_liftTopCLM hV) hle

/-- Global `IsBAdjoint` specialization without norm restrictions. -/
theorem IsBFrame.isKBFrame_adjoint_of_isBAdjoint
    {b : H →L[𝕜] B →L[𝕜] Z} {U : B →L[𝕜] B} {V : Z →L[𝕜] Z} {x : ι → B}
    (hx : IsBFrame b x) (hV : IsBAdjoint b U V) :
    IsKBFrame b V.adjoint (fun i ↦ U (x i)) := by
  obtain ⟨A, B₀, hBx⟩ := isBFrame_iff.mp hx
  exact isKBFrame_iff.mpr
    ⟨_, _, hBx.isKBFrame_adjoint_of_isBAdjointOn (fun _ ↦ Submodule.mem_top)
      (isBAdjointOn_liftTopCLM hV)⟩

/-- Preservation of the $b$-frame property on a $b$-orthonormal basis `x` when
`i ↦ (U (bClosedSpanElem x i) : B)` is $b$-Besselian, using the canonical $b$-adjoint
`bAdjointOn b (bClosedSpan 𝕜 x) U`. -/
theorem IsBOrthonormalBasis.isKBFrame_bAdjointOn_of_isBBessel
    {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x)
    (hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B))) :
    IsKBFrame b (bAdjointOn b (bClosedSpan 𝕜 x) U).adjoint
      (fun i ↦ (U ⟨x i, mem_bClosedSpan_range x i⟩ : B)) := by
  obtain ⟨V, hV, -⟩ := existsUnique_isBAdjointOn_of_isBBessel hx U hu
  have hadj := isBAdjointOn_bAdjointOn (b := b) (X := bClosedSpan 𝕜 x) (U := U) ⟨V, hV⟩
  have hframe1 : IsBFrameWithBounds b x 1 1 :=
    isBFrameWithBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun z ↦
      ⟨hx.isBOrthonormal.summable_norm_bDual_sq z,
        by rw [hx.tsum_norm_bDual_sq z, one_mul],
        by rw [hx.tsum_norm_bDual_sq z, one_mul]⟩⟩
  exact isKBFrame_iff.mpr ⟨_, _, hframe1.isKBFrame_adjoint_of_isBAdjointOn
    (fun i ↦ mem_bClosedSpan_range x i) hadj⟩

/-- Preservation of the $b$-frame property on a $b$-orthonormal basis with summable norms, using
the canonical $b$-adjoint `bAdjointOn b (bClosedSpan 𝕜 x) U`. -/
theorem IsBOrthonormalBasis.isKBFrame_bAdjointOn_of_summable
    {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) (hsumm : Summable (fun i : ι ↦ ‖x i‖))
    (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    IsKBFrame b (bAdjointOn b (bClosedSpan 𝕜 x) U).adjoint
      (fun i ↦ (U ⟨x i, mem_bClosedSpan_range x i⟩ : B)) :=
  hx.isKBFrame_bAdjointOn_of_isBBessel U (isBBessel_apply_of_summable b hsumm U)

/-- Counterexample showing that `A ≤ B₀ * ‖U^b‖ ^ 2` need not hold unconditionally when
preserving $b$-frames: on `H = B = Z = ℂ` with `U = (1 / 2 : ℂ) • id`, `x` is a
`(1, 1)`-$b$-frame and a $b$-orthonormal basis with `U^b = U`, so `B₀ * ‖U^b‖ ^ 2 = 1 / 4 < 1 =
  A`. -/
theorem exists_isBFrame_bAdjoint_upper_lt_lower :
    ∃ (b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (U V : ℂ →L[ℂ] ℂ) (x : Fin 1 → ℂ),
      DenseRange (fun p : ℂ × ℂ ↦ b p.1 p.2) ∧
      IsBOrthonormalBasis b x ∧
      IsBFrameWithBounds b x 1 1 ∧
      IsBAdjoint b U V ∧
      1 * ‖V‖ ^ 2 < (1 : ℝ) := by
  let b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  let x : Fin 1 → ℂ := fun _ ↦ 1
  let U : ℂ →L[ℂ] ℂ := (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hdense : DenseRange (fun p : ℂ × ℂ ↦ b p.1 p.2) :=
    Function.Surjective.denseRange fun z ↦ ⟨(1, z), by simp [b]⟩
  have hbDual : ∀ (z u : ℂ), bDual b z u = starRingEnd ℂ u * z := fun z u ↦
    ext_inner_right ℂ fun h ↦ by
      rw [inner_bDual_left]
      simp [b, RCLike.inner_apply]
      ring
  have hx : IsBFrameWithBounds b x 1 1 :=
    isBFrameWithBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun z ↦
      ⟨Summable.of_finite, by simp [x, hbDual], by simp [x, hbDual]⟩⟩
  have horth : IsBOrthonormal b x := isBOrthonormal_iff.mpr fun h i j ↦ by
    rw [Subsingleton.elim i j]
    simp [x, b, hbDual]
  have hV : IsBAdjoint b U U := isBAdjoint_iff.mpr fun u z ↦ by
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
    simp [U, hbDual, h2]
    ring
  have hnormV : ‖U‖ = 1 / 2 := by
    rw [norm_smul, ContinuousLinearMap.norm_id]
    norm_num
  refine ⟨b, U, U, x, hdense, horth.isBOrthonormalBasis_of_isBComplete hx.isBComplete, hx, hV, ?_⟩
  rw [hnormV]
  norm_num

/-- Subspace $b$-frame preservation on `V.kerᗮ` for a closed-range nonzero $b$-adjoint: if `x` is
an `(A, B₀)`-$b$-frame supported in `X` and `V : Z →L[𝕜] Z` is a nonzero closed-range $b$-adjoint
of `U : X →L[𝕜] X`, then `fun i ↦ (U ⟨x i, hx_mem i⟩ : B)` is an
`(A * ‖V.moorePenrose hV_closed‖⁻¹ ^ 2, B₀ * ‖V‖ ^ 2)`-$b$-frame on `V.kerᗮ`. -/
theorem IsBFrameWithBounds.isKBFrameOnWithBounds_ker_orthogonal_of_isBAdjointOn
    {b : H →L[𝕜] B →L[𝕜] Z} {X : Submodule 𝕜 B} {U : X →L[𝕜] X} {V : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ}
    (hx : IsBFrameWithBounds b x A B₀) (hx_mem : ∀ i : ι, x i ∈ X)
    (hV : IsBAdjointOn b X U V) (hV_closed : IsClosed (V.range : Set Z)) (hV_ne : V ≠ 0) :
    IsKBFrameOnWithBounds b (ContinuousLinearMap.id 𝕜 Z) V.kerᗮ
      (fun i ↦ (U ⟨x i, hx_mem i⟩ : B))
      (A * ‖V.moorePenrose hV_closed‖⁻¹ ^ 2) (B₀ * ‖V‖ ^ 2) := by
  obtain ⟨hA_pos, hAB_le, hbound⟩ := isBFrameWithBounds_iff.mp hx
  obtain ⟨z₀, hz₀⟩ := ContinuousLinearMap.exists_ne_zero hV_ne
  have hz₀_mem : V z₀ ∈ V.range := ⟨z₀, rfl⟩
  have hmp_apply : V (V.moorePenrose hV_closed (V z₀)) = V z₀ :=
    V.apply_moorePenrose_of_mem_range hV_closed hz₀_mem
  have hprod_ge_one : 1 ≤ ‖V‖ * ‖V.moorePenrose hV_closed‖ := by
    have hnorm : ‖V z₀‖ ≤ ‖V‖ * (‖V.moorePenrose hV_closed‖ * ‖V z₀‖) := by
      calc
        ‖V z₀‖ = ‖V (V.moorePenrose hV_closed (V z₀))‖ := by rw [hmp_apply]
        _ ≤ ‖V‖ * ‖V.moorePenrose hV_closed (V z₀)‖ := V.le_opNorm _
        _ ≤ ‖V‖ * (‖V.moorePenrose hV_closed‖ * ‖V z₀‖) :=
            mul_le_mul_of_nonneg_left ((V.moorePenrose hV_closed).le_opNorm _) (norm_nonneg V)
    have hz₀_pos : 0 < ‖V z₀‖ := norm_pos_iff.mpr hz₀
    nlinarith
  have hmp_pos : 0 < ‖V.moorePenrose hV_closed‖ := by
    by_contra hle0
    have h0 : ‖V.moorePenrose hV_closed‖ = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg _)
    rw [h0, mul_zero] at hprod_ge_one
    linarith
  have hV_pos : 0 < ‖V‖ := by
    by_contra hle0
    have h0 : ‖V‖ = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg _)
    rw [h0, zero_mul] at hprod_ge_one
    linarith
  have hinv_le : ‖V.moorePenrose hV_closed‖⁻¹ ≤ ‖V‖ := by
    rw [inv_le_iff_one_le_mul₀' hmp_pos]
    simpa [mul_comm] using hprod_ge_one
  have hle_bounds : A * ‖V.moorePenrose hV_closed‖⁻¹ ^ 2 ≤ B₀ * ‖V‖ ^ 2 :=
    mul_le_mul hAB_le (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv_le 2)
      (sq_nonneg _) (hA_pos.trans_le hAB_le).le
  refine isKBFrameOnWithBounds_iff.mpr
    ⟨mul_pos hA_pos (sq_pos_of_pos (inv_pos.mpr hmp_pos)), hle_bounds, fun z hz ↦ ?_⟩
  have hterm : (fun i : ι ↦ ‖bDual b z (U ⟨x i, hx_mem i⟩ : B)‖ ^ 2) =
      fun i : ι ↦ ‖bDual b (V z) (x i)‖ ^ 2 := by
    ext i; rw [← isBAdjointOn_iff.mp hV ⟨x i, hx_mem i⟩ z]
  rw [hterm, adjoint_id, ContinuousLinearMap.id_apply]
  obtain ⟨hsumm, hlow, hupp⟩ := hbound (V z)
  have hz_eq : V.moorePenrose hV_closed (V z) = z := by
    have hcomp := DFunLike.congr_fun
      (V.moorePenrose_comp_eq_starProjection_ker_orthogonal hV_closed) z
    simpa only [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hz]
      using hcomp
  have hz_le : ‖z‖ ≤ ‖V.moorePenrose hV_closed‖ * ‖V z‖ := by
    calc
      ‖z‖ = ‖V.moorePenrose hV_closed (V z)‖ := by rw [hz_eq]
      _ ≤ ‖V.moorePenrose hV_closed‖ * ‖V z‖ := (V.moorePenrose hV_closed).le_opNorm _
  have hinv_norm : ‖V.moorePenrose hV_closed‖⁻¹ * ‖z‖ ≤ ‖V z‖ := by
    rw [inv_mul_le_iff₀ hmp_pos]
    exact hz_le
  refine ⟨hsumm, ?_, hupp.trans ?_⟩
  · calc
      A * ‖V.moorePenrose hV_closed‖⁻¹ ^ 2 * ‖z‖ ^ 2
          = A * (‖V.moorePenrose hV_closed‖⁻¹ * ‖z‖) ^ 2 := by ring
      _ ≤ A * ‖V z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hmp_pos.le) (norm_nonneg z)) hinv_norm 2)
            hA_pos.le
      _ ≤ ∑' i, ‖bDual b (V z) (x i)‖ ^ 2 := hlow
  · have hVz : ‖V z‖ ≤ ‖V‖ * ‖z‖ := V.le_opNorm z
    calc
      B₀ * ‖V z‖ ^ 2 ≤ B₀ * (‖V‖ * ‖z‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hVz 2)
          (hA_pos.trans_le hAB_le).le
      _ = B₀ * ‖V‖ ^ 2 * ‖z‖ ^ 2 := by ring

/-- Subspace $b$-frame preservation on `V.range` for self-adjoint closed-range $b$-adjoints:
when `V` is self-adjoint with closed range (`V.kerᗮ = V.range`), `fun i ↦ (U ⟨x i, hx_mem i⟩ : B)`
is an `(A * ‖V.moorePenrose hV_closed‖⁻¹ ^ 2, B₀ * ‖V‖ ^ 2)`-$b$-frame on `V.range`. -/
theorem IsBFrameWithBounds.isKBFrameOnWithBounds_range_of_isSelfAdjoint_isBAdjointOn
    {b : H →L[𝕜] B →L[𝕜] Z} {X : Submodule 𝕜 B} {U : X →L[𝕜] X} {V : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ}
    (hx : IsBFrameWithBounds b x A B₀) (hx_mem : ∀ i : ι, x i ∈ X)
    (hV : IsBAdjointOn b X U V) (hV_sa : IsSelfAdjoint V)
    (hV_closed : IsClosed (V.range : Set Z)) (hV_ne : V ≠ 0) :
    IsKBFrameOnWithBounds b (ContinuousLinearMap.id 𝕜 Z) V.range
      (fun i ↦ (U ⟨x i, hx_mem i⟩ : B))
      (A * ‖V.moorePenrose hV_closed‖⁻¹ ^ 2) (B₀ * ‖V‖ ^ 2) := by
  have hker_eq : V.kerᗮ = V.range := by
    have hadj : V.adjoint = V := hV_sa
    have h1 := ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range V hV_closed
    rw [hadj] at h1
    exact h1.symm
  rw [← hker_eq]
  exact hx.isKBFrameOnWithBounds_ker_orthogonal_of_isBAdjointOn hx_mem hV hV_closed hV_ne

/-- Global $b$-frame preservation when the $b$-adjoint `V` is injective with closed range: on a
nontrivial Hilbert space `Z`, `V.kerᗮ = ⊤` and `fun i ↦ (U ⟨x i, hx_mem i⟩ : B)` is a global
`(A * ‖V.moorePenrose hV_closed‖⁻¹ ^ 2, B₀ * ‖V‖ ^ 2)`-$b$-frame for `Z`. -/
theorem IsBFrameWithBounds.isBFrameWithBounds_of_injective_closedRange_isBAdjointOn [Nontrivial Z]
    {b : H →L[𝕜] B →L[𝕜] Z} {X : Submodule 𝕜 B} {U : X →L[𝕜] X} {V : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ}
    (hx : IsBFrameWithBounds b x A B₀) (hx_mem : ∀ i : ι, x i ∈ X)
    (hV : IsBAdjointOn b X U V) (hV_inj : Function.Injective V)
    (hV_closed : IsClosed (V.range : Set Z)) :
    IsBFrameWithBounds b (fun i ↦ (U ⟨x i, hx_mem i⟩ : B))
      (A * ‖V.moorePenrose hV_closed‖⁻¹ ^ 2) (B₀ * ‖V‖ ^ 2) := by
  have hV_ne : V ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := exists_ne (0 : Z)
    exact hz (hV_inj (by simp [h0]))
  have hker_bot : V.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker, coe_coe] at hz
    exact hV_inj (hz.trans V.map_zero.symm)
  have hker_orth_top : V.kerᗮ = ⊤ := by rw [hker_bot, Submodule.bot_orthogonal_eq_top]
  have hsub := hx.isKBFrameOnWithBounds_ker_orthogonal_of_isBAdjointOn hx_mem hV hV_closed hV_ne
  rw [hker_orth_top, isKBFrameOnWithBounds_top_iff, isKBFrameWithBounds_id_iff] at hsub
  exact hsub

/-- Global `IsBAdjoint` specialization when `V` is injective with closed range. -/
theorem IsBFrameWithBounds.isBFrameWithBounds_of_injective_closedRange_isBAdjoint [Nontrivial Z]
    {b : H →L[𝕜] B →L[𝕜] Z} {U : B →L[𝕜] B} {V : Z →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ}
    (hx : IsBFrameWithBounds b x A B₀) (hV : IsBAdjoint b U V)
    (hV_inj : Function.Injective V) (hV_closed : IsClosed (V.range : Set Z)) :
    IsBFrameWithBounds b (fun i ↦ U (x i))
      (A * ‖V.moorePenrose hV_closed‖⁻¹ ^ 2) (B₀ * ‖V‖ ^ 2) := by
  simpa [liftTopCLM] using hx.isBFrameWithBounds_of_injective_closedRange_isBAdjointOn
    (fun _ ↦ Submodule.mem_top) (isBAdjointOn_liftTopCLM hV) hV_inj hV_closed

/-- Counterexample showing that `U ∘ x` need not be a $b$-frame on `V.range` for a non-self-adjoint
closed-range $b$-adjoint `V`: on `EuclideanSpace ℂ (Fin 2)` with
`b(h, u) = (h₀ u₀ + h₁ u₀, h₀ u₁)`, `U(x₀, x₁) = (x₁, 0)` has nonzero closed-range $b$-adjoint
`V(z₀, z₁) = (0, z₀)` satisfying `V e₁ = 0` for `e₁ = (0, 1) ∈ V.range`. -/
theorem exists_isBFrame_closedRange_bAdjoint_not_isBFrameOn_range :
    ∃ (b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2))
      (U V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (x : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      DenseRange (fun p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) ↦ b p.1 p.2) ∧
      IsBComplete b x ∧
      IsBFrameWithBounds b x 1 2 ∧
      IsBAdjoint b U V ∧
      IsClosed (V.range : Set (EuclideanSpace ℂ (Fin 2))) ∧
      V ≠ 0 ∧
      ¬ IsKBFrameOn b (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) V.range
          (fun i ↦ U (x i)) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  let e₁ : E := WithLp.toLp 2 ![0, 1]
  have hproj0 : ∀ w : E, EuclideanSpace.proj 0 w = w 0 := fun _ ↦ rfl
  have hproj1 : ∀ w : E, EuclideanSpace.proj 1 w = w 1 := fun _ ↦ rfl
  have hadd_apply : ∀ (u v : E) (i : Fin 2), (u + v) i = u i + v i := fun _ _ _ ↦ rfl
  have hsmul_apply : ∀ (c : ℂ) (u : E) (i : Fin 2), (c • u) i = c * u i := fun _ _ _ ↦ rfl
  let b : E →L[ℂ] E →L[ℂ] E :=
    (EuclideanSpace.proj 0).smulRight ((EuclideanSpace.proj 0).smulRight e₀) +
    (EuclideanSpace.proj 1).smulRight ((EuclideanSpace.proj 1).smulRight e₀) +
    (EuclideanSpace.proj 0).smulRight ((EuclideanSpace.proj 1).smulRight e₁)
  let U : E →L[ℂ] E := (EuclideanSpace.proj 1).smulRight e₀
  let V : E →L[ℂ] E := (EuclideanSpace.proj 0).smulRight e₁
  let x : Fin 2 → E := ![e₀, e₁]
  have hb_apply : ∀ (h u : E), b h u = WithLp.toLp 2 ![h 0 * u 0 + h 1 * u 1, h 0 * u 1] :=
    fun h u ↦ by
      ext i; fin_cases i <;>
        simp [b, e₀, e₁, hproj0, hproj1, hadd_apply, hsmul_apply]
  have hdense : DenseRange (fun p : E × E ↦ b p.1 p.2) :=
    Function.Surjective.denseRange fun z ↦ ⟨(e₀, z), by
      ext i; fin_cases i <;> simp [hb_apply, e₀]⟩
  have hU_apply : ∀ u : E, U u = WithLp.toLp 2 ![u 1, 0] := fun u ↦ by
    ext i; fin_cases i <;> simp [U, e₀, hproj1, hsmul_apply]
  have hV_apply : ∀ z : E, V z = WithLp.toLp 2 ![0, z 0] := fun z ↦ by
    ext i; fin_cases i <;> simp [V, e₁, hproj0, hsmul_apply]
  have hbDual_apply : ∀ (z u : E),
      bDual b z u =
        WithLp.toLp 2 ![starRingEnd ℂ (u 0) * z 0 + starRingEnd ℂ (u 1) * z 1,
          starRingEnd ℂ (u 1) * z 0] := fun z u ↦
    ext_inner_right ℂ fun h ↦ by
      rw [inner_bDual_left, hb_apply, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        map_add, map_mul, starRingEnd_self_apply]
      ring
  have hx0 : ∀ z : E, bDual b z (x 0) = WithLp.toLp 2 ![z 0, 0] := fun z ↦ by
    ext k; fin_cases k <;> simp [x, e₀, hbDual_apply]
  have hx1 : ∀ z : E, bDual b z (x 1) = WithLp.toLp 2 ![z 1, z 0] := fun z ↦ by
    ext k; fin_cases k <;> simp [x, e₁, hbDual_apply]
  have hx : IsBFrameWithBounds b x 1 2 := by
    refine isBFrameWithBounds_iff.mpr ⟨zero_lt_one, by norm_num, fun z ↦
      ⟨Summable.of_finite, ?_, ?_⟩⟩
    · rw [tsum_fintype, Fin.sum_univ_two, hx0, hx1, one_mul,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]
    · rw [tsum_fintype, Fin.sum_univ_two, hx0, hx1,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]
  have hV : IsBAdjoint b U V := isBAdjoint_iff.mpr fun u z ↦ by
    ext k; fin_cases k <;> simp [hU_apply, hV_apply, hbDual_apply]
  have hV_ne : V ≠ 0 := by
    intro h0
    have he := congrArg (fun T : E →L[ℂ] E ↦ (T e₀) 1) h0
    simp [hV_apply, e₀] at he
  have he1_mem : e₁ ∈ V.range := ⟨e₀, by ext k; fin_cases k <;> simp [hV_apply, e₀, e₁]⟩
  refine ⟨b, U, V, x, hdense, hx.isBComplete, hx, hV,
    Submodule.isClosed_of_finiteDimensional _, hV_ne, fun hOn ↦ ?_⟩
  obtain ⟨A, B₀, hOnAB⟩ := isKBFrameOn_iff.mp hOn
  obtain ⟨hA, _, hbound⟩ := isKBFrameOnWithBounds_iff.mp hOnAB
  have h1 := (hbound he1_mem).2.1
  have h0_term : bDual b e₁ (U (x 0)) = 0 := by
    have hUx0 : U (x 0) = 0 := by ext k; fin_cases k <;> simp [x, e₀, hU_apply]
    rw [hUx0, bDual_zero_right]
  have h1_term : bDual b e₁ (U (x 1)) = 0 := by
    have hUx1 : U (x 1) = e₀ := by ext k; fin_cases k <;> simp [x, e₀, e₁, hU_apply]
    rw [hUx1]; ext k; fin_cases k <;> simp [e₀, e₁, hbDual_apply]
  have he1_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₁]
    nlinarith [norm_nonneg e₁]
  rw [tsum_fintype, Fin.sum_univ_two, adjoint_id, ContinuousLinearMap.id_apply,
    h0_term, h1_term, he1_norm] at h1
  simp at h1
  linarith

/-- Counterexample showing that the lower frame bound `A` cannot be omitted from
`A * ‖V.moorePenrose hV_closed‖⁻¹ ^ 2` when `0 < A < 1`: on `ℂ` with `A = B₀ = 1 / 2` and
`U = V = id`, `{U x_i}` fails to satisfy `IsBFrameWithBounds` with lower bound
`‖V.moorePenrose hV_closed‖⁻¹ ^ 2 = 1`. -/
theorem exists_isBFrame_bAdjoint_not_lower_bound_without_A :
    ∃ (b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (U V : ℂ →L[ℂ] ℂ) (x : ℕ → ℂ)
      (hV_closed : IsClosed (V.range : Set ℂ)),
      DenseRange (fun p : ℂ × ℂ ↦ b p.1 p.2) ∧
      IsBComplete b x ∧
      IsBFrameWithBounds b x (1 / 2) (1 / 2) ∧
      IsBAdjoint b U V ∧
      V ≠ 0 ∧
      ¬ IsBFrameWithBounds b (fun i ↦ U (x i))
          (‖V.moorePenrose hV_closed‖⁻¹ ^ 2) ((1 / 2) * ‖V‖ ^ 2) := by
  let b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  let x : ℕ → ℂ := fun n ↦ if n = 0 then (Real.sqrt (1 / 2) : ℂ) else 0
  let U : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
  have hV_closed : IsClosed (U.range : Set ℂ) := Submodule.isClosed_of_finiteDimensional _
  have hdense : DenseRange (fun p : ℂ × ℂ ↦ b p.1 p.2) :=
    Function.Surjective.denseRange fun z ↦ ⟨(1, z), by simp [b]⟩
  have hbDual : ∀ (z u : ℂ), bDual b z u = starRingEnd ℂ u * z := fun z u ↦
    ext_inner_right ℂ fun h ↦ by
      rw [inner_bDual_left]
      simp [b, RCLike.inner_apply]
      ring
  have hsqrt_sq : ‖(Real.sqrt (1 / 2) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
  have hx : IsBFrameWithBounds b x (1 / 2) (1 / 2) := by
    refine isBFrameWithBounds_iff.mpr ⟨by norm_num, le_rfl, fun z ↦ ?_⟩
    have hterm : (fun i : ℕ ↦ ‖bDual b z (x i)‖ ^ 2) =
        fun i : ℕ ↦ if i = 0 then (1 / 2) * ‖z‖ ^ 2 else 0 := by
      ext i
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte, x, hbDual, norm_mul, RCLike.norm_conj, mul_pow, hsqrt_sq]
      · simp [x, hbDual, hi]
    rw [hterm]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun i hi ↦
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finset.notMem_singleton.mp hi), ?_, ?_⟩ <;> simp
  have hV : IsBAdjoint b U U := isBAdjoint_iff.mpr fun u z ↦ by simp [U, hbDual]
  have hV_ne : U ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) h0
    simp [U] at h1
  have hmp : U.moorePenrose hV_closed = U :=
    ((U.eq_moorePenrose_iff_isMoorePenroseInverse hV_closed U).mp
      ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩).symm
  have hnormU : ‖U‖ = 1 := ContinuousLinearMap.norm_id
  refine ⟨b, U, U, x, hV_closed, hdense, hx.isBComplete, hx, hV, hV_ne, fun hFrame ↦ ?_⟩
  have hle := (isBFrameWithBounds_iff.mp hFrame).2.1
  rw [hmp, hnormU] at hle
  norm_num at hle

/-- Exact bounds for `K`-$b$-frame preservation when `A ≤ B₀ * ‖V‖ ^ 2`: if `x : ι → B` is an
`(A, B₀)`-$K$-$b$-frame supported in `X ≤ B`, `V : Z →L[𝕜] Z` is a $b$-adjoint of `U : X →L[𝕜] X`
on `X`, and `A ≤ B₀ * ‖V‖ ^ 2`, then `fun i ↦ (U ⟨x i, hx_mem i⟩ : B)` is an
`(A, B₀ * ‖V‖ ^ 2)`-`(V.adjoint ∘L K)`-$b$-frame for `Z`. -/
theorem IsKBFrameWithBounds.comp_adjoint_of_isBAdjointOn
    {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {X : Submodule 𝕜 B} {U : X →L[𝕜] X}
    {V : Z →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ}
    (hx : IsKBFrameWithBounds b K x A B₀) (hx_mem : ∀ i : ι, x i ∈ X)
    (hV : IsBAdjointOn b X U V) (hle : A ≤ B₀ * ‖V‖ ^ 2) :
    IsKBFrameWithBounds b (V.adjoint ∘L K) (fun i ↦ (U ⟨x i, hx_mem i⟩ : B))
      A (B₀ * ‖V‖ ^ 2) := by
  refine isKBFrameWithBounds_iff.mpr ⟨hx.lower_pos, hle, fun z ↦ ?_⟩
  have hterm : (fun i : ι ↦ ‖bDual b z (U ⟨x i, hx_mem i⟩ : B)‖ ^ 2) =
      fun i : ι ↦ ‖bDual b (V z) (x i)‖ ^ 2 := by
    ext i; rw [← isBAdjointOn_iff.mp hV ⟨x i, hx_mem i⟩ z]
  rw [hterm, adjoint_comp, adjoint_adjoint, ContinuousLinearMap.comp_apply]
  refine ⟨hx.summable (V z), hx.lower_le (V z), (hx.le_upper (V z)).trans ?_⟩
  have hVz : ‖V z‖ ≤ ‖V‖ * ‖z‖ := V.le_opNorm z
  calc
    B₀ * ‖V z‖ ^ 2 ≤ B₀ * (‖V‖ * ‖z‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hVz 2) hx.upper_pos.le
    _ = B₀ * ‖V‖ ^ 2 * ‖z‖ ^ 2 := by ring

/-- Unconditional upper bound `max A (B₀ * ‖V‖ ^ 2)` for `K`-$b$-frame preservation: for any
`(A, B₀)`-$K$-$b$-frame `x` supported in `X` and any $b$-adjoint `V` of `U : X →L[𝕜] X`,
`fun i ↦ (U ⟨x i, hx_mem i⟩ : B)` is an `(A, max A (B₀ * ‖V‖ ^ 2))`-`(V.adjoint ∘L K)`-$b$-frame
for `Z`. -/
theorem IsKBFrameWithBounds.isKBFrame_comp_adjoint_of_isBAdjointOn
    {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {X : Submodule 𝕜 B} {U : X →L[𝕜] X}
    {V : Z →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ}
    (hx : IsKBFrameWithBounds b K x A B₀) (hx_mem : ∀ i : ι, x i ∈ X)
    (hV : IsBAdjointOn b X U V) :
    IsKBFrameWithBounds b (V.adjoint ∘L K) (fun i ↦ (U ⟨x i, hx_mem i⟩ : B))
      A (max A (B₀ * ‖V‖ ^ 2)) := by
  refine isKBFrameWithBounds_iff.mpr ⟨hx.lower_pos, le_max_left _ _, fun z ↦ ?_⟩
  have hterm : (fun i : ι ↦ ‖bDual b z (U ⟨x i, hx_mem i⟩ : B)‖ ^ 2) =
      fun i : ι ↦ ‖bDual b (V z) (x i)‖ ^ 2 := by
    ext i; rw [← isBAdjointOn_iff.mp hV ⟨x i, hx_mem i⟩ z]
  rw [hterm, adjoint_comp, adjoint_adjoint, ContinuousLinearMap.comp_apply]
  refine ⟨hx.summable (V z), hx.lower_le (V z), (hx.le_upper (V z)).trans ?_⟩
  have hVz : ‖V z‖ ≤ ‖V‖ * ‖z‖ := V.le_opNorm z
  calc
    B₀ * ‖V z‖ ^ 2 ≤ B₀ * (‖V‖ * ‖z‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hVz 2) hx.upper_pos.le
    _ = B₀ * ‖V‖ ^ 2 * ‖z‖ ^ 2 := by ring
    _ ≤ max A (B₀ * ‖V‖ ^ 2) * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Global `IsBAdjoint` specialization of `K`-$b$-frame preservation with exact bounds
`(A, B₀ * ‖V‖ ^ 2)` when `A ≤ B₀ * ‖V‖ ^ 2`. -/
theorem IsKBFrameWithBounds.comp_adjoint_of_isBAdjoint
    {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {U : B →L[𝕜] B} {V : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ}
    (hx : IsKBFrameWithBounds b K x A B₀) (hV : IsBAdjoint b U V) (hle : A ≤ B₀ * ‖V‖ ^ 2) :
    IsKBFrameWithBounds b (V.adjoint ∘L K) (fun i ↦ U (x i)) A (B₀ * ‖V‖ ^ 2) := by
  simpa [liftTopCLM] using hx.comp_adjoint_of_isBAdjointOn
    (fun _ ↦ Submodule.mem_top) (isBAdjointOn_liftTopCLM hV) hle

/-- Global `IsBAdjoint` specialization of `K`-$b$-frame preservation without norm restrictions. -/
theorem IsKBFrame.isKBFrame_comp_adjoint_of_isBAdjoint
    {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {U : B →L[𝕜] B} {V : Z →L[𝕜] Z} {x : ι → B}
    (hx : IsKBFrame b K x) (hV : IsBAdjoint b U V) :
    IsKBFrame b (V.adjoint ∘L K) (fun i ↦ U (x i)) := by
  obtain ⟨A, B₀, hBx⟩ := isKBFrame_iff.mp hx
  exact isKBFrame_iff.mpr
    ⟨_, _, hBx.isKBFrame_comp_adjoint_of_isBAdjointOn (fun _ ↦ Submodule.mem_top)
      (isBAdjointOn_liftTopCLM hV)⟩

/-- Preservation of the $K$-$b$-frame property on a $b$-orthonormal basis `x` when
`i ↦ (U (bClosedSpanElem x i) : B)` is $b$-Besselian, using the canonical $b$-adjoint
`bAdjointOn b (bClosedSpan 𝕜 x) U`. -/
theorem IsKBFrameWithBounds.isKBFrame_bAdjointOn_of_isBBessel
    {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ}
    (hbasis : IsBOrthonormalBasis b x)
    (hx : IsKBFrameWithBounds b K x A B₀) (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x)
    (hu : IsBBessel b (fun i ↦ (U (bClosedSpanElem x i) : B))) :
    IsKBFrame b ((bAdjointOn b (bClosedSpan 𝕜 x) U).adjoint ∘L K)
      (fun i ↦ (U ⟨x i, mem_bClosedSpan_range x i⟩ : B)) := by
  obtain ⟨V, hV, -⟩ := existsUnique_isBAdjointOn_of_isBBessel hbasis U hu
  have hadj := isBAdjointOn_bAdjointOn (b := b) (X := bClosedSpan 𝕜 x) (U := U) ⟨V, hV⟩
  exact isKBFrame_iff.mpr
    ⟨_, _, hx.isKBFrame_comp_adjoint_of_isBAdjointOn (fun i ↦ mem_bClosedSpan_range x i) hadj⟩

/-- Preservation of the $K$-$b$-frame property on a $b$-orthonormal basis with summable norms,
using the canonical $b$-adjoint `bAdjointOn b (bClosedSpan 𝕜 x) U`. -/
theorem IsKBFrameWithBounds.isKBFrame_bAdjointOn_of_summable
    {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ}
    (hbasis : IsBOrthonormalBasis b x) (hsumm : Summable (fun i : ι ↦ ‖x i‖))
    (hx : IsKBFrameWithBounds b K x A B₀) (U : bClosedSpan 𝕜 x →L[𝕜] bClosedSpan 𝕜 x) :
    IsKBFrame b ((bAdjointOn b (bClosedSpan 𝕜 x) U).adjoint ∘L K)
      (fun i ↦ (U ⟨x i, mem_bClosedSpan_range x i⟩ : B)) :=
  hx.isKBFrame_bAdjointOn_of_isBBessel hbasis U (isBBessel_apply_of_summable b hsumm U)

/-- Infinite-dimensional intended-domain joint witness: on `Z = lp (fun _ : ℕ ↦ ℂ) 2` with
`H = ℂ`, `B = lp (fun _ : ℕ ↦ ℂ) 1`, and `b = lpOneScalarBilinear`, the canonical basis
`x n = lp.single 1 n 1`, the unilateral left shift `U = lpOneLeftShift`, and its exact $b$-adjoint
`V = example8RightShift` jointly satisfy `IsBFrameWithBounds`, `IsBAdjoint`, `IsKBFrameWithBounds`
for `V.adjoint = lpLeftShift ℂ ℂ`, and range-dominance transfer (`IsKBFrame.of_range_le`). -/
theorem exists_infiniteDimensional_kbFrame_bAdjoint_joint_witness :
    ∃ (x : ℕ → lp (fun _ : ℕ ↦ ℂ) 1),
      Infinite (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      IsBFrameWithBounds lpOneScalarBilinear x 1 1 ∧
      IsBAdjoint lpOneScalarBilinear lpOneLeftShift example8RightShift ∧
      IsKBFrameWithBounds lpOneScalarBilinear example8RightShift.adjoint
        (fun i ↦ lpOneLeftShift (x i)) 1 1 ∧
      IsKBFrame lpOneScalarBilinear (example8RightShift.adjoint ^ 2)
        (fun i ↦ lpOneLeftShift (x i)) := by
  let x : ℕ → lp (fun _ : ℕ ↦ ℂ) 1 := fun n ↦ lp.single 1 n (1 : ℂ)
  have hbDual_single : ∀ (z : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ),
      bDual lpOneScalarBilinear z (x n) = z n := by
    intro z n
    refine ext_inner_right ℂ fun h ↦ ?_
    rw [inner_bDual_left, lp.inner_eq_tsum]
    have hterm : (fun k : ℕ ↦ ⟪z k, lpOneScalarBilinear h (x n) k⟫_ℂ) =
        fun k : ℕ ↦ if k = n then ⟪z n, h⟫_ℂ else 0 := by
      ext k
      rw [lpOneScalarBilinear_apply]
      by_cases hk : k = n
      · subst hk; simp [x, lp.single_apply]
      · simp [x, lp.single_apply, hk]
    rw [hterm, tsum_ite_eq n]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum_z : ∀ z : lp (fun _ : ℕ ↦ ℂ) 2,
      HasSum (fun n : ℕ ↦ ‖z n‖ ^ 2) (‖z‖ ^ 2) := by
    intro z
    have hs := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z
    rw [h2] at hs
    simpa [Real.rpow_two] using hs
  have hx : IsBFrameWithBounds lpOneScalarBilinear x 1 1 := by
    refine isBFrameWithBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun z ↦ ?_⟩
    have hterm : (fun n : ℕ ↦ ‖bDual lpOneScalarBilinear z (x n)‖ ^ 2) =
        fun n : ℕ ↦ ‖z n‖ ^ 2 := by
      ext n; simp [hbDual_single]
    rw [hterm]
    exact ⟨(hsum_z z).summable, by rw [(hsum_z z).tsum_eq, one_mul],
      by rw [(hsum_z z).tsum_eq, one_mul]⟩
  have hshift_norm_le : ∀ z : lp (fun _ : ℕ ↦ ℂ) 2, ‖example8RightShift z‖ ≤ 1 * ‖z‖ := by
    intro z
    have hsumm_shift : Summable (fun n : ℕ ↦ ‖example8RightShift z n‖ ^ 2) := by
      rw [← summable_nat_add_iff 1]
      simpa only [example8RightShift_apply_succ] using (hsum_z z).summable
    have htsum_shift : (∑' n : ℕ, ‖example8RightShift z n‖ ^ 2) = ‖z‖ ^ 2 := by
      rw [hsumm_shift.tsum_eq_zero_add]
      simp only [example8RightShift_apply_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, example8RightShift_apply_succ]
      exact (hsum_z z).tsum_eq
    refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
    simp only [h2, Real.rpow_two, one_mul]
    exact htsum_shift.le
  have hnormV : ‖example8RightShift‖ = 1 :=
    ContinuousLinearMap.opNorm_eq_of_bounds zero_le_one hshift_norm_le fun N _ hle ↦ by
      have hsingle : example8RightShift (lp.single 2 0 (1 : ℂ)) = lp.single 2 1 (1 : ℂ) :=
        lp.ext <| funext fun n ↦ by
          cases n <;> simp [example8RightShift_apply_zero, example8RightShift_apply_succ,
            lp.single_apply, Pi.single_apply]
      have h1_norm : ‖example8RightShift (lp.single 2 0 (1 : ℂ))‖ = 1 := by
        rw [hsingle, lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 2) 1 (1 : ℂ),
          norm_one]
      have h0_norm : ‖(lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1 := by
        rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (1 : ℂ),
          norm_one]
      have h := hle (lp.single 2 0 (1 : ℂ))
      rw [h1_norm, h0_norm, mul_one] at h
      exact h
  have hkb : IsKBFrameWithBounds lpOneScalarBilinear example8RightShift.adjoint
      (fun i ↦ lpOneLeftShift (x i)) 1 1 := by
    have h1 := hx.isKBFrameWithBounds_adjoint_of_isBAdjoint isBAdjoint_lpOneLeftShift
      (by rw [hnormV]; norm_num)
    simpa [hnormV] using h1
  have hrange : (example8RightShift.adjoint ^ 2).range ≤ example8RightShift.adjoint.range := by
    rintro _ ⟨z, rfl⟩
    exact ⟨example8RightShift.adjoint z, rfl⟩
  have hinf : Infinite (lp (fun _ : ℕ ↦ ℂ) 2) :=
    Infinite.of_injective (fun n : ℕ ↦ (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2))
      fun m n hmn ↦ by
        have h := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z m) hmn
        by_cases hne : m = n
        · exact hne
        · simp [lp.single_apply, hne] at h
  exact ⟨x, hinf, hx, isBAdjoint_lpOneLeftShift, hkb, hkb.isKBFrame.of_range_le hrange⟩

end Papers.arxiv_2303_16057
