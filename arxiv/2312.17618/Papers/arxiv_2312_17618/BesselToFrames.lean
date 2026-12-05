module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara and Khadija Mabrouk,
"Bessel sequences in Hilbert C*-modules", arXiv:2312.17618 (v1),
https://arxiv.org/abs/2312.17618. Original paper copyright (c) 2023 Abdelilah Karara and
Khadija Mabrouk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2312_17618.Defs

/-!
# From Bessel Sequences to Frames in Hilbert `C*`-Modules

This module formalizes Section 2 (lines 120–228) of Karara and Mabrouk, *Bessel sequences in
Hilbert `C*`-modules* (arXiv:2312.17618v1):

1. Frame, boundedness, self-adjointness, and positivity criteria for Bessel sequences with frame
   operator `S = T + ξ • 1`, both for bundled `T : AdjointableEnd A H` and for unbundled
   `T : H →ₗ[ℂ] H` (automatic boundedness, `A`-linearity, self-adjointness, and unique bundling).
2. Dragomir's reverse Cauchy–Schwarz condition over `ℂ` versus general Hilbert `C*`-modules:
   reverse implication over `ℂ`, spectral localization `|α - μ| ≤ √(η² / (1 + η²)) * |μ|` on
   complete Hilbert `C*`-modules, a counterexample on `StandardModule ℂ ℕ` refuting the forward
   implication, and a counterexample on `StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ` refuting both
   the reverse implication over `M₂(ℂ)` and line 200 of the source proof.
3. Passages from `∑' k, ⟪f k, x⟫_A • f k = T x + ξ • x` to Bessel sequences, frames via spectral
   calculus when `T` is self-adjoint and bounded below by `ρ` with `0 < √(ρ² / (1 + η²)) - |ξ|`,
   and `μ`-perturbation frame bounds, together with a joint `M₂(ℂ)`-`ℓ²` witness.

## Main declarations

* `Papers.arxiv_2312_17618.isFrameWithBounds_of_frameOp_eq_add_pos`,
  `Papers.arxiv_2312_17618.isFrame_of_frameOp_eq_add_pos`,
  `Papers.arxiv_2312_17618.isSelfAdjoint_and_norm_le_of_frameOp_eq_add`,
  `Papers.arxiv_2312_17618.isPositive_of_frameOp_eq_add_of_le_lower`,
  `Papers.arxiv_2312_17618.isPositive_of_exists_isFrameWithBounds_of_frameOp_eq_add`,
  `Papers.arxiv_2312_17618.exists_adjointableEnd_of_frameOp_eq_linear_add`.
* `Papers.arxiv_2312_17618.norm_mul_norm_le_of_norm_smul_sub_le_complex`,
  `Papers.arxiv_2312_17618.norm_mul_norm_apply_le_of_norm_smul_sub_le_complex`,
  `Papers.arxiv_2312_17618.abs_sub_le_of_mem_spectrum_of_norm_smul_sub_le`,
  `Papers.arxiv_2312_17618.exists_complex_reverse_schwarz_forward_counterexample`,
  `Papers.arxiv_2312_17618.exists_noncomm_counterexample_reverse_schwarz_and_line200`.
* `Papers.arxiv_2312_17618.isBesselWithBound_of_hasSum_eq_add`,
  `Papers.arxiv_2312_17618.isBesselSequence_of_hasSum_eq_add`,
  `Papers.arxiv_2312_17618.frameOp_eq_of_hasSum_eq_add`,
  `Papers.arxiv_2312_17618.isBesselSequence_and_frameOp_eq_of_hasSum`,
  `Papers.arxiv_2312_17618.isFrame_of_hasSum_eq_add_of_isBoundedBelowBy`,
  `Papers.arxiv_2312_17618.isFrameWithBounds_of_hasSum_eq_add_of_isBoundedBelowBy`,
  `Papers.arxiv_2312_17618.isFrameWithBounds_of_isMuPerturbation`,
  `Papers.arxiv_2312_17618.isFrameWithBounds_of_isMuPerturbation_of_hasSum_eq_add`,
  `Papers.arxiv_2312_17618.exists_noncomm_witness_section2_besselToFrames`.

## Source correspondence

* Section 2, Proposition 2.1 (lines 121–152) —
  `Papers.arxiv_2312_17618.isFrameWithBounds_of_frameOp_eq_add_pos`,
  `Papers.arxiv_2312_17618.isFrame_of_frameOp_eq_add_pos`,
  `Papers.arxiv_2312_17618.isSelfAdjoint_and_norm_le_of_frameOp_eq_add`,
  `Papers.arxiv_2312_17618.isPositive_of_frameOp_eq_add_of_le_lower`,
  `Papers.arxiv_2312_17618.isPositive_of_exists_isFrameWithBounds_of_frameOp_eq_add`,
  `Papers.arxiv_2312_17618.exists_adjointableEnd_of_frameOp_eq_linear_add`.
* Section 2, Equations (2.1)–(2.2) (lines 154–159, 168–171, 200) —
  `Papers.arxiv_2312_17618.norm_mul_norm_le_of_norm_smul_sub_le_complex`,
  `Papers.arxiv_2312_17618.norm_mul_norm_apply_le_of_norm_smul_sub_le_complex`,
  `Papers.arxiv_2312_17618.abs_sub_le_of_mem_spectrum_of_norm_smul_sub_le`,
  `Papers.arxiv_2312_17618.exists_complex_reverse_schwarz_forward_counterexample`,
  `Papers.arxiv_2312_17618.exists_noncomm_counterexample_reverse_schwarz_and_line200`.
* Section 2, Theorem 2.2(1)–(3) (lines 160–227) —
  `Papers.arxiv_2312_17618.isBesselWithBound_of_hasSum_eq_add`,
  `Papers.arxiv_2312_17618.isBesselSequence_of_hasSum_eq_add`,
  `Papers.arxiv_2312_17618.frameOp_eq_of_hasSum_eq_add`,
  `Papers.arxiv_2312_17618.isBesselSequence_and_frameOp_eq_of_hasSum`,
  `Papers.arxiv_2312_17618.isFrame_of_hasSum_eq_add_of_isBoundedBelowBy`,
  `Papers.arxiv_2312_17618.isFrameWithBounds_of_hasSum_eq_add_of_isBoundedBelowBy`,
  `Papers.arxiv_2312_17618.isFrameWithBounds_of_isMuPerturbation`,
  `Papers.arxiv_2312_17618.isFrameWithBounds_of_isMuPerturbation_of_hasSum_eq_add`,
  `Papers.arxiv_2312_17618.exists_noncomm_witness_section2_besselToFrames`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open Filter Topology CStarModule

namespace Papers.arxiv_2312_17618

/-! ### Frame Operator Decompositions `S = T + ξ • 1` -/

section FrameOpDecomposition
variable {A H ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [SMul A H] [CStarModule A H]

omit [StarOrderedRing A] [CompleteSpace H] in
private lemma smul_inner_self_nonneg_aux {c : ℝ} (hc : 0 ≤ c) (x : H) : 0 ≤ c • ⟪x, x⟫_A := by
  have heq : c • ⟪x, x⟫_A = ⟪(√c : ℂ) • x, (√c : ℂ) • x⟫_A := by
    rw [inner_smul_left_complex, inner_smul_right_complex, Complex.star_def, Complex.conj_ofReal,
      smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc, Complex.coe_smul]
  exact heq ▸ inner_self_nonneg

omit [CompleteSpace H] in
private lemma smul_inner_self_mono_aux {c d : ℝ} (hcd : c ≤ d) (x : H) :
    c • ⟪x, x⟫_A ≤ d • ⟪x, x⟫_A := by
  rw [← sub_nonneg, ← sub_smul]; exact smul_inner_self_nonneg_aux (sub_nonneg.mpr hcd) x

omit [StarOrderedRing A] [CompleteSpace H] in
private lemma norm_algebraMap_real_le (ξ : ℝ) :
    ‖algebraMap ℝ (AdjointableEnd A H) ξ‖ ≤ |ξ| :=
  AdjointableMap.opNorm_le_bound _ (abs_nonneg ξ) fun x ↦ by
    rw [algebraMap_real_apply, ← Complex.coe_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs]

/-- If `f : ι → H` is a Bessel sequence with upper bound `η` whose frame operator decomposes as
`frameOp A f hf.isBesselSequence = T + algebraMap ℝ _ ξ` for a positive operator
`T : AdjointableEnd A H` and `ξ > 0`, then `f` is a frame with bounds `(ξ, η)`. -/
theorem isFrameWithBounds_of_frameOp_eq_add_pos {f : ι → H} {η ξ : ℝ} {T : AdjointableEnd A H}
    (hf : IsBesselWithBound A f η)
    (hS : frameOp A f hf.isBesselSequence = T + algebraMap ℝ (AdjointableEnd A H) ξ)
    (hT : IsPositive T) (hξ : 0 < ξ) : IsFrameWithBounds A f ξ η := by
  rw [isFrameWithBounds_iff]
  refine ⟨hξ, hf.pos, fun x ↦ ⟨hf.summable x, ?_, hf.tsum_le x⟩⟩
  rw [← inner_frameOp_self hf.isBesselSequence x, hS, AdjointableMap.add_apply,
    algebraMap_real_apply, CStarModule.inner_add_right, inner_smul_right_real]
  exact le_add_of_nonneg_left (hT.inner_nonneg x)

/-- If `f : ι → H` is a Bessel sequence with upper bound `η` whose frame operator decomposes as
`frameOp A f hf.isBesselSequence = T + algebraMap ℝ _ ξ` for a positive operator
`T : AdjointableEnd A H` and `ξ > 0`, then `f` is a frame. -/
theorem isFrame_of_frameOp_eq_add_pos {f : ι → H} {η ξ : ℝ} {T : AdjointableEnd A H}
    (hf : IsBesselWithBound A f η)
    (hS : frameOp A f hf.isBesselSequence = T + algebraMap ℝ (AdjointableEnd A H) ξ)
    (hT : IsPositive T) (hξ : 0 < ξ) : IsFrame A f :=
  (isFrameWithBounds_of_frameOp_eq_add_pos hf hS hT hξ).isFrame

/-- If `f : ι → H` is a Bessel sequence with upper bound `η` whose frame operator decomposes as
`frameOp A f hf.isBesselSequence = T + algebraMap ℝ _ ξ`, then `T` is self-adjoint and satisfies
`‖T‖ ≤ η + |ξ|`. -/
theorem isSelfAdjoint_and_norm_le_of_frameOp_eq_add {f : ι → H} {η ξ : ℝ} {T : AdjointableEnd A H}
    (hf : IsBesselWithBound A f η)
    (hS : frameOp A f hf.isBesselSequence = T + algebraMap ℝ (AdjointableEnd A H) ξ) :
    IsSelfAdjoint T ∧ ‖T‖ ≤ η + |ξ| := by
  rw [eq_sub_of_add_eq hS.symm]
  exact ⟨(isSelfAdjoint_frameOp hf.isBesselSequence).sub
      (isSelfAdjoint_algebraMap_real ξ),
    (norm_sub_le _ _).trans (add_le_add (norm_frameOp_le hf) (norm_algebraMap_real_le ξ))⟩

/-- If `f : ι → H` is a frame with bounds `(A₀, η)` whose frame operator decomposes as
`frameOp A f hf.isBesselSequence = T + algebraMap ℝ _ ξ` with `ξ ≤ A₀`, then `T` is inner-product
positive (`IsPositive T`). -/
theorem isPositive_of_frameOp_eq_add_of_le_lower {f : ι → H} {A₀ η ξ : ℝ} {T : AdjointableEnd A H}
    (hf : IsFrameWithBounds A f A₀ η)
    (hS : frameOp A f hf.isBesselSequence = T + algebraMap ℝ (AdjointableEnd A H) ξ)
    (hξ : ξ ≤ A₀) : IsPositive T := by
  have hT_eq := eq_sub_of_add_eq hS.symm
  rw [isPositive_iff]
  refine ⟨hT_eq ▸ (isSelfAdjoint_frameOp hf.isBesselSequence).sub
    (isSelfAdjoint_algebraMap_real ξ), fun x ↦ ?_⟩
  rw [hT_eq, AdjointableMap.sub_apply', algebraMap_real_apply, CStarModule.inner_sub_right,
    inner_smul_right_real, inner_frameOp_self, sub_nonneg]
  exact (smul_inner_self_mono_aux hξ x).trans (hf.le_tsum x)

/-- If `f : ι → H` is a Bessel sequence with bound `η` that is also a frame with lower bound `A₀`,
and `frameOp A f hf.isBesselSequence = T + algebraMap ℝ _ ξ` with `ξ ≤ A₀`, then `T` is
inner-product positive (`IsPositive T`). -/
theorem isPositive_of_exists_isFrameWithBounds_of_frameOp_eq_add {f : ι → H} {A₀ η ξ : ℝ}
    {T : AdjointableEnd A H} (hf : IsBesselWithBound A f η)
    (hframe : ∃ B₀, IsFrameWithBounds A f A₀ B₀)
    (hS : frameOp A f hf.isBesselSequence = T + algebraMap ℝ (AdjointableEnd A H) ξ)
    (hξ : ξ ≤ A₀) : IsPositive T := by
  obtain ⟨B₀, hf₀⟩ := hframe
  exact isPositive_of_frameOp_eq_add_of_le_lower hf₀ hS hξ

/-- Unbundled automatic-adjointability version of the frame-operator decomposition: if `f` is a
Bessel sequence with bound `η` and `T : H →ₗ[ℂ] H` satisfies
`frameOp A f hf.isBesselSequence x = T x + ξ • x` for all `x : H`, then `T` is norm-bounded by
`η + |ξ|`, symmetrically `A`-adjointable (`IsAdjointPair A T T`), `A`-linear, and represented by a
unique self-adjoint bundled endomorphism `T₀ : AdjointableEnd A H`. -/
theorem exists_adjointableEnd_of_frameOp_eq_linear_add {f : ι → H} {η ξ : ℝ} {T : H →ₗ[ℂ] H}
    (hf : IsBesselWithBound A f η)
    (hS : ∀ x : H, frameOp A f hf.isBesselSequence x = T x + ξ • x) :
    (∀ x : H, ‖T x‖ ≤ (η + |ξ|) * ‖x‖) ∧ IsAdjointPair A T T ∧
      (∀ (a : A) (x : H), T (a • x) = a • T x) ∧
      ∃! T₀ : AdjointableEnd A H, (∀ x : H, T₀ x = T x) ∧ IsSelfAdjoint T₀ ∧ ‖T₀‖ ≤ η + |ξ| ∧
        frameOp A f hf.isBesselSequence = T₀ + algebraMap ℝ (AdjointableEnd A H) ξ := by
  let T₀ := frameOp A f hf.isBesselSequence - algebraMap ℝ (AdjointableEnd A H) ξ
  have hT₀_apply : ∀ x : H, T₀ x = T x := fun x ↦ by
    change (frameOp A f hf.isBesselSequence - algebraMap ℝ (AdjointableEnd A H) ξ) x = T x
    rw [AdjointableMap.sub_apply', algebraMap_real_apply, hS x, add_sub_cancel_right]
  have hS_eq : frameOp A f hf.isBesselSequence = T₀ + algebraMap ℝ (AdjointableEnd A H) ξ :=
    (sub_add_cancel _ _).symm
  obtain ⟨hT₀_sa, hT₀_norm⟩ := isSelfAdjoint_and_norm_le_of_frameOp_eq_add hf hS_eq
  refine ⟨fun x ↦ hT₀_apply x ▸ (T₀.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hT₀_norm (norm_nonneg x)),
    isAdjointPair_iff.mpr fun x y ↦ by
      rw [← hT₀_apply x, ← hT₀_apply y, T₀.inner_map_left, ← AdjointableMap.star_apply,
        hT₀_sa.star_eq],
    fun a x ↦ by rw [← hT₀_apply (a • x), ← hT₀_apply x, T₀.map_op_smul],
    T₀, ⟨hT₀_apply, hT₀_sa, hT₀_norm, hS_eq⟩, ?_⟩
  rintro T₁ ⟨hT₁_apply, -, -, -⟩
  exact AdjointableMap.ext fun x ↦ (hT₁_apply x).trans (hT₀_apply x).symm

end FrameOpDecomposition

/-! ### Reverse Cauchy–Schwarz Over `ℂ` and Spectral Consequence -/

section ReverseSchwarzComplex
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CStarModule ℂ H]

private lemma re_inner_self_eq_norm_sq (z : H) : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := by
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (inner_self_nonneg (A := ℂ) (x := z))
  have heq : ⟪z, z⟫_ℂ = ((⟪z, z⟫_ℂ).re : ℂ) := Complex.ext rfl him.symm
  symm
  calc ‖z‖ ^ 2 = ‖⟪z, z⟫_ℂ‖ := CStarModule.norm_sq_eq ℂ
    _ = ‖((⟪z, z⟫_ℂ).re : ℂ)‖ := congrArg (fun w : ℂ ↦ ‖w‖) heq
    _ = (⟪z, z⟫_ℂ).re := by rw [Complex.norm_real, Real.norm_of_nonneg hre]

/-- Dragomir's reverse Cauchy–Schwarz inequality on a complex Hilbert space (`CStarModule ℂ H`):
if `‖α • x - y‖ ≤ √(η ^ 2 / (1 + η ^ 2)) * ‖y‖` for real scalars `α, η : ℝ`, then
`‖x‖ * ‖y‖ ≤ √(1 + η ^ 2) * ‖⟪x, y⟫_ℂ‖`. -/
theorem norm_mul_norm_le_of_norm_smul_sub_le_complex {x y : H} {α η : ℝ}
    (h : ‖α • x - y‖ ≤ √(η ^ 2 / (1 + η ^ 2)) * ‖y‖) :
    ‖x‖ * ‖y‖ ≤ √(1 + η ^ 2) * ‖⟪x, y⟫_ℂ‖ := by
  have h1η_pos : 0 < 1 + η ^ 2 := by positivity
  have hdiv_nonneg : 0 ≤ η ^ 2 / (1 + η ^ 2) := div_nonneg (sq_nonneg η) h1η_pos.le
  by_cases hα : α = 0
  · subst hα; rw [zero_smul, zero_sub, norm_neg] at h
    have hsqrt_lt : √(η ^ 2 / (1 + η ^ 2)) < 1 :=
      (Real.sqrt_lt_sqrt hdiv_nonneg ((div_lt_one h1η_pos).mpr (by linarith))).trans_eq
        Real.sqrt_one
    have hy0 : ‖y‖ = 0 := by
      by_contra hy_ne; nlinarith [lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy_ne)]
    rw [hy0, mul_zero]; positivity
  · have hα_pos : 0 < |α| := abs_pos.mpr hα
    have hsq_ineq : ‖α • x - y‖ ^ 2 ≤ (η ^ 2 / (1 + η ^ 2)) * ‖y‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (norm_nonneg _) h 2
      rwa [mul_pow, Real.sq_sqrt hdiv_nonneg] at hpow
    have hmul_ineq : (1 + η ^ 2) * ‖α • x - y‖ ^ 2 ≤ η ^ 2 * ‖y‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsq_ineq h1η_pos.le
      rwa [← mul_assoc, mul_div_cancel₀ _ h1η_pos.ne'] at h1
    have hexpand : ‖α • x - y‖ ^ 2 = α ^ 2 * ‖x‖ ^ 2 - 2 * α * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 := by
      rw [← re_inner_self_eq_norm_sq (α • x - y), ← Complex.coe_smul α x,
        CStarModule.inner_sub_left, CStarModule.inner_sub_right, CStarModule.inner_sub_right,
        inner_smul_left_complex, inner_smul_right_complex,
        inner_smul_left_complex, inner_smul_right_complex, ← star_inner (A := ℂ) x y]
      simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re]
      rw [re_inner_self_eq_norm_sq x, re_inner_self_eq_norm_sq y]; ring
    rw [hexpand] at hmul_ineq
    have hquad : (1 + η ^ 2) * α ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤
        2 * (1 + η ^ 2) * (α * (⟪x, y⟫_ℂ).re) := by linarith
    have hre_bound : α * (⟪x, y⟫_ℂ).re ≤ |α| * ‖⟪x, y⟫_ℂ‖ :=
      (le_abs_self _).trans <| (abs_mul α _).trans_le <|
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg α)
    have hamgm : 2 * √(1 + η ^ 2) * |α| * (‖x‖ * ‖y‖) ≤
        (1 + η ^ 2) * α ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      have hsq0 : 0 ≤ (√(1 + η ^ 2) * |α| * ‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
      have hexp : (√(1 + η ^ 2) * |α| * ‖x‖ - ‖y‖) ^ 2 =
          (1 + η ^ 2) * α ^ 2 * ‖x‖ ^ 2 - 2 * √(1 + η ^ 2) * |α| * (‖x‖ * ‖y‖) + ‖y‖ ^ 2 := by
        calc (√(1 + η ^ 2) * |α| * ‖x‖ - ‖y‖) ^ 2
            = √(1 + η ^ 2) ^ 2 * |α| ^ 2 * ‖x‖ ^ 2 -
                2 * √(1 + η ^ 2) * |α| * (‖x‖ * ‖y‖) + ‖y‖ ^ 2 := by ring
          _ = (1 + η ^ 2) * α ^ 2 * ‖x‖ ^ 2 -
                2 * √(1 + η ^ 2) * |α| * (‖x‖ * ‖y‖) + ‖y‖ ^ 2 := by
                rw [Real.sq_sqrt h1η_pos.le, sq_abs]
      linarith
    have hsqrt_pos : 0 < √(1 + η ^ 2) := Real.sqrt_pos.mpr h1η_pos
    have h1η_split : 1 + η ^ 2 = √(1 + η ^ 2) * √(1 + η ^ 2) :=
      (Real.mul_self_sqrt h1η_pos.le).symm
    have hchain : 2 * √(1 + η ^ 2) * |α| * (‖x‖ * ‖y‖) ≤
        2 * √(1 + η ^ 2) * |α| * (√(1 + η ^ 2) * ‖⟪x, y⟫_ℂ‖) := by
      calc 2 * √(1 + η ^ 2) * |α| * (‖x‖ * ‖y‖)
          ≤ (1 + η ^ 2) * α ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 := hamgm
        _ ≤ 2 * (1 + η ^ 2) * (α * (⟪x, y⟫_ℂ).re) := hquad
        _ ≤ 2 * (1 + η ^ 2) * (|α| * ‖⟪x, y⟫_ℂ‖) :=
            mul_le_mul_of_nonneg_left hre_bound (by positivity)
        _ = 2 * √(1 + η ^ 2) * |α| * (√(1 + η ^ 2) * ‖⟪x, y⟫_ℂ‖) := by nth_rw 1 [h1η_split]; ring
    exact le_of_mul_le_mul_left hchain (by positivity)

/-- Operator-level Dragomir inequality on a complex Hilbert space (`CStarModule ℂ H`): if an
adjointable operator `T : AdjointableEnd ℂ H` satisfies
`‖α • x - T x‖ ≤ √(η ^ 2 / (1 + η ^ 2)) * ‖T x‖` for all `x : H`, then
`‖x‖ * ‖T x‖ ≤ √(1 + η ^ 2) * ‖⟪x, T x⟫_ℂ‖` for all `x : H`. -/
theorem norm_mul_norm_apply_le_of_norm_smul_sub_le_complex {T : AdjointableEnd ℂ H} {α η : ℝ}
    (h : ∀ x : H, ‖α • x - T x‖ ≤ √(η ^ 2 / (1 + η ^ 2)) * ‖T x‖) (x : H) :
    ‖x‖ * ‖T x‖ ≤ √(1 + η ^ 2) * ‖⟪x, T x⟫_ℂ‖ :=
  norm_mul_norm_le_of_norm_smul_sub_le_complex (h x)

end ReverseSchwarzComplex

section SpectralConsequence
variable {A H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [SMul A H] [CStarModule A H]

omit [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CompleteSpace H]
  [SMul A H] [CStarModule A H] in
private lemma norm_real_smul_vec (r : ℝ) (v : H) : ‖r • v‖ = |r| * ‖v‖ := by
  rw [← Complex.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Spectral localization consequence on any complete Hilbert `C*`-module: if a self-adjoint
operator `T : AdjointableEnd A H` satisfies `‖α • x - T x‖ ≤ √(η ^ 2 / (1 + η ^ 2)) * ‖T x‖` for
all `x : H`, then every `μ ∈ spectrum ℝ T` satisfies `|α - μ| ≤ √(η ^ 2 / (1 + η ^ 2)) * |μ|`. -/
theorem abs_sub_le_of_mem_spectrum_of_norm_smul_sub_le {T : AdjointableEnd A H} {α η : ℝ}
    (hT : IsSelfAdjoint T) (h : ∀ x : H, ‖α • x - T x‖ ≤ √(η ^ 2 / (1 + η ^ 2)) * ‖T x‖)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ T) : |α - μ| ≤ √(η ^ 2 / (1 + η ^ 2)) * |μ| := by
  by_contra! hlt
  let c : ℝ := √(η ^ 2 / (1 + η ^ 2))
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  let ε : ℝ := |α - μ| - c * |μ|
  have hε : 0 < ε := sub_pos.mpr hlt
  let δ : ℝ := ε / (4 * (1 + c))
  have h1c_pos : 0 < 1 + c := by linarith
  have hδ : 0 < δ := div_pos hε (by positivity)
  let g : ℝ → ℝ := fun t ↦ max 0 (1 - |t - μ| / δ)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hnorm_ge : 1 ≤ ‖cfc g T‖ := by
    simpa [g] using norm_apply_le_norm_cfc g T hμ hg_cont.continuousOn hT
  obtain ⟨y, hy⟩ : ∃ y : H, (1 / 2 : ℝ) * ‖y‖ < ‖cfc g T y‖ := by
    by_contra! hall; linarith [AdjointableMap.opNorm_le_bound (cfc g T) (by norm_num) hall]
  let z : H := cfc g T y
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hy
  have hy2 : ‖y‖ ≤ 2 * ‖z‖ := by linarith
  have hmul_cfc : (T - algebraMap ℝ (AdjointableEnd A H) μ) * cfc g T =
      cfc (fun t : ℝ ↦ (t - μ) * g t) T := by
    rw [cfc_mul (fun t : ℝ ↦ t - μ) g T (continuous_sub_right μ).continuousOn hg_cont.continuousOn,
      cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ μ) T continuousOn_id continuousOn_const,
      cfc_id' ℝ T hT, cfc_const μ T hT]
  have hprod_le : ‖cfc (fun t : ℝ ↦ (t - μ) * g t) T‖ ≤ δ := by
    refine norm_cfc_le hδ.le fun t _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases ht : δ ≤ |t - μ|
    · rw [show g t = 0 from max_eq_left (by linarith [(one_le_div hδ).mpr ht]), abs_zero, mul_zero]
      exact hδ.le
    · push Not at ht
      have hg_nonneg : 0 ≤ g t := le_max_left _ _
      rw [abs_of_nonneg hg_nonneg]
      nlinarith [abs_nonneg (t - μ),
        (max_le zero_le_one (sub_le_self 1 (by positivity)) : g t ≤ 1)]
  have hdiff_z : ‖T z - μ • z‖ ≤ 2 * δ * ‖z‖ := by
    have heval : T z - μ • z = cfc (fun t : ℝ ↦ (t - μ) * g t) T y := by
      rw [← hmul_cfc]; change T z - μ • z = (T - algebraMap ℝ (AdjointableEnd A H) μ) z
      rw [AdjointableMap.sub_apply', algebraMap_real_apply]
    calc ‖T z - μ • z‖ ≤ ‖cfc (fun t : ℝ ↦ (t - μ) * g t) T‖ * ‖y‖ := by
          rw [heval]; exact (cfc (fun t : ℝ ↦ (t - μ) * g t) T).le_opNorm y
      _ ≤ δ * (2 * ‖z‖) := mul_le_mul hprod_le hy2 (norm_nonneg y) hδ.le
      _ = 2 * δ * ‖z‖ := by ring
  have hTz_upper : ‖T z‖ ≤ (2 * δ + |μ|) * ‖z‖ := by
    calc ‖T z‖ = ‖(T z - μ • z) + μ • z‖ := by rw [sub_add_cancel]
      _ ≤ ‖T z - μ • z‖ + ‖μ • z‖ := norm_add_le _ _
      _ ≤ 2 * δ * ‖z‖ + |μ| * ‖z‖ := by rw [norm_real_smul_vec]; gcongr
      _ = (2 * δ + |μ|) * ‖z‖ := by ring
  have hαμ_lower : |α - μ| * ‖z‖ ≤ ‖α • z - T z‖ + 2 * δ * ‖z‖ := by
    have hdecomp : (α - μ) • z = (α • z - T z) + (T z - μ • z) := by rw [sub_smul]; abel
    calc |α - μ| * ‖z‖ = ‖(α - μ) • z‖ := (norm_real_smul_vec _ _).symm
      _ ≤ ‖α • z - T z‖ + ‖T z - μ • z‖ := hdecomp ▸ norm_add_le _ _
      _ ≤ ‖α • z - T z‖ + 2 * δ * ‖z‖ := by gcongr
  have hcancel : |α - μ| ≤ c * (2 * δ + |μ|) + 2 * δ := le_of_mul_le_mul_right
    (by linarith [(h z).trans (mul_le_mul_of_nonneg_left hTz_upper hc_nonneg)]) hz_pos
  have h2cδ : 2 * (1 + c) * δ = ε / 2 := by dsimp [δ]; field_simp [h1c_pos.ne']; ring
  linarith

end SpectralConsequence

/-! ### From Synthesis-Analysis Series to Bessel Sequences, Frames, and `μ`-Perturbations -/

section SeriesToFrames
variable {A H ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [SMul A H] [CStarModule A H]

omit [CompleteSpace H] in
private lemma summable_and_norm_tsum_le_of_hasSum_eq_add {f : ι → H} {ξ : ℝ}
    {T : AdjointableEnd A H}
    (hS : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (T x + ξ • x)) (x : H) :
    Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
      ‖∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A‖ ≤ (‖T‖ + |ξ|) * ‖x‖ ^ 2 := by
  have hmap := (hS x).map (innerSL (A := A) x) (innerSL (A := A) x).continuous
  have hterm : (⇑(innerSL (A := A) x) ∘ fun k ↦ ⟪f k, x⟫_A • f k) =
      fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A :=
    funext fun k ↦ by rw [Function.comp_apply, innerSL_apply, inner_op_smul_right]
  rw [hterm, innerSL_apply, CStarModule.inner_add_right, inner_smul_right_real] at hmap
  refine ⟨hmap.summable, hmap.tsum_eq.symm ▸ ?_⟩
  calc ‖⟪x, T x⟫_A + ξ • ⟪x, x⟫_A‖ ≤ ‖⟪x, T x⟫_A‖ + ‖ξ • ⟪x, x⟫_A‖ := norm_add_le _ _
    _ ≤ ‖x‖ * ‖T x‖ + |ξ| * ‖x‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, CStarModule.norm_sq_eq A]
        gcongr; exact CStarModule.norm_inner_le H
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) + |ξ| * ‖x‖ ^ 2 := by gcongr; exact T.le_opNorm x
    _ = (‖T‖ + |ξ|) * ‖x‖ ^ 2 := by ring

/-- If `∑' k, ⟪f k, x⟫_A • f k` converges unconditionally to `T x + ξ • x` for every `x : H` and
`0 < ‖T‖ + |ξ|`, then `f` is a Bessel sequence with bound `‖T‖ + |ξ|`. -/
theorem isBesselWithBound_of_hasSum_eq_add {f : ι → H} {ξ : ℝ} {T : AdjointableEnd A H}
    (hS : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (T x + ξ • x)) (hpos : 0 < ‖T‖ + |ξ|) :
    IsBesselWithBound A f (‖T‖ + |ξ|) :=
  isBesselWithBound_of_norm_tsum_le hpos (summable_and_norm_tsum_le_of_hasSum_eq_add hS)

private lemma isBesselWithBound_max_of_hasSum_eq_add {f : ι → H} {ξ : ℝ} {T : AdjointableEnd A H}
    (hS : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (T x + ξ • x)) :
    IsBesselWithBound A f (max (‖T‖ + |ξ|) 1) :=
  isBesselWithBound_of_norm_tsum_le (lt_of_lt_of_le one_pos (le_max_right _ _)) fun x ↦
    let ⟨hsum, hnorm⟩ := summable_and_norm_tsum_le_of_hasSum_eq_add hS x
    ⟨hsum, hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖x‖))⟩

/-- If `∑' k, ⟪f k, x⟫_A • f k` converges unconditionally to `T x + ξ • x` for every `x : H`, then
`f` is a Bessel sequence in `H`. -/
theorem isBesselSequence_of_hasSum_eq_add {f : ι → H} {ξ : ℝ} {T : AdjointableEnd A H}
    (hS : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (T x + ξ • x)) : IsBesselSequence A f :=
  (isBesselWithBound_max_of_hasSum_eq_add hS).isBesselSequence

/-- If `f` is a Bessel sequence satisfying `HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (T x + ξ • x)` for
all `x : H`, then `frameOp A f hf = T + algebraMap ℝ (AdjointableEnd A H) ξ`. -/
theorem frameOp_eq_of_hasSum_eq_add {f : ι → H} {ξ : ℝ} {T : AdjointableEnd A H}
    (hf : IsBesselSequence A f)
    (hS : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (T x + ξ • x)) :
    frameOp A f hf = T + algebraMap ℝ (AdjointableEnd A H) ξ :=
  AdjointableMap.ext fun x ↦ by
    rw [AdjointableMap.add_apply, algebraMap_real_apply]
    exact (hasSum_frameOp hf x).unique (hS x)

/-- If `∑' k, ⟪f k, x⟫_A • f k` converges unconditionally to `T x + ξ • x` for every `x : H`, then
`f` is a Bessel sequence whose frame operator equals `T + algebraMap ℝ (AdjointableEnd A H) ξ`. -/
theorem isBesselSequence_and_frameOp_eq_of_hasSum {f : ι → H} {ξ : ℝ} {T : AdjointableEnd A H}
    (hS : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (T x + ξ • x)) :
    ∃ hf : IsBesselSequence A f, frameOp A f hf = T + algebraMap ℝ (AdjointableEnd A H) ξ :=
  ⟨isBesselSequence_of_hasSum_eq_add hS,
    frameOp_eq_of_hasSum_eq_add (isBesselSequence_of_hasSum_eq_add hS) hS⟩

private lemma sqrt_div_one_add_sq_le {ρ η : ℝ} (hρ : 0 ≤ ρ) : √(ρ ^ 2 / (1 + η ^ 2)) ≤ ρ :=
  (Real.sqrt_le_sqrt (div_le_self (sq_nonneg ρ) (by linarith [sq_nonneg η]))).trans_eq
    (Real.sqrt_sq hρ)

private lemma lower_bound_tsum_of_hasSum_eq_add_of_isBoundedBelowBy {f : ι → H} {ρ η ξ : ℝ}
    {T : AdjointableEnd A H}
    (hS : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (T x + ξ • x))
    (hT_sa : IsSelfAdjoint T) (hT_low : IsBoundedBelowBy T ρ)
    (hgap : 0 < √(ρ ^ 2 / (1 + η ^ 2)) - |ξ|) (x : H) :
    (√(ρ ^ 2 / (1 + η ^ 2)) - |ξ|) • ⟪x, x⟫_A ≤ ∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A := by
  let hf : IsBesselSequence A f := isBesselSequence_of_hasSum_eq_add hS
  let S : AdjointableEnd A H := frameOp A f hf
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_frameOp hf
  have hsqrt_le_ρ : √(ρ ^ 2 / (1 + η ^ 2)) ≤ ρ :=
    sqrt_div_one_add_sq_le (isBoundedBelowBy_iff.mp hT_low).1
  have hξ_lt_ρ : |ξ| < ρ := lt_of_lt_of_le (sub_pos.mp hgap) hsqrt_le_ρ
  have hT_cfc : T = cfc (fun t : ℝ ↦ t - ξ) S := by
    rw [eq_sub_of_add_eq (frameOp_eq_of_hasSum_eq_add hf hS).symm,
      cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ ξ) S continuousOn_id continuousOn_const,
      cfc_id' ℝ S hS_sa, cfc_const ξ S hS_sa]
  have hspec_bound : ∀ s ∈ spectrum ℝ S, √(ρ ^ 2 / (1 + η ^ 2)) - |ξ| ≤ s := fun s hs ↦ by
    have hs_nonneg : 0 ≤ s := spectrum_nonneg_of_nonneg (frameOp_nonneg hf) hs
    have hsξ_mem : s - ξ ∈ spectrum ℝ T := by
      rw [hT_cfc, cfc_map_spectrum (fun t : ℝ ↦ t - ξ) S (ha := hS_sa)
        (hf := (continuous_sub_right ξ).continuousOn)]
      exact ⟨s, hs, rfl⟩
    have hρ_le_abs := le_abs_of_mem_spectrum_of_isBoundedBelowBy hT_sa hT_low hsξ_mem
    have hsξ_nonneg : 0 ≤ s - ξ := by
      by_contra! hneg; rw [abs_of_neg hneg] at hρ_le_abs; linarith [le_abs_self ξ]
    rw [abs_of_nonneg hsξ_nonneg] at hρ_le_abs; linarith [neg_abs_le ξ]
  have halg_le : algebraMap ℝ (AdjointableEnd A H) (√(ρ ^ 2 / (1 + η ^ 2)) - |ξ|) ≤ S := by
    have hcfc_le := (algebraMap_le_cfc_iff id (√(ρ ^ 2 / (1 + η ^ 2)) - |ξ|) S continuousOn_id
      hS_sa).mpr hspec_bound
    rwa [cfc_id ℝ S hS_sa] at hcfc_le
  simpa only [S, inner_frameOp_self] using
    (forall_smul_inner_le_iff hS_sa (√(ρ ^ 2 / (1 + η ^ 2)) - |ξ|)).mpr halg_le x

private lemma isFrameWithBounds_max_of_hasSum_eq_add {f : ι → H} {ρ η ξ : ℝ}
    {T : AdjointableEnd A H}
    (hS : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (T x + ξ • x))
    (hT_sa : IsSelfAdjoint T) (hT_low : IsBoundedBelowBy T ρ)
    (hgap : 0 < √(ρ ^ 2 / (1 + η ^ 2)) - |ξ|) :
    IsFrameWithBounds A f (√(ρ ^ 2 / (1 + η ^ 2)) - |ξ|) (max (‖T‖ + |ξ|) 1) :=
  let hBessel := isBesselWithBound_max_of_hasSum_eq_add hS
  isFrameWithBounds_iff.mpr ⟨hgap, hBessel.pos, fun x ↦ ⟨hBessel.summable x,
    lower_bound_tsum_of_hasSum_eq_add_of_isBoundedBelowBy hS hT_sa hT_low hgap x,
    hBessel.tsum_le x⟩⟩

/-- If `∑' k, ⟪f k, x⟫_A • f k` converges unconditionally to `T x + ξ • x` for every `x : H`, where
`T : AdjointableEnd A H` is self-adjoint and bounded from below by `ρ` with
`0 < √(ρ ^ 2 / (1 + η ^ 2)) - |ξ|`, then `f` is a frame in `H`. -/
theorem isFrame_of_hasSum_eq_add_of_isBoundedBelowBy {f : ι → H} {ρ η ξ : ℝ}
    {T : AdjointableEnd A H}
    (hS : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (T x + ξ • x))
    (hT_sa : IsSelfAdjoint T) (hT_low : IsBoundedBelowBy T ρ)
    (hgap : 0 < √(ρ ^ 2 / (1 + η ^ 2)) - |ξ|) : IsFrame A f :=
  (isFrameWithBounds_max_of_hasSum_eq_add hS hT_sa hT_low hgap).isFrame

/-- On a nontrivial complete Hilbert `C*`-module `H`, if `∑' k, ⟪f k, x⟫_A • f k` converges
unconditionally to `T x + ξ • x` for every `x : H`, where `T : AdjointableEnd A H` is self-adjoint
and bounded from below by `ρ` with `0 < √(ρ ^ 2 / (1 + η ^ 2)) - |ξ|`, then `f` is a frame with
bounds `(√(ρ ^ 2 / (1 + η ^ 2)) - |ξ|, ‖T‖ + |ξ|)`. -/
theorem isFrameWithBounds_of_hasSum_eq_add_of_isBoundedBelowBy [Nontrivial H]
    {f : ι → H} {ρ η ξ : ℝ} {T : AdjointableEnd A H}
    (hS : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (T x + ξ • x))
    (hT_sa : IsSelfAdjoint T) (hT_low : IsBoundedBelowBy T ρ)
    (hgap : 0 < √(ρ ^ 2 / (1 + η ^ 2)) - |ξ|) :
    IsFrameWithBounds A f (√(ρ ^ 2 / (1 + η ^ 2)) - |ξ|) (‖T‖ + |ξ|) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  obtain ⟨hρ_nonneg, hT_low_apply⟩ := isBoundedBelowBy_iff.mp hT_low
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (abs_nonneg ξ)
    (lt_of_lt_of_le (sub_pos.mp hgap) (sqrt_div_one_add_sq_le hρ_nonneg))
  have hT_pos : 0 < ‖T‖ := pos_of_mul_pos_left
    ((mul_pos hρ_pos (norm_pos_iff.mpr hx₀)).trans_le ((hT_low_apply x₀).trans (T.le_opNorm x₀)))
    (norm_nonneg x₀)
  have hB_pos : 0 < ‖T‖ + |ξ| := add_pos_of_pos_of_nonneg hT_pos (abs_nonneg ξ)
  have hBessel := isBesselWithBound_of_hasSum_eq_add hS hB_pos
  exact isFrameWithBounds_iff.mpr ⟨hgap, hB_pos, fun x ↦ ⟨hBessel.summable x,
    lower_bound_tsum_of_hasSum_eq_add_of_isBoundedBelowBy hS hT_sa hT_low hgap x,
    hBessel.tsum_le x⟩⟩

private lemma isFrameWithBounds_of_analysisOp_perturbation {f g : ι → H}
    (hf : IsBesselSequence A f) {c d μ : ℝ}
    (hlow : ∀ x : H, c * ‖x‖ ≤ ‖analysisOp A f hf x‖)
    (hup : ∀ x : H, ‖analysisOp A f hf x‖ ≤ d * ‖x‖)
    (hpert : IsMuPerturbation A f g μ) (hc : μ < c) (hd : 0 ≤ d) :
    IsFrameWithBounds A g ((c - μ) ^ 2) ((μ + d) ^ 2) := by
  obtain ⟨hμ_pos, _, hg, hsynth⟩ := isMuPerturbation_iff.mp hpert
  have hpert' : IsMuPerturbation A f g μ := isMuPerturbation_iff.mpr ⟨hμ_pos, _, hg, hsynth⟩
  refine isFrameWithBounds_of_norm_analysisOp_bounds hg (sub_pos.mpr hc)
    (add_pos_of_pos_of_nonneg hμ_pos hd) (fun x ↦ ?_) (fun x ↦ ?_)
  · have htri : ‖analysisOp A f hf x‖ ≤
        ‖analysisOp A f hf x - analysisOp A g hg x‖ + ‖analysisOp A g hg x‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (analysisOp A f hf x - analysisOp A g hg x) (analysisOp A g hg x)
    linarith [hlow x, hpert'.norm_analysisOp_sub_apply_le (hf := hf) (hg := hg) x]
  · have htri : ‖analysisOp A g hg x‖ ≤
        ‖analysisOp A g hg x - analysisOp A f hf x‖ + ‖analysisOp A f hf x‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (analysisOp A g hg x - analysisOp A f hf x) (analysisOp A f hf x)
    linarith [hup x, hpert'.symm.norm_analysisOp_sub_apply_le (hf := hg) (hg := hf) x]

/-- General `μ`-perturbation stability for Hilbert `C*`-module frames: if `f` is a frame with
bounds `(A₀, B₀)` and `g` is a `μ`-perturbation of `f` with `μ < √A₀`, then `g` is a frame with
bounds `((√A₀ - μ) ^ 2, (μ + √B₀) ^ 2)`. -/
theorem isFrameWithBounds_of_isMuPerturbation {f g : ι → H} {A₀ B₀ μ : ℝ}
    (hf : IsFrameWithBounds A f A₀ B₀) (hpert : IsMuPerturbation A f g μ) (hμ : μ < √A₀) :
    IsFrameWithBounds A g ((√A₀ - μ) ^ 2) ((μ + √B₀) ^ 2) :=
  isFrameWithBounds_of_analysisOp_perturbation hf.isBesselSequence (le_norm_analysisOp_apply hf)
    (norm_analysisOp_apply_le hf.isBesselWithBound) hpert hμ (Real.sqrt_nonneg B₀)

/-- Perturbation frame theorem for synthesis-analysis series: if `∑' k, ⟪f k, x⟫_A • f k`
converges unconditionally to `T x + ξ • x` for every `x : H` with `T : AdjointableEnd A H`
self-adjoint and bounded from below by `ρ`, and `g` is a `μ`-perturbation of `f` satisfying
`μ < √(√(ρ ^ 2 / (1 + η ^ 2)) - |ξ|)`, then `g` is a frame with bounds
`((√(√(ρ ^ 2 / (1 + η ^ 2)) - |ξ|) - μ) ^ 2, (μ + √(‖T‖ + |ξ|)) ^ 2)`. -/
theorem isFrameWithBounds_of_isMuPerturbation_of_hasSum_eq_add {f g : ι → H} {ρ η ξ μ : ℝ}
    {T : AdjointableEnd A H}
    (hS : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (T x + ξ • x))
    (hT_sa : IsSelfAdjoint T) (hT_low : IsBoundedBelowBy T ρ)
    (hpert : IsMuPerturbation A f g μ) (hμ : μ < √(√(ρ ^ 2 / (1 + η ^ 2)) - |ξ|)) :
    IsFrameWithBounds A g
      ((√(√(ρ ^ 2 / (1 + η ^ 2)) - |ξ|) - μ) ^ 2) ((μ + √(‖T‖ + |ξ|)) ^ 2) := by
  have hgap : 0 < √(ρ ^ 2 / (1 + η ^ 2)) - |ξ| := Real.sqrt_pos.mp (hpert.pos.trans hμ)
  have hfwb := isFrameWithBounds_max_of_hasSum_eq_add hS hT_sa hT_low hgap
  have hB_nonneg : 0 ≤ ‖T‖ + |ξ| := add_nonneg (norm_nonneg T) (abs_nonneg ξ)
  have hf_up : ∀ x : H, ‖analysisOp A f hfwb.isBesselSequence x‖ ≤ √(‖T‖ + |ξ|) * ‖x‖ := fun x ↦ by
    have hsq : ‖analysisOp A f hfwb.isBesselSequence x‖ ^ 2 ≤ (√(‖T‖ + |ξ|) * ‖x‖) ^ 2 := by
      rw [norm_analysisOp_sq_eq, inner_frameOp_self, mul_pow, Real.sq_sqrt hB_nonneg]
      exact (summable_and_norm_tsum_le_of_hasSum_eq_add hS x).2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  exact isFrameWithBounds_of_analysisOp_perturbation hfwb.isBesselSequence
    (le_norm_analysisOp_apply hfwb) hf_up hpert hμ (Real.sqrt_nonneg _)

end SeriesToFrames

/-! ### Counterexamples and Non-Commutative `M₂(ℂ)`-`ℓ²` Witness -/

section ConcreteWitnesses

/-- Counterexample on `StandardModule ℂ ℕ` to the forward real-scalar implication (`⟹`) of the
reverse Cauchy–Schwarz equivalence: with `x = stdBasis ℂ ℕ 0`, `y = I • stdBasis ℂ ℕ 0`, and
`η = 1 > 0`, one has `‖x‖ * ‖y‖ ≤ √(1 + η ^ 2) * ‖⟪x, y⟫_ℂ‖`, yet for every real scalar `α : ℝ`,
`¬ (‖α • x - y‖ ≤ √(η ^ 2 / (1 + η ^ 2)) * ‖y‖)`. -/
theorem exists_complex_reverse_schwarz_forward_counterexample :
    ∃ (x y : StandardModule ℂ ℕ) (η : ℝ), x ≠ 0 ∧ y ≠ 0 ∧ 0 < η ∧
      ‖x‖ * ‖y‖ ≤ √(1 + η ^ 2) * ‖⟪x, y⟫_ℂ‖ ∧
      ∀ α : ℝ, ¬ (‖α • x - y‖ ≤ √(η ^ 2 / (1 + η ^ 2)) * ‖y‖) := by
  let x : StandardModule ℂ ℕ := StandardModule.stdBasis ℂ ℕ 0
  let y : StandardModule ℂ ℕ := Complex.I • x
  have hx_norm : ‖x‖ = 1 := by
    dsimp [x]; rw [StandardModule.stdBasis_def, StandardModule.norm_single, norm_one]
  have hy_norm : ‖y‖ = 1 := by dsimp [y]; rw [norm_smul, Complex.norm_I, hx_norm, mul_one]
  have hxy_inner : ⟪x, y⟫_ℂ = Complex.I := by
    dsimp [x, y]; rw [inner_smul_right_complex, StandardModule.inner_stdBasis_left,
      StandardModule.stdBasis_apply_self, smul_eq_mul, mul_one]
  refine ⟨x, y, 1, norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero),
    norm_ne_zero_iff.mp (by rw [hy_norm]; exact one_ne_zero), one_pos, ?_, fun α hle ↦ ?_⟩
  · rw [hx_norm, hy_norm, hxy_inner, Complex.norm_I, mul_one, mul_one, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · have hsub_eq : α • x - y = StandardModule.single 0 ((α : ℂ) - Complex.I) := by
      dsimp [x, y]; ext k
      rw [← Complex.coe_smul, StandardModule.stdBasis_def, StandardModule.smul_single,
        StandardModule.smul_single, smul_eq_mul, mul_one, smul_eq_mul, mul_one,
        StandardModule.sub_apply]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [StandardModule.single_apply_of_ne _ hk]
    have hnorm_ge : 1 ≤ ‖α • x - y‖ := by
      rw [hsub_eq, StandardModule.norm_single]
      simpa using Complex.abs_im_le_norm ((α : ℂ) - Complex.I)
    have hrhs_lt : √((1 : ℝ) ^ 2 / (1 + (1 : ℝ) ^ 2)) * ‖y‖ < 1 := by
      rw [hy_norm, mul_one]
      exact (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq Real.sqrt_one
    linarith

open scoped Matrix.Norms.L2Operator MatrixOrder

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Mod2" => StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ

private def matProj00 : Mat2 := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
private def matProj11 : Mat2 := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

private lemma matProj_props :
    star matProj00 = matProj00 ∧ star matProj11 = matProj11 ∧
      matProj00 * matProj00 = matProj00 ∧ matProj11 * matProj11 = matProj11 ∧
      matProj00 * matProj11 = 0 ∧ matProj11 * matProj00 = 0 ∧
      matProj00 + matProj11 = 1 ∧ matProj00 ≠ 0 ∧ matProj11 ≠ 0 :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [matProj00, Matrix.star_apply],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [matProj11, Matrix.star_apply],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [matProj00, Matrix.mul_apply],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [matProj11, Matrix.mul_apply],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [matProj00, matProj11, Matrix.mul_apply],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [matProj00, matProj11, Matrix.mul_apply],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [matProj00, matProj11],
   fun h ↦ by simpa [matProj00] using congrArg (fun M : Mat2 ↦ M 0 0) h,
   fun h ↦ by simpa [matProj11] using congrArg (fun M : Mat2 ↦ M 1 1) h⟩

private lemma norm_of_selfAdjoint_idempotent {p : Mat2} (hstar : star p = p) (hmul : p * p = p)
    (hne : p ≠ 0) : ‖p‖ = 1 := by
  have hsq : ‖p‖ * ‖p‖ = ‖p‖ := by rw [← CStarRing.norm_self_mul_star, hstar, hmul]
  nlinarith [norm_pos_iff.mpr hne]

private lemma norm_diag_matProj {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) :
    ‖r₀ • matProj00 + r₁ • matProj11‖ = max r₀ r₁ := by
  obtain ⟨hstar0, hstar1, hmul0, hmul1, h01, h10, hsum1, hne0, hne1⟩ := matProj_props
  have hn0 : ‖matProj00‖ = 1 := norm_of_selfAdjoint_idempotent hstar0 hmul0 hne0
  have hn1 : ‖matProj11‖ = 1 := norm_of_selfAdjoint_idempotent hstar1 hmul1 hne1
  have hp0 : 0 ≤ matProj00 := by
    rw [← hmul0]; nth_rw 2 [← hstar0]; exact mul_star_self_nonneg matProj00
  have hp1 : 0 ≤ matProj11 := by
    rw [← hmul1]; nth_rw 2 [← hstar1]; exact mul_star_self_nonneg matProj11
  let M : Mat2 := r₀ • matProj00 + r₁ • matProj11
  have hM_le : M ≤ max r₀ r₁ • (1 : Mat2) := by
    rw [← hsum1, smul_add]; refine add_le_add (sub_nonneg.mp ?_) (sub_nonneg.mp ?_)
    · rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr (le_max_left _ _)) hp0
    · rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr (le_max_right _ _)) hp1
  have hupper : ‖M‖ ≤ max r₀ r₁ :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg hM_le
      (add_nonneg (smul_nonneg hr₀ hp0) (smul_nonneg hr₁ hp1))).trans_eq <| by
      rw [norm_smul, Real.norm_of_nonneg (hr₀.trans (le_max_left r₀ r₁)), norm_one, mul_one]
  have hm0 : M * matProj00 = r₀ • matProj00 := by
    dsimp [M]; rw [add_mul, smul_mul_assoc, smul_mul_assoc, hmul0, h10, smul_zero, add_zero]
  have hm1 : M * matProj11 = r₁ • matProj11 := by
    dsimp [M]; rw [add_mul, smul_mul_assoc, smul_mul_assoc, h01, hmul1, smul_zero, zero_add]
  exact le_antisymm hupper (max_le
    (by simpa [hm0, norm_smul, Real.norm_of_nonneg hr₀, hn0] using norm_mul_le M matProj00)
    (by simpa [hm1, norm_smul, Real.norm_of_nonneg hr₁, hn1] using norm_mul_le M matProj11))

private noncomputable def noncommModelOp : AdjointableEnd Mat2 Mod2 :=
  1 + AdjointableMap.rankOne Mat2
    (StandardModule.stdBasis Mat2 ℕ 0) (StandardModule.stdBasis Mat2 ℕ 0)

private lemma noncommModelOp_apply (y : Mod2) :
    noncommModelOp y = y + y 0 • StandardModule.stdBasis Mat2 ℕ 0 := by
  change y + ⟪StandardModule.stdBasis Mat2 ℕ 0, y⟫_Mat2 • StandardModule.stdBasis Mat2 ℕ 0 = _
  rw [StandardModule.inner_stdBasis_left]

private noncomputable def noncommModelSeq : ℕ → Mod2
  | 0 => StandardModule.stdBasis Mat2 ℕ 0
  | k + 1 => (√(5 / 4 : ℝ) : ℂ) • StandardModule.stdBasis Mat2 ℕ k

private lemma one_add_model_eta_sq : 1 + (1 / (2 * √2 : ℝ)) ^ 2 = 9 / 8 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma model_gap_gt_quarter :
    (1 / 4 : ℝ) < √((1 : ℝ) ^ 2 / (1 + (1 / (2 * √2 : ℝ)) ^ 2)) - |(1 / 4 : ℝ)| := by
  rw [one_add_model_eta_sq, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
  linarith [(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_lt
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 / 2 : ℝ) ^ 2 < 1 ^ 2 / (9 / 8)))]

private lemma hasSum_head_add_modelSeq_tail {s : ℕ → Mod2}
    (hs : ∀ k, s (k + 1) = noncommModelSeq (k + 1)) (y : Mod2) :
    HasSum (fun k ↦ ⟪s k, y⟫_Mat2 • s k) (⟪s 0, y⟫_Mat2 • s 0 + (5 / 4 : ℝ) • y) := by
  let G : ℕ → Mod2 := fun k ↦ ⟪s k, y⟫_Mat2 • s k
  have htail : HasSum (fun k ↦ G (k + 1)) ((5 / 4 : ℝ) • y) := by
    have hbasis := (StandardModule.hasSum_stdBasis (A := Mat2) (ι := ℕ) y).const_smul
      ((5 / 4 : ℝ) : ℂ)
    rw [Complex.coe_smul] at hbasis
    refine hbasis.congr_fun fun k ↦ ?_
    dsimp [G]; rw [hs k]
    change ⟪(√(5 / 4 : ℝ) : ℂ) • StandardModule.stdBasis Mat2 ℕ k, y⟫_Mat2 •
        ((√(5 / 4 : ℝ) : ℂ) • StandardModule.stdBasis Mat2 ℕ k) =
      (5 / 4 : ℝ) • (⟪StandardModule.stdBasis Mat2 ℕ k, y⟫_Mat2 • StandardModule.stdBasis Mat2 ℕ k)
    rw [inner_smul_left_complex, Complex.star_def, Complex.conj_ofReal, op_smul_comm_complex,
      complex_smul_op_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
      Complex.coe_smul]
  rw [add_comm]; refine (hasSum_nat_add_iff' 1 (f := G)).mp ?_
  rw [Finset.range_one, Finset.sum_singleton]; dsimp [G]; rwa [add_sub_cancel_right]

private lemma noncommModelOp_props :
    IsPositive noncommModelOp ∧ IsBoundedBelowBy noncommModelOp 1 ∧
      (∀ y : Mod2, ‖(4 / 3 : ℝ) • y - noncommModelOp y‖ ≤
        √((1 / (2 * √2)) ^ 2 / (1 + (1 / (2 * √2)) ^ 2)) * ‖noncommModelOp y‖) ∧
      ∀ y : Mod2, HasSum (fun k ↦ ⟪noncommModelSeq k, y⟫_Mat2 • noncommModelSeq k)
        (noncommModelOp y + (1 / 4 : ℝ) • y) := by
  let e₀ : Mod2 := StandardModule.stdBasis Mat2 ℕ 0
  have he₀_inner : ⟪e₀, e₀⟫_Mat2 = 1 := by
    dsimp [e₀]; rw [StandardModule.inner_stdBasis_left, StandardModule.stdBasis_apply_self]
  have hsa : IsSelfAdjoint noncommModelOp := by
    dsimp [noncommModelOp]; rw [IsSelfAdjoint, star_add, star_one, AdjointableMap.star_rankOne]
  have hpos : IsPositive noncommModelOp := isPositive_iff.mpr ⟨hsa, fun y ↦ by
    rw [noncommModelOp_apply, CStarModule.inner_add_right, inner_op_smul_right,
      StandardModule.inner_stdBasis_right]
    exact add_nonneg inner_self_nonneg (mul_star_self_nonneg _)⟩
  have hinner_T_sq : ∀ y : Mod2, ⟪noncommModelOp y, noncommModelOp y⟫_Mat2 =
        ⟪y, y⟫_Mat2 + (3 : ℝ) • (y 0 * star (y 0)) := fun y ↦ by
    rw [noncommModelOp_apply, CStarModule.inner_add_left, CStarModule.inner_add_right,
      CStarModule.inner_add_right, inner_op_smul_left,
      inner_op_smul_right, inner_op_smul_left, inner_op_smul_right, he₀_inner, mul_one,
      StandardModule.inner_stdBasis_right, StandardModule.inner_stdBasis_left,
      show (3 : ℝ) • (y 0 * star (y 0)) =
        y 0 * star (y 0) + y 0 * star (y 0) + y 0 * star (y 0) by
        rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]]
    abel
  have hlow : IsBoundedBelowBy noncommModelOp 1 := isBoundedBelowBy_iff.mpr ⟨zero_le_one, fun y ↦ by
    rw [one_mul]
    have hle : ⟪y, y⟫_Mat2 ≤ ⟪noncommModelOp y, noncommModelOp y⟫_Mat2 := (hinner_T_sq y).symm ▸
      le_add_of_nonneg_right (smul_nonneg (by norm_num) (mul_star_self_nonneg _))
    have hsq : ‖y‖ ^ 2 ≤ ‖noncommModelOp y‖ ^ 2 := by
      rw [CStarModule.norm_sq_eq Mat2, CStarModule.norm_sq_eq Mat2]
      exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hle inner_self_nonneg
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq⟩
  have heh : ∀ y : Mod2, ‖(4 / 3 : ℝ) • y - noncommModelOp y‖ ≤
        √((1 / (2 * √2)) ^ 2 / (1 + (1 / (2 * √2)) ^ 2)) * ‖noncommModelOp y‖ := fun y ↦ by
    have hconst : (1 / (2 * √2 : ℝ)) ^ 2 / (1 + (1 / (2 * √2 : ℝ)) ^ 2) = (1 / 3 : ℝ) ^ 2 := by
      rw [one_add_model_eta_sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hconst, Real.sqrt_sq (by norm_num)]
    have hdiff_eq : (4 / 3 : ℝ) • y - noncommModelOp y = (1 / 3 : ℝ) • y - (y 0) • e₀ := by
      rw [noncommModelOp_apply, sub_add_eq_sub_sub]; nth_rw 2 [← one_smul ℝ y]
      rw [← sub_smul, show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num]
    have hinner_diff : ⟪(4 / 3 : ℝ) • y - noncommModelOp y,
          (4 / 3 : ℝ) • y - noncommModelOp y⟫_Mat2 =
        (1 / 9 : ℝ) • ⟪noncommModelOp y, noncommModelOp y⟫_Mat2 := by
      rw [hdiff_eq, hinner_T_sq y, ← Complex.coe_smul, CStarModule.inner_sub_left,
        CStarModule.inner_sub_right, CStarModule.inner_sub_right, inner_smul_left_complex,
        inner_smul_right_complex,
        inner_smul_left_complex, inner_smul_right_complex, inner_op_smul_left,
        inner_op_smul_right, inner_op_smul_left, inner_op_smul_right, he₀_inner, mul_one,
        StandardModule.inner_stdBasis_right, StandardModule.inner_stdBasis_left]
      simp only [Complex.star_def, Complex.conj_ofReal]
      rw [smul_smul, ← Complex.ofReal_mul, show (1 / 3 : ℝ) * (1 / 3) = 1 / 9 by norm_num,
        Complex.coe_smul, Complex.coe_smul, smul_add, smul_smul]
      calc (1 / 9 : ℝ) • ⟪y, y⟫_Mat2 - (1 / 3 : ℝ) • (y 0 * star (y 0)) -
            ((1 / 3 : ℝ) • (y 0 * star (y 0)) - y 0 * star (y 0))
          = (1 / 9 : ℝ) • ⟪y, y⟫_Mat2 + ((1 : ℝ) - 1 / 3 - 1 / 3) • (y 0 * star (y 0)) := by
              rw [sub_smul, sub_smul, one_smul]; abel
        _ = (1 / 9 : ℝ) • ⟪y, y⟫_Mat2 + ((1 / 9 : ℝ) * 3) • (y 0 * star (y 0)) := by norm_num
    have hnorm_sq : ‖(4 / 3 : ℝ) • y - noncommModelOp y‖ ^ 2 =
        ((1 / 3 : ℝ) * ‖noncommModelOp y‖) ^ 2 := by
      rw [CStarModule.norm_sq_eq Mat2, hinner_diff, norm_smul, Real.norm_of_nonneg (by norm_num),
        ← CStarModule.norm_sq_eq Mat2, mul_pow]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hnorm_sq.le
  have hsum : ∀ y : Mod2, HasSum (fun k ↦ ⟪noncommModelSeq k, y⟫_Mat2 • noncommModelSeq k)
        (noncommModelOp y + (1 / 4 : ℝ) • y) := fun y ↦ by
    have hrhs : ⟪noncommModelSeq 0, y⟫_Mat2 • noncommModelSeq 0 + (5 / 4 : ℝ) • y =
        noncommModelOp y + (1 / 4 : ℝ) • y := by
      change ⟪e₀, y⟫_Mat2 • e₀ + (5 / 4 : ℝ) • y = noncommModelOp y + (1 / 4 : ℝ) • y
      rw [StandardModule.inner_stdBasis_left, noncommModelOp_apply,
        show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, add_smul, one_smul]; abel
    exact hrhs ▸ hasSum_head_add_modelSeq_tail (fun _ ↦ rfl) y
  exact ⟨hpos, hlow, heh, hsum⟩

private lemma inner_single01_matProj (r₀ r₁ s₀ s₁ : ℝ) :
    ⟪StandardModule.single 0 (r₀ • matProj11) + StandardModule.single 1 (r₁ • matProj00),
      StandardModule.single 0 (s₀ • matProj11) + StandardModule.single 1 (s₁ • matProj00)⟫_Mat2 =
        (r₁ * s₁) • matProj00 + (r₀ * s₀) • matProj11 := by
  obtain ⟨hstar0, hstar1, hmul0, hmul1, -, -, -, -, -⟩ := matProj_props
  rw [CStarModule.inner_add_left, CStarModule.inner_add_right, CStarModule.inner_add_right,
    StandardModule.inner_single_left,
    StandardModule.inner_single_left, StandardModule.inner_single_left,
    StandardModule.inner_single_left, StandardModule.single_apply_self,
    StandardModule.single_apply_self, StandardModule.single_apply_of_ne _ zero_ne_one,
    StandardModule.single_apply_of_ne _ one_ne_zero, zero_mul, zero_mul, add_zero, zero_add,
    ← Complex.coe_smul r₀, ← Complex.coe_smul r₁, ← Complex.coe_smul s₀, ← Complex.coe_smul s₁,
    star_smul, star_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, hstar0,
    hstar1, smul_mul_smul_comm, smul_mul_smul_comm, hmul0, hmul1, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.coe_smul, Complex.coe_smul, mul_comm s₀ r₀, mul_comm s₁ r₁,
    add_comm]

/-- Non-commutative counterexample on `H = StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ`: there
exist a self-adjoint operator `T : AdjointableEnd M₂(ℂ) H` bounded from below by `1`, a sequence
`f : ℕ → H`, scalars `α, η, ξ : ℝ` with `0 < η`, `0 < ξ`, and `0 < √(1 ^ 2 / (1 + η ^ 2)) - |ξ|`,
and a vector `x : H` such that `∑' k, ⟪f k, y⟫ • f k = T y + ξ • y` and
`‖α • y - T y‖ ≤ √(η ^ 2 / (1 + η ^ 2)) * ‖T y‖` for all `y : H`, yet
`‖⟪x, T x⟫‖ < (1 / √(1 + η ^ 2)) * ‖T x‖ * ‖x‖` and
`√(1 + η ^ 2) * ‖⟪x, T x⟫‖ < ‖x‖ * ‖T x‖`. -/
theorem exists_noncomm_counterexample_reverse_schwarz_and_line200 :
    ∃ (T : AdjointableEnd (Matrix (Fin 2) (Fin 2) ℂ)
        (StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ))
      (f : ℕ → StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ) (α η ξ : ℝ)
      (x : StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ),
      IsSelfAdjoint T ∧ IsBoundedBelowBy T 1 ∧
      (∀ y, HasSum (fun k ↦ ⟪f k, y⟫_(Matrix (Fin 2) (Fin 2) ℂ) • f k) (T y + ξ • y)) ∧
      0 < η ∧ 0 < ξ ∧ 0 < √((1 : ℝ) ^ 2 / (1 + η ^ 2)) - |ξ| ∧
      (∀ y, ‖α • y - T y‖ ≤ √(η ^ 2 / (1 + η ^ 2)) * ‖T y‖) ∧
      ‖⟪x, T x⟫_(Matrix (Fin 2) (Fin 2) ℂ)‖ < (1 / √(1 + η ^ 2)) * ‖T x‖ * ‖x‖ ∧
      √(1 + η ^ 2) * ‖⟪x, T x⟫_(Matrix (Fin 2) (Fin 2) ℂ)‖ < ‖x‖ * ‖T x‖ := by
  obtain ⟨hpos, hlow, heh, hsum⟩ := noncommModelOp_props
  let η : ℝ := 1 / (2 * √2); let ξ : ℝ := 1 / 4
  let x : Mod2 := StandardModule.single 0 ((2 : ℝ) • matProj11) +
    StandardModule.single 1 ((3 : ℝ) • matProj00)
  have h1η : 1 + η ^ 2 = 9 / 8 := one_add_model_eta_sq
  have hTx : noncommModelOp x = StandardModule.single 0 ((4 : ℝ) • matProj11) +
      StandardModule.single 1 ((3 : ℝ) • matProj00) := by
    rw [noncommModelOp_apply]; dsimp [x]
    rw [StandardModule.single_apply_self, StandardModule.single_apply_of_ne _ zero_ne_one, add_zero,
      StandardModule.op_smul_stdBasis, add_right_comm, ← StandardModule.single_add 0,
      show (2 : ℝ) • matProj11 + (2 : ℝ) • matProj11 = (4 : ℝ) • matProj11 by
        rw [← add_smul]; norm_num]
  have hx_norm : ‖x‖ = 3 := by
    rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := Mat2), inner_single01_matProj,
      norm_diag_matProj (by norm_num) (by norm_num),
      show max ((3 : ℝ) * 3) (2 * 2) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hTx_norm : ‖noncommModelOp x‖ = 4 := by
    rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := Mat2), hTx, inner_single01_matProj,
      norm_diag_matProj (by norm_num) (by norm_num),
      show max ((3 : ℝ) * 3) (4 * 4) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hxTx_norm : ‖⟪x, noncommModelOp x⟫_Mat2‖ = 9 := by
    rw [hTx, inner_single01_matProj, norm_diag_matProj (by norm_num) (by norm_num)]; norm_num
  have hstrict : √(1 + η ^ 2) * ‖⟪x, noncommModelOp x⟫_Mat2‖ < ‖x‖ * ‖noncommModelOp x‖ := by
    rw [h1η, hxTx_norm, hx_norm, hTx_norm]
    linarith [(Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (9 / 8 : ℝ) < (4 / 3) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))]
  have hline200 : ‖⟪x, noncommModelOp x⟫_Mat2‖ < (1 / √(1 + η ^ 2)) * ‖noncommModelOp x‖ * ‖x‖ := by
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div,
      lt_div_iff₀ (Real.sqrt_pos.mpr (by rw [h1η]; norm_num))]
    linarith
  exact ⟨noncommModelOp, noncommModelSeq, 4 / 3, η, ξ, x, hpos.isSelfAdjoint, hlow, hsum,
    by dsimp [η]; positivity, by norm_num, by linarith [model_gap_gt_quarter], heh, hline200,
    hstrict⟩

/-- Joint non-vacuity witness on `StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ` simultaneously
inhabiting all operator-sum, bounded-below, reverse-Schwarz, and `μ`-perturbation hypotheses and
frame conclusions: non-commutativity of `M₂(ℂ)`, a non-scalar positive self-adjoint operator `T`
bounded below by `1` satisfying Dragomir's operator condition with `0 < η`, a sequence `f` with
`∑' k, ⟪f k, y⟫ • f k = T y + ξ • y` (`ξ > 0`), and a distinct `μ`-perturbed sequence `g ≠ f` with
`μ < √(√(1 ^ 2 / (1 + η ^ 2)) - |ξ|)` forming a frame. -/
theorem exists_noncomm_witness_section2_besselToFrames :
    (∃ a b : Matrix (Fin 2) (Fin 2) ℂ, a * b ≠ b * a) ∧
      ∃ (T : AdjointableEnd (Matrix (Fin 2) (Fin 2) ℂ)
          (StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ))
        (f g : ℕ → StandardModule (Matrix (Fin 2) (Fin 2) ℂ) ℕ) (α η ξ μ : ℝ),
        (∀ c : ℂ, T ≠ algebraMap ℂ _ c) ∧ IsPositive T ∧ IsSelfAdjoint T ∧
        IsBoundedBelowBy T 1 ∧ 0 < η ∧ 0 < ξ ∧ 0 < μ ∧ f ≠ g ∧
        (∀ y, HasSum (fun k ↦ ⟪f k, y⟫_(Matrix (Fin 2) (Fin 2) ℂ) • f k) (T y + ξ • y)) ∧
        (∀ y, ‖α • y - T y‖ ≤ √(η ^ 2 / (1 + η ^ 2)) * ‖T y‖) ∧
        IsMuPerturbation (Matrix (Fin 2) (Fin 2) ℂ) f g μ ∧
        μ < √(√((1 : ℝ) ^ 2 / (1 + η ^ 2)) - |ξ|) ∧
        IsFrameWithBounds (Matrix (Fin 2) (Fin 2) ℂ) f
          (√((1 : ℝ) ^ 2 / (1 + η ^ 2)) - |ξ|) (‖T‖ + |ξ|) ∧
        IsFrameWithBounds (Matrix (Fin 2) (Fin 2) ℂ) g
          ((√(√((1 : ℝ) ^ 2 / (1 + η ^ 2)) - |ξ|) - μ) ^ 2)
          ((μ + √(‖T‖ + |ξ|)) ^ 2) := by
  let a : Mat2 := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let b : Mat2 := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hnoncomm : ∃ x y : Mat2, x * y ≠ y * x := ⟨a, b, fun h ↦ by
    have h00 := congrArg (fun M : Mat2 ↦ M 0 0) h
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    norm_num [a, b] at h00⟩
  obtain ⟨hpos, hlow, heh, hsum⟩ := noncommModelOp_props
  let e₀ : Mod2 := StandardModule.stdBasis Mat2 ℕ 0
  let e₁ : Mod2 := StandardModule.stdBasis Mat2 ℕ 1
  have hnonscalar : ∀ c : ℂ, noncommModelOp ≠ algebraMap ℂ (AdjointableEnd Mat2 Mod2) c :=
      fun c hc ↦ by
    have h0 := congrArg (fun M : Mat2 ↦ M 0 0) (congrArg (⟪e₀, ·⟫_Mat2) (DFunLike.congr_fun hc e₀))
    have h1 := congrArg (fun M : Mat2 ↦ M 0 0) (congrArg (⟪e₁, ·⟫_Mat2) (DFunLike.congr_fun hc e₁))
    rw [noncommModelOp_apply, Algebra.algebraMap_eq_smul_one, AdjointableMap.smul_apply',
      AdjointableMap.one_apply] at h0 h1
    simp only [e₀, e₁, CStarModule.inner_add_right, inner_op_smul_right, inner_smul_right_complex,
      StandardModule.inner_stdBasis_left, StandardModule.stdBasis_apply_self,
      StandardModule.stdBasis_apply_of_ne one_ne_zero,
      StandardModule.stdBasis_apply_of_ne zero_ne_one, mul_zero, add_zero, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, mul_one] at h0 h1
    norm_num at h0 h1; exact absurd (h0.trans h1.symm) (by norm_num)
  have hnontriv : Nontrivial Mod2 := ⟨e₀, 0, fun h ↦ by
    simpa [e₀] using congrArg (fun M : Mat2 ↦ M 0 0) (congrArg (⟪e₀, ·⟫_Mat2) h)⟩
  let η : ℝ := 1 / (2 * √2)
  let ξ : ℝ := 1 / 4
  let μ : ℝ := 1 / 4
  have hgap : 0 < √((1 : ℝ) ^ 2 / (1 + η ^ 2)) - |ξ| := by linarith [model_gap_gt_quarter]
  have hμ_lt : μ < √(√((1 : ℝ) ^ 2 / (1 + η ^ 2)) - |ξ|) :=
    lt_trans (by norm_num : (1 / 4 : ℝ) < 1 / 2) <|
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_lt <|
        Real.sqrt_lt_sqrt (by norm_num) (by linarith [model_gap_gt_quarter])
  let g : ℕ → Mod2 | 0 => (3 / 4 : ℂ) • e₀ | k + 1 => noncommModelSeq (k + 1)
  have hfg_ne : noncommModelSeq ≠ g := fun h ↦ by
    have h0 := congrArg (fun M : Mat2 ↦ M 0 0) (congrArg (fun s : ℕ → Mod2 ↦ ⟪e₀, s 0⟫_Mat2) h)
    simp [noncommModelSeq, g, e₀] at h0; norm_num at h0
  let Tg : AdjointableEnd Mat2 Mod2 := (9 / 16 : ℂ) • AdjointableMap.rankOne Mat2 e₀ e₀
  have hg_sum : ∀ y : Mod2, HasSum (fun k ↦ ⟪g k, y⟫_Mat2 • g k) (Tg y + (5 / 4 : ℝ) • y) :=
      fun y ↦ by
    have hhead : ⟪g 0, y⟫_Mat2 • g 0 = Tg y := by
      change ⟪(3 / 4 : ℂ) • e₀, y⟫_Mat2 • ((3 / 4 : ℂ) • e₀) = (9 / 16 : ℂ) • (⟪e₀, y⟫_Mat2 • e₀)
      rw [inner_smul_left_complex, show star (3 / 4 : ℂ) = 3 / 4 by simp, op_smul_comm_complex,
        complex_smul_op_smul, smul_smul]
      norm_num
    exact hhead ▸ hasSum_head_add_modelSeq_tail (s := g) (fun _ ↦ rfl) y
  let hf_bessel : IsBesselSequence Mat2 noncommModelSeq := isBesselSequence_of_hasSum_eq_add hsum
  let hg_bessel : IsBesselSequence Mat2 g := isBesselSequence_of_hasSum_eq_add hg_sum
  have hpert : IsMuPerturbation Mat2 noncommModelSeq g μ := isMuPerturbation_iff.mpr
    ⟨by dsimp [μ]; norm_num, hf_bessel, hg_bessel,
      AdjointableMap.opNorm_le_bound _ (by dsimp [μ]; norm_num) fun u ↦ by
        rw [AdjointableMap.sub_apply']
        have hsub_sum := (hasSum_synthesisOp hf_bessel u).sub (hasSum_synthesisOp hg_bessel u)
        have hterm : (fun k ↦ u k • noncommModelSeq k - u k • g k) =
            fun k ↦ if k = 0 then (1 / 4 : ℂ) • StandardModule.single 0 (u 0) else 0 := by
          funext k; cases k with
          | zero =>
            simp only [ite_true]
            change u 0 • e₀ - u 0 • ((3 / 4 : ℂ) • e₀) = (1 / 4 : ℂ) • StandardModule.single 0 (u 0)
            rw [op_smul_comm_complex, StandardModule.op_smul_stdBasis]
            nth_rw 1 [← one_smul ℂ (StandardModule.single 0 (u 0))]
            rw [← sub_smul]; norm_num
          | succ k => simp [g]
        rw [hsub_sum.unique (hterm ▸ hasSum_ite_eq 0 _), norm_smul,
          show ‖(1 / 4 : ℂ)‖ = μ by dsimp [μ]; norm_num, StandardModule.norm_single]
        exact mul_le_mul_of_nonneg_left (StandardModule.norm_apply_le u 0) (by dsimp [μ]; norm_num)⟩
  exact ⟨hnoncomm, noncommModelOp, noncommModelSeq, g, 4 / 3, η, ξ, μ, hnonscalar, hpos,
    hpos.isSelfAdjoint, hlow, by dsimp [η]; positivity, by dsimp [ξ]; norm_num,
    by dsimp [μ]; norm_num, hfg_ne, hsum, heh, hpert, hμ_lt,
    isFrameWithBounds_of_hasSum_eq_add_of_isBoundedBelowBy (η := η) hsum hpos.isSelfAdjoint hlow
      hgap,
    isFrameWithBounds_of_isMuPerturbation_of_hasSum_eq_add hsum hpos.isSelfAdjoint hlow hpert
      hμ_lt⟩

end ConcreteWitnesses

end Papers.arxiv_2312_17618
