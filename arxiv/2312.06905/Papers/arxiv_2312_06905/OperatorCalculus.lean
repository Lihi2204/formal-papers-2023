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

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2312_06905.Basic

/-!
# Sesquilinear Polarization and Operator Functional Calculus for Biframes

This module proves automatic boundedness of the biframe sesquilinear form over `ℂ` via
complex polarization, strict positivity and invertibility of the biframe operator of any
continuous biframe on a complex Hilbert space (`Theorem 3.5(i)` and `Theorem 3.10`), the
operator norm-inner-product inequality (`eq. 4`), and the Musazadeh–Khandani operator
factorization (`Proposition 2.5` / `p1`).

## Main declarations

* `Papers.arxiv_2312_06905.IsContinuousBiframe.hasBoundedBiframeForm`: every continuous
  biframe over `ℂ` induces a bounded biframe sesquilinear form.
* `Papers.arxiv_2312_06905.IsContinuousBiframe.inner_biframeOperator_apply`: weak defining
  identity of `biframeOperator` for any continuous biframe over `ℂ`.
* `Papers.arxiv_2312_06905.norm_apply_sq_le_opNorm_mul_re_inner`: positive-operator bound
  `‖T x‖ ^ 2 ≤ ‖T‖ * RCLike.re ⟪T x, x⟫_ℂ` (`eq. 4`).
* `Papers.arxiv_2312_06905.IsContinuousBiframe.isStrictlyPositive_biframeOperator`: strict
  positivity of `biframeOperator ℂ μ Ξ Φ` for any continuous biframe over `ℂ`.
* `Papers.arxiv_2312_06905.isContinuousBiframe_of_isStrictlyPositive_biframeOperator`:
  converse construction of a continuous biframe from a strictly positive biframe operator.
* `Papers.arxiv_2312_06905.musazadeh_factorization_iff`: Musazadeh–Khandani operator
  factorization `S₂ = U ∘L S₁ ∘L V.adjoint` (`p1`).

## Source correspondence

* `main.tex` Section 2 (`p1`): Proposition 2.5 (Musazadeh–Khandani factorization).
* `main.tex` Section 3 (`t4`, `t8`, `eq. 4`): strict positivity of the biframe operator and
  characterization of continuous biframes via `IsStrictlyPositive (biframeOperator ℂ μ Ξ Φ)`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the invertibility hypothesis
needed in Theorem 3.10 (`t8`).
-/

public section

namespace Papers.arxiv_2312_06905

open MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace NNReal

section Polarization

variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma complex_sesquilinear_polarization (x y ξ η : H) :
    (4 : ℂ) * (⟪ξ, x⟫_ℂ * ⟪y, η⟫_ℂ) =
      ⟪ξ + η, x⟫_ℂ * ⟪y, ξ + η⟫_ℂ - ⟪ξ - η, x⟫_ℂ * ⟪y, ξ - η⟫_ℂ -
        Complex.I * (⟪ξ + Complex.I • η, x⟫_ℂ * ⟪y, ξ + Complex.I • η⟫_ℂ) +
        Complex.I * (⟪ξ - Complex.I • η, x⟫_ℂ * ⟪y, ξ - Complex.I • η⟫_ℂ) := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Every continuous biframe over `ℂ` automatically induces a bounded biframe sesquilinear form
via complex polarization. -/
theorem IsContinuousBiframe.hasBoundedBiframeForm {μ : Measure Ω} {Ξ Φ : Ω → H}
    (h : IsContinuousBiframe ℂ μ Ξ Φ) :
    HasBoundedBiframeForm ℂ μ Ξ Φ := by
  rw [isContinuousBiframe_def] at h
  rcases h with ⟨_, _, C, D, hC, hD, hbound⟩
  have hdiag : ∀ z : H,
      Integrable (fun ω ↦ ⟪z, Ξ ω⟫_ℂ * ⟪Φ ω, z⟫_ℂ) μ ∧
      ‖∫ ω, ⟪z, Ξ ω⟫_ℂ * ⟪Φ ω, z⟫_ℂ ∂μ‖ ≤ D * ‖z‖ ^ 2 := by
    intro z
    rcases hbound z with ⟨hint, r, hr, hlow, hupp⟩
    refine ⟨hint, ?_⟩
    have hr_nonneg : 0 ≤ r := le_trans (by positivity) hlow
    rw [← hr, RCLike.norm_ofReal, abs_of_nonneg hr_nonneg]
    exact hupp
  have hint_all : ∀ ξ η : H, Integrable (fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪Φ ω, η⟫_ℂ) μ := by
    intro ξ η
    have h1 := (hdiag (ξ + η)).1
    have h2 := (hdiag (ξ - η)).1
    have h3 := (hdiag (ξ + Complex.I • η)).1
    have h4 := (hdiag (ξ - Complex.I • η)).1
    have hcomb : Integrable (fun ω ↦
        (4 : ℂ)⁻¹ * (⟪ξ + η, Ξ ω⟫_ℂ * ⟪Φ ω, ξ + η⟫_ℂ -
          ⟪ξ - η, Ξ ω⟫_ℂ * ⟪Φ ω, ξ - η⟫_ℂ -
          Complex.I * (⟪ξ + Complex.I • η, Ξ ω⟫_ℂ * ⟪Φ ω, ξ + Complex.I • η⟫_ℂ) +
          Complex.I * (⟪ξ - Complex.I • η, Ξ ω⟫_ℂ * ⟪Φ ω, ξ - Complex.I • η⟫_ℂ))) μ :=
      (((h1.sub h2).sub (h3.const_mul Complex.I)).add (h4.const_mul Complex.I)).const_mul _
    refine hcomb.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only
    rw [← complex_sesquilinear_polarization]
    ring
  rw [hasBoundedBiframeForm_def]
  refine ⟨2 * D, by positivity, fun ξ η ↦ ⟨hint_all ξ η, ?_⟩⟩
  by_cases hξ : ξ = 0
  · simp [hξ]
  by_cases hη : η = 0
  · simp [hη]
  let u : H := ((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ
  let v : H := ((‖η‖⁻¹ : ℝ) : ℂ) • η
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have hv_norm : ‖v‖ = 1 := by
    simp only [v, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]
  have hunit_bound : ‖∫ ω, ⟪u, Ξ ω⟫_ℂ * ⟪Φ ω, v⟫_ℂ ∂μ‖ ≤ 2 * D := by
    have hpol : ∫ ω, ⟪u + v, Ξ ω⟫_ℂ * ⟪Φ ω, u + v⟫_ℂ -
          ⟪u - v, Ξ ω⟫_ℂ * ⟪Φ ω, u - v⟫_ℂ -
          Complex.I * (⟪u + Complex.I • v, Ξ ω⟫_ℂ * ⟪Φ ω, u + Complex.I • v⟫_ℂ) +
          Complex.I * (⟪u - Complex.I • v, Ξ ω⟫_ℂ * ⟪Φ ω, u - Complex.I • v⟫_ℂ) ∂μ =
        (4 : ℂ) * ∫ ω, ⟪u, Ξ ω⟫_ℂ * ⟪Φ ω, v⟫_ℂ ∂μ := by
      have heq : (fun ω ↦ ⟪u + v, Ξ ω⟫_ℂ * ⟪Φ ω, u + v⟫_ℂ -
            ⟪u - v, Ξ ω⟫_ℂ * ⟪Φ ω, u - v⟫_ℂ -
            Complex.I * (⟪u + Complex.I • v, Ξ ω⟫_ℂ * ⟪Φ ω, u + Complex.I • v⟫_ℂ) +
            Complex.I * (⟪u - Complex.I • v, Ξ ω⟫_ℂ * ⟪Φ ω, u - Complex.I • v⟫_ℂ)) =
          fun ω ↦ (4 : ℂ) * (⟪u, Ξ ω⟫_ℂ * ⟪Φ ω, v⟫_ℂ) := by
        ext ω; exact (complex_sesquilinear_polarization _ _ u v).symm
      rw [heq, integral_const_mul]
    have h1 := (hdiag (u + v)).1
    have h2 := (hdiag (u - v)).1
    have h3 := (hdiag (u + Complex.I • v)).1
    have h4 := (hdiag (u - Complex.I • v)).1
    have h12 : Integrable (fun ω ↦ ⟪u + v, Ξ ω⟫_ℂ * ⟪Φ ω, u + v⟫_ℂ -
        ⟪u - v, Ξ ω⟫_ℂ * ⟪Φ ω, u - v⟫_ℂ) μ := h1.sub h2
    have h123 : Integrable (fun ω ↦ ⟪u + v, Ξ ω⟫_ℂ * ⟪Φ ω, u + v⟫_ℂ -
        ⟪u - v, Ξ ω⟫_ℂ * ⟪Φ ω, u - v⟫_ℂ -
        Complex.I * (⟪u + Complex.I • v, Ξ ω⟫_ℂ * ⟪Φ ω, u + Complex.I • v⟫_ℂ)) μ :=
      h12.sub (h3.const_mul Complex.I)
    have hsplit : ∫ ω, ⟪u + v, Ξ ω⟫_ℂ * ⟪Φ ω, u + v⟫_ℂ -
          ⟪u - v, Ξ ω⟫_ℂ * ⟪Φ ω, u - v⟫_ℂ -
          Complex.I * (⟪u + Complex.I • v, Ξ ω⟫_ℂ * ⟪Φ ω, u + Complex.I • v⟫_ℂ) +
          Complex.I * (⟪u - Complex.I • v, Ξ ω⟫_ℂ * ⟪Φ ω, u - Complex.I • v⟫_ℂ) ∂μ =
        (∫ ω, ⟪u + v, Ξ ω⟫_ℂ * ⟪Φ ω, u + v⟫_ℂ ∂μ) -
        (∫ ω, ⟪u - v, Ξ ω⟫_ℂ * ⟪Φ ω, u - v⟫_ℂ ∂μ) -
        Complex.I * (∫ ω, ⟪u + Complex.I • v, Ξ ω⟫_ℂ * ⟪Φ ω, u + Complex.I • v⟫_ℂ ∂μ) +
        Complex.I * (∫ ω, ⟪u - Complex.I • v, Ξ ω⟫_ℂ * ⟪Φ ω, u - Complex.I • v⟫_ℂ ∂μ) := by
      rw [integral_add h123 (h4.const_mul Complex.I),
        integral_sub h12 (h3.const_mul Complex.I),
        integral_sub h1 h2, integral_const_mul, integral_const_mul]
    have hnorm4 : 4 * ‖∫ ω, ⟪u, Ξ ω⟫_ℂ * ⟪Φ ω, v⟫_ℂ ∂μ‖ ≤
        D * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 + ‖u + Complex.I • v‖ ^ 2 + ‖u - Complex.I • v‖ ^ 2) := by
      have hlhs : ‖(4 : ℂ) * ∫ ω, ⟪u, Ξ ω⟫_ℂ * ⟪Φ ω, v⟫_ℂ ∂μ‖ =
          4 * ‖∫ ω, ⟪u, Ξ ω⟫_ℂ * ⟪Φ ω, v⟫_ℂ ∂μ‖ := by
        rw [norm_mul]; norm_num
      rw [← hlhs, ← hpol, hsplit]
      have b1 := (hdiag (u + v)).2
      have b2 := (hdiag (u - v)).2
      have b3 := (hdiag (u + Complex.I • v)).2
      have b4 := (hdiag (u - Complex.I • v)).2
      have t1 := norm_add_le
        ((∫ ω, ⟪u + v, Ξ ω⟫_ℂ * ⟪Φ ω, u + v⟫_ℂ ∂μ) -
          (∫ ω, ⟪u - v, Ξ ω⟫_ℂ * ⟪Φ ω, u - v⟫_ℂ ∂μ) -
          Complex.I * (∫ ω, ⟪u + Complex.I • v, Ξ ω⟫_ℂ * ⟪Φ ω, u + Complex.I • v⟫_ℂ ∂μ))
        (Complex.I * (∫ ω, ⟪u - Complex.I • v, Ξ ω⟫_ℂ * ⟪Φ ω, u - Complex.I • v⟫_ℂ ∂μ))
      have t2 := norm_sub_le
        ((∫ ω, ⟪u + v, Ξ ω⟫_ℂ * ⟪Φ ω, u + v⟫_ℂ ∂μ) -
          (∫ ω, ⟪u - v, Ξ ω⟫_ℂ * ⟪Φ ω, u - v⟫_ℂ ∂μ))
        (Complex.I * (∫ ω, ⟪u + Complex.I • v, Ξ ω⟫_ℂ * ⟪Φ ω, u + Complex.I • v⟫_ℂ ∂μ))
      have t3 := norm_sub_le
        (∫ ω, ⟪u + v, Ξ ω⟫_ℂ * ⟪Φ ω, u + v⟫_ℂ ∂μ)
        (∫ ω, ⟪u - v, Ξ ω⟫_ℂ * ⟪Φ ω, u - v⟫_ℂ ∂μ)
      simp only [norm_mul, Complex.norm_I, one_mul] at t1 t2
      linarith
    have hpara : ∀ x y : H, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      intro x y
      apply RCLike.ofReal_injective (K := ℂ)
      push_cast
      rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
        ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      ring
    have hpara1 : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
      have hp := hpara u v
      rw [hu_norm, hv_norm] at hp
      linarith
    have hpara2 : ‖u + Complex.I • v‖ ^ 2 + ‖u - Complex.I • v‖ ^ 2 = 4 := by
      have hp := hpara u (Complex.I • v)
      have hiv : ‖Complex.I • v‖ = 1 := by simp [norm_smul, hv_norm]
      rw [hu_norm, hiv] at hp
      linarith
    have h8D : D * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 + ‖u + Complex.I • v‖ ^ 2 + ‖u - Complex.I • v‖ ^ 2) =
        4 * (2 * D) := by
      rw [add_assoc (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2), hpara1, hpara2]; ring
    linarith
  have hscale : ∫ ω, ⟪ξ, Ξ ω⟫_ℂ * ⟪Φ ω, η⟫_ℂ ∂μ =
      ((‖ξ‖ * ‖η‖ : ℝ) : ℂ) * ∫ ω, ⟪u, Ξ ω⟫_ℂ * ⟪Φ ω, v⟫_ℂ ∂μ := by
    have heq : (fun ω ↦ ⟪ξ, Ξ ω⟫_ℂ * ⟪Φ ω, η⟫_ℂ) =
        fun ω ↦ ((‖ξ‖ * ‖η‖ : ℝ) : ℂ) * (⟪u, Ξ ω⟫_ℂ * ⟪Φ ω, v⟫_ℂ) := by
      ext ω
      simp only [u, v, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_inv]
      have hξ0 : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
      have hη0 : (‖η‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hη)
      field_simp
    rw [heq, integral_const_mul]
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖ξ‖ * ‖η‖ * ‖∫ ω, ⟪u, Ξ ω⟫_ℂ * ⟪Φ ω, v⟫_ℂ ∂μ‖
      ≤ ‖ξ‖ * ‖η‖ * (2 * D) := mul_le_mul_of_nonneg_left hunit_bound (by positivity)
    _ = 2 * D * ‖ξ‖ * ‖η‖ := by ring

/-- Weak defining identity for the biframe operator of a continuous biframe over `ℂ`. -/
theorem IsContinuousBiframe.inner_biframeOperator_apply [CompleteSpace H] {μ : Measure Ω}
    {Ξ Φ : Ω → H} (h : IsContinuousBiframe ℂ μ Ξ Φ) (ξ η : H) :
    ⟪biframeOperator ℂ μ Ξ Φ ξ, η⟫_ℂ = ∫ ω, ⟪ξ, Ξ ω⟫_ℂ * ⟪Φ ω, η⟫_ℂ ∂μ :=
  _root_.Papers.arxiv_2312_06905.inner_biframeOperator_apply h.hasBoundedBiframeForm ξ η

end Polarization

section OperatorTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma cfc_rpow_adjoint (S : H →L[ℂ] H) (r : ℝ) :
    (CFC.rpow S r).adjoint = CFC.rpow S r := by
  have hsa : IsSelfAdjoint (CFC.rpow S r) :=
    (nonneg_iff_isPositive.mp CFC.rpow_nonneg).isSelfAdjoint
  rw [← star_eq_adjoint]
  exact hsa.star_eq

private lemma cfc_rpow_comp (S : H →L[ℂ] H) (hS : IsStrictlyPositive S) (r s : ℝ) :
    CFC.rpow S r ∘L CFC.rpow S s = CFC.rpow S (r + s) :=
  (CFC.rpow_add hS.isUnit).symm

private lemma cfc_rpow_one_eq (S : H →L[ℂ] H) (hS : 0 ≤ S) :
    CFC.rpow S 1 = S :=
  CFC.rpow_one S hS

private lemma cfc_rpow_zero_eq (S : H →L[ℂ] H) (hS : 0 ≤ S) :
    CFC.rpow S 0 = 1 :=
  CFC.rpow_zero S hS

/-- Every positive operator `T : H →L[ℂ] H` on a complex Hilbert space satisfies
`‖T x‖ ^ 2 ≤ ‖T‖ * RCLike.re ⟪T x, x⟫_ℂ` (`eq. 4`). -/
theorem norm_apply_sq_le_opNorm_mul_re_inner {T : H →L[ℂ] H} (hT : T.IsPositive) (x : H) :
    ‖T x‖ ^ 2 ≤ ‖T‖ * RCLike.re ⟪T x, x⟫_ℂ := by
  have h0 : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  have hsq : CFC.sqrt T * CFC.sqrt T = T := CFC.sqrt_mul_sqrt_self T h0
  have hsq_comp : CFC.sqrt T ∘L CFC.sqrt T = T := hsq
  have hsa : IsSelfAdjoint (CFC.sqrt T) :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint
  have hadj : (CFC.sqrt T).adjoint = CFC.sqrt T := by
    rw [← star_eq_adjoint]; exact hsa.star_eq
  have hnorm_sq : ‖CFC.sqrt T‖ ^ 2 = ‖T‖ := by
    calc ‖CFC.sqrt T‖ ^ 2 = ‖CFC.sqrt T‖ * ‖CFC.sqrt T‖ := sq _
      _ = ‖star (CFC.sqrt T) * CFC.sqrt T‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖CFC.sqrt T * CFC.sqrt T‖ := by rw [hsa.star_eq]
      _ = ‖T‖ := by rw [hsq]
  have hinner : ‖CFC.sqrt T x‖ ^ 2 = RCLike.re ⟪T x, x⟫_ℂ := by
    calc ‖CFC.sqrt T x‖ ^ 2 = RCLike.re ⟪CFC.sqrt T x, CFC.sqrt T x⟫_ℂ :=
          (inner_self_eq_norm_sq _).symm
      _ = RCLike.re ⟪(CFC.sqrt T).adjoint (CFC.sqrt T x), x⟫_ℂ := by
          rw [adjoint_inner_left]
      _ = RCLike.re ⟪(CFC.sqrt T ∘L CFC.sqrt T) x, x⟫_ℂ := by
          rw [hadj, comp_apply]
      _ = RCLike.re ⟪T x, x⟫_ℂ := by rw [hsq_comp]
  have hTx : T x = CFC.sqrt T (CFC.sqrt T x) := by
    rw [← comp_apply, hsq_comp]
  calc ‖T x‖ ^ 2 = ‖CFC.sqrt T (CFC.sqrt T x)‖ ^ 2 := by rw [hTx]
    _ ≤ (‖CFC.sqrt T‖ * ‖CFC.sqrt T x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_opNorm _ _) 2
    _ = ‖CFC.sqrt T‖ ^ 2 * ‖CFC.sqrt T x‖ ^ 2 := mul_pow _ _ _
    _ = ‖T‖ * RCLike.re ⟪T x, x⟫_ℂ := by rw [hnorm_sq, hinner]

private lemma opNorm_le_of_isPositive_of_re_inner_le {A : H →L[ℂ] H} (hA : A.IsPositive)
    {r : ℝ} (hr : 0 ≤ r) (hbound : ∀ x : H, RCLike.re ⟪A x, x⟫_ℂ ≤ r * ‖x‖ ^ 2) :
    ‖A‖ ≤ r := by
  have hsqrt : ‖A‖ ≤ Real.sqrt (‖A‖ * r) := by
    refine ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg _) fun y ↦ ?_
    have hy1 := norm_apply_sq_le_opNorm_mul_re_inner hA y
    have hy2 := mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg A)
    have hsq : ‖A y‖ ^ 2 ≤ (Real.sqrt (‖A‖ * r) * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (norm_nonneg A) hr)]
      nlinarith
    nlinarith [norm_nonneg (A y), mul_nonneg (Real.sqrt_nonneg (‖A‖ * r)) (norm_nonneg y)]
  have hsq_norm : ‖A‖ ^ 2 ≤ ‖A‖ * r := by
    have h := pow_le_pow_left₀ (norm_nonneg A) hsqrt 2
    rwa [Real.sq_sqrt (mul_nonneg (norm_nonneg A) hr)] at h
  by_cases hA0 : ‖A‖ = 0
  · rw [hA0]; exact hr
  · have hApos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)
    nlinarith

/-- For any continuous biframe `(Ξ, Φ)` on a complex Hilbert space, its biframe operator
`biframeOperator ℂ μ Ξ Φ` is strictly positive (`IsStrictlyPositive`, hence positive and
invertible). -/
theorem IsContinuousBiframe.isStrictlyPositive_biframeOperator {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Ξ Φ : Ω → H} (h : IsContinuousBiframe ℂ μ Ξ Φ) :
    IsStrictlyPositive (biframeOperator ℂ μ Ξ Φ) := by
  have hb := h.hasBoundedBiframeForm
  rw [isContinuousBiframe_def] at h
  rcases h with ⟨_, _, C, D, hC, hD, hbound⟩
  set T := biframeOperator ℂ μ Ξ Φ
  have hinner_real : ∀ ξ : H, ∃ r : ℝ, ⟪T ξ, ξ⟫_ℂ = (r : ℂ) ∧
      C * ‖ξ‖ ^ 2 ≤ r ∧ r ≤ D * ‖ξ‖ ^ 2 := by
    intro ξ
    rcases hbound ξ with ⟨_, r, hr, hlow, hupp⟩
    refine ⟨r, ?_, hlow, hupp⟩
    rw [_root_.Papers.arxiv_2312_06905.inner_biframeOperator_apply hb, ← hr]
    rfl
  have hTpos : T.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def]
    refine ⟨fun x y ↦ ?_, fun ξ ↦ ?_⟩
    · have hadjT : T.adjoint = T := by
        refine ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
        rw [adjoint_inner_left, ← inner_conj_symm]
        have hpol_id : ∀ z : H, starRingEnd ℂ ⟪T z, z⟫_ℂ = ⟪T z, z⟫_ℂ := fun z ↦ by
          rcases hinner_real z with ⟨r, hr, _, _⟩
          rw [hr, Complex.conj_ofReal]
        have hlin : ∀ a b : H,
            (4 : ℂ) * ⟪T a, b⟫_ℂ =
              ⟪T (a + b), a + b⟫_ℂ - ⟪T (a - b), a - b⟫_ℂ -
              Complex.I * ⟪T (a + Complex.I • b), a + Complex.I • b⟫_ℂ +
              Complex.I * ⟪T (a - Complex.I • b), a - Complex.I • b⟫_ℂ := fun a b ↦ by
          simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
            inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            Complex.conj_I]
          ring_nf
          simp only [Complex.I_sq]
          ring
        have h4vu := congrArg (starRingEnd ℂ) (hlin v u)
        simp only [map_mul, map_add, map_sub, Complex.conj_I, Complex.conj_ofNat] at h4vu
        rw [← map_add T v u, ← map_sub T v u, ← map_add T v (Complex.I • u),
          ← map_sub T v (Complex.I • u), hpol_id (v + u), hpol_id (v - u),
          hpol_id (v + Complex.I • u), hpol_id (v - Complex.I • u)] at h4vu
        have h4 : (4 : ℂ) * starRingEnd ℂ ⟪T v, u⟫_ℂ = (4 : ℂ) * ⟪T u, v⟫_ℂ := by
          rw [h4vu, hlin u v]
          have heq1 : v + u = u + v := add_comm _ _
          have heq2 : v - u = -(u - v) := (neg_sub u v).symm
          have heq3 : v + Complex.I • u = Complex.I • (u - Complex.I • v) := by
            simp only [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
          have heq4 : v - Complex.I • u = (-Complex.I) • (u + Complex.I • v) := by
            simp only [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
              neg_smul, sub_eq_add_neg, add_comm]
          have hneg : ∀ z : H, ⟪T (-z), -z⟫_ℂ = ⟪T z, z⟫_ℂ := fun z ↦ by
            simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg]
          have hi1 : ⟪T (Complex.I • (u - Complex.I • v)), Complex.I • (u - Complex.I • v)⟫_ℂ =
              ⟪T (u - Complex.I • v), u - Complex.I • v⟫_ℂ := by
            simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_I]
            ring_nf; simp [Complex.I_sq]
          have hi2 :
              ⟪T ((-Complex.I) • (u + Complex.I • v)), (-Complex.I) • (u + Complex.I • v)⟫_ℂ =
              ⟪T (u + Complex.I • v), u + Complex.I • v⟫_ℂ := by
            simp only [map_smul, inner_smul_left, inner_smul_right, map_neg,
              Complex.conj_I, neg_neg]
            ring_nf; simp [Complex.I_sq]
          rw [heq1, heq2, hneg, heq3, hi1, heq4, hi2]
          ring
        exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4
      change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
      rw [← adjoint_inner_left, hadjT]
    · rcases hinner_real ξ with ⟨r, hr, hlow, _⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, hr]
      exact le_trans (by positivity) hlow
  by_cases hH : Subsingleton H
  · rw [IsStrictlyPositive.iff_of_unital, nonneg_iff_isPositive]
    exact ⟨hTpos, isUnit_of_subsingleton T⟩
  rw [not_subsingleton_iff_nontrivial] at hH
  have hCD_le : C ≤ D := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    rcases hinner_real x with ⟨r, _, hlow, hupp⟩
    have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    nlinarith
  let A : H →L[ℂ] H := 1 - ((D⁻¹ : ℝ) : ℂ) • T
  have hA_re : ∀ ξ : H, ∃ r : ℝ,
      RCLike.re ⟪A ξ, ξ⟫_ℂ = ‖ξ‖ ^ 2 - D⁻¹ * r ∧ C * ‖ξ‖ ^ 2 ≤ r ∧ r ≤ D * ‖ξ‖ ^ 2 := by
    intro ξ
    rcases hinner_real ξ with ⟨r, hr, hlow, hupp⟩
    refine ⟨r, ?_, hlow, hupp⟩
    have h1 : ⟪A ξ, ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ - ((D⁻¹ : ℝ) : ℂ) * ⟪T ξ, ξ⟫_ℂ := by
      simp [A, inner_sub_left, inner_smul_left]
    rw [h1, hr, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hApos : A.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def]
    refine ⟨fun x y ↦ ?_, fun ξ ↦ ?_⟩
    · have hadjA : A.adjoint = A := by
        rw [← star_eq_adjoint]
        simp only [A, star_sub, star_one, star_smul, Complex.star_def, Complex.conj_ofReal,
          star_eq_adjoint, hTpos.isSelfAdjoint.adjoint_eq]
      change ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ
      rw [← adjoint_inner_left, hadjA]
    · rcases hA_re ξ with ⟨r, hreq, _, hupp⟩
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, hreq]
      have h1 : D⁻¹ * r ≤ D⁻¹ * (D * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hupp (inv_nonneg.mpr hD.le)
      have h2 : D⁻¹ * (D * ‖ξ‖ ^ 2) = ‖ξ‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]
      linarith
  have hA_bound : ∀ ξ : H, RCLike.re ⟪A ξ, ξ⟫_ℂ ≤ ((D - C) / D) * ‖ξ‖ ^ 2 := by
    intro ξ
    rcases hA_re ξ with ⟨r, hreq, hlow, _⟩
    rw [hreq]
    have h1 : D⁻¹ * (C * ‖ξ‖ ^ 2) ≤ D⁻¹ * r :=
      mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hD.le)
    have h2 : ‖ξ‖ ^ 2 - D⁻¹ * (C * ‖ξ‖ ^ 2) = ((D - C) / D) * ‖ξ‖ ^ 2 := by
      field_simp
    linarith
  have hratio_nonneg : 0 ≤ (D - C) / D := div_nonneg (sub_nonneg.mpr hCD_le) hD.le
  have hratio_lt_one : (D - C) / D < 1 := by
    rw [div_lt_one hD]
    linarith
  have hAnorm : ‖(1 : H →L[ℂ] H) - ((D⁻¹ : ℝ) : ℂ) • T‖ < 1 :=
    lt_of_le_of_lt (opNorm_le_of_isPositive_of_re_inner_le hApos hratio_nonneg hA_bound)
      hratio_lt_one
  obtain ⟨u, hu⟩ := isUnit_of_norm_one_sub_lt_one hAnorm
  have hu_T : IsUnit T := by
    have hDu : ((D : ℝ) : ℂ) • (u : H →L[ℂ] H) = T := by
      rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hD.ne', Complex.ofReal_one, one_smul]
    refine ⟨⟨T, ((D⁻¹ : ℝ) : ℂ) • (u.inv : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
    · rw [← hDu, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hD.ne', Complex.ofReal_one, one_smul]
      exact u.mul_inv
    · rw [← hDu, mul_smul_comm, smul_mul_assoc, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hD.ne', Complex.ofReal_one, one_smul]
      exact u.inv_mul
  rw [IsStrictlyPositive.iff_of_unital, nonneg_iff_isPositive]
  exact ⟨hTpos, hu_T⟩

/-- Converse characterization (`Theorem 3.10` / `t8`): if `(Ξ, Φ)` are weakly measurable with a
bounded biframe form and strictly positive biframe operator `biframeOperator ℂ μ Ξ Φ`, then
`(Ξ, Φ)` is a continuous biframe. -/
theorem isContinuousBiframe_of_isStrictlyPositive_biframeOperator {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {Ξ Φ : Ω → H}
    (hmΞ : IsWeaklyMeasurable ℂ Ξ) (hmΦ : IsWeaklyMeasurable ℂ Φ)
    (hb : HasBoundedBiframeForm ℂ μ Ξ Φ)
    (hpos : IsStrictlyPositive (biframeOperator ℂ μ Ξ Φ)) :
    IsContinuousBiframe ℂ μ Ξ Φ := by
  set T := biframeOperator ℂ μ Ξ Φ
  have hTpos : T.IsPositive := nonneg_iff_isPositive.mp hpos.nonneg
  obtain ⟨u, hu⟩ := hpos.isUnit
  have hb' := hb
  rw [hasBoundedBiframeForm_def] at hb
  rcases hb with ⟨M, _, hMbound⟩
  let a : ℝ := (‖(u.inv : H →L[ℂ] H)‖ + 1)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (by positivity)
  let D : ℝ := ‖T‖ + 1
  have hD_pos : 0 < D := by positivity
  let C : ℝ := a ^ 2 / D
  have hC_pos : 0 < C := div_pos (sq_pos_of_pos ha_pos) hD_pos
  rw [isContinuousBiframe_def]
  refine ⟨hmΞ, hmΦ, C, D, hC_pos, hD_pos, fun ξ ↦ ?_⟩
  refine ⟨(hMbound ξ ξ).1, RCLike.re ⟪T ξ, ξ⟫_ℂ, ?_, ?_, ?_⟩
  · rw [← inner_biframeOperator_apply hb']
    have hself : starRingEnd ℂ ⟪T ξ, ξ⟫_ℂ = ⟪T ξ, ξ⟫_ℂ := by
      rw [inner_conj_symm]
      rw [← adjoint_inner_left, hTpos.isSelfAdjoint.adjoint_eq]
    exact RCLike.conj_eq_iff_re.mp hself
  · have hnorm_le : ‖ξ‖ ≤ (‖(u.inv : H →L[ℂ] H)‖ + 1) * ‖T ξ‖ := by
      have h1 : u.inv (T ξ) = ξ := by
        rw [← hu]
        exact DFunLike.congr_fun u.inv_mul ξ
      calc ‖ξ‖ = ‖u.inv (T ξ)‖ := by rw [h1]
        _ ≤ ‖(u.inv : H →L[ℂ] H)‖ * ‖T ξ‖ := le_opNorm _ _
        _ ≤ (‖(u.inv : H →L[ℂ] H)‖ + 1) * ‖T ξ‖ := by gcongr; linarith
    have ha_mul : a * ‖ξ‖ ≤ ‖T ξ‖ := by
      dsimp only [a]
      rw [inv_mul_le_iff₀ (by positivity)]
      exact hnorm_le
    have hsq1 : a ^ 2 * ‖ξ‖ ^ 2 ≤ ‖T ξ‖ ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) ha_mul 2
      simpa [mul_pow] using h
    have hre_nonneg : 0 ≤ RCLike.re ⟪T ξ, ξ⟫_ℂ := hTpos.2 ξ
    have hsq2 : ‖T ξ‖ ^ 2 ≤ D * RCLike.re ⟪T ξ, ξ⟫_ℂ := by
      have h1 := norm_apply_sq_le_opNorm_mul_re_inner hTpos ξ
      calc ‖T ξ‖ ^ 2 ≤ ‖T‖ * RCLike.re ⟪T ξ, ξ⟫_ℂ := h1
        _ ≤ (‖T‖ + 1) * RCLike.re ⟪T ξ, ξ⟫_ℂ := by gcongr; linarith
    dsimp only [C]
    rw [div_mul_eq_mul_div, div_le_iff₀ hD_pos]
    linarith
  · calc RCLike.re ⟪T ξ, ξ⟫_ℂ ≤ ‖⟪T ξ, ξ⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖T ξ‖ * ‖ξ‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖ξ‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
      _ = ‖T‖ * ‖ξ‖ ^ 2 := by ring
      _ ≤ D * ‖ξ‖ ^ 2 := by dsimp only [D]; gcongr; linarith

/-- **Musazadeh–Khandani operator factorization** (`Proposition 2.5` / `p1`):
for `𝒮₁, 𝒮₂ ∈ GL⁺(𝒳)` (`IsStrictlyPositive`) and real exponents `a, b, c, d` with
`c + d = 1` and `a + b = 1`, we have `𝒮₂ = U ∘L 𝒮₁ ∘L 𝒱.adjoint` if and only if there exist
`𝒯, 𝒲 : H →L[ℂ] H` such that `𝒯 ∘L 𝒲.adjoint = 1`, `𝒱 = CFC.rpow 𝒮₂ c ∘L 𝒲 ∘L CFC.rpow 𝒮₁ (-a)`,
and `U = CFC.rpow 𝒮₂ d ∘L 𝒯 ∘L CFC.rpow 𝒮₁ (-b)`. -/
theorem musazadeh_factorization_iff {S₁ S₂ U V : H →L[ℂ] H}
    (hS₁ : IsStrictlyPositive S₁) (hS₂ : IsStrictlyPositive S₂)
    {a b c d : ℝ} (hcd : c + d = 1) (hab : a + b = 1) :
    S₂ = U ∘L S₁ ∘L V.adjoint ↔
      ∃ T W : H →L[ℂ] H,
        T ∘L W.adjoint = 1 ∧
        V = CFC.rpow S₂ c ∘L W ∘L CFC.rpow S₁ (-a) ∧
        U = CFC.rpow S₂ d ∘L T ∘L CFC.rpow S₁ (-b) := by
  have hS₁0 : 0 ≤ S₁ := hS₁.nonneg
  have hS₂0 : 0 ≤ S₂ := hS₂.nonneg
  constructor
  · intro h_eq
    refine ⟨CFC.rpow S₂ (-d) ∘L U ∘L CFC.rpow S₁ b,
      CFC.rpow S₂ (-c) ∘L V ∘L CFC.rpow S₁ a, ?_, ?_, ?_⟩
    · rw [adjoint_comp, adjoint_comp, cfc_rpow_adjoint, cfc_rpow_adjoint]
      have hmid : CFC.rpow S₁ b ∘L CFC.rpow S₁ a = S₁ := by
        rw [cfc_rpow_comp S₁ hS₁, add_comm, hab, cfc_rpow_one_eq S₁ hS₁0]
      calc (CFC.rpow S₂ (-d) ∘L U ∘L CFC.rpow S₁ b) ∘L
              (CFC.rpow S₁ a ∘L (V.adjoint ∘L CFC.rpow S₂ (-c)))
          = CFC.rpow S₂ (-d) ∘L (U ∘L (CFC.rpow S₁ b ∘L CFC.rpow S₁ a) ∘L V.adjoint) ∘L
              CFC.rpow S₂ (-c) := by simp only [comp_assoc]
        _ = CFC.rpow S₂ (-d) ∘L (U ∘L S₁ ∘L V.adjoint) ∘L CFC.rpow S₂ (-c) := by rw [hmid]
        _ = CFC.rpow S₂ (-d) ∘L S₂ ∘L CFC.rpow S₂ (-c) := by rw [← h_eq]
        _ = CFC.rpow S₂ (-d) ∘L (CFC.rpow S₂ 1 ∘L CFC.rpow S₂ (-c)) := by
              rw [cfc_rpow_one_eq S₂ hS₂0]
        _ = CFC.rpow S₂ (-d + (1 + -c)) := by
              rw [cfc_rpow_comp S₂ hS₂, cfc_rpow_comp S₂ hS₂]
        _ = CFC.rpow S₂ 0 := by congr 1; linarith
        _ = 1 := cfc_rpow_zero_eq S₂ hS₂0
    · calc V = 1 * V * 1 := by simp
        _ = (CFC.rpow S₂ c ∘L CFC.rpow S₂ (-c)) ∘L V ∘L
              (CFC.rpow S₁ a ∘L CFC.rpow S₁ (-a)) := by
              rw [cfc_rpow_comp S₂ hS₂, add_neg_cancel, cfc_rpow_zero_eq S₂ hS₂0,
                cfc_rpow_comp S₁ hS₁, add_neg_cancel, cfc_rpow_zero_eq S₁ hS₁0]; rfl
        _ = CFC.rpow S₂ c ∘L (CFC.rpow S₂ (-c) ∘L V ∘L CFC.rpow S₁ a) ∘L CFC.rpow S₁ (-a) := by
              simp only [comp_assoc]
    · calc U = 1 * U * 1 := by simp
        _ = (CFC.rpow S₂ d ∘L CFC.rpow S₂ (-d)) ∘L U ∘L
              (CFC.rpow S₁ b ∘L CFC.rpow S₁ (-b)) := by
              rw [cfc_rpow_comp S₂ hS₂, add_neg_cancel, cfc_rpow_zero_eq S₂ hS₂0,
                cfc_rpow_comp S₁ hS₁, add_neg_cancel, cfc_rpow_zero_eq S₁ hS₁0]; rfl
        _ = CFC.rpow S₂ d ∘L (CFC.rpow S₂ (-d) ∘L U ∘L CFC.rpow S₁ b) ∘L CFC.rpow S₁ (-b) := by
              simp only [comp_assoc]
  · rintro ⟨T, W, hTW, hV, hU⟩
    subst hV hU
    rw [adjoint_comp, adjoint_comp, cfc_rpow_adjoint, cfc_rpow_adjoint]
    have hS₁_mid : CFC.rpow S₁ (-b) ∘L S₁ ∘L CFC.rpow S₁ (-a) = 1 := by
      calc CFC.rpow S₁ (-b) ∘L S₁ ∘L CFC.rpow S₁ (-a)
          = CFC.rpow S₁ (-b) ∘L (CFC.rpow S₁ 1 ∘L CFC.rpow S₁ (-a)) := by
              rw [cfc_rpow_one_eq S₁ hS₁0]
        _ = CFC.rpow S₁ (-b + (1 + -a)) := by
              rw [cfc_rpow_comp S₁ hS₁, cfc_rpow_comp S₁ hS₁]
        _ = CFC.rpow S₁ 0 := by congr 1; linarith
        _ = 1 := cfc_rpow_zero_eq S₁ hS₁0
    have h1W : T ∘L 1 ∘L W.adjoint = 1 := by
      have h1 : (1 : H →L[ℂ] H) ∘L W.adjoint = W.adjoint := one_mul _
      rw [h1]
      exact hTW
    calc S₂ = CFC.rpow S₂ 1 := (cfc_rpow_one_eq S₂ hS₂0).symm
      _ = CFC.rpow S₂ (d + c) := by rw [add_comm, hcd]
      _ = CFC.rpow S₂ d ∘L CFC.rpow S₂ c := (cfc_rpow_comp S₂ hS₂ d c).symm
      _ = CFC.rpow S₂ d ∘L (1 ∘L CFC.rpow S₂ c) := by
            rw [show (1 : H →L[ℂ] H) ∘L CFC.rpow S₂ c = CFC.rpow S₂ c from one_mul _]
      _ = CFC.rpow S₂ d ∘L ((T ∘L 1 ∘L W.adjoint) ∘L CFC.rpow S₂ c) := by rw [h1W]
      _ = CFC.rpow S₂ d ∘L ((T ∘L (CFC.rpow S₁ (-b) ∘L S₁ ∘L CFC.rpow S₁ (-a)) ∘L W.adjoint) ∘L
            CFC.rpow S₂ c) := by rw [hS₁_mid]
      _ = (CFC.rpow S₂ d ∘L T ∘L CFC.rpow S₁ (-b)) ∘L S₁ ∘L
            (CFC.rpow S₁ (-a) ∘L (W.adjoint ∘L CFC.rpow S₂ c)) := by
            simp only [comp_assoc]

end OperatorTheory

end Papers.arxiv_2312_06905
