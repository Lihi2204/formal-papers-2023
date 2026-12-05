module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Afraz, Ramatollah Lashkaripour,
   Mojtaba Bakherad, "Further norm and numerical radius inequalities for sum of Hilbert space
   operators", arXiv:2301.10029, https://arxiv.org/abs/2301.10029. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.KatoInequality
public import PaperLib.Analysis.PositiveOperator.Basic
public import PaperLib.Analysis.PositiveOperator.Cordes
public import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Operator-Matrix, Functional-Calculus, and Normal-Sum Preliminaries

Foundational lemmas supporting the formalization of Afraz, Lashkaripour, and Bakherad
(`arXiv:2301.10029`): block-operator norm domination by `2 × 2` entrywise norm matrices,
the exact `L²` operator norm of symmetric nonnegative `2 × 2` real matrices, the trace-like
real-part bound `‖S ∘L T‖ ≤ ‖ℜ(T ∘L S)‖` when `S ∘L T` is self-adjoint, Horn's normal-sum
modulus inequality, diagonal `blockOp` functional calculus and numerical radius, and scalar
infimum identities on `(0, ∞)`.

## Main declarations

* `Papers.«arxiv-2301.10029».blockOp_opNorm_le_matrixNorm`:
  `‖[[S, T], [X, Y]]‖ ≤ ‖[[‖S‖, ‖T‖], [‖X‖, ‖Y‖]]‖`.
* `Papers.«arxiv-2301.10029».symmTwoByTwoMatrix_l2_opNorm`: exact `L²` operator norm of a
  symmetric nonnegative `2 × 2` real matrix.
* `Papers.«arxiv-2301.10029».norm_comp_le_norm_realPart_comp_swap`:
  `IsSelfAdjoint (S ∘L T) → ‖S ∘L T‖ ≤ ‖(ℜ (T ∘L S) : H →L[ℂ] H)‖`.
* `Papers.«arxiv-2301.10029».norm_add_le_norm_modulus_add`: Horn's normal-sum inequality
  `‖S + T‖ ≤ ‖S.modulus + T.modulus‖`.
* `Papers.«arxiv-2301.10029».isStarNormal_numericalRadius_eq_opNorm`: `S.numericalRadius = ‖S‖`
  for normal `S`.
* `isSelfAdjoint_blockOp_offDiag_adjoint`,
  `Papers.«arxiv-2301.10029».cfc_blockOp_diag`,
  `Papers.«arxiv-2301.10029».modulus_blockOp_offDiag_adjoint`,
  `Papers.«arxiv-2301.10029».norm_blockOp_diag`,
  `Papers.«arxiv-2301.10029».numericalRadius_blockOp_diag`: Hermitian dilation self-adjointness,
  block-operator functional calculus, modulus of Hermitian dilations, and diagonal block
  norms/numerical radii.
* `Papers.«arxiv-2301.10029».sInf_inv_mul_add_mul_Ioi`,
  `Papers.«arxiv-2301.10029».sInf_sqrt_sq_add_sq_Ioi`: infimum identities on `Set.Ioi 0`.

## Source correspondence

* Section 2 of `arXiv:2301.10029`: Lemmas 2.1 and 2.2, Horn's inequality (Eq. (3)), and
  block-dilation functional calculus used in Theorem 2.8 and Theorem 3.1.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace ComplexStarModule Matrix.Norms.L2Operator

namespace Papers.arxiv_2301_10029

section MatrixAndBlockNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator norm of a `2 × 2` block operator `blockOp S T X Y` is bounded above by the `L²`
operator norm of the `2 × 2` real matrix of entrywise operator norms. -/
theorem blockOp_opNorm_le_matrixNorm (S T X Y : H →L[ℂ] H) :
    ‖ContinuousLinearMap.blockOp S T X Y‖ ≤
      ‖Matrix.of (α := ℝ) fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => ‖S‖
        | 0, 1 => ‖T‖
        | 1, 0 => ‖X‖
        | 1, 1 => ‖Y‖‖ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ‖S‖
    | 0, 1 => ‖T‖
    | 1, 0 => ‖X‖
    | 1, 1 => ‖Y‖
  have hM00 : M 0 0 = ‖S‖ := rfl
  have hM01 : M 0 1 = ‖T‖ := rfl
  have hM10 : M 1 0 = ‖X‖ := rfl
  have hM11 : M 1 1 = ‖Y‖ := rfl
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  let v : EuclideanSpace ℝ (Fin 2) := !₂[‖z.fst‖, ‖z.snd‖]
  have hv0 : v.ofLp 0 = ‖z.fst‖ := rfl
  have hv1 : v.ofLp 1 = ‖z.snd‖ := rfl
  have hv_norm : ‖v‖ = ‖z‖ := by
    refine (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg z)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, WithLp.prod_norm_sq_eq_of_L2]
    simp [hv0, hv1]
  have hMv0 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v).ofLp 0 =
      ‖S‖ * ‖z.fst‖ + ‖T‖ * ‖z.snd‖ := by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [hM00, hM01, hv0, hv1]
  have hMv1 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v).ofLp 1 =
      ‖X‖ * ‖z.fst‖ + ‖Y‖ * ‖z.snd‖ := by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [hM10, hM11, hv0, hv1]
  have hfst : ‖(ContinuousLinearMap.blockOp S T X Y z).fst‖ ≤
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v).ofLp 0 := by
    rw [hMv0, ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst]
    exact (norm_add_le _ _).trans (add_le_add (S.le_opNorm _) (T.le_opNorm _))
  have hsnd : ‖(ContinuousLinearMap.blockOp S T X Y z).snd‖ ≤
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v).ofLp 1 := by
    rw [hMv1, ContinuousLinearMap.blockOp_apply, WithLp.toLp_snd]
    exact (norm_add_le _ _).trans (add_le_add (X.le_opNorm _) (Y.le_opNorm _))
  have hsq : ‖ContinuousLinearMap.blockOp S T X Y z‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : 0 ≤ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v).ofLp 0 := by
      rw [hMv0]; positivity
    have h1 : 0 ≤ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v).ofLp 1 := by
      rw [hMv1]; positivity
    simp only [Real.norm_eq_abs, sq_abs]
    exact add_le_add
      (sq_le_sq' (by linarith [norm_nonneg (ContinuousLinearMap.blockOp S T X Y z).fst]) hfst)
      (sq_le_sq' (by linarith [norm_nonneg (ContinuousLinearMap.blockOp S T X Y z).snd]) hsnd)
  have hnorm_le : ‖ContinuousLinearMap.blockOp S T X Y z‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact hnorm_le.trans <|
    by simpa [hv_norm] using (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M).le_opNorm v

/-- The `L²` operator norm of the symmetric nonnegative `2 × 2` real matrix `[[a, c], [c, b]]`
equals `(1 / 2) * (a + b + √((a - b) ^ 2 + 4 * c ^ 2))`. -/
theorem symmTwoByTwoMatrix_l2_opNorm {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ‖Matrix.of (α := ℝ) fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => a
        | 0, 1 => c
        | 1, 0 => c
        | 1, 1 => b‖ =
      (1 / 2 : ℝ) * (a + b + √((a - b) ^ 2 + 4 * c ^ 2)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => c
    | 1, 0 => c
    | 1, 1 => b
  have hM00 : M 0 0 = a := rfl
  have hM01 : M 0 1 = c := rfl
  have hM10 : M 1 0 = c := rfl
  have hM11 : M 1 1 = b := rfl
  set Λ : ℝ := (1 / 2 : ℝ) * (a + b + √((a - b) ^ 2 + 4 * c ^ 2))
  have hdisc : 0 ≤ (a - b) ^ 2 + 4 * c ^ 2 := by positivity
  have hΛ_nn : 0 ≤ Λ := by positivity
  have hsqrt_ge : |a - b| ≤ √((a - b) ^ 2 + 4 * c ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have hΛ_ge_a : a ≤ Λ := by
    have hab : a - b ≤ √((a - b) ^ 2 + 4 * c ^ 2) := (le_abs_self _).trans hsqrt_ge
    dsimp only [Λ]; linarith
  have hΛ_ge_b : b ≤ Λ := by
    have hba : b - a ≤ √((a - b) ^ 2 + 4 * c ^ 2) :=
      (neg_sub a b ▸ neg_le_abs (a - b)).trans hsqrt_ge
    dsimp only [Λ]; linarith
  have hprod : (Λ - a) * (Λ - b) = c ^ 2 := by
    have hsq : (2 * Λ - a - b) ^ 2 = (a - b) ^ 2 + 4 * c ^ 2 := by
      have h2 : 2 * Λ - a - b = √((a - b) ^ 2 + 4 * c ^ 2) := by dsimp only [Λ]; ring
      rw [h2, Real.sq_sqrt hdisc]
    linarith
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hΛ_nn fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hΛ_nn (norm_nonneg v))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    have hv0 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v).ofLp 0 =
        a * v.ofLp 0 + c * v.ofLp 1 := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [hM00, hM01]
    have hv1 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v).ofLp 1 =
        c * v.ofLp 0 + b * v.ofLp 1 := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [hM10, hM11]
    rw [hv0, hv1]
    simp only [Real.norm_eq_abs, sq_abs]
    have hΛ1 : Λ ^ 2 - (a ^ 2 + c ^ 2) = (a + b) * (Λ - a) := by nlinarith
    have hΛ2 : Λ ^ 2 - (b ^ 2 + c ^ 2) = (a + b) * (Λ - b) := by nlinarith
    set u₀ := v.ofLp 0
    set u₁ := v.ofLp 1
    have hdiff_id : Λ ^ 2 * (u₀ ^ 2 + u₁ ^ 2) - ((a * u₀ + c * u₁) ^ 2 + (c * u₀ + b * u₁) ^ 2) =
        (a + b) * ((Λ - a) * u₀ ^ 2 - 2 * c * u₀ * u₁ + (Λ - b) * u₁ ^ 2) := by
      calc Λ ^ 2 * (u₀ ^ 2 + u₁ ^ 2) - ((a * u₀ + c * u₁) ^ 2 + (c * u₀ + b * u₁) ^ 2)
          = (Λ ^ 2 - (a ^ 2 + c ^ 2)) * u₀ ^ 2 - 2 * c * (a + b) * u₀ * u₁ +
              (Λ ^ 2 - (b ^ 2 + c ^ 2)) * u₁ ^ 2 := by ring
        _ = (a + b) * ((Λ - a) * u₀ ^ 2 - 2 * c * u₀ * u₁ + (Λ - b) * u₁ ^ 2) := by
              rw [hΛ1, hΛ2]; ring
    have hquad_nn : 0 ≤ (Λ - a) * u₀ ^ 2 - 2 * c * u₀ * u₁ + (Λ - b) * u₁ ^ 2 := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr hΛ_ge_a) with hzero | hpos
      · have hc0 : c = 0 := sq_eq_zero_iff.mp (by rw [← hprod, ← hzero, zero_mul])
        rw [← hzero, hc0]
        nlinarith [sub_nonneg.mpr hΛ_ge_b, sq_nonneg u₁]
      · refine nonneg_of_mul_nonneg_left ?_ hpos
        have hid : (Λ - a) * ((Λ - a) * u₀ ^ 2 - 2 * c * u₀ * u₁ + (Λ - b) * u₁ ^ 2) =
            ((Λ - a) * u₀ - c * u₁) ^ 2 := by
          calc (Λ - a) * ((Λ - a) * u₀ ^ 2 - 2 * c * u₀ * u₁ + (Λ - b) * u₁ ^ 2)
              = ((Λ - a) * u₀) ^ 2 - 2 * ((Λ - a) * u₀) * (c * u₁) +
                  ((Λ - a) * (Λ - b)) * u₁ ^ 2 := by ring
            _ = ((Λ - a) * u₀ - c * u₁) ^ 2 := by rw [hprod]; ring
        rw [mul_comm, hid]
        exact sq_nonneg _
    have hmul_nn : 0 ≤ (a + b) * ((Λ - a) * u₀ ^ 2 - 2 * c * u₀ * u₁ + (Λ - b) * u₁ ^ 2) :=
      mul_nonneg (add_nonneg ha hb) hquad_nn
    linarith
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have hΛ_max : Λ = max a b := by
        dsimp only [Λ]
        rw [show (4 : ℝ) * 0 ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs]
        rcases le_total a b with hab | hba
        · rw [abs_of_nonpos (sub_nonpos.mpr hab), max_eq_right hab]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr hba), max_eq_left hba]; ring
      rw [hΛ_max]
      refine max_le ?_ ?_
      · let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
        have he₀0 : e₀.ofLp 0 = 1 := rfl
        have he₀1 : e₀.ofLp 1 = 0 := rfl
        have h0 := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M).le_opNorm e₀
        have hm0 : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M e₀‖ = a := by
          refine (sq_eq_sq₀ (norm_nonneg _) ha).mp ?_
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Fin.isValue, hM00, hM01, hM10, hM11, he₀0, he₀1, mul_one, mul_zero, add_zero,
            Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        have hn0 : ‖e₀‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [he₀0, he₀1]
        simpa [hm0, hn0] using h0
      · let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
        have he₁0 : e₁.ofLp 0 = 0 := rfl
        have he₁1 : e₁.ofLp 1 = 1 := rfl
        have h1 := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M).le_opNorm e₁
        have hm1 : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M e₁‖ = b := by
          refine (sq_eq_sq₀ (norm_nonneg _) hb).mp ?_
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Fin.isValue, hM00, hM01, hM10, hM11, he₁0, he₁1, mul_one, mul_zero, add_zero, zero_add,
            Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        have hn1 : ‖e₁‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [he₁0, he₁1]
        simpa [hm1, hn1] using h1
    · let v : EuclideanSpace ℝ (Fin 2) := !₂[c, Λ - a]
      have hv0 : v.ofLp 0 = c := rfl
      have hv1 : v.ofLp 1 = Λ - a := rfl
      have hv_ne : v ≠ 0 := fun hv ↦ by
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hv
        rw [hv0] at h0
        simp only [PiLp.zero_apply] at h0
        linarith
      have hMv : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v = Λ • v := by
        ext i; fin_cases i
        · rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          change M 0 0 * c + M 0 1 * (Λ - a) = Λ * c
          rw [hM00, hM01]; ring
        · rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          change M 1 0 * c + M 1 1 * (Λ - a) = Λ * (Λ - a)
          rw [hM10, hM11]; nlinarith [hprod]
      have hle := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M).le_opNorm v
      rw [hMv, norm_smul, Real.norm_of_nonneg hΛ_nn] at hle
      exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv_ne)

end MatrixAndBlockNorm

section OperatorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `S ∘L T` is self-adjoint, then `‖S ∘L T‖ ≤ ‖(ℜ (T ∘L S) : H →L[ℂ] H)‖`. -/
theorem norm_comp_le_norm_realPart_comp_swap {S T : H →L[ℂ] H} (hST : IsSelfAdjoint (S ∘L T)) :
    ‖S ∘L T‖ ≤ ‖(ℜ (T ∘L S) : H →L[ℂ] H)‖ := by
  by_cases hH : Subsingleton H
  · simp [Subsingleton.elim (S ∘L T) 0]
  have hre_inner : ∀ x : H,
      (⟪x, (T ∘L S) x⟫_ℂ).re = RCLike.re ⟪x, (ℜ (T ∘L S) : H →L[ℂ] H) x⟫_ℂ := fun x ↦ by
    rw [realPart_apply_coe, smul_apply, ← Complex.coe_smul, inner_smul_right,
      ContinuousLinearMap.star_eq_adjoint, add_apply, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm ((T ∘L S) x) x,
      Complex.add_conj ⟪x, (T ∘L S) x⟫_ℂ, RCLike.re_to_complex]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hle_re : ∀ z ∈ (T ∘L S).numericalRange, |z.re| ≤ ‖(ℜ (T ∘L S) : H →L[ℂ] H)‖ := by
    rintro z hz
    obtain ⟨x, hx, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
    rw [hre_inner x]
    calc |RCLike.re ⟪x, (ℜ (T ∘L S) : H →L[ℂ] H) x⟫_ℂ|
        ≤ ‖⟪x, (ℜ (T ∘L S) : H →L[ℂ] H) x⟫_ℂ‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖x‖ * ‖(ℜ (T ∘L S) : H →L[ℂ] H) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖(ℜ (T ∘L S) : H →L[ℂ] H)‖ * ‖x‖) :=
          by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖(ℜ (T ∘L S) : H →L[ℂ] H)‖ := by simp [hx]
  have hle_clos : ∀ μ ∈ closure (T ∘L S).numericalRange,
      |μ.re| ≤ ‖(ℜ (T ∘L S) : H →L[ℂ] H)‖ :=
    closure_minimal (fun z hz ↦ hle_re z hz)
      (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const)
  have hspec_C : (spectralRadius ℂ (S ∘L T)).toReal = ‖S ∘L T‖ := by
    rw [ContinuousLinearMap.spectralRadius_eq_nnNorm (𝕜 := ℂ) (S ∘L T) hST, ENNReal.coe_toReal,
      coe_nnNorm]
  rw [← hspec_C, spectralRadius_eq_of_unital]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (iSup₂_le fun μ hμ ↦ ?_)
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  · have hμ_TS : μ ∈ spectrum ℂ (T ∘L S) := by
      rw [← ContinuousLinearMap.mul_def] at hμ ⊢
      exact ((spectrum.nonzero_mul_comm (𝕜 := ℂ) S T).subset ⟨hμ, hμ0⟩).1
    have hμ_im : μ.im = 0 := hST.im_eq_zero_of_mem_spectrum hμ
    have hnorm_eq : ‖μ‖ = |μ.re| := by
      rw [← Complex.re_add_im μ, hμ_im, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.norm_real, Real.norm_eq_abs]
      simp
    have hle : ‖μ‖ ≤ ‖(ℜ (T ∘L S) : H →L[ℂ] H)‖ :=
      hnorm_eq.symm ▸ hle_clos μ ((T ∘L S).spectrum_subset_closure_numericalRange hμ_TS)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal hle

/-- **Horn's normal-sum inequality**: for normal bounded operators `S, T : H →L[ℂ] H`,
`‖S + T‖ ≤ ‖S.modulus + T.modulus‖`. -/
theorem norm_add_le_norm_modulus_add (S T : H →L[ℂ] H) [IsStarNormal S] [IsStarNormal T] :
    ‖S + T‖ ≤ ‖S.modulus + T.modulus‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  by_cases hy : (S + T) y = 0
  · rw [hy, norm_zero]; positivity
  set x : H := (S + T) y
  have hSx : ‖⟪x, S y⟫_ℂ‖ ≤
      ‖(S.modulus ^ (1 / 2 : ℝ)) y‖ * ‖(S.modulus ^ (1 / 2 : ℝ)) x‖ := by
    have hk := ContinuousLinearMap.norm_inner_le_norm_rpow_modulus_mul S
      (t := (1 / 2 : ℝ)) (by norm_num) y x
    rw [IsStarNormal.modulus_adjoint_eq, show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
      norm_inner_symm] at hk
    exact hk
  have hTx : ‖⟪x, T y⟫_ℂ‖ ≤
      ‖(T.modulus ^ (1 / 2 : ℝ)) y‖ * ‖(T.modulus ^ (1 / 2 : ℝ)) x‖ := by
    have hk := ContinuousLinearMap.norm_inner_le_norm_rpow_modulus_mul T
      (t := (1 / 2 : ℝ)) (by norm_num) y x
    rw [IsStarNormal.modulus_adjoint_eq, show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
      norm_inner_symm] at hk
    exact hk
  have hy_sum : ‖(S.modulus ^ (1 / 2 : ℝ)) y‖ ^ 2 + ‖(T.modulus ^ (1 / 2 : ℝ)) y‖ ^ 2 =
      RCLike.re ⟪(S.modulus + T.modulus) y, y⟫_ℂ := by
    rw [ContinuousLinearMap.norm_rpow_apply_sq S.modulus_nonneg (by norm_num),
      ContinuousLinearMap.norm_rpow_apply_sq T.modulus_nonneg (by norm_num),
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, CFC.rpow_one _ S.modulus_nonneg,
      CFC.rpow_one _ T.modulus_nonneg, add_apply, inner_add_left, map_add]
  have hx_sum : ‖(S.modulus ^ (1 / 2 : ℝ)) x‖ ^ 2 + ‖(T.modulus ^ (1 / 2 : ℝ)) x‖ ^ 2 =
      RCLike.re ⟪(S.modulus + T.modulus) x, x⟫_ℂ := by
    rw [ContinuousLinearMap.norm_rpow_apply_sq S.modulus_nonneg (by norm_num),
      ContinuousLinearMap.norm_rpow_apply_sq T.modulus_nonneg (by norm_num),
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, CFC.rpow_one _ S.modulus_nonneg,
      CFC.rpow_one _ T.modulus_nonneg, add_apply, inner_add_left, map_add]
  have hM : ∀ z : H, RCLike.re ⟪(S.modulus + T.modulus) z, z⟫_ℂ ≤
      ‖S.modulus + T.modulus‖ * ‖z‖ ^ 2 := fun z ↦ by
    calc RCLike.re ⟪(S.modulus + T.modulus) z, z⟫_ℂ
        ≤ ‖⟪(S.modulus + T.modulus) z, z⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖(S.modulus + T.modulus) z‖ * ‖z‖ := norm_inner_le_norm _ _
      _ ≤ (‖S.modulus + T.modulus‖ * ‖z‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right ((S.modulus + T.modulus).le_opNorm z) (norm_nonneg z)
      _ = ‖S.modulus + T.modulus‖ * ‖z‖ ^ 2 := by ring
  have hcs : (‖(S.modulus ^ (1 / 2 : ℝ)) y‖ * ‖(S.modulus ^ (1 / 2 : ℝ)) x‖ +
      ‖(T.modulus ^ (1 / 2 : ℝ)) y‖ * ‖(T.modulus ^ (1 / 2 : ℝ)) x‖) ^ 2 ≤
      (‖(S.modulus ^ (1 / 2 : ℝ)) y‖ ^ 2 + ‖(T.modulus ^ (1 / 2 : ℝ)) y‖ ^ 2) *
      (‖(S.modulus ^ (1 / 2 : ℝ)) x‖ ^ 2 + ‖(T.modulus ^ (1 / 2 : ℝ)) x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖(S.modulus ^ (1 / 2 : ℝ)) y‖ * ‖(T.modulus ^ (1 / 2 : ℝ)) x‖ -
      ‖(T.modulus ^ (1 / 2 : ℝ)) y‖ * ‖(S.modulus ^ (1 / 2 : ℝ)) x‖)]
  have hnorm_sq : ‖x‖ ^ 4 ≤ (‖S.modulus + T.modulus‖ * ‖y‖ * ‖x‖) ^ 2 := by
    have hxx : ‖x‖ ^ 2 ≤ ‖⟪x, S y⟫_ℂ‖ + ‖⟪x, T y⟫_ℂ‖ := by
      calc ‖x‖ ^ 2 = RCLike.re ⟪x, x⟫_ℂ := (inner_self_eq_norm_sq x).symm
        _ ≤ ‖⟪x, x⟫_ℂ‖ := RCLike.re_le_norm _
        _ = ‖⟪x, S y + T y⟫_ℂ‖ := rfl
        _ ≤ ‖⟪x, S y⟫_ℂ‖ + ‖⟪x, T y⟫_ℂ‖ := by rw [inner_add_right]; exact norm_add_le _ _
    have hxy_le : ‖x‖ ^ 2 ≤
        ‖(S.modulus ^ (1 / 2 : ℝ)) y‖ * ‖(S.modulus ^ (1 / 2 : ℝ)) x‖ +
        ‖(T.modulus ^ (1 / 2 : ℝ)) y‖ * ‖(T.modulus ^ (1 / 2 : ℝ)) x‖ :=
      hxx.trans (add_le_add hSx hTx)
    have hsq2 : (‖x‖ ^ 2) ^ 2 ≤
        (‖(S.modulus ^ (1 / 2 : ℝ)) y‖ ^ 2 + ‖(T.modulus ^ (1 / 2 : ℝ)) y‖ ^ 2) *
        (‖(S.modulus ^ (1 / 2 : ℝ)) x‖ ^ 2 + ‖(T.modulus ^ (1 / 2 : ℝ)) x‖ ^ 2) :=
      (pow_le_pow_left₀ (sq_nonneg _) hxy_le 2).trans hcs
    rw [hy_sum, hx_sum] at hsq2
    have hprod : RCLike.re ⟪(S.modulus + T.modulus) y, y⟫_ℂ *
        RCLike.re ⟪(S.modulus + T.modulus) x, x⟫_ℂ ≤
        (‖S.modulus + T.modulus‖ * ‖y‖ ^ 2) * (‖S.modulus + T.modulus‖ * ‖x‖ ^ 2) :=
      mul_le_mul (hM y) (hM x) (by rw [← hx_sum]; positivity) (by positivity)
    linarith [show (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 4 by ring,
      show (‖S.modulus + T.modulus‖ * ‖y‖ ^ 2) * (‖S.modulus + T.modulus‖ * ‖x‖ ^ 2) =
        (‖S.modulus + T.modulus‖ * ‖y‖ * ‖x‖) ^ 2 by ring]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hy
  have hle2 : ‖x‖ ^ 2 ≤ ‖S.modulus + T.modulus‖ * ‖y‖ * ‖x‖ := by
    refine (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp ?_
    simpa only [show (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 4 by ring] using hnorm_sq
  nlinarith

/-- For every normal bounded operator `S : H →L[ℂ] H`, `S.numericalRadius = ‖S‖`. -/
theorem isStarNormal_numericalRadius_eq_opNorm (S : H →L[ℂ] H) [IsStarNormal S] :
    S.numericalRadius = ‖S‖ := by
  refine le_antisymm S.numericalRadius_le_opNorm ?_
  have hspec : (spectralRadius ℂ S).toReal = ‖S‖ := by
    rw [IsStarNormal.spectralRadius_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]
  exact hspec ▸ S.toReal_spectralRadius_le_numericalRadius

end OperatorBounds

section BlockDilationAndCFC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hermitian dilation `blockOp 0 S (S†) 0` is self-adjoint. -/
theorem isSelfAdjoint_blockOp_offDiag_adjoint (S : H →L[ℂ] H) :
    IsSelfAdjoint (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (S†) 0) :=
  ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr
    ⟨IsSelfAdjoint.zero _, IsSelfAdjoint.zero _, (ContinuousLinearMap.adjoint_adjoint S).symm⟩

/-- The operator norm of `blockOp 0 S (S†) 0` equals `‖S‖`. -/
theorem norm_blockOp_offDiag_adjoint (S : H →L[ℂ] H) :
    ‖ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (S†) 0‖ = ‖S‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun z ↦ ?_
    have hsq : ‖ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (S†) 0 z‖ ^ 2 ≤ (‖S‖ * ‖z‖) ^ 2 := by
      rw [ContinuousLinearMap.blockOp_apply, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, zero_add, add_zero]
      rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      have h1 : ‖S z.snd‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖z.snd‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) 2
      have h2 : ‖(S†) z.fst‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖z.fst‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [LinearIsometryEquiv.norm_map] using (S†).le_opNorm z.fst) 2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · have h := ContinuousLinearMap.opNorm_blockEntry12_le
      (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (S†) 0)
    rwa [ContinuousLinearMap.blockEntry12_blockOp] at h

/-- The modulus of the Hermitian dilation `blockOp 0 S (S†) 0` is `blockOp |S†| 0 0 |S|`. -/
theorem modulus_blockOp_offDiag_adjoint (S : H →L[ℂ] H) :
    (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (S†) 0).modulus =
      ContinuousLinearMap.blockOp (S†).modulus 0 0 S.modulus := by
  refine (ContinuousLinearMap.eq_modulus_iff.mpr ⟨?_, ?_⟩).symm
  · rw [ContinuousLinearMap.isPositive_def']
    refine ⟨ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr
      ⟨(S†).isSelfAdjoint_modulus, S.isSelfAdjoint_modulus, by simp⟩, fun z ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm,
      ContinuousLinearMap.inner_blockOp_apply]
    simp only [zero_apply, inner_zero_right, add_zero, map_add]
    have h1 := (S†).isPositive_modulus.re_inner_nonneg_right z.fst
    have h2 := S.isPositive_modulus.re_inner_nonneg_right z.snd
    linarith
  · rw [ContinuousLinearMap.blockOp_comp_blockOp,
      (isSelfAdjoint_blockOp_offDiag_adjoint S).adjoint_eq,
      ContinuousLinearMap.blockOp_comp_blockOp]
    simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero, zero_add,
      ContinuousLinearMap.modulus_comp_modulus, ContinuousLinearMap.adjoint_adjoint]

omit [CompleteSpace H] in
/-- The real spectrum of a diagonal block operator `blockOp A 0 0 B` is the union of the real
spectra of `A` and `B`. -/
theorem spectrum_blockOp_diag (A B : H →L[ℂ] H) :
    spectrum ℝ (ContinuousLinearMap.blockOp A 0 0 B) = spectrum ℝ A ∪ spectrum ℝ B := by
  ext r
  simp only [spectrum.mem_iff, Set.mem_union]
  have hsub : algebraMap ℝ (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) r -
        ContinuousLinearMap.blockOp A 0 0 B =
      ContinuousLinearMap.blockOp (algebraMap ℝ (H →L[ℂ] H) r - A) 0 0
        (algebraMap ℝ (H →L[ℂ] H) r - B) := by
    ext z
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
      simp [Algebra.algebraMap_eq_smul_one]
  rw [hsub, ContinuousLinearMap.isUnit_blockOp_diag_iff]
  tauto

/-- Continuous functional calculus commutes with diagonal `2 × 2` block operators. -/
theorem cfc_blockOp_diag {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ A ∪ spectrum ℝ B)) :
    cfc f (ContinuousLinearMap.blockOp A 0 0 B) =
      ContinuousLinearMap.blockOp (cfc f A) 0 0 (cfc f B) := by
  have hAB : IsSelfAdjoint (ContinuousLinearMap.blockOp A 0 0 B) :=
    ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr ⟨hA, hB, by simp⟩
  have hspec_A : spectrum ℝ A ∪ spectrum ℝ (ContinuousLinearMap.blockOp A 0 0 B) =
      spectrum ℝ A ∪ spectrum ℝ B := by
    rw [spectrum_blockOp_diag]; ext x; simp
  have hspec_B : spectrum ℝ B ∪ spectrum ℝ (ContinuousLinearMap.blockOp A 0 0 B) =
      spectrum ℝ A ∪ spectrum ℝ B := by
    rw [spectrum_blockOp_diag]; ext x; simp
  have hinl : WithLp.inlL 2 ℂ H H ∘L cfc f A =
      cfc f (ContinuousLinearMap.blockOp A 0 0 B) ∘L WithLp.inlL 2 ℂ H H :=
    ContinuousLinearMap.cfc_comp_eq_comp_cfc hA hAB
      (by ext x; apply WithLp.ofLp_injective 2; simp) (hspec_A ▸ hf)
  have hinr : WithLp.inrL 2 ℂ H H ∘L cfc f B =
      cfc f (ContinuousLinearMap.blockOp A 0 0 B) ∘L WithLp.inrL 2 ℂ H H :=
    ContinuousLinearMap.cfc_comp_eq_comp_cfc hB hAB
      (by ext x; apply WithLp.ofLp_injective 2; simp) (hspec_B ▸ hf)
  ext z
  have hz : z = WithLp.inlL 2 ℂ H H z.fst + WithLp.inrL 2 ℂ H H z.snd := by
    apply WithLp.ofLp_injective 2; ext <;> simp
  conv_lhs => rw [hz, map_add]
  have h1 := DFunLike.congr_fun hinl z.fst
  have h2 := DFunLike.congr_fun hinr z.snd
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  rw [← h1, ← h2]
  apply WithLp.ofLp_injective 2
  ext <;> simp

omit [CompleteSpace H] in
/-- The operator norm of a diagonal block operator `blockOp A 0 0 B` is `max ‖A‖ ‖B‖`. -/
theorem norm_blockOp_diag (A B : H →L[ℂ] H) :
    ‖ContinuousLinearMap.blockOp A 0 0 B‖ = max ‖A‖ ‖B‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    have hsq : ‖ContinuousLinearMap.blockOp A 0 0 B z‖ ^ 2 ≤ (max ‖A‖ ‖B‖ * ‖z‖) ^ 2 := by
      rw [ContinuousLinearMap.blockOp_apply, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, add_zero, zero_add]
      rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      have hA : ‖A z.fst‖ ^ 2 ≤ max ‖A‖ ‖B‖ ^ 2 * ‖z.fst‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
      have hB : ‖B z.snd‖ ^ 2 ≤ max ‖A‖ ‖B‖ ^ 2 * ‖z.snd‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · have h := ContinuousLinearMap.opNorm_blockEntry11_le (ContinuousLinearMap.blockOp A 0 0 B)
    rwa [ContinuousLinearMap.blockEntry11_blockOp] at h
  · have h := ContinuousLinearMap.opNorm_blockEntry22_le (ContinuousLinearMap.blockOp A 0 0 B)
    rwa [ContinuousLinearMap.blockEntry22_blockOp] at h

omit [CompleteSpace H] in
/-- The numerical radius of a diagonal block operator `blockOp S 0 0 T` is
`max S.numericalRadius T.numericalRadius`. -/
theorem numericalRadius_blockOp_diag (S T : H →L[ℂ] H) :
    (ContinuousLinearMap.blockOp S 0 0 T).numericalRadius =
      max S.numericalRadius T.numericalRadius := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [ContinuousLinearMap.numericalRadius_le_iff
      (le_max_of_le_left S.numericalRadius_nonneg)]
    intro z hz
    have hzsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, hz, one_pow]
    have hinner : ⟪z, ContinuousLinearMap.blockOp S 0 0 T z⟫_ℂ =
        ⟪z.fst, S z.fst⟫_ℂ + ⟪z.snd, T z.snd⟫_ℂ := by
      rw [ContinuousLinearMap.inner_blockOp_apply]
      simp
    rw [hinner]
    calc ‖⟪z.fst, S z.fst⟫_ℂ + ⟪z.snd, T z.snd⟫_ℂ‖
        ≤ ‖⟪z.fst, S z.fst⟫_ℂ‖ + ‖⟪z.snd, T z.snd⟫_ℂ‖ := norm_add_le _ _
      _ ≤ S.numericalRadius * ‖z.fst‖ ^ 2 + T.numericalRadius * ‖z.snd‖ ^ 2 :=
          add_le_add (S.norm_inner_apply_self_le_numericalRadius z.fst)
            (T.norm_inner_apply_self_le_numericalRadius z.snd)
      _ ≤ max S.numericalRadius T.numericalRadius * ‖z.fst‖ ^ 2 +
            max S.numericalRadius T.numericalRadius * ‖z.snd‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      _ = max S.numericalRadius T.numericalRadius * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by ring
      _ = max S.numericalRadius T.numericalRadius := by rw [hzsq, mul_one]
  · rw [ContinuousLinearMap.numericalRadius_le_iff
      (ContinuousLinearMap.numericalRadius_nonneg _)]
    intro x hx
    have hz : ‖WithLp.toLp 2 (x, (0 : H))‖ = 1 := by simpa [WithLp.prod_norm_sq_eq_of_L2] using hx
    have hinner : ⟪WithLp.toLp 2 (x, (0 : H)),
        ContinuousLinearMap.blockOp S 0 0 T (WithLp.toLp 2 (x, (0 : H)))⟫_ℂ = ⟪x, S x⟫_ℂ := by
      rw [ContinuousLinearMap.inner_blockOp_apply]; simp
    rw [← hinner]
    simpa [hz] using
      (ContinuousLinearMap.blockOp S 0 0 T).norm_inner_apply_self_le_numericalRadius
        (WithLp.toLp 2 (x, (0 : H)))
  · rw [ContinuousLinearMap.numericalRadius_le_iff
      (ContinuousLinearMap.numericalRadius_nonneg _)]
    intro x hx
    have hz : ‖WithLp.toLp 2 ((0 : H), x)‖ = 1 := by simpa [WithLp.prod_norm_sq_eq_of_L2] using hx
    have hinner : ⟪WithLp.toLp 2 ((0 : H), x),
        ContinuousLinearMap.blockOp S 0 0 T (WithLp.toLp 2 ((0 : H), x))⟫_ℂ = ⟪x, T x⟫_ℂ := by
      rw [ContinuousLinearMap.inner_blockOp_apply]; simp
    rw [← hinner]
    simpa [hz] using
      (ContinuousLinearMap.blockOp S 0 0 T).norm_inner_apply_self_le_numericalRadius
        (WithLp.toLp 2 ((0 : H), x))

end BlockDilationAndCFC

section ScalarInfima

/-- On `(0, ∞)`, `sInf ((fun t ↦ t⁻¹ * a + t * b) '' Set.Ioi 0) = 2 * √(a * b)` for `a, b ≥ 0`. -/
theorem sInf_inv_mul_add_mul_Ioi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sInf ((fun t : ℝ ↦ t⁻¹ * a + t * b) '' Set.Ioi 0) = 2 * √(a * b) := by
  have hne : ((fun t : ℝ ↦ t⁻¹ * a + t * b) '' Set.Ioi 0).Nonempty :=
    ⟨1⁻¹ * a + 1 * b, 1, zero_lt_one, rfl⟩
  have hlow : ∀ t ∈ Set.Ioi (0 : ℝ), 2 * √(a * b) ≤ t⁻¹ * a + t * b := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hsq : (2 * √(a * b)) ^ 2 ≤ (t⁻¹ * a + t * b) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb)]
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hdiff : (t⁻¹ * a + t * b) ^ 2 - 4 * (a * b) = (t⁻¹ * a - t * b) ^ 2 := by
        field_simp; ring
      linarith [sq_nonneg (t⁻¹ * a - t * b)]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  refine le_antisymm ?_ (le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact hlow t ht))
  have hbdd : BddBelow ((fun t : ℝ ↦ t⁻¹ * a + t * b) '' Set.Ioi 0) :=
    ⟨2 * √(a * b), by rintro _ ⟨t, ht, rfl⟩; exact hlow t ht⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := ε / (b + 1)
    have ht_pos : 0 < t := div_pos hε (by linarith)
    have hcs : sInf ((fun t : ℝ ↦ t⁻¹ * 0 + t * b) '' Set.Ioi 0) ≤ t⁻¹ * 0 + t * b :=
      csInf_le hbdd ⟨t, ht_pos, rfl⟩
    have htb : t * b ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    have hrhs : 2 * √(0 * b) = 0 := by norm_num
    linarith
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t : ℝ := a / ε + 1
    have ht_pos : 0 < t := by positivity
    have hcs : sInf ((fun t : ℝ ↦ t⁻¹ * a + t * 0) '' Set.Ioi 0) ≤ t⁻¹ * a + t * 0 :=
      csInf_le hbdd ⟨t, ht_pos, rfl⟩
    have hta : t⁻¹ * a ≤ ε := by
      rw [inv_mul_eq_div, div_le_iff₀ ht_pos]
      nlinarith [mul_div_cancel₀ a hε.ne']
    have hrhs : 2 * √(a * 0) = 0 := by norm_num
    linarith
  · set t₀ : ℝ := √(a / b)
    have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr (div_pos ha_pos hb_pos)
    refine (csInf_le hbdd ⟨t₀, ht₀_pos, rfl⟩).trans_eq ?_
    have hsq : (t₀⁻¹ * a + t₀ * b) ^ 2 = (2 * √(a * b)) ^ 2 := by
      have ht₀_sq : t₀ ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha hb)
      have hsub : t₀⁻¹ * a - t₀ * b = 0 := by
        have ht₀_ne : t₀ ≠ 0 := ht₀_pos.ne'
        have h1 : t₀ * (t₀⁻¹ * a - t₀ * b) = a - t₀ ^ 2 * b := by
          field_simp
        have h2 : a - t₀ ^ 2 * b = 0 := by
          rw [ht₀_sq, div_mul_cancel₀ _ hb_pos.ne', sub_self]
        rw [h2] at h1
        exact (mul_eq_zero.mp h1).resolve_left ht₀_ne
      rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb)]
      have hid : (t₀⁻¹ * a + t₀ * b) ^ 2 - 4 * (a * b) = (t₀⁻¹ * a - t₀ * b) ^ 2 := by
        field_simp [ht₀_pos.ne']; ring
      rw [hsub, zero_pow two_ne_zero] at hid
      linarith
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

/-- On `(0, ∞)`, `sInf ((fun t ↦ √(d ^ 2 + (t⁻¹ * a + t * b) ^ 2)) '' Set.Ioi 0)` equals
`√(d ^ 2 + 4 * a * b)` for `a, b ≥ 0`. -/
theorem sInf_sqrt_sq_add_sq_Ioi (d : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sInf ((fun t : ℝ ↦ √(d ^ 2 + (t⁻¹ * a + t * b) ^ 2)) '' Set.Ioi 0) =
      √(d ^ 2 + 4 * a * b) := by
  have hne : ((fun t : ℝ ↦ √(d ^ 2 + (t⁻¹ * a + t * b) ^ 2)) '' Set.Ioi 0).Nonempty :=
    ⟨√(d ^ 2 + (1⁻¹ * a + 1 * b) ^ 2), 1, zero_lt_one, rfl⟩
  have hlow : ∀ t ∈ Set.Ioi (0 : ℝ),
      √(d ^ 2 + 4 * a * b) ≤ √(d ^ 2 + (t⁻¹ * a + t * b) ^ 2) := fun t ht ↦ by
    refine Real.sqrt_le_sqrt ?_
    have h4 : 4 * a * b ≤ (t⁻¹ * a + t * b) ^ 2 := by
      have hdiff : (t⁻¹ * a + t * b) ^ 2 - 4 * a * b = (t⁻¹ * a - t * b) ^ 2 := by
        field_simp [ne_of_gt (Set.mem_Ioi.mp ht)]; ring
      linarith [sq_nonneg (t⁻¹ * a - t * b)]
    linarith
  have hbdd : BddBelow ((fun t : ℝ ↦ √(d ^ 2 + (t⁻¹ * a + t * b) ^ 2)) '' Set.Ioi 0) :=
    ⟨√(d ^ 2 + 4 * a * b), by rintro _ ⟨t, ht, rfl⟩; exact hlow t ht⟩
  refine le_antisymm ?_ (le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact hlow t ht))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set S₀ : ℝ := √(d ^ 2 + 4 * a * b)
  set δ : ℝ := ε ^ 2 + 2 * S₀ * ε
  have hδ : 0 < δ := by positivity
  have hsInf_eq := sInf_inv_mul_add_mul_Ioi ha hb
  have hex : ∃ t ∈ Set.Ioi (0 : ℝ), t⁻¹ * a + t * b < √(4 * a * b + δ) := by
    by_contra! hnot
    have hle : √(4 * a * b + δ) ≤ sInf ((fun t : ℝ ↦ t⁻¹ * a + t * b) '' Set.Ioi 0) :=
      le_csInf ⟨1⁻¹ * a + 1 * b, 1, zero_lt_one, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hnot t ht)
    rw [hsInf_eq] at hle
    have hsq : 4 * a * b + δ ≤ (2 * √(a * b)) ^ 2 := by
      have h1 : (√(4 * a * b + δ)) ^ 2 ≤ (2 * √(a * b)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb)] at hsq
    linarith
  obtain ⟨t, ht, hyt⟩ := hex
  have ht_pos : 0 < t := ht
  refine (csInf_le hbdd ⟨t, ht, rfl⟩).trans ?_
  have hsq : d ^ 2 + (t⁻¹ * a + t * b) ^ 2 ≤ (S₀ + ε) ^ 2 := by
    have hy_sq : (t⁻¹ * a + t * b) ^ 2 ≤ 4 * a * b + δ := by
      have h1 : (t⁻¹ * a + t * b) ^ 2 < (√(4 * a * b + δ)) ^ 2 :=
        pow_lt_pow_left₀ hyt (by positivity) two_ne_zero
      rw [Real.sq_sqrt (by positivity)] at h1
      exact h1.le
    have hS0_sq : S₀ ^ 2 = d ^ 2 + 4 * a * b := Real.sq_sqrt (by positivity)
    nlinarith [hS0_sq]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

end ScalarInfima

end Papers.arxiv_2301_10029
