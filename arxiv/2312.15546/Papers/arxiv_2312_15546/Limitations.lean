module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Tadmor, "Runge-Kutta methods are
   stable", arXiv:2312.15546v1, https://arxiv.org/abs/2312.15546. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HenriciPerturbation
public import PaperLib.Analysis.Matrix.OrderedSchur
public import PaperLib.LinearAlgebra.Matrix.TridiagonalToeplitz
public import Papers.arxiv_2312_15546.Defs

import PaperLib.Analysis.Matrix.SpectralSet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Limitations of Spectral, Resolvent, and Strong Stability Analysis

Formalization of §1.1–§1.3 and §2 of `arXiv:2312.15546v1` (Tadmor, 2023) under standard Lean
axioms. Line 478 prints $S_\delta R S_\delta^{-1}$ vs. $S_\delta^{-1} R S_\delta$; line 539 uses
$\Delta x \le 1$; line 562 notes $R_4 = 2\sqrt{2}$ though instability holds already at $a\mu = 2$.
-/

public section
noncomputable section

open Matrix Set
open Polynomial (aeval eval)
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Pointwise Polynomial

namespace Papers.arxiv_2312_15546

private lemma real_smul_matrix {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    r • M = (r : ℂ) • M := by ext i j; simp [Complex.real_smul]
private lemma norm_ofReal_pos {x : ℝ} (hx : 0 < x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
private lemma norm_pow_le_of_le {A : Type*} [NormedRing A] {a : A} {c : ℝ}
    (h1 : ‖(1 : A)‖ ≤ 1) (ha : ‖a‖ ≤ c) : ∀ m : ℕ, ‖a ^ m‖ ≤ c ^ m
  | 0 => by simpa using h1
  | m + 1 => (norm_pow_le' a m.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg a) ha _)
private lemma norm_le_one_of_pow_le {z : ℂ} {C : ℝ} (hC : ∀ m : ℕ, ‖z‖ ^ m ≤ C) :
    ‖z‖ ≤ 1 := by
  by_contra! hgt; obtain ⟨m, hm⟩ := exists_nat_gt ((C - 1) / (‖z‖ - 1))
  have hlin : C < 1 + (m : ℝ) * (‖z‖ - 1) := by linarith [(div_lt_iff₀ (sub_pos.mpr hgt)).mp hm]
  have hp := one_add_mul_le_pow (by linarith [norm_nonneg z] : (-2 : ℝ) ≤ ‖z‖ - 1) m
  rw [show (1 : ℝ) + (‖z‖ - 1) = ‖z‖ by ring] at hp; exact (hC m).not_gt (hlin.trans_le hp)

section MatrixHelpers
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma conj_pow_eq {A B T S : Matrix n n ℂ} (hTS : T * S = 1) (hST : S * T = 1)
    (hAB : A = S * B * T) : ∀ m : ℕ, A ^ m = S * B ^ m * T
  | 0 => by simp [hST]
  | m + 1 => by rw [pow_succ, conj_pow_eq hTS hST hAB m, hAB, pow_succ]; simp only [mul_assoc]
                rw [← mul_assoc T S, hTS, one_mul]
private lemma norm_pow_le_of_conj {A B T S : Matrix n n ℂ} (hTS : T * S = 1) (hST : S * T = 1)
    (hAB : A = S * B * T) {c : ℝ} (hB : ‖B‖ ≤ c) (m : ℕ) : ‖A ^ m‖ ≤ ‖S‖ * ‖T‖ * c ^ m := by
  rw [conj_pow_eq hTS hST hAB m]; have hBm := norm_pow_le_of_le l2_opNorm_one_le hB m
  exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _))).trans ((by gcongr : ‖S‖ * ‖B ^ m‖ * ‖T‖ ≤ ‖S‖ * c ^ m * ‖T‖).trans_eq
      (by ring))
private lemma aeval_diagonal (d : n → ℂ) (p : ℂ[X]) :
    aeval (diagonal d) p = diagonal (fun i : n ↦ eval (d i) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, diagonal_add]
  | monomial k c => ext i j; simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Algebra.algebraMap_eq_smul_one, diagonal_pow]; by_cases hij : i = j <;> simp [hij]
private lemma aeval_real_eq_map (A : Matrix n n ℂ) (P : ℝ[X]) :
    aeval A P = aeval A (P.map (algebraMap ℝ ℂ)) :=
  Polynomial.aeval_eq_aeval_map (R := ℝ) (T := ℂ)
    (by ext r; simp [Algebra.algebraMap_eq_smul_one]) P A
private lemma le_iff_herm_and_re_weightedInner_le {A B : Matrix n n ℂ} : A ≤ B ↔
    (B - A).IsHermitian ∧ ∀ x : EuclideanSpace ℂ n,
      RCLike.re (weightedInner A x x) ≤ RCLike.re (weightedInner B x x) := by
  rw [← sub_nonneg, nonneg_iff_isHermitian_and_re_weightedInner_nonneg]
  simp only [weightedInner_apply, map_sub, LinearMap.sub_apply, inner_sub_right, sub_nonneg]
private lemma re_weightedInner_real_smul_one (r : ℝ) (x : EuclideanSpace ℂ n) :
    RCLike.re (weightedInner (r • (1 : Matrix n n ℂ)) x x) = r * ‖x‖ ^ 2 := by
  rw [real_smul_matrix, weightedInner_apply, map_smul, LinearMap.smul_apply, inner_smul_right,
    toEuclideanLin, toLpLin_one, LinearMap.id_apply, RCLike.re_to_complex, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]
private lemma weightedInner_conjTranspose_mul (G H : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    weightedInner (Gᴴ * H * G) x x = weightedInner H (G.toEuclideanLin x)
      (G.toEuclideanLin x) := by
  rw [weightedInner_apply, weightedInner_apply, mul_assoc, toEuclideanLin, toLpLin_mul_same,
    LinearMap.comp_apply, toLpLin_mul_same, LinearMap.comp_apply, ← toEuclideanLin,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
private lemma mul_toEuclideanLin_eq {A B : Matrix n n ℂ} (h : A * B = 1)
    (x : EuclideanSpace ℂ n) : A.toEuclideanLin (B.toEuclideanLin x) = x := by
  simpa [toEuclideanLin, toLpLin_mul_same, toLpLin_one] using congrArg (·.toEuclideanLin x) h
private lemma norm_toEuclideanLin_le (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [← toEuclideanCLM_apply, ← l2_opNorm_toEuclideanCLM]
  exact (toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm x
private lemma l2_opNorm_le_of_forall {m : Type*} [Fintype m] {A : Matrix m n ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x : EuclideanSpace ℂ n, ‖A.toEuclideanLin x‖ ≤ c * ‖x‖) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]; exact ContinuousLinearMap.opNorm_le_bound _ hc h
end MatrixHelpers

/-! ### Section 1.1: Spectral Mapping, Necessary Condition, and Diagonalizable Bound -/
section SpectralStability
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral mapping theorem for complex polynomials evaluated at `A : Matrix n n ℂ`. -/
theorem spectrum_aeval_complex_eq (A : Matrix n n ℂ) (p : ℂ[X]) :
    spectrum ℂ (Polynomial.aeval A p) = (fun z : ℂ ↦ Polynomial.eval z p) '' spectrum ℂ A := by
  rcases isEmpty_or_nonempty n with hn | _
  · have hemp (M : Matrix n n ℂ) : spectrum ℂ M = ∅ := by
      ext z; simp only [spectrum.mem_iff, mem_empty_iff_false, iff_false, not_not]
      exact isUnit_iff_exists.mpr ⟨1, by ext i; exact hn.elim i, by ext i; exact hn.elim i⟩
    rw [hemp, hemp, image_empty]
  · exact spectrum.map_polynomial_aeval_of_nonempty A p
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A)
private lemma spectrum_aeval_real_eq (A : Matrix n n ℂ) (P : ℝ[X]) :
    spectrum ℂ (Polynomial.aeval A P) = (fun z : ℂ ↦ Polynomial.aeval z P) '' spectrum ℂ A := by
  rw [aeval_real_eq_map, spectrum_aeval_complex_eq]
  congr 1; ext z; simp [Polynomial.eval_map_algebraMap]
/-- Spectral mapping for the Runge-Kutta step matrix (`\label{eq:spectral-mapping}`). -/
theorem spectrum_rkStep_eq (P : ℝ[X]) (Δt : ℝ) (L : Matrix n n ℂ) :
    spectrum ℂ (rkStep P Δt L) =
      (fun lam : ℂ ↦ Polynomial.aeval ((Δt : ℂ) * lam) P) '' spectrum ℂ L := by
  let q : ℂ[X] := (P.map (algebraMap ℝ ℂ)).comp (Polynomial.C (Δt : ℂ) * Polynomial.X)
  rw [(show rkStep P Δt L = aeval L q by
    rw [rkStep_apply, real_smul_matrix, aeval_real_eq_map, Polynomial.aeval_comp]
    simp [Algebra.smul_def]), spectrum_aeval_complex_eq]
  congr 1; ext lam; simp [q, Polynomial.eval_comp, Polynomial.eval_map_algebraMap]
/-- Necessity of absolute spectral stability (`\label{eq:absolute-stability}`). -/
theorem mem_absStabilityRegion_of_pow_l2_opNorm_le {P : ℝ[X]} {Δt : ℝ} {L : Matrix n n ℂ}
    {C : ℝ} (hpow : ∀ m : ℕ, ‖(rkStep P Δt L) ^ m‖ ≤ C) :
    ∀ lam ∈ spectrum ℂ L, (Δt : ℂ) * lam ∈ absStabilityRegion P := by
  intro lam hlam; rw [mem_absStabilityRegion_iff]; refine norm_le_one_of_pow_le (C := C) fun m ↦ ?_
  simpa [norm_pow] using (norm_le_l2_opNorm_of_mem_numericalRange (spectrum_subset_numericalRange _
    (spectrum.pow_mem_pow _ m (spectrum_rkStep_eq P Δt L ▸ mem_image_of_mem _ hlam)))).trans
    (hpow m)
/-- Diagonalizable power bound (`\label{eq:CCbound}`). -/
theorem pow_l2_opNorm_rkStep_le_of_diagonalizable {P : ℝ[X]} {Δt : ℝ}
    {L T : Matrix n n ℂ} {d : n → ℂ} (hT : IsUnit T) (hdiag : T * L * T⁻¹ = diagonal d)
    (hstab : ∀ i : n, (Δt : ℂ) * d i ∈ absStabilityRegion P) (m : ℕ) :
    ‖(rkStep P Δt L) ^ m‖ ≤ ‖T⁻¹‖ * ‖T‖ := by
  have hdet := (isUnit_iff_isUnit_det T).mp hT
  have hT1 := mul_nonsing_inv T hdet; have hT2 := nonsing_inv_mul T hdet
  let ψ : Matrix n n ℂ →ₐ[ℝ] Matrix n n ℂ :=
    { toFun := (T⁻¹ * · * T), map_one' := (by rw [mul_one, hT2]), map_zero' := (by simp),
      map_add' := fun _ _ ↦ (by simp [mul_add, add_mul]),
      map_mul' := fun _ _ ↦ (by simp only [mul_assoc]; rw [← mul_assoc T T⁻¹, hT1, one_mul]),
      commutes' := fun _ ↦ (by simp [Algebra.algebraMap_eq_smul_one, mul_one, hT2]) }
  let D := diagonal (fun i : n ↦ aeval ((Δt : ℂ) * d i) P)
  have hsmul : Δt • L = ψ (diagonal fun i : n ↦ (Δt : ℂ) * d i) := by
    have hd : diagonal (fun i : n ↦ (Δt : ℂ) * d i) = (Δt : ℂ) • diagonal d := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    change _ = T⁻¹ * _ * T
    rw [hd, ← hdiag, real_smul_matrix, Matrix.mul_smul, Matrix.smul_mul]
    simp only [mul_assoc, hT2, mul_one]; rw [← mul_assoc, hT2, one_mul]
  have hconj : rkStep P Δt L = T⁻¹ * D * T := by
    change _ = ψ D
    rw [rkStep_apply, hsmul, Polynomial.aeval_algHom_apply ψ, aeval_real_eq_map, aeval_diagonal]
    congr 1; congr 1; ext i; simp [Polynomial.eval_map_algebraMap]
  have hdiag_le : ‖D‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
      mem_absStabilityRegion_iff.mp (hstab i)
  simpa only [one_pow, mul_one] using norm_pow_le_of_conj hT1 hT2 hconj hdiag_le m
end SpectralStability

/-! ### Section 1.2: Necessity of Imaginary Interval Condition and RK1–RK4 Analysis -/
section ImaginaryInterval
private lemma norm_le_one_iff_sq {z : ℂ} : ‖z‖ ≤ 1 ↔ ‖z‖ ^ 2 ≤ 1 :=
  ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩
private lemma one_add_even_pow_mul_sub_le_one_iff {k : ℕ} (hk : Even k) {c d σ : ℝ}
    (hc : 0 < c) (hd : 0 < d) : 1 + σ ^ k * (σ ^ 2 - c) / d ≤ 1 ↔ σ ^ 2 ≤ c := by
  refine ⟨fun h ↦ by_contra fun hgt ↦ ?_, fun h ↦ ?_⟩
  · push Not at hgt; have hσ0 : σ ≠ 0 := fun h0 ↦ by subst h0; norm_num at hgt; linarith
    linarith [div_pos (mul_pos (hk.pow_pos hσ0) (sub_pos.mpr hgt)) hd]
  · linarith [div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (hk.pow_nonneg σ) (sub_nonpos.mpr h)) hd.le]
/-- Necessity of Imaginary Interval Condition (`\label{def:interval-condition}`). -/
theorem imaginaryIntervalConditionAt_of_scalar_power_bounded {P : ℝ[X]} {CFL C : ℝ}
    (hCFL : 0 < CFL) (hstab : ∀ (L : Matrix (Fin 1) (Fin 1) ℂ) (Δt : ℝ),
      Lᴴ + L ≤ 0 → 0 < Δt → Δt * ‖L‖ ≤ CFL → ∀ m : ℕ, ‖(rkStep P Δt L) ^ m‖ ≤ C) :
    ImaginaryIntervalConditionAt P CFL := by
  rw [imaginaryIntervalConditionAt_iff]; refine ⟨hCFL, fun σ hσ ↦ ?_⟩
  let L : Matrix (Fin 1) (Fin 1) ℂ := diagonal (fun _ : Fin 1 ↦ Complex.I * (σ : ℂ))
  have hpow := hstab L 1 (by rw [show Lᴴ + L = 0 by ext i j; fin_cases i; fin_cases j; simp [L]])
    one_pos (by rw [one_mul, l2_opNorm_diagonal]; simpa [Complex.norm_real] using abs_le.mpr hσ)
  refine norm_le_one_of_pow_le (C := C) fun m ↦ ?_
  have h0 := norm_le_pi_norm (fun _ : Fin 1 ↦ (aeval (Complex.I * (σ : ℂ)) P) ^ m) 0
  rw [← l2_opNorm_diagonal, ← show (rkStep P 1 L) ^ m = diagonal (fun _ : Fin 1 ↦
      (aeval (Complex.I * (σ : ℂ)) P) ^ m) by
    rw [rkStep_apply, one_smul, aeval_real_eq_map, aeval_diagonal, diagonal_pow]
    congr 1; ext _; simp [Polynomial.eval_map_algebraMap], norm_pow] at h0
  exact h0.trans (hpow m)
theorem imaginaryIntervalCondition_of_scalar_power_bounded {P : ℝ[X]} {CFL C : ℝ} (hCFL : 0 < CFL)
    (hstab : ∀ (L : Matrix (Fin 1) (Fin 1) ℂ) (Δt : ℝ),
      Lᴴ + L ≤ 0 → 0 < Δt → Δt * ‖L‖ ≤ CFL → ∀ m : ℕ, ‖(rkStep P Δt L) ^ m‖ ≤ C) :
    ImaginaryIntervalCondition P :=
  imaginaryIntervalCondition_iff.mpr ⟨CFL, imaginaryIntervalConditionAt_of_scalar_power_bounded
    hCFL hstab⟩
theorem normSq_rkPoly1_imag (σ : ℝ) :
    ‖Polynomial.aeval (Complex.I * (σ : ℂ)) rkPoly1‖ ^ 2 = 1 + σ ^ 2 := by
  rw [aeval_rkPoly1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]; ring
theorem not_imaginaryIntervalCondition_rkPoly1 : ¬ ImaginaryIntervalCondition rkPoly1 := by
  rw [imaginaryIntervalCondition_iff]; rintro ⟨R, hR⟩; rw [imaginaryIntervalConditionAt_iff] at hR
  have hsq := norm_le_one_iff_sq.mp (hR.2 R ⟨by linarith [hR.1], le_rfl⟩)
  rw [normSq_rkPoly1_imag] at hsq; nlinarith [sq_pos_of_pos hR.1]
theorem normSq_rkPoly2_imag (σ : ℝ) :
    ‖Polynomial.aeval (Complex.I * (σ : ℂ)) rkPoly2‖ ^ 2 = 1 + σ ^ 4 / 4 := by
  rw [aeval_rkPoly2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.real_smul, pow_two, Complex.mul_re, Complex.mul_im]; ring
theorem not_imaginaryIntervalCondition_rkPoly2 : ¬ ImaginaryIntervalCondition rkPoly2 := by
  rw [imaginaryIntervalCondition_iff]; rintro ⟨R, hR⟩; rw [imaginaryIntervalConditionAt_iff] at hR
  have hsq := norm_le_one_iff_sq.mp (hR.2 R ⟨by linarith [hR.1], le_rfl⟩)
  rw [normSq_rkPoly2_imag] at hsq; linarith [pow_pos hR.1 4]
theorem normSq_rkPoly3_imag (σ : ℝ) :
    ‖Polynomial.aeval (Complex.I * (σ : ℂ)) rkPoly3‖ ^ 2 = 1 - σ ^ 4 / 12 + σ ^ 6 / 36 := by
  rw [aeval_rkPoly3, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.real_smul, pow_two, pow_three, Complex.mul_re, Complex.mul_im]; ring
theorem norm_rkPoly3_imag_le_one_iff (σ : ℝ) :
    ‖Polynomial.aeval (Complex.I * (σ : ℂ)) rkPoly3‖ ≤ 1 ↔ |σ| ≤ Real.sqrt 3 := by
  rw [norm_le_one_iff_sq, normSq_rkPoly3_imag,
    show 1 - σ ^ 4 / 12 + σ ^ 6 / 36 = 1 + σ ^ 4 * (σ ^ 2 - 3) / 36 by ring,
    show |σ| ≤ Real.sqrt 3 ↔ σ ^ 2 ≤ 3 by
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff (by norm_num)]]
  exact one_add_even_pow_mul_sub_le_one_iff (by decide) (by norm_num) (by norm_num)
/-- Sharp Imaginary Interval Condition for RK3 with radius $R_3 = \sqrt{3}$. -/
theorem imaginaryIntervalConditionAt_rkPoly3 : ImaginaryIntervalConditionAt rkPoly3 (Real.sqrt 3) :=
  imaginaryIntervalConditionAt_iff.mpr ⟨Real.sqrt_pos.mpr (by norm_num),
    fun σ hσ ↦ (norm_rkPoly3_imag_le_one_iff σ).mpr (abs_le.mpr hσ)⟩
theorem normSq_rkPoly4_imag (σ : ℝ) :
    ‖Polynomial.aeval (Complex.I * (σ : ℂ)) rkPoly4‖ ^ 2 = 1 + σ ^ 6 * (σ ^ 2 - 8) / 576 := by
  rw [aeval_rkPoly4, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.real_smul, pow_succ, Complex.mul_re, Complex.mul_im]; ring
theorem norm_rkPoly4_imag_le_one_iff (σ : ℝ) :
    ‖Polynomial.aeval (Complex.I * (σ : ℂ)) rkPoly4‖ ≤ 1 ↔ |σ| ≤ 2 * Real.sqrt 2 := by
  rw [norm_le_one_iff_sq, normSq_rkPoly4_imag, show |σ| ≤ 2 * Real.sqrt 2 ↔ σ ^ 2 ≤ 8 by
    rw [← sq_le_sq₀ (abs_nonneg σ) (by positivity), sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num]
  exact one_add_even_pow_mul_sub_le_one_iff (by decide) (by norm_num) (by norm_num)
/-- Sharp Imaginary Interval Condition for RK4 with radius $R_4 = 2\sqrt{2}$. -/
theorem imaginaryIntervalConditionAt_rkPoly4 :
    ImaginaryIntervalConditionAt rkPoly4 (2 * Real.sqrt 2) :=
  imaginaryIntervalConditionAt_iff.mpr ⟨by positivity,
    fun σ hσ ↦ (norm_rkPoly4_imag_le_one_iff σ).mpr (abs_le.mpr hσ)⟩
end ImaginaryInterval

/-! ### Section 1.3 & 2.3: Strong Stability Equivalences -/
section StrongStability
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma posDef_conjTranspose_mul_self_of_isUnit {T : Matrix n n ℂ} (hT : IsUnit T) :
    (Tᴴ * T).PosDef := by
  have hinv := nonsing_inv_mul T ((isUnit_iff_isUnit_det _).mp hT)
  exact PosDef.conjTranspose_mul_self T fun u v h ↦ by
    have h' := congrArg (T⁻¹ *ᵥ ·) h; rwa [mulVec_mulVec, mulVec_mulVec, hinv, one_mulVec,
      one_mulVec] at h'
/-- Equivalence between $G^* H G \le H$ (`\label{eq:strongstability}`) and $\|G\|_H \le 1$. -/
theorem conjTranspose_mul_le_iff_weightedOpNorm_le_one {H : Matrix n n ℂ} (hH : H.PosDef)
    (G : Matrix n n ℂ) : Gᴴ * H * G ≤ H ↔ weightedOpNorm H G ≤ 1 := by
  have hH0 : 0 ≤ H := nonneg_iff_posSemidef.mpr hH.posSemidef
  have hHerm : (H - Gᴴ * H * G).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hH.isHermitian.eq, mul_assoc]
  rw [le_iff_herm_and_re_weightedInner_le]
  refine ⟨fun hle ↦ weightedOpNorm_le_of_forall hH zero_le_one fun x ↦ ?_, fun hw ↦ ⟨hHerm, ?_⟩⟩
  · have hx := hle.2 x; rw [weightedInner_conjTranspose_mul, ← sq_weightedNorm hH0,
      ← sq_weightedNorm hH0] at hx; rw [one_mul]
    nlinarith [weightedNorm_nonneg H x, weightedNorm_nonneg H (G.toEuclideanLin x)]
  · intro x; rw [weightedInner_conjTranspose_mul, ← sq_weightedNorm hH0, ← sq_weightedNorm hH0]
    have hle := (weightedNorm_toEuclideanLin_le hH G x).trans
      (mul_le_of_le_one_left (weightedNorm_nonneg H x) hw)
    nlinarith [weightedNorm_nonneg H x, weightedNorm_nonneg H (G.toEuclideanLin x)]
/-- Power-boundedness from similarity to a contraction (`\label{eq:sub-multiplicativity}`). -/
theorem pow_l2_opNorm_le_of_similarity_contraction {G T : Matrix n n ℂ} {K : ℝ} (hT : IsUnit T)
    (hK : ‖T⁻¹‖ * ‖T‖ ≤ K) (hcon : ‖T * G * T⁻¹‖ ≤ 1) (m : ℕ) : ‖G ^ m‖ ≤ K := by
  have hdet := (isUnit_iff_isUnit_det T).mp hT
  have hT1 := mul_nonsing_inv T hdet; have hT2 := nonsing_inv_mul T hdet
  have hG : G = T⁻¹ * (T * G * T⁻¹) * T := by
    rw [mul_assoc T⁻¹ _ T, mul_assoc (T * G) T⁻¹ T, hT2, mul_one, ← mul_assoc, hT2, one_mul]
  exact ((norm_pow_le_of_conj hT1 hT2 hG hcon m).trans_eq (by simp)).trans hK
/-- Uniform power-boundedness from strong stability with symmetrizer `H`. -/
theorem pow_l2_opNorm_le_of_strongStability {G H : Matrix n n ℂ} {K_H : ℝ} (hH : H.PosDef)
    (hK : 0 < K_H) (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H)
    (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ)) (hG : Gᴴ * H * G ≤ H) (m : ℕ) :
    ‖G ^ m‖ ≤ K_H := by
  have hw := (conjTranspose_mul_le_iff_weightedOpNorm_le_one hH G).mp hG
  have hm := (weightedOpNorm_pow_le hH G m).trans (pow_le_one₀ (weightedOpNorm_nonneg hH G) hw)
  exact (l2_opNorm_le_mul_weightedOpNorm hH hK hlo hhi _).trans
    ((mul_le_mul_of_nonneg_left hm hK.le).trans_eq (mul_one K_H))
/-- Equivalence of uniform similarity to a contraction (`\label{eq:contract}`) and strong
stability via a uniformly positive-definite symmetrizer (`\label{eq:strongstability}`). -/
theorem strongStability_iff_similarity_contraction {G : Matrix n n ℂ} {K : ℝ} (hK : 0 < K) :
    (∃ T : Matrix n n ℂ, IsUnit T ∧ ‖T⁻¹‖ * ‖T‖ ≤ K ∧ ‖T * G * T⁻¹‖ ≤ 1) ↔
      (∃ H : Matrix n n ℂ, H.PosDef ∧ (K⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H ∧
        H ≤ (K : ℝ) • (1 : Matrix n n ℂ) ∧ Gᴴ * H * G ≤ H) := by
  constructor
  · rintro ⟨T, hT, hKT, hcon⟩; rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
    · have hle (A B : Matrix n n ℂ) : A ≤ B := le_of_eq (by ext i; exact hn.elim i)
      exact ⟨1, PosDef.one, hle _ _, hle _ _, hle _ _⟩
    · have hdet := (isUnit_iff_isUnit_det T).mp hT
      have hT1 := mul_nonsing_inv T hdet; have hT2 := nonsing_inv_mul T hdet
      have h1_le : (1 : ℝ) ≤ ‖T‖ * ‖T⁻¹‖ := by
        have h := norm_apply_le_l2_opNorm (1 : Matrix n n ℂ) i₀ i₀
        simp only [one_apply_eq, norm_one] at h; exact h.trans (hT1 ▸ norm_mul_le _ _)
      have hT_pos : 0 < ‖T‖ := by by_contra! h; nlinarith [norm_nonneg T, norm_nonneg T⁻¹]
      have hTinv_pos : 0 < ‖T⁻¹‖ := by by_contra! h; nlinarith [norm_nonneg T, norm_nonneg T⁻¹]
      let α : ℝ := ‖T⁻¹‖ / ‖T‖; have hα : 0 < α := div_pos hTinv_pos hT_pos
      let H : Matrix n n ℂ := α • (Tᴴ * T)
      have hH_pos : H.PosDef := (posDef_conjTranspose_mul_self_of_isUnit hT).smul hα
      have hquad (x : EuclideanSpace ℂ n) :
          RCLike.re (weightedInner H x x) = α * ‖T.toEuclideanLin x‖ ^ 2 := by
        dsimp only [H]; rw [real_smul_matrix, weightedInner_apply, map_smul, LinearMap.smul_apply,
          inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
          ← weightedInner_apply, ← mul_one Tᴴ, weightedInner_conjTranspose_mul, weightedInner_one,
          inner_self_eq_norm_sq]
      refine ⟨H, hH_pos, ?_, ?_, ?_⟩ <;> rw [le_iff_herm_and_re_weightedInner_le]
      · refine ⟨hH_pos.isHermitian.sub (PosDef.one.smul (inv_pos.mpr hK)).isHermitian, fun x ↦ ?_⟩
        let y := T.toEuclideanLin x; rw [re_weightedInner_real_smul_one, hquad, inv_mul_le_iff₀ hK]
        have h1 : ‖x‖ ≤ ‖T⁻¹‖ * ‖y‖ := by
          rw [← mul_toEuclideanLin_eq hT2 x]; exact norm_toEuclideanLin_le T⁻¹ y
        have hsq : ‖x‖ ^ 2 ≤ (‖T⁻¹‖ * ‖T‖) * (α * ‖y‖ ^ 2) := (pow_le_pow_left₀ (norm_nonneg _)
          h1 2).trans_eq (by dsimp [α]; field_simp [hT_pos.ne'])
        exact hsq.trans (mul_le_mul_of_nonneg_right hKT (mul_nonneg hα.le (sq_nonneg _)))
      · refine ⟨(PosDef.one.smul hK).isHermitian.sub hH_pos.isHermitian, fun x ↦ ?_⟩
        rw [re_weightedInner_real_smul_one, hquad]
        have hsq : α * ‖T.toEuclideanLin x‖ ^ 2 ≤ (‖T⁻¹‖ * ‖T‖) * ‖x‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le T x)
            2) hα.le).trans_eq (by dsimp [α]; field_simp [hT_pos.ne'])
        exact hsq.trans (mul_le_mul_of_nonneg_right hKT (sq_nonneg _))
      · refine ⟨hH_pos.isHermitian.sub (by rw [IsHermitian, conjTranspose_mul, conjTranspose_mul,
            conjTranspose_conjTranspose, hH_pos.isHermitian.eq]; simp only [mul_assoc]), fun x ↦ ?_⟩
        have h2 : T.toEuclideanLin (G.toEuclideanLin x) =
            (T * G * T⁻¹).toEuclideanLin (T.toEuclideanLin x) := by
          simpa [toEuclideanLin, toLpLin_mul_same] using congrArg (·.toEuclideanLin x)
            (show T * G = (T * G * T⁻¹) * T by simp only [mul_assoc, hT2, mul_one])
        rw [weightedInner_conjTranspose_mul, hquad, hquad, h2]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_toEuclideanLin_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hcon)) 2)
          hα.le
  · rintro ⟨H, hH, hlo, hhi, hG⟩
    refine ⟨CFC.sqrt H, hH.isStrictlyPositive.isUnit_cfcSqrt H, ?_, ?_⟩
    · have hH0 : 0 ≤ H := nonneg_iff_posSemidef.mpr hH.posSemidef
      have hinv := mul_nonsing_inv _
        ((isUnit_iff_isUnit_det _).mp (hH.isStrictlyPositive.isUnit_cfcSqrt H))
      refine (mul_le_mul ?_ ?_ (norm_nonneg _) (Real.sqrt_nonneg K)).trans_eq
        (Real.mul_self_sqrt hK.le)
      · exact l2_opNorm_le_of_forall (Real.sqrt_nonneg K) fun y ↦ (norm_le_sqrt_mul_weightedNorm hK
          hlo _).trans_eq (by rw [weightedNorm_eq_norm_sqrt hH0, mul_toEuclideanLin_eq hinv y])
      · exact l2_opNorm_le_of_forall (Real.sqrt_nonneg K) fun x ↦ by
          rw [← weightedNorm_eq_norm_sqrt hH0]; exact weightedNorm_le_sqrt_mul_norm hK.le hH0 hhi x
    · rw [← sqrtConj_apply, ← weightedOpNorm_eq_sqrtConj hH]
      exact (conjTranspose_mul_le_iff_weightedOpNorm_le_one hH G).mp hG
/-- Concrete strong stability witness: every unitary matrix is strongly stable (`H = 1, K = 1`).
-/
theorem strongStability_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    (1 : Matrix n n ℂ).PosDef ∧ (1⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ 1 ∧
      1 ≤ (1 : ℝ) • (1 : Matrix n n ℂ) ∧ Uᴴ * 1 * U ≤ 1 :=
  ⟨PosDef.one, by simp, by simp,
    by simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hU).le⟩
/-- Separation witness: $1 + \mathbb{J}_0 \in M_2(\mathbb{C})$ fails similarity to a contraction.
-/
theorem not_similarity_contraction_one_add_nilpotentShift (K : ℝ) :
    ¬ ∃ T : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit T ∧ ‖T⁻¹‖ * ‖T‖ ≤ K ∧ ‖T * (1 + nilpotentShift 2) * T⁻¹‖ ≤ 1 := by
  rintro ⟨T, hT, hKT, hcon⟩; let m : ℕ := Nat.floor (max 0 K) + 1
  have hm_gt : K < (m : ℝ) :=
    (le_max_right 0 K).trans_lt (by simpa [m] using Nat.lt_floor_add_one (max 0 K))
  have hpow_le := pow_l2_opNorm_le_of_similarity_contraction hT hKT hcon m
  have hN2 : nilpotentShift 2 * nilpotentShift 2 = 0 := by
    ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [nilpotentShift_apply]
  have hbin : (1 + nilpotentShift 2) ^ m = 1 + (m : ℂ) • nilpotentShift 2 := by
    induction m with | zero => simp | succ k ih =>
      rw [pow_succ, ih, add_mul, mul_add, mul_one, one_mul, Matrix.smul_mul, mul_add, mul_one, hN2,
        add_zero]; push_cast; module
  have hle := norm_apply_le_l2_opNorm ((1 + nilpotentShift 2) ^ m) 0 1
  rw [show ((1 + nilpotentShift 2) ^ m) 0 1 = (m : ℂ) by rw [hbin]; simp [nilpotentShift_apply],
    Complex.norm_natCast] at hle; linarith
end StrongStability

/-! ### Section 2.1: Failure of Spectral Analysis — Triangular Scaling, Jordan Blocks, Transport
-/
section TriangularScaling
/-- Explicit Frobenius norm $\sqrt{\sum_{i, j} |A_{i j}|^2}$ on complex matrices. -/
def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2)
theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A = Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) := by rfl
theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNorm A := Real.sqrt_nonneg _
theorem l2_opNorm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ‖A‖ ≤ frobNorm A := by
  refine l2_opNorm_le_of_forall (frobNorm_nonneg A) fun x ↦ ?_
  have hAx : ‖A.toEuclideanLin x‖ ^ 2 = ∑ i : m, ‖(A *ᵥ x.ofLp) i‖ ^ 2 := by
    simpa [toEuclideanLin, toLpLin_apply] using EuclideanSpace.norm_sq_eq (A.toEuclideanLin x)
  have hsum : ‖A.toEuclideanLin x‖ ^ 2 ≤ (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [hAx, EuclideanSpace.norm_sq_eq x, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)) 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖))
  have hsqrt := Real.sqrt_le_sqrt hsum
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_sq (norm_nonneg x), ← frobNorm_def]
    at hsqrt
/-- Diagonal scaling matrix $S_\delta = \mathrm{diag}(\delta, \delta^2, \ldots, \delta^N)$. -/
def diagScale (N : ℕ) (δ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal (fun i : Fin N ↦ (δ : ℂ) ^ ((i : ℕ) + 1))
theorem diagScale_def (N : ℕ) (δ : ℝ) :
    diagScale N δ = diagonal (fun i : Fin N ↦ (δ : ℂ) ^ ((i : ℕ) + 1)) := by rfl
private lemma diagScale_inv {N : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    (diagScale N δ)⁻¹ = diagonal (fun i : Fin N ↦ ((δ : ℂ) ^ ((i : ℕ) + 1))⁻¹) :=
  inv_eq_right_inv <| by
    rw [diagScale_def, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hδ))
/-- Counterexample to the printed scaling order $S_\delta R S_\delta^{-1}$ at line 478. -/
theorem not_frobenius_rescaling_printed_order {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 < ‖diagScale 2 δ * nilpotentShift 2 * (diagScale 2 δ)⁻¹‖ := by
  have h01 : (diagScale 2 δ * nilpotentShift 2 * (diagScale 2 δ)⁻¹) 0 1 = (δ⁻¹ : ℂ) := by
    rw [diagScale_inv hδ0.ne', diagScale_def, mul_assoc, diagonal_mul, mul_diagonal]
    simp [nilpotentShift_apply, pow_two]; field_simp [Complex.ofReal_ne_zero.mpr hδ0.ne']
  have hle := norm_apply_le_l2_opNorm (diagScale 2 δ * nilpotentShift 2 * (diagScale 2 δ)⁻¹) 0 1
  rw [h01, norm_inv, norm_ofReal_pos hδ0] at hle; exact ((one_lt_inv₀ hδ0).mpr hδ1).trans_le hle
/-- Corrected Frobenius rescaling $S_\delta^{-1} R S_\delta$ for strictly upper-triangular $R$. -/
theorem l2_opNorm_inv_diagScale_mul_strictUpper_le {N : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : ∀ i j : Fin N, j ≤ i → R i j = 0) :
    ‖(diagScale N δ)⁻¹ * R * diagScale N δ‖ ≤ δ * frobNorm R := by
  refine (l2_opNorm_le_frobNorm _).trans ?_; rw [frobNorm_def, frobNorm_def]
  conv_rhs => rw [← Real.sqrt_sq hδ0.le, ← Real.sqrt_mul (sq_nonneg δ), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_); rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_; rw [diagScale_inv hδ0.ne', diagScale_def,
    mul_assoc, diagonal_mul, mul_diagonal, ← mul_assoc]
  by_cases hji : j ≤ i
  · simp [hR i j hji]
  · have hij : (i : ℕ) < (j : ℕ) := not_le.mp hji
    have hpow : ((δ : ℂ) ^ ((i : ℕ) + 1))⁻¹ * R i j * (δ : ℂ) ^ ((j : ℕ) + 1) =
        R i j * (δ : ℂ) ^ ((j : ℕ) - (i : ℕ)) := by
      rw [show (j : ℕ) + 1 = ((i : ℕ) + 1) + ((j : ℕ) - (i : ℕ)) by omega, pow_add]
      field_simp [pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hδ0.ne')]; ring
    rw [hpow, norm_mul, norm_pow, norm_ofReal_pos hδ0, mul_pow, mul_comm (‖R i j‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hδ0.le _)
      ((pow_le_pow_of_le_one hδ0.le hδ1 (by omega)).trans_eq (pow_one δ)) 2) (sq_nonneg _)
/-- Triangular Schur power-growth bound (`\label{eq:atneqN}`). -/
theorem triangular_schur_pow_bound {N : ℕ} {G U R : Matrix (Fin N) (Fin N) ℂ}
    {lam : Fin N → ℂ} {θ : ℝ} (hU : U ∈ unitaryGroup (Fin N) ℂ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hlam : ∀ i : Fin N, ‖lam i‖ ≤ θ) (hR : ∀ i j : Fin N, j ≤ i → R i j = 0)
    (hG : G = Uᴴ * (diagonal lam + R) * U) (n : ℕ) :
    ‖G ^ n‖ ≤ max 1 ((2 * frobNorm R / (1 - θ)) ^ (N - 1)) * ((1 + θ) / 2) ^ n := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1; have hhalf : 0 ≤ (1 + θ) / 2 := by linarith
  have hdiag_le : ‖diagonal lam‖ ≤ θ := by
    rw [l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hθ0).mpr hlam
  cases N with
  | zero => rw [show G ^ n = 0 by ext i; exact Fin.elim0 i, norm_zero]
            exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (pow_nonneg hhalf n)
  | succ N =>
    have hpow_G : ‖G ^ n‖ = ‖(diagonal lam + R) ^ n‖ := by
      have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
      have hU'U : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
      rw [conj_pow_eq hUU hU'U hG n]; change ‖((⟨star U, Unitary.star_mem hU⟩ :
        unitary (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) :
          Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) * (diagonal lam + R) ^ n *
          ((⟨U, hU⟩ : unitary (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) :
            Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)‖ = _
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    rw [hpow_G]; by_cases hRf : 2 * frobNorm R ≤ 1 - θ
    · exact (norm_pow_le_of_le l2_opNorm_one_le
        ((norm_add_le _ _).trans (by linarith [l2_opNorm_le_frobNorm R])) n).trans
        (le_mul_of_one_le_left (pow_nonneg hhalf n) (le_max_left _ _))
    · push Not at hRf; have hRf_pos : 0 < frobNorm R := by linarith
      let δ : ℝ := (1 - θ) / (2 * frobNorm R); have hδ0 : 0 < δ := div_pos h1θ (by positivity)
      have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).mpr hRf.le
      let S := diagScale (N + 1) δ; let B := diagonal lam + S⁻¹ * R * S
      have hSm : S * S⁻¹ = 1 := by
        dsimp only [S]; rw [diagScale_inv hδ0.ne', diagScale_def, diagonal_mul_diagonal,
          ← diagonal_one]; congr 1; ext i
        exact mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hδ0.ne'))
      have hmS : S⁻¹ * S = 1 := mul_eq_one_comm.mp hSm
      have hS_conj : diagonal lam + R = S * B * S⁻¹ := by
        have hcomm : S * diagonal lam * S⁻¹ = diagonal lam := by
          rw [show S * diagonal lam = diagonal lam * S by
            dsimp [S]; simp [diagScale_def, diagonal_mul_diagonal, mul_comm], mul_assoc, hSm,
            mul_one]
        rw [mul_add, add_mul, hcomm]; congr 1
        rw [← mul_assoc S, ← mul_assoc S, hSm, one_mul, mul_assoc, hSm, mul_one]
      have hR' : ‖S⁻¹ * R * S‖ ≤ (1 - θ) / 2 :=
        (l2_opNorm_inv_diagScale_mul_strictUpper_le hδ0 hδ1 hR).trans_eq
          (by dsimp [δ]; field_simp [hRf_pos.ne'])
      have hB_norm : ‖B‖ ≤ (1 + θ) / 2 :=
        (norm_add_le _ _).trans ((add_le_add hdiag_le hR').trans_eq (by ring))
      have hS_norm : ‖S‖ ≤ δ := by
        dsimp only [S]; rw [diagScale_def, l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg hδ0.le).mpr fun i ↦ ?_
        rw [norm_pow, norm_ofReal_pos hδ0]
        exact (pow_le_pow_of_le_one hδ0.le hδ1 (Nat.succ_pos i)).trans_eq (pow_one δ)
      have hSinv_norm : ‖S⁻¹‖ ≤ δ⁻¹ ^ (N + 1) := by
        dsimp only [S]; rw [diagScale_inv hδ0.ne', l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ0.le) _)).mpr fun i ↦ ?_
        rw [norm_inv, norm_pow, norm_ofReal_pos hδ0, ← inv_pow]
        exact pow_le_pow_right₀ ((one_le_inv₀ hδ0).mpr hδ1) i.isLt
      have hcond : ‖S‖ * ‖S⁻¹‖ ≤ max 1 ((2 * frobNorm R / (1 - θ)) ^ N) := by
        refine (mul_le_mul hS_norm hSinv_norm (norm_nonneg _) hδ0.le).trans ?_
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul,
          show δ⁻¹ = 2 * frobNorm R / (1 - θ) by simp [δ]]; exact le_max_right _ _
      simpa only [Nat.succ_sub_one] using (norm_pow_le_of_conj hmS hSm hS_conj hB_norm n).trans
        (mul_le_mul_of_nonneg_right hcond (pow_nonneg hhalf n))
/-- Specialization of `triangular_schur_pow_bound` at $n = N - 1$ (`\label{eq:grow-with-N}`). -/
theorem triangular_schur_pow_at_pred {N : ℕ} {G U R : Matrix (Fin N) (Fin N) ℂ}
    {lam : Fin N → ℂ} {θ : ℝ} (hU : U ∈ unitaryGroup (Fin N) ℂ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hlam : ∀ i : Fin N, ‖lam i‖ ≤ θ) (hR : ∀ i j : Fin N, j ≤ i → R i j = 0)
    (hRf : (1 - θ) / 2 ≤ frobNorm R) (hG : G = Uᴴ * (diagonal lam + R) * U) :
    ‖G ^ (N - 1)‖ ≤ (frobNorm R * ((1 + θ) / (1 - θ))) ^ (N - 1) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h := triangular_schur_pow_bound hU hθ0 hθ1 hlam hR hG (N - 1)
  rw [max_eq_right (one_le_pow₀ (by rw [le_div_iff₀ h1θ]; linarith)), ← mul_pow] at h
  convert h using 2; field_simp [h1θ.ne']
theorem nilpotentShift_pow_apply (N m : ℕ) (i j : Fin N) :
    ((nilpotentShift N) ^ m) i j = if (i : ℕ) + m = (j : ℕ) then 1 else 0 := by
  induction m generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; simp [Fin.ext_iff]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, nilpotentShift_apply]; split_ifs with h
    · exact (Finset.sum_eq_single ⟨(i : ℕ) + m, by omega⟩ (fun r _ hr ↦ by
        split_ifs with h1 <;> simp_all [Fin.ext_iff]) (by simp)).trans
        (by simp [show (i : ℕ) + m + 1 = (j : ℕ) by omega])
    · exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> first | omega | simp
theorem nilpotentShift_pow_eq_zero {N m : ℕ} (hm : N ≤ m) : (nilpotentShift N) ^ m = 0 := by
  ext i j; rw [nilpotentShift_pow_apply, Matrix.zero_apply, ite_eq_right_iff.mpr (by omega)]
theorem spectrum_jordanBlock {N : ℕ} (hN : 0 < N) (q : ℝ) :
    spectrum ℂ (jordanBlock N q) = {(-q : ℂ)} := by
  have hSchur : star (1 : Matrix (Fin N) (Fin N) ℂ) * jordanBlock N q * 1 =
      diagonal (fun _ : Fin N ↦ (-q : ℂ)) + ((1 + q : ℝ) : ℂ) • nilpotentShift N := by
    rw [star_one, one_mul, mul_one, jordanBlock_def, real_smul_matrix, real_smul_matrix]
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [spectrum_eq_range_diag_of_schur (Submonoid.one_mem _) hSchur (isDiag_diagonal _)
    fun i j hji ↦ by simp [nilpotentShift_apply, show (i : ℕ) + 1 ≠ (j : ℕ) by omega]]
  ext z; simp only [mem_range, diagonal_apply_eq, mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, hN⟩, h.symm⟩⟩
/-- Exact entrywise binomial formula for powers of $\mathbb{J}_q$ (`\label{eq:Jordan}`). -/
theorem jordanBlock_pow_apply (N : ℕ) (q : ℝ) (m : ℕ) (i j : Fin N) :
    ((jordanBlock N q) ^ m) i j =
      if (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) - (i : ℕ) ≤ m then
        (Nat.choose m ((j : ℕ) - (i : ℕ)) : ℂ) * (-q : ℂ) ^ (m - ((j : ℕ) - (i : ℕ))) *
          (1 + (q : ℂ)) ^ ((j : ℕ) - (i : ℕ))
      else 0 := by
  let A := (-q : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let B := (1 + (q : ℂ)) • nilpotentShift N
  have hAB : Commute B A := ((Commute.one_left _).smul_left _ |>.smul_right _).symm
  rw [show jordanBlock N q = B + A by
    rw [jordanBlock_def, real_smul_matrix, real_smul_matrix, add_comm]; simp [A, B],
    hAB.add_pow, Matrix.sum_apply, Finset.sum_congr rfl fun k _ ↦ show
      (B ^ k * A ^ (m - k) * (m.choose k : Matrix (Fin N) (Fin N) ℂ)) i j =
        if (i : ℕ) + k = (j : ℕ) then
          (m.choose k : ℂ) * (-q : ℂ) ^ (m - k) * (1 + (q : ℂ)) ^ k else 0 from by
      rw [show B ^ k * A ^ (m - k) = ((-q : ℂ) ^ (m - k) * (1 + (q : ℂ)) ^ k) •
        (nilpotentShift N) ^ k by simp only [A, B, smul_pow, one_pow, Matrix.mul_smul,
          mul_one, smul_smul], ← nsmul_eq_mul', Matrix.smul_apply, nsmul_eq_mul,
        Matrix.smul_apply, smul_eq_mul, nilpotentShift_pow_apply]; split_ifs <;> ring]
  split_ifs with hcond
  · exact (Finset.sum_eq_single ((j : ℕ) - (i : ℕ)) (fun _ _ hk ↦ ite_eq_right_iff.mpr
      (by omega)) (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega))))).trans
      (ite_eq_left_iff.mpr (by omega))
  · exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [ite_eq_right_iff.mpr (by omega)]
/-- Exponential growth in $N$ of $\|\mathbb{J}_q^{N-1}\|$ (`\label{eq:Jordan}`). -/
theorem pow_le_l2_opNorm_jordanBlock {N : ℕ} (hN : 0 < N) {q : ℝ} (hq : -1 ≤ q) :
    (1 + q) ^ (N - 1) ≤ ‖(jordanBlock N q) ^ (N - 1)‖ := by
  have h01 := jordanBlock_pow_apply N q (N - 1) ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN one_pos⟩
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨Nat.zero_le _, le_rfl⟩ hc] at h01
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_self, pow_zero, Nat.cast_one, one_mul] at h01
  have hle := norm_apply_le_l2_opNorm ((jordanBlock N q) ^ (N - 1)) ⟨0, hN⟩
    ⟨N - 1, Nat.sub_lt hN one_pos⟩
  rw [h01, norm_pow, show (1 + (q : ℂ)) = ((1 + q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hle; exact hle
theorem jordanBlock_pow_unbounded_in_dim {q : ℝ} (hq : 0 < q) (C : ℝ) :
    ∃ N : ℕ, 0 < N ∧ C < ‖(jordanBlock N q) ^ (N - 1)‖ := by
  let k : ℕ := Nat.floor (max 0 C / q) + 1; refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  have hk : max 0 C < (k : ℝ) * q :=
    (div_lt_iff₀ hq).mp (by simpa [k] using Nat.lt_floor_add_one (max 0 C / q))
  have hpow := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q) k
  have hle := pow_le_l2_opNorm_jordanBlock (Nat.succ_pos k) (by linarith : (-1 : ℝ) ≤ q)
  rw [Nat.succ_sub_one] at hle; rw [Nat.add_sub_cancel]; linarith [le_max_right 0 C]
theorem nilpotentShift_add_conjTranspose (N : ℕ) :
    nilpotentShift N + (nilpotentShift N)ᴴ = tridiagUnit ℂ N := by
  ext i j
  simp only [Matrix.add_apply, conjTranspose_apply, nilpotentShift_apply, tridiagUnit_apply]
  by_cases hij : (i : ℕ) + 1 = (j : ℕ)
  · simp [hij, show (j : ℕ) + 1 ≠ (i : ℕ) by omega]
  · by_cases hji : (j : ℕ) + 1 = (i : ℕ) <;> simp [hij, hji]
/-- Sharp upper Loewner bound $\mathbb{J}_0 + \mathbb{J}_0^* \le 2\cos(\pi / (N + 1)) I_N$. -/
theorem tridiagUnit_complex_le {N : ℕ} (hN : 0 < N) : Matrix.tridiagUnit ℂ N ≤
    (2 * Real.cos (Real.pi / ((N : ℝ) + 1))) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hTc_herm : (tridiagUnit ℂ N).IsHermitian := by
    rw [IsHermitian, ← nilpotentShift_add_conjTranspose, conjTranspose_add,
      conjTranspose_conjTranspose, add_comm]
  let lam0 : ℝ := 2 * Real.cos (Real.pi / ((N : ℝ) + 1))
  have heig : ∀ i : Fin N, hTc_herm.eigenvalues i ∈ Set.Icc (-2 : ℝ) lam0 := fun i ↦ by
    set μ := hTc_herm.eigenvalues i; let v : Fin N → ℂ := (hTc_herm.eigenvectorBasis i).ofLp
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      simpa [WithLp.ofLp_injective 2 h0] using hTc_herm.eigenvectorBasis.norm_eq_one i
    have hmul : tridiagUnit ℂ N *ᵥ v = (μ : ℂ) • v := by
      ext r; simpa [Complex.real_smul] using congrFun (hTc_herm.mulVec_eigenvectorBasis i) r
    have hre : tridiagUnit ℝ N *ᵥ (fun j ↦ (v j).re) = μ • (fun j ↦ (v j).re) := by
      ext r; simpa [mulVec, dotProduct, tridiagUnit_apply, apply_ite Complex.re,
        Complex.re_sum, Complex.re_ofReal_mul] using congrArg Complex.re (congrFun hmul r)
    have him : tridiagUnit ℝ N *ᵥ (fun j ↦ (v j).im) = μ • (fun j ↦ (v j).im) := by
      ext r; simpa [mulVec, dotProduct, tridiagUnit_apply, apply_ite Complex.im,
        Complex.im_sum, Complex.im_ofReal_mul] using congrArg Complex.im (congrFun hmul r)
    have hdet0 : (μ • (1 : Matrix (Fin N) (Fin N) ℝ) - tridiagUnit ℝ N).det = 0 := by
      rw [← exists_mulVec_eq_zero_iff]; by_cases h0 : (fun j ↦ (v j).re) = 0
      · exact ⟨_, fun hi ↦ hv_ne (by ext j; exact Complex.ext (congrFun h0 j) (congrFun hi j)),
          by rw [sub_mulVec, smul_mulVec, one_mulVec, him, sub_self]⟩
      · exact ⟨_, h0, by rw [sub_mulVec, smul_mulVec, one_mulVec, hre, sub_self]⟩
    obtain ⟨k, hk⟩ := (det_smul_one_sub_tridiagUnit_eq_zero_iff N μ).mp hdet0
    have hanti := (tridiagEigenvalue_strictAnti N).antitone
      (show (⟨0, hN⟩ : Fin N) ≤ k from Nat.zero_le _)
    rw [hk]; exact ⟨(tridiagEigenvalue_mem_Ioo k.isLt).1.le,
      hanti.trans_eq (by rw [tridiagEigenvalue_def]; simp [lam0])⟩
  let L : Matrix (Fin N) (Fin N) ℂ := (1 / 2 : ℝ) • tridiagUnit ℂ N
  have hLsum : Lᴴ * 1 + 1 * L = tridiagUnit ℂ N := by
    rw [mul_one, one_mul]; dsimp [L]
    rw [conjTranspose_smul, star_trivial, hTc_herm.eq, ← add_smul]; norm_num
  rw [← hLsum]; refine (semiBounded_iff_re_weightedNumericalRange_le PosDef.one L
    (Real.cos (Real.pi / ((N : ℝ) + 1)))).mpr fun z hz ↦ ?_
  rw [weightedNumericalRange_one, show L = ((1 / 2 : ℝ) : ℂ) • tridiagUnit ℂ N from
    real_smul_matrix _ _, numericalRange_smul] at hz
  rcases hz with ⟨w, hw, rfl⟩
  have hw_re := (hTc_herm.re_mem_Icc_of_eigenvalues_mem_Icc heig hw).2
  dsimp only [lam0] at hw_re; rw [RCLike.re_to_complex] at hw_re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; linarith
/-- Strict dissipativity of `oneSidedDiff N Δx` (`\label{eq:transport}`, line 539). -/
theorem oneSidedDiff_strictly_dissipative {N : ℕ} (hN : 0 < N) {Δx : ℝ} (hΔx : 0 < Δx) :
    (oneSidedDiff N Δx)ᴴ + oneSidedDiff N Δx ≤ (-2 * Δx⁻¹ *
      (1 - Real.cos (Real.pi / ((N : ℝ) + 1)))) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hsum : (oneSidedDiff N Δx)ᴴ + oneSidedDiff N Δx =
      (Δx⁻¹ : ℝ) • ((-2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ) + tridiagUnit ℂ N) := by
    rw [oneSidedDiff_def, conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_neg,
      conjTranspose_one, ← smul_add]; congr 1; rw [← nilpotentShift_add_conjTranspose]
    ext i j; simp [real_smul_matrix]; ring
  have hpos := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr (tridiagUnit_complex_le hN))).smul
    (inv_pos.mpr hΔx).le
  rw [← nonneg_iff_posSemidef] at hpos; rw [hsum, ← sub_nonneg]
  convert hpos using 1; ext i j; simp [real_smul_matrix]; split_ifs <;> ring
/-- Specialization of `oneSidedDiff_strictly_dissipative` for $0 < \Delta x \le 1$ (line 539). -/
theorem oneSidedDiff_strictly_dissipative_of_le_one {N : ℕ} (hN : 0 < N) {Δx : ℝ}
    (hΔx0 : 0 < Δx) (hΔx1 : Δx ≤ 1) : (oneSidedDiff N Δx)ᴴ + oneSidedDiff N Δx ≤
      (-2 * (1 - Real.cos (Real.pi / ((N : ℝ) + 1)))) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  refine (oneSidedDiff_strictly_dissipative hN hΔx0).trans ?_
  have hpos := (PosSemidef.one : (1 : Matrix (Fin N) (Fin N) ℂ).PosSemidef).smul
    (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr ((one_le_inv₀ hΔx0).mpr hΔx1)))
      (sub_nonneg.mpr (Real.cos_le_one (Real.pi / ((N : ℝ) + 1)))))
  rw [← nonneg_iff_posSemidef] at hpos; rw [← sub_nonneg]
  convert hpos using 1; ext i j; simp [real_smul_matrix]; ring
/-- Exact Jordan-block form of Forward Euler on advection (`\label{eq:FE-Jordan}`). -/
theorem rkStep_rkPoly1_oneSidedDiff (N : ℕ) {a Δt Δx : ℝ} (hΔx : Δx ≠ 0) :
    rkStep rkPoly1 Δt (a • oneSidedDiff N Δx) = jordanBlock N (a * (Δt / Δx) - 1) := by
  rw [rkStep_apply, aeval_rkPoly1, oneSidedDiff_def, jordanBlock_def, real_smul_matrix,
    real_smul_matrix, real_smul_matrix, real_smul_matrix, real_smul_matrix]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply, smul_eq_mul]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hΔx]; ring
/-- Failure of spectral analysis for Forward Euler on advection (lines 552–556). -/
theorem forwardEuler_oneSidedDiff_unstable {a Δt Δx : ℝ} (hΔx : Δx ≠ 0)
    (h1 : 1 < a * (Δt / Δx)) (h2 : a * (Δt / Δx) < 2) :
    (∀ (N : ℕ), 0 < N → ∀ lam ∈ spectrum ℂ (rkStep rkPoly1 Δt (a • oneSidedDiff N Δx)),
      ‖lam‖ < 1) ∧ (∀ C : ℝ, ∃ N : ℕ, 0 < N ∧
        C < ‖(rkStep rkPoly1 Δt (a • oneSidedDiff N Δx)) ^ (N - 1)‖) := by
  refine ⟨fun N hN lam hlam ↦ ?_, fun C ↦ ?_⟩
  · rw [rkStep_rkPoly1_oneSidedDiff N hΔx, spectrum_jordanBlock hN, mem_singleton_iff] at hlam
    subst hlam; rw [norm_neg, norm_ofReal_pos (by linarith)]; linarith
  · obtain ⟨N, hN, hC⟩ := jordanBlock_pow_unbounded_in_dim (q := a * (Δt / Δx) - 1) (by linarith) C
    exact ⟨N, hN, by rwa [rkStep_rkPoly1_oneSidedDiff N hΔx]⟩
/-- Real-axis remark on line 562: $|\mathcal{P}_4(-2\sqrt{2})| > 1$. -/
theorem one_lt_norm_rkPoly4_neg_two_sqrt_two :
    1 < ‖Polynomial.aeval (-(2 * Real.sqrt 2 : ℂ)) rkPoly4‖ := by
  have heq : aeval (-(2 * Real.sqrt 2 : ℂ)) rkPoly4 =
      (((23 - 14 * Real.sqrt 2) / 3 : ℝ) : ℂ) := by
    rw [show -(2 * Real.sqrt 2 : ℂ) = (((-(2 * Real.sqrt 2) : ℝ) : ℂ)) by push_cast; rfl]
    simp only [aeval_rkPoly4, Complex.real_smul]; norm_cast
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, hs2],
      show Real.sqrt 2 ^ 4 = 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num,
      hs2]; ring
  have hlt : 14 * Real.sqrt 2 < 20 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [heq, norm_ofReal_pos (by linarith)]; linarith
private lemma nilpotentShift_pow_mulVec_apply {N : ℕ} (r : ℕ) (u : Fin N → ℂ) (k : Fin N) :
    ((nilpotentShift N) ^ r *ᵥ u) k =
      if hk : (k : ℕ) + r < N then u ⟨(k : ℕ) + r, hk⟩ else 0 := by
  rw [mulVec, dotProduct]; simp_rw [nilpotentShift_pow_apply]; split_ifs with hk
  · exact (Finset.sum_eq_single ⟨(k : ℕ) + r, hk⟩ (fun j _ hj ↦ by
      simp [show (k : ℕ) + r ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]) (by simp)).trans
      (by simp)
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show (k : ℕ) + r ≠ (j : ℕ) by omega]
/-- Failure of spectral analysis for RK4 on advection (lines 558–563) at $a\mu = 2 < 2\sqrt{2}$.
-/
theorem rk4_oneSidedDiff_spectral_cfl_unstable {a : ℝ} (ha : 0 < a) :
    (∀ (N : ℕ), 0 < N →
      ∀ lam ∈ spectrum ℂ (rkStep rkPoly4 (2 / (a * N)) (a • oneSidedDiff N (N : ℝ)⁻¹)),
        ‖lam‖ = 1 / 3) ∧ (∀ C : ℝ, ∃ N m : ℕ, 0 < N ∧
      C < ‖(rkStep rkPoly4 (2 / (a * N)) (a • oneSidedDiff N (N : ℝ)⁻¹)) ^ m‖) := by
  constructor
  · intro N hN lam hlam; rw [spectrum_rkStep_eq] at hlam; rcases hlam with ⟨μ, hμ, rfl⟩
    have hSchur : star (1 : Matrix (Fin N) (Fin N) ℂ) * (a • oneSidedDiff N (N : ℝ)⁻¹) * 1 =
        diagonal (fun _ : Fin N ↦ -(a * N : ℂ)) + (a * N : ℂ) • nilpotentShift N := by
      rw [star_one, one_mul, mul_one, oneSidedDiff_def, real_smul_matrix, real_smul_matrix]
      ext i j; by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    rw [spectrum_eq_range_diag_of_schur (Submonoid.one_mem _) hSchur (isDiag_diagonal _)
      fun i j hji ↦ by simp [nilpotentShift_apply, show (i : ℕ) + 1 ≠ (j : ℕ) by omega]] at hμ
    rcases hμ with ⟨_, rfl⟩
    have hval : ((2 / (a * N) : ℝ) : ℂ) * (-(a * N : ℂ)) = (-2 : ℂ) := by
      push_cast; field_simp [Nat.cast_ne_zero.mpr hN.ne', Complex.ofReal_ne_zero.mpr ha.ne']
    simp only [diagonal_apply_eq, hval, aeval_rkPoly4, Complex.real_smul]; norm_num
  · intro C; obtain ⟨m0, hm0⟩ := exists_nat_gt ((max 0 C) / (2 / 3)); let m := m0 + 1
    have hm_gt : C < (5 / 3 : ℝ) ^ m := by
      have hlin := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 / 3)).mp hm0
      have hpow := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 2 / 3) m
      push_cast [m] at hlin hpow ⊢; linarith [le_max_right 0 C]
    let N := 4 * m + 1; have hN : 0 < N := Nat.succ_pos _; refine ⟨N, m, hN, ?_⟩
    let J₀ := nilpotentShift N; let q : ℂ[X] := Polynomial.C 2 * (Polynomial.X - 1)
    let M := rkStep rkPoly4 (2 / (a * N)) (a • oneSidedDiff N (N : ℝ)⁻¹)
    have hM_eq : M = (1 / 3 : ℂ) • 1 + (-2 / 3 : ℂ) • J₀ + (2 : ℂ) • J₀ ^ 2 +
        (-4 / 3 : ℂ) • J₀ ^ 3 + (2 / 3 : ℂ) • J₀ ^ 4 := by
      have harg : (2 / (a * N) : ℝ) • (a • oneSidedDiff N (N : ℝ)⁻¹) = aeval J₀ q := by
        rw [oneSidedDiff_def, smul_smul, smul_smul, show (2 / (a * N)) * a * ((N : ℝ)⁻¹)⁻¹ = 2 by
          field_simp [Nat.cast_ne_zero.mpr hN.ne', ha.ne'], real_smul_matrix]
        simp [J₀, q, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm]
      have hp : (rkPoly4.map (algebraMap ℝ ℂ)).comp q = Polynomial.C (1 / 3 : ℂ) +
          Polynomial.C (-2 / 3) * Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2 +
          Polynomial.C (-4 / 3) * Polynomial.X ^ 3 + Polynomial.C (2 / 3) * Polynomial.X ^ 4 := by
        apply Polynomial.funext; intro z
        simp [q, Polynomial.eval_comp, Polynomial.eval_map_algebraMap]; ring
      change rkStep rkPoly4 (2 / (a * N)) (a • oneSidedDiff N (N : ℝ)⁻¹) = _
      rw [rkStep_apply, harg, aeval_real_eq_map, ← Polynomial.aeval_comp, hp]
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
    let v : Fin N → ℂ := fun k ↦ (-1 : ℂ) ^ (k : ℕ); let u := WithLp.toLp 2 v
    have hM_step : ∀ (w : Fin N → ℂ) (k : Fin N) (hk : (k : ℕ) + 4 < N),
        (∀ r (hr : r ≤ 4), w ⟨(k : ℕ) + r, by omega⟩ = w k * (-1 : ℂ) ^ r) →
        (M *ᵥ w) k = 5 * w k := fun w k hk hw ↦ by
      rw [hM_eq]; dsimp only [J₀]; simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
        one_mulVec, smul_eq_mul]; nth_rw 1 [← pow_one (nilpotentShift N)]
      simp only [nilpotentShift_pow_mulVec_apply, show (k : ℕ) + 1 < N by omega,
        show (k : ℕ) + 2 < N by omega, show (k : ℕ) + 3 < N by omega, hk, ↓reduceDIte,
        hw 1 (by omega), hw 2 (by omega), hw 3 (by omega), hw 4 le_rfl]; ring
    have hM_pow : ∀ r ≤ m, ∀ (k : Fin N) (hk : (k : ℕ) + 4 * r < N),
        ((M ^ r) *ᵥ v) k = (5 : ℂ) ^ r * v k := fun r hr ↦ by
      induction r with | zero => intro k _; simp | succ r ih =>
        intro k hk
        rw [pow_succ', ← mulVec_mulVec, hM_step _ k (by omega), ih (by omega) k (by omega)]
        · ring
        · intro s hs; rw [ih (by omega) _ (by dsimp; omega), ih (by omega) k (by omega)]
          simp only [v, pow_add]; ring
    have hu_sq : ‖u‖ ^ 2 = 4 * (m : ℝ) + 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u, v, N, Nat.cast_add, Nat.cast_mul]
    have hnat : ∀ k : ℕ, 4 * k + 1 ≤ (3 ^ k) ^ 2 := by
      intro k; induction k with | zero => norm_num | succ k ih =>
        exact Nat.le_trans (by omega)
          ((Nat.mul_le_mul_left 9 ih).trans_eq (by rw [pow_succ (3 : ℕ), mul_pow]; ring))
    have hu_le : ‖u‖ ≤ (3 : ℝ) ^ m :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [hu_sq]; exact_mod_cast hnat m)
    have h0 : ((M ^ m).toEuclideanLin u).ofLp ⟨0, hN⟩ = (5 : ℂ) ^ m := by
      change ((M ^ m) *ᵥ v) ⟨0, hN⟩ = _; simpa [v] using hM_pow m le_rfl ⟨0, hN⟩ (by simp [N])
    have h5 : (5 : ℝ) ^ m ≤ ‖M ^ m‖ * ‖u‖ :=
      (show (5 : ℝ) ^ m = ‖((M ^ m).toEuclideanLin u).ofLp ⟨0, hN⟩‖ by
        rw [h0, norm_pow]; norm_num).trans_le
        ((PiLp.norm_apply_le ((M ^ m).toEuclideanLin u) ⟨0, hN⟩).trans
          (norm_toEuclideanLin_le _ _))
    have hupos : 0 < ‖u‖ :=
      lt_of_le_of_ne (norm_nonneg _) fun h ↦ by simp [← h] at hu_sq; linarith
    exact hm_gt.trans_le <| le_of_mul_le_mul_right (calc (5 / 3 : ℝ) ^ m * ‖u‖
      _ ≤ (5 / 3 : ℝ) ^ m * (3 : ℝ) ^ m := by gcongr
      _ = (5 : ℝ) ^ m := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      _ ≤ ‖M ^ m‖ * ‖u‖ := h5) hupos
end TriangularScaling

/-! ### Section 2.2: Resolvent Bound from Power-Boundedness -/
section ResolventBound
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_and_inv_of_factor {G M S : Matrix n n ℂ} {z : ℂ} (hz : z ≠ 0)
    (hG : G = z • M) (h1 : (1 - M) * S = 1) (h2 : S * (1 - M) = 1) :
    IsUnit (z • (1 : Matrix n n ℂ) - G) ∧ (z • (1 : Matrix n n ℂ) - G)⁻¹ = z⁻¹ • S := by
  have hfac : z • (1 : Matrix n n ℂ) - G = z • (1 - M) := by rw [hG, smul_sub]
  have hR1 : (z • (1 : Matrix n n ℂ) - G) * (z⁻¹ • S) = 1 := by
    rw [hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz, one_smul, h1]
  have hR2 : (z⁻¹ • S) * (z • (1 : Matrix n n ℂ) - G) = 1 := by
    rw [hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hz, one_smul, h2]
  exact ⟨isUnit_iff_exists.mpr ⟨z⁻¹ • S, hR1, hR2⟩, inv_eq_right_inv hR1⟩
/-- Resolvent bound from power-boundedness (`\label{eq:resolvent-stable}`, line 574). -/
theorem resolvent_bound_of_pow_l2_opNorm_le {G : Matrix n n ℂ} {C : ℝ}
    (hpow : ∀ m : ℕ, ‖G ^ m‖ ≤ C) {z : ℂ} (hz : 1 < ‖z‖) : IsUnit (z • (1 : Matrix n n ℂ) - G)
      ∧ ‖(z • (1 : Matrix n n ℂ) - G)⁻¹‖ ≤ C / (‖z‖ - 1) := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith); have hz_pos := norm_pos_iff.mpr hz_ne
  let M : Matrix n n ℂ := z⁻¹ • G
  have hM_norm (k : ℕ) : ‖M ^ k‖ ≤ C * (‖z‖⁻¹) ^ k := by
    rw [smul_pow, norm_smul, norm_pow, norm_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hpow k) (pow_nonneg (inv_nonneg.mpr hz_pos.le) k)
  have hgeom : Summable (fun k : ℕ ↦ C * (‖z‖⁻¹) ^ k) := (summable_geometric_of_lt_one
    (inv_nonneg.mpr hz_pos.le) (inv_lt_one_of_one_lt₀ hz)).mul_left C
  have hsum : Summable (fun k : ℕ ↦ M ^ k) := Summable.of_norm_bounded hgeom hM_norm
  let S : Matrix n n ℂ := ∑' k : ℕ, M ^ k
  have hsplit : S = 1 + ∑' k : ℕ, M ^ (k + 1) := by simpa [S] using hsum.tsum_eq_zero_add
  have hMS : M * S = ∑' k : ℕ, M ^ (k + 1) := by
    change ContinuousLinearMap.mul ℂ (Matrix n n ℂ) M (∑' k : ℕ, M ^ k) = _
    rw [ContinuousLinearMap.map_tsum _ hsum]; congr 1; ext k; simp [pow_succ']
  have hSM : S * M = ∑' k : ℕ, M ^ (k + 1) := by
    change (ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip M (∑' k : ℕ, M ^ k) = _
    rw [ContinuousLinearMap.map_tsum _ hsum]; rfl
  obtain ⟨hu, hinv⟩ := isUnit_and_inv_of_factor hz_ne
    (show G = z • M by simp [M, smul_smul, mul_inv_cancel₀ hz_ne])
    (by rw [sub_mul, one_mul, hMS]; nth_rw 1 [hsplit]; rw [add_sub_cancel_right])
    (by rw [mul_sub, mul_one, hSM]; nth_rw 1 [hsplit]; rw [add_sub_cancel_right])
  refine ⟨hu, ?_⟩; rw [hinv, norm_smul, norm_inv]
  have hS_norm : ‖S‖ ≤ C * (1 - ‖z‖⁻¹)⁻¹ := (norm_tsum_le_tsum_norm hsum.norm).trans
    ((Summable.tsum_le_tsum hM_norm hsum.norm hgeom).trans_eq (by rw [tsum_mul_left,
      tsum_geometric_of_lt_one (inv_nonneg.mpr hz_pos.le) (inv_lt_one_of_one_lt₀ hz)]))
  exact (mul_le_mul_of_nonneg_left hS_norm (inv_nonneg.mpr hz_pos.le)).trans_eq
    (by field_simp [hz_pos.ne', (sub_pos.mpr hz).ne'])
/-- Exact resolvent entry for $A_N = N \mathbb{J}_0$ (line 581). -/
theorem resolvent_scaled_nilpotentShift_apply {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : z ≠ 0) :
    IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - (N : ℂ) • nilpotentShift N) ∧
      ((z • (1 : Matrix (Fin N) (Fin N) ℂ) - (N : ℂ) • nilpotentShift N)⁻¹)
          ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN one_pos⟩ = (N : ℂ) ^ (N - 1) / z ^ N := by
  let M : Matrix (Fin N) (Fin N) ℂ := (z⁻¹ * N) • nilpotentShift N
  have hMN : (-M) ^ N = 0 := by
    rw [← neg_one_mul M, (Commute.neg_one_left M).mul_pow, smul_pow,
      nilpotentShift_pow_eq_zero le_rfl, smul_zero, mul_zero]
  let S : Matrix (Fin N) (Fin N) ℂ := ∑ k ∈ Finset.range N, M ^ k
  obtain ⟨hu, hinv⟩ := isUnit_and_inv_of_factor hz (show (N : ℂ) • nilpotentShift N = z • M by
      simp [M, smul_smul, ← mul_assoc, mul_inv_cancel₀ hz])
    (by simpa [S, sub_eq_add_neg] using one_add_mul_geom_sum_neg_of_pow_eq_zero hMN)
    (by simpa [S, sub_eq_add_neg] using geom_sum_neg_mul_one_add_of_pow_eq_zero hMN)
  refine ⟨hu, ?_⟩; rw [hinv, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
  refine (Finset.sum_eq_single (N - 1) (fun k hk _ ↦ ?_)
    (fun hm ↦ False.elim (hm (Finset.mem_range.mpr (Nat.sub_lt hN one_pos))))).trans ?_
  · rw [Finset.mem_range] at hk; rw [smul_pow, Matrix.smul_apply, smul_eq_mul,
      nilpotentShift_pow_apply, ite_eq_right_iff.mpr (by dsimp; omega), mul_zero, mul_zero]
  · simp only [M, smul_pow, Matrix.smul_apply, smul_eq_mul, nilpotentShift_pow_apply]
    rw [ite_eq_left_iff.mpr (by omega), mul_one, mul_pow, inv_pow,
      show z ^ N = z ^ (N - 1) * z by rw [← pow_succ, Nat.sub_add_cancel hN]]; field_simp [hz]
end ResolventBound
end Papers.arxiv_2312_15546
