module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Tadmor, "Runge-Kutta methods are
   stable", arXiv:2312.15546v1, https://arxiv.org/abs/2312.15546. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.LinearAlgebra.Matrix.TridiagonalToeplitz
public import Papers.arxiv_2312_15546.Defs

import PaperLib.Analysis.Matrix.SpectralSet
import TauCeti.Analysis.Matrix.L2OpNorm

/-! # Weighted Numerical Range, Coercivity, and SSP Runge-Kutta Stability
Formalization of §3.1–§3.4 (`Tadmor_RK_is_stable_2023-12-24_.tex`, lines 619–831) of
`arXiv:2312.15546v1` under standard Lean axioms, including a counterexample to the literal
$\Delta x^{-1}$ prefactor in Eq. (3.13) (`\label{eq:centered}`, line 820 vs. line 828). -/

public section
noncomputable section
open Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Pointwise
open scoped Polynomial
namespace Papers.arxiv_2312_15546

private lemma real_smul_matrix {n : Type*} (r : ℝ) (M : Matrix n n ℂ) : r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]
private lemma cos_pi_div_succ_nonneg {N : ℕ} (hN : 0 < N) :
    0 ≤ Real.cos (Real.pi / ((N : ℝ) + 1)) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, show 0 ≤ Real.pi / (N + 1) by positivity],
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by exact_mod_cast Nat.succ_le_succ hN)⟩
private lemma cos_pi_div_succ_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < Real.cos (Real.pi / ((N : ℝ) + 1)) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, show 0 < Real.pi / (N + 1) by positivity],
    div_lt_div_of_pos_left Real.pi_pos two_pos (by exact_mod_cast Nat.lt_succ_of_le hN)⟩
private lemma inner_one_self {n : Type*} [Fintype n] [DecidableEq n] {x : EuclideanSpace ℂ n}
    (hx : ‖x‖ = 1) : ⟪x, (1 : Matrix n n ℂ).toEuclideanLin x⟫_ℂ = 1 := by
  simp [toEuclideanLin, toLpLin_one, inner_self_eq_norm_sq_to_K, hx]
private lemma cfcSqrt_props {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.PosDef) : CFC.sqrt H * (CFC.sqrt H)⁻¹ = 1 ∧ (CFC.sqrt H)⁻¹ * CFC.sqrt H = 1 ∧
      H * (CFC.sqrt H)⁻¹ = CFC.sqrt H ∧ (CFC.sqrt H)⁻¹ * H = CFC.sqrt H := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (hH.isStrictlyPositive.isUnit_cfcSqrt H)
  have h1 := Matrix.mul_nonsing_inv _ hu; have h2 := Matrix.nonsing_inv_mul _ hu
  have hS2 := CFC.sqrt_mul_sqrt_self H (Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef)
  refine ⟨h1, h2,
    by conv_lhs => arg 1; rw [← hS2]
       rw [Matrix.mul_assoc, h1, Matrix.mul_one],
    by conv_lhs => arg 2; rw [← hS2]
       rw [← Matrix.mul_assoc, h2, Matrix.one_mul]⟩

/-! ### §3.1 Weighted Numerical Range Properties and `W(\bbJ_0)` -/
section NumericalRangeProps
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Under $H > 0$, $W_H(A) \subseteq \mathbb{C}$ is compact. -/
theorem isCompact_weightedNumericalRange {H : Matrix n n ℂ} (hH : H.PosDef) (A : Matrix n n ℂ) :
    IsCompact (weightedNumericalRange H A) :=
  (weightedNumericalRange_eq_sqrtConj hH A).symm ▸ Matrix.isCompact_numericalRange _
/-- Under $H > 0$, $W_H(A)$ is convex over $\mathbb{R}$ (Toeplitz–Hausdorff). -/
theorem convex_weightedNumericalRange {H : Matrix n n ℂ} (hH : H.PosDef) (A : Matrix n n ℂ) :
    Convex ℝ (weightedNumericalRange H A) :=
  (weightedNumericalRange_eq_sqrtConj hH A).symm ▸ Matrix.convex_numericalRange _
@[simp] theorem weightedNumericalRange_nonempty_iff {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) : (weightedNumericalRange H A).Nonempty ↔ Nonempty n := by
  rw [weightedNumericalRange_eq_sqrtConj hH, Matrix.numericalRange_nonempty_iff]
omit [Fintype n] [DecidableEq n] in
private lemma skewHermitian_iff_isHermitian_I_smul (M : Matrix n n ℂ) :
    Mᴴ = -M ↔ (Complex.I • M).IsHermitian := by
  change Mᴴ = -M ↔ (Complex.I • M)ᴴ = Complex.I • M
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul]
  exact ⟨fun h ↦ by rw [h, smul_neg, neg_neg], fun h ↦ neg_eq_iff_eq_neg.mp <| by
    simpa only [smul_neg, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using
      congrArg ((-Complex.I) • ·) h⟩
private lemma isHermitian_sqrtConj_iff {H : Matrix n n ℂ} (hH : H.PosDef) (A : Matrix n n ℂ) :
    (sqrtConj H A).IsHermitian ↔ (H * A).IsHermitian := by
  have hS := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  obtain ⟨h1, h2, hHS, hSH⟩ := cfcSqrt_props hH
  have hS2 := CFC.sqrt_mul_sqrt_self H (Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef)
  rw [IsHermitian, sqrtConj_apply, conjTranspose_mul, conjTranspose_mul, hS.eq, hS.inv.eq,
    Matrix.mul_assoc, show (H * A).IsHermitian ↔ Aᴴ * H = H * A by
      change (H * A)ᴴ = H * A ↔ _; rw [conjTranspose_mul, hH.isHermitian.eq]]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (CFC.sqrt H * · * CFC.sqrt H) h; simp only [Matrix.mul_assoc] at this
    rwa [hS2, ← Matrix.mul_assoc (CFC.sqrt H), h1, Matrix.one_mul, h2, Matrix.mul_one,
      ← Matrix.mul_assoc, hS2] at this
  · have := congrArg ((CFC.sqrt H)⁻¹ * · * (CFC.sqrt H)⁻¹) h; simp only [Matrix.mul_assoc] at this
    rwa [hHS, ← Matrix.mul_assoc (CFC.sqrt H)⁻¹ H, hSH] at this
/-- $W_H(A) \subseteq \mathbb{R}$ if and only if $H A$ is Hermitian. -/
theorem forall_mem_weightedNumericalRange_im_eq_zero_iff {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) : (∀ z ∈ weightedNumericalRange H A, z.im = 0) ↔ (H * A).IsHermitian := by
  rw [weightedNumericalRange_eq_sqrtConj hH,
    Matrix.forall_mem_numericalRange_im_eq_zero_iff_isHermitian, isHermitian_sqrtConj_iff hH A]
/-- $W(A) \subseteq i\mathbb{R}$ if and only if $A$ is skew-Hermitian ($A^* = -A$). -/
theorem forall_mem_numericalRange_re_eq_zero_iff_skewHermitian (A : Matrix n n ℂ) :
    (∀ z ∈ A.numericalRange, z.re = 0) ↔ Aᴴ = -A := by
  rw [show (∀ z ∈ A.numericalRange, z.re = 0) ↔ ∀ w ∈ (Complex.I • A).numericalRange, w.im = 0 by
    rw [Matrix.numericalRange_smul]; simp [Complex.mul_im],
    Matrix.forall_mem_numericalRange_im_eq_zero_iff_isHermitian,
    ← skewHermitian_iff_isHermitian_I_smul]
/-- $W_H(A) \subseteq i\mathbb{R}$ if and only if $H A$ is skew-Hermitian. -/
theorem forall_mem_weightedNumericalRange_re_eq_zero_iff {H : Matrix n n ℂ} (hH : H.PosDef)
    (A : Matrix n n ℂ) : (∀ z ∈ weightedNumericalRange H A, z.re = 0) ↔ (H * A)ᴴ = -(H * A) := by
  rw [weightedNumericalRange_eq_sqrtConj hH,
    forall_mem_numericalRange_re_eq_zero_iff_skewHermitian, skewHermitian_iff_isHermitian_I_smul,
    ← sqrtConj_smul, isHermitian_sqrtConj_iff hH, Matrix.mul_smul,
    ← skewHermitian_iff_isHermitian_I_smul]
/-- Real projection of $W_H(A)$ via the $H$-Hermitian part $\frac{1}{2}(A + H^{-1} A^* H)$. -/
theorem image_re_weightedNumericalRange_eq {H : Matrix n n ℂ} (hH : H.PosDef) (A : Matrix n n ℂ) :
    Complex.re '' weightedNumericalRange H A =
      Complex.re '' weightedNumericalRange H ((1 / 2 : ℂ) • (A + H⁻¹ * Aᴴ * H)) := by
  have hS := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  obtain ⟨hmul, _, hHS, _⟩ := cfcSqrt_props hH
  have hHinv : H⁻¹ = (CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹ := Matrix.inv_eq_right_inv (by
    conv_lhs =>
      arg 1; rw [← CFC.sqrt_mul_sqrt_self H (Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef)]
    rw [Matrix.mul_assoc (CFC.sqrt H), ← Matrix.mul_assoc _ (CFC.sqrt H)⁻¹, hmul,
      Matrix.one_mul, hmul])
  rw [weightedNumericalRange_eq_sqrtConj hH, weightedNumericalRange_eq_sqrtConj hH,
    show sqrtConj H ((1 / 2 : ℂ) • (A + H⁻¹ * Aᴴ * H)) = (sqrtConj H A).hermitianPart by
      rw [sqrtConj_smul, sqrtConj_add, Matrix.hermitianPart_def, sqrtConj_apply,
        sqrtConj_apply, conjTranspose_mul, conjTranspose_mul, hS.eq, hS.inv.eq, hHinv]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt H) (CFC.sqrt H)⁻¹ _, hmul, Matrix.one_mul, hHS],
    Matrix.image_re_numericalRange_eq_hermitianPart_re]
end NumericalRangeProps
theorem numericalRange_nilpotentShift_zero : (nilpotentShift 0).numericalRange = ∅ :=
  Matrix.numericalRange_eq_empty_of_isEmpty _
private lemma exp_mul_mem_numericalRange_nilpotentShift {N : ℕ} {z : ℂ}
    (hz : z ∈ (nilpotentShift N).numericalRange) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) * z ∈ (nilpotentShift N).numericalRange := by
  rw [Matrix.mem_numericalRange_iff_exists_dotProduct] at hz ⊢; obtain ⟨x, hx, rfl⟩ := hz
  let y : EuclideanSpace ℂ (Fin N) :=
    WithLp.toLp 2 fun j : Fin N ↦ Complex.exp (Complex.I * ((j : ℕ) : ℂ) * θ) * x j
  have hy_norm : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, y]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖Complex.exp (Complex.I * ((j : ℕ) : ℂ) * θ) * x j‖ ^ 2 = ‖x j‖ ^ 2
    simp [Complex.norm_exp, Complex.mul_re]
  refine ⟨y, ((sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp hy_norm).trans hx, ?_⟩
  simp only [dotProduct, mulVec, Pi.star_apply, y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nilpotentShift_apply]; split_ifs with hij
  · have hc : star (Complex.exp (Complex.I * ((i : ℕ) : ℂ) * θ)) * Complex.exp (Complex.I *
        ((j : ℕ) : ℂ) * θ) = Complex.exp (Complex.I * θ) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp only [map_mul, Complex.conj_I,
        Complex.conj_ofReal, map_natCast, ← Complex.exp_add]; congr 1
      rw [(by exact_mod_cast hij.symm : ((j : ℕ) : ℂ) = ((i : ℕ) : ℂ) + 1)]; ring
    simp only [star_mul, one_mul]; linear_combination (star (x i) * x j) * hc
  · simp
private lemma nilpotentShift_add_conjTranspose (N : ℕ) :
    nilpotentShift N + (nilpotentShift N)ᴴ = Matrix.tridiagUnit ℂ N := by
  ext i j; simp only [Matrix.add_apply, Matrix.conjTranspose_apply, nilpotentShift_apply,
    Matrix.tridiagUnit_apply]
  by_cases h1 : (i : ℕ) + 1 = j <;> by_cases h2 : (j : ℕ) + 1 = i <;> simp [h1, h2]; omega
private lemma hermitianPart_nilpotentShift_eigenvalues_le (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (Matrix.isHermitian_hermitianPart (nilpotentShift N)).eigenvalues i ∈
      Set.Icc (-1 : ℝ) (Real.cos (Real.pi / ((N : ℝ) + 1))) := by
  let hH := Matrix.isHermitian_hermitianPart (nilpotentShift N)
  set μ : ℝ := hH.eigenvalues i; let v : Fin N → ℂ := (hH.eigenvectorBasis i).ofLp
  have hmul : Matrix.tridiagUnit ℂ N *ᵥ v = ((2 * μ : ℝ) : ℂ) • v := by
    have heig : (nilpotentShift N).hermitianPart *ᵥ v = μ • v :=
      hH.mulVec_eigenvectorBasis i
    rw [Matrix.hermitianPart_def, nilpotentShift_add_conjTranspose, Matrix.smul_mulVec] at heig
    ext r; have hr := congrArg (2 * ·) (congrFun heig r); simp only [Pi.smul_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hr ⊢; linear_combination hr
  have hlin : ∀ φ : ℂ →ₗ[ℝ] ℝ, Matrix.tridiagUnit ℝ N *ᵥ (fun j ↦ φ (v j)) =
      (2 * μ) • (fun j ↦ φ (v j)) := fun φ ↦ by
    ext r; simpa only [Matrix.mulVec, dotProduct, Matrix.tridiagUnit_apply, ite_mul, one_mul,
      zero_mul, map_sum, apply_ite φ, map_zero, Pi.smul_apply, smul_eq_mul, ← Complex.real_smul,
      map_smul] using congrArg φ (congrFun hmul r)
  have hdet0 : ((2 * μ) • (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.tridiagUnit ℝ N).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]; by_cases h0 : (fun j ↦ (v j).re) = 0
    · refine ⟨fun j ↦ Complex.imLm (v j), fun h1 ↦ ?_, ?_⟩
      · have hv0 : hH.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 (funext fun j ↦
          Complex.ext (by simpa using congrFun h0 j) (by simpa using congrFun h1 j))
        have hnorm := hH.eigenvectorBasis.norm_eq_one i
        rw [hv0, norm_zero] at hnorm
        exact one_ne_zero hnorm.symm
      · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hlin Complex.imLm, sub_self]
    · exact ⟨fun j ↦ Complex.reLm (v j), h0, by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hlin Complex.reLm, sub_self]⟩
  obtain ⟨k, hk⟩ := (Matrix.det_smul_one_sub_tridiagUnit_eq_zero_iff N (2 * μ)).mp hdet0
  have hlo := (Matrix.tridiagEigenvalue_mem_Ioo k.isLt).1; have hle :=
    (Matrix.tridiagEigenvalue_strictAnti N).antitone
      (show (⟨0, hN⟩ : Fin N) ≤ k from Nat.zero_le _)
  rw [← hk] at hlo hle; simp only [Matrix.tridiagEigenvalue_def, Nat.cast_zero, zero_add,
    one_mul] at hle; exact ⟨by linarith, by linarith⟩
private lemma mem_numericalRange_nilpotentShift_norm_le {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hz : z ∈ (nilpotentShift N).numericalRange) : ‖z‖ ≤ Real.cos (Real.pi / ((N : ℝ) + 1)) := by
  have hp : Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) * z = (‖z‖ : ℂ) := by
    conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_left_comm, ← Complex.exp_add, show Complex.I * ((-Complex.arg z : ℝ) : ℂ) +
      (Complex.arg z : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero, mul_one]
  have hre := (Matrix.IsHermitian.re_mem_Icc_of_eigenvalues_mem_Icc
    (Matrix.isHermitian_hermitianPart (nilpotentShift N))
    (hermitianPart_nilpotentShift_eigenvalues_le N hN)
    (Matrix.ofReal_re_mem_numericalRange_hermitianPart (hp ▸
      exp_mul_mem_numericalRange_nilpotentShift hz (-Complex.arg z)))).2
  rwa [RCLike.re_to_complex, Complex.ofReal_re] at hre
private lemma cos_pi_div_mem_numericalRange_nilpotentShift (N : ℕ) (hN : 0 < N) :
    (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ) ∈ (nilpotentShift N).numericalRange := by
  set r := Real.cos (Real.pi / ((N : ℝ) + 1)); let k₀ : Fin N := ⟨0, hN⟩
  let v : Fin N → ℝ :=
    fun j ↦ (Polynomial.Chebyshev.U ℝ (j : ℕ)).eval (Matrix.tridiagEigenvalue N k₀ / 2)
  have hv : (fun j ↦ (v j : ℂ)) ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 k₀; simp [v, k₀, Polynomial.Chebyshev.U_zero] at h00
  have hmul : (nilpotentShift N).hermitianPart *ᵥ (fun j ↦ (v j : ℂ)) =
      (r : ℂ) • fun j ↦ (v j : ℂ) := by
    rw [Matrix.hermitianPart_def, nilpotentShift_add_conjTranspose, Matrix.smul_mulVec]
    ext j; have hj := congrArg (Complex.ofReal : ℝ → ℂ)
      (congrFun (Matrix.tridiagUnit_mulVec_chebyshevU N k₀) j)
    have heig : Matrix.tridiagEigenvalue N k₀ = 2 * r := by
      simp [r, k₀, Matrix.tridiagEigenvalue_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.tridiagUnit_apply, Complex.ofReal_sum,
      apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, one_mul,
      zero_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Pi.smul_apply, smul_eq_mul, heig,
      v] at hj ⊢
    linear_combination (1 / 2 : ℂ) * hj
  obtain ⟨w, hw, hwr⟩ : r ∈ Complex.re '' (nilpotentShift N).numericalRange := by
    rw [Matrix.image_re_numericalRange_eq_hermitianPart_re]
    exact ⟨(r : ℂ), Matrix.mem_numericalRange_of_mulVec_eq_smul hmul hv, rfl⟩
  have him : w.im = 0 := by
    have hnsq : w.re ^ 2 + w.im ^ 2 ≤ r ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg w) (mem_numericalRange_nilpotentShift_norm_le hN hw) 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
      nlinarith
    have him2 : w.im ^ 2 ≤ 0 := by rw [hwr] at hnsq; linarith
    exact sq_eq_zero_iff.mp (le_antisymm him2 (sq_nonneg _))
  rwa [show (r : ℂ) = w from Complex.ext (by simpa using hwr.symm) (by simpa using him.symm)]
/-- Exact numerical range of $\mathbb{J}_0$ for $N > 0$ (`\label{eq:W-of-J}`):
$W(\mathbb{J}_0) = \overline{B}_{\cos(\pi/(N+1))}(0)$. -/
theorem numericalRange_nilpotentShift {N : ℕ} (hN : 0 < N) : (nilpotentShift N).numericalRange =
    Metric.closedBall (0 : ℂ) (Real.cos (Real.pi / ((N : ℝ) + 1))) := by
  set r := Real.cos (Real.pi / ((N : ℝ) + 1)); have hr0 := cos_pi_div_succ_nonneg hN
  ext z; rw [Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun hz ↦ mem_numericalRange_nilpotentShift_norm_le hN hz, fun hz ↦ ?_⟩
  have hr_mem := cos_pi_div_mem_numericalRange_nilpotentShift N hN
  rcases hr0.eq_or_lt with h0 | hr_pos
  · rw [norm_le_zero_iff.mp (hz.trans_eq h0.symm)]; simpa [← h0] using hr_mem
  · set θ := Complex.arg z; set ζ := Complex.exp (Complex.I * (θ : ℂ))
    have hneg : -(ζ * (r : ℂ)) ∈ (nilpotentShift N).numericalRange := by
      have hpi := exp_mul_mem_numericalRange_nilpotentShift hr_mem (θ + Real.pi)
      rwa [show Complex.I * ((θ + Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + (Real.pi : ℂ) *
        Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one,
        neg_mul] at hpi
    let t₁ := (r + ‖z‖) / (2 * r); let t₂ := (r - ‖z‖) / (2 * r)
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have ht1 : 0 ≤ t₁ := div_nonneg (by linarith [norm_nonneg z]) (by positivity)
    have ht2 : 0 ≤ t₂ := div_nonneg (by linarith) (by positivity)
    have hsum : t₁ + t₂ = 1 := by simp only [t₁, t₂]; field_simp [hr_ne]; ring
    have hcomb := (Matrix.convex_numericalRange (nilpotentShift N))
      (exp_mul_mem_numericalRange_nilpotentShift hr_mem θ) hneg ht1 ht2 hsum
    have hdiff : ((t₁ : ℂ) - (t₂ : ℂ)) * (r : ℂ) = (‖z‖ : ℂ) := by exact_mod_cast
      (by simp only [t₁, t₂]; field_simp [hr_ne]; ring : (t₁ - t₂) * r = ‖z‖)
    rwa [show t₁ • (ζ * (r : ℂ)) + t₂ • (-(ζ * (r : ℂ))) = (((t₁ : ℂ) - (t₂ : ℂ)) * (r : ℂ)) * ζ
      by rw [Complex.real_smul, Complex.real_smul]; ring, hdiff, show (‖z‖ : ℂ) * ζ = z by
        dsimp only [ζ]; rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I z] at hcomb
/-- Exact numerical radius of $\mathbb{J}_0$ for $N > 0$: $r(\mathbb{J}_0) = \cos(\pi/(N+1))$. -/
theorem numericalRadius_nilpotentShift {N : ℕ} (hN : 0 < N) :
    (nilpotentShift N).numericalRadius = Real.cos (Real.pi / ((N : ℝ) + 1)) := by
  have hr0 := cos_pi_div_succ_nonneg hN
  refine le_antisymm ((Matrix.numericalRadius_le_iff hr0).mpr fun z hz ↦ ?_) ?_
  · rwa [numericalRange_nilpotentShift hN, Metric.mem_closedBall, dist_zero_right] at hz
  · have h := Matrix.norm_le_numericalRadius_of_mem
      (cos_pi_div_mem_numericalRange_nilpotentShift N hN)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] at h

/-! ### §3.2 Weighted Halmos Power Inequality, Lax–Wendroff Stability, and Resolvent Bound -/
section HalmosAndResolvent
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma numericalRadius_toEuclideanCLM (A : Matrix n n ℂ) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).numericalRadius = A.numericalRadius := by
  have hr : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).numericalRange = A.numericalRange := by
    ext z; simp [ContinuousLinearMap.mem_numericalRange_iff, Matrix.mem_numericalRange_iff,
      Matrix.toEuclideanCLM_apply]
  rw [ContinuousLinearMap.numericalRadius_def, hr, Matrix.numericalRadius_def]
/-- Halmos's numerical radius power inequality (`\label{eq:Halmos}`): $r(A^m) \le r(A)^m$. -/
theorem numericalRadius_pow_le (A : Matrix n n ℂ) (m : ℕ) :
    (A ^ m).numericalRadius ≤ A.numericalRadius ^ m := by
  rw [← numericalRadius_toEuclideanCLM (A ^ m), ← numericalRadius_toEuclideanCLM A, map_pow]
  exact ContinuousLinearMap.numericalRadius_pow_le _ m
/-- Weighted Halmos inequality (`\label{eq:weighted-Halmos}`): $r_H(G^m) \le r_H(G)^m$. -/
theorem weightedNumericalRadius_pow_le {H : Matrix n n ℂ} (hH : H.PosDef) (G : Matrix n n ℂ)
    (m : ℕ) : weightedNumericalRadius H (G ^ m) ≤ weightedNumericalRadius H G ^ m := by
  rw [weightedNumericalRadius_eq_sqrtConj hH, weightedNumericalRadius_eq_sqrtConj hH,
    sqrtConj_pow hH]; exact numericalRadius_pow_le _ m
/-- Weighted Lax–Wendroff bound: $r_H(G) \le 1 \implies \|G^m\|_H \le 2$ for all $m$. -/
theorem weightedOpNorm_pow_le_two_of_weightedNumericalRadius_le_one {H : Matrix n n ℂ}
    (hH : H.PosDef) {G : Matrix n n ℂ} (hG : weightedNumericalRadius H G ≤ 1) (m : ℕ) :
    weightedOpNorm H (G ^ m) ≤ 2 := by
  have := (weightedNumericalRadius_pow_le hH G m).trans
    (pow_le_one₀ (weightedNumericalRadius_nonneg hH G) hG)
  linarith [weightedOpNorm_le_two_mul_weightedNumericalRadius hH (G ^ m)]
/-- Unweighted Lax–Wendroff stability (`\label{eq:LW-stability}`):
$r(G) \le 1 \implies \|G^m\| \le 2$. -/
theorem l2_opNorm_pow_le_two_of_numericalRadius_le_one {G : Matrix n n ℂ}
    (hG : G.numericalRadius ≤ 1) (m : ℕ) : ‖G ^ m‖ ≤ 2 := by
  simpa using weightedOpNorm_pow_le_two_of_weightedNumericalRadius_le_one
    (Matrix.PosDef.one (n := n) (R := ℂ)) (by simpa using hG) m
/-- Weighted Lax–Wendroff $\ell^2$ stability (`\label{eq:weighted-Halmos}`):
$\|G^m\| \le 2 K_H$. -/
theorem l2_opNorm_pow_le_of_weightedNumericalRadius_le_one {H : Matrix n n ℂ} {K_H : ℝ}
    (hH : H.PosDef) (hK : 0 < K_H) (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H)
    (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ)) {G : Matrix n n ℂ}
    (hG : weightedNumericalRadius H G ≤ 1) (m : ℕ) : ‖G ^ m‖ ≤ 2 * K_H := by
  nlinarith [weightedOpNorm_pow_le_two_of_weightedNumericalRadius_le_one hH hG m,
    l2_opNorm_le_mul_weightedOpNorm hH hK hlo hhi (G ^ m)]
private lemma infDist_pos_of_notMem {A : Matrix n n ℂ} {z : ℂ} [Nonempty n]
    (hz : z ∉ A.numericalRange) : 0 < Metric.infDist z A.numericalRange :=
  (A.isCompact_numericalRange.isClosed.notMem_iff_infDist_pos
    (Matrix.numericalRange_nonempty_iff.mpr inferInstance)).mp hz
private lemma infDist_le_norm_sub_toEuclideanLin {A : Matrix n n ℂ} {z : ℂ}
    (x : EuclideanSpace ℂ n) :
    Metric.infDist z A.numericalRange * ‖x‖ ≤ ‖(z • 1 - A).toEuclideanLin x‖ := by
  by_cases hx : x = 0; · simp [hx]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℂ n := (‖x‖ : ℂ)⁻¹ • x
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos,
      inv_mul_cancel₀ hx_pos.ne']
  have hd : Metric.infDist z A.numericalRange ≤ ‖⟪u, (z • 1 - A).toEuclideanLin u⟫_ℂ‖ := by
    have hquad : ⟪u, (z • 1 - A).toEuclideanLin u⟫_ℂ = z - ⟪u, A.toEuclideanLin u⟫_ℂ := by
      have h1 : (z • (1 : Matrix n n ℂ) - A).toEuclideanLin =
          z • (1 : Matrix n n ℂ).toEuclideanLin - A.toEuclideanLin := by
        rw [map_sub, map_smul]
      rw [h1, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right, inner_smul_right,
        inner_one_self hu1, mul_one]
    rw [hquad]
    exact (Metric.infDist_le_dist_of_mem
      (Matrix.mem_numericalRange_iff.mpr ⟨u, hu1, rfl⟩)).trans_eq (Complex.dist_eq _ _)
  have hlin : ‖(z • 1 - A).toEuclideanLin x‖ = ‖x‖ * ‖(z • 1 - A).toEuclideanLin u‖ := by
    conv_lhs => rw [(smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne') x).symm]
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
  rw [hlin, mul_comm (Metric.infDist z A.numericalRange) ‖x‖]
  exact mul_le_mul_of_nonneg_left (hd.trans ((norm_inner_le_norm u _).trans_eq
    (by simp [hu1]))) hx_pos.le
theorem isUnit_smul_one_sub_of_notMem_numericalRange {A : Matrix n n ℂ} {z : ℂ}
    (hz : z ∉ A.numericalRange) : IsUnit (z • (1 : Matrix n n ℂ) - A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; by_cases hn : Nonempty n
  · have hd_pos := infDist_pos_of_notMem hz; rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨v, hv_ne, hv0⟩
    have h0 := infDist_le_norm_sub_toEuclideanLin (A := A) (z := z) (WithLp.toLp 2 v)
    rw [show (z • 1 - A).toEuclideanLin (WithLp.toLp 2 v) = 0 by
      change WithLp.toLp 2 ((z • 1 - A) *ᵥ v) = 0; rw [hv0]; rfl, norm_zero] at h0
    have hnorm0 : ‖WithLp.toLp 2 v‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (WithLp.toLp 2 v)]) (norm_nonneg _)
    exact hv_ne (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm0))
  · have : IsEmpty n := not_nonempty_iff.mp hn; simp [Matrix.det_isEmpty]
/-- Resolvent bound outside $W(A)$: $\|(z I - A)^{-1}\| \le \mathrm{dist}(z, W(A))^{-1}$. -/
theorem l2_opNorm_inv_sub_le_inv_infDist {A : Matrix n n ℂ} {z : ℂ} (hz : z ∉ A.numericalRange) :
    ‖(z • (1 : Matrix n n ℂ) - A)⁻¹‖ ≤ (Metric.infDist z A.numericalRange)⁻¹ := by
  by_cases hn : Nonempty n
  · have hd_pos := infDist_pos_of_notMem hz; have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_smul_one_sub_of_notMem_numericalRange hz)
    rw [l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hd_pos.le) ?_
    intro y; let x : EuclideanSpace ℂ n := ((z • 1 - A)⁻¹).toEuclideanLin y
    have hinv : (z • 1 - A).toEuclideanLin x = y := by
      change (z • 1 - A).toEuclideanLin (((z • 1 - A)⁻¹).toEuclideanLin y) = y
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdet, toLpLin_one,
        LinearMap.id_apply]
    have hle := infDist_le_norm_sub_toEuclideanLin (A := A) (z := z) x
    rw [hinv] at hle
    exact (le_inv_mul_iff₀ hd_pos).mpr hle
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [← Matrix.l2_opNorm_toEuclideanCLM,
      Subsingleton.elim (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((z • 1 - A)⁻¹)) 0, norm_zero]
    exact inv_nonneg.mpr Metric.infDist_nonneg
/-- Kreiss resolvent bound: $r(A) \le 1 \implies \|(z I - A)^{-1}\| \le (|z| - 1)^{-1}$. -/
theorem l2_opNorm_inv_sub_le_of_numericalRadius_le_one {A : Matrix n n ℂ}
    (hA : A.numericalRadius ≤ 1) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖(z • (1 : Matrix n n ℂ) - A)⁻¹‖ ≤ (‖z‖ - 1)⁻¹ := by
  refine (l2_opNorm_inv_sub_le_inv_infDist fun hmem ↦ by
    linarith [(Matrix.norm_le_numericalRadius_of_mem hmem).trans hA]).trans ?_
  by_cases hn : Nonempty n
  · refine inv_anti₀ (by linarith) ((Metric.le_infDist
      (Matrix.numericalRange_nonempty_iff.mpr hn)).mpr fun w hw ↦ ?_)
    rw [Complex.dist_eq]
    linarith [(Matrix.norm_le_numericalRadius_of_mem hw).trans hA, norm_sub_norm_le z w]
  · have : IsEmpty n := not_nonempty_iff.mp hn
    simp [Matrix.numericalRange_eq_empty_of_isEmpty, inv_nonneg.mpr (by linarith : 0 ≤ ‖z‖ - 1)]
/-- Weighted Kreiss bound: $r_H(A) \le 1 \implies \|(z I - A)^{-1}\|_H \le (|z| - 1)^{-1}$. -/
theorem weightedOpNorm_inv_sub_le_of_weightedNumericalRadius_le_one {H : Matrix n n ℂ}
    (hH : H.PosDef) {A : Matrix n n ℂ} (hA : weightedNumericalRadius H A ≤ 1)
    {z : ℂ} (hz : 1 < ‖z‖) :
    weightedOpNorm H ((z • (1 : Matrix n n ℂ) - A)⁻¹) ≤ (‖z‖ - 1)⁻¹ := by
  have hsqA : (sqrtConj H A).numericalRadius ≤ 1 := by
    rwa [← weightedNumericalRadius_eq_sqrtConj hH]
  let R := (z • 1 - sqrtConj H A)⁻¹
  have hR : (z • 1 - sqrtConj H A) * R = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_one_sub_of_notMem_numericalRange fun h ↦ by
      linarith [(Matrix.norm_le_numericalRadius_of_mem h).trans hsqA]))
  obtain ⟨hmul, hinv, _, _⟩ := cfcSqrt_props hH
  have hconj_eq : (CFC.sqrt H)⁻¹ * (z • 1 - sqrtConj H A) * CFC.sqrt H = z • 1 - A := by
    calc (CFC.sqrt H)⁻¹ * (z • 1 - sqrtConj H A) * CFC.sqrt H
        = (CFC.sqrt H)⁻¹ * (sqrtConj H (z • 1 - A)) * CFC.sqrt H := by
          rw [sqrtConj_sub, sqrtConj_smul, sqrtConj_one hH]
      _ = z • 1 - A := by
          rw [sqrtConj_apply]
          simp only [Matrix.mul_assoc]
          rw [hinv, Matrix.mul_one, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hinv_eq : (z • 1 - A)⁻¹ = (CFC.sqrt H)⁻¹ * R * CFC.sqrt H := Matrix.inv_eq_right_inv (by
    rw [← hconj_eq]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt H) (CFC.sqrt H)⁻¹ _, hmul, Matrix.one_mul,
      ← Matrix.mul_assoc (z • 1 - sqrtConj H A) R _, hR, Matrix.one_mul, hinv])
  rw [weightedOpNorm_eq_sqrtConj hH, show sqrtConj H ((z • 1 - A)⁻¹) = R by
    rw [hinv_eq, sqrtConj_apply]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.mul_one, ← Matrix.mul_assoc, hmul, Matrix.one_mul]]
  exact l2_opNorm_inv_sub_le_of_numericalRadius_le_one hsqA hz
end HalmosAndResolvent

/-! ### §3.3 Coercivity, Theorem 3.2, Example 3.3, Corollary 3.4, and Remark 3.5 -/
section CoerciveFE
variable {n : Type*} [Fintype n] [DecidableEq n]
theorem absStabilityRegion_rkPoly1_eq :
    absStabilityRegion rkPoly1 = Metric.closedBall (-1 : ℂ) 1 := by
  ext z; rw [mem_absStabilityRegion_iff, aeval_rkPoly1, Metric.mem_closedBall, dist_eq_norm,
    sub_neg_eq_add, add_comm]
theorem weightedNumericalRadius_rkStep_rkPoly1_le_one {H : Matrix n n ℂ} (hH : H.PosDef)
    {Δt : ℝ} {L : Matrix n n ℂ} (hCFL : ((Δt : ℂ) • ·) '' weightedNumericalRange H L ⊆
      absStabilityRegion rkPoly1) : weightedNumericalRadius H (rkStep rkPoly1 Δt L) ≤ 1 := by
  rw [weightedNumericalRadius_eq_sqrtConj hH, Matrix.numericalRadius_le_iff zero_le_one,
    show sqrtConj H (rkStep rkPoly1 Δt L) = (Δt : ℂ) • sqrtConj H L + (1 : ℂ) • 1 by rw [
      rkStep_apply, aeval_rkPoly1, add_comm, sqrtConj_add, sqrtConj_one hH, real_smul_matrix,
      sqrtConj_smul, one_smul], Matrix.numericalRange_smul_add_smul_one,
    ← weightedNumericalRange_eq_sqrtConj hH]
  rintro _ ⟨z, hz, rfl⟩; simpa [mem_absStabilityRegion_iff, add_comm] using hCFL ⟨z, hz, rfl⟩
theorem weightedNorm_rkIterate_rkPoly1_le {H : Matrix n n ℂ} (hH : H.PosDef) {Δt : ℝ}
    {L : Matrix n n ℂ} (hCFL : ((Δt : ℂ) • ·) '' weightedNumericalRange H L ⊆
      absStabilityRegion rkPoly1) (u₀ : EuclideanSpace ℂ n) (m : ℕ) :
    weightedNorm H (rkIterate rkPoly1 Δt L u₀ m) ≤ 2 * weightedNorm H u₀ := by
  rw [rkIterate_apply]; exact (weightedNorm_toEuclideanLin_le hH _ u₀).trans
    (mul_le_mul_of_nonneg_right (weightedOpNorm_pow_le_two_of_weightedNumericalRadius_le_one hH
      (weightedNumericalRadius_rkStep_rkPoly1_le_one hH hCFL) m) (weightedNorm_nonneg H u₀))
/-- **Theorem 3.2** (`\label{thm:coercive-FE}`): $\Delta t\, W_H(L) \subseteq \mathscr{A}_1$
and $K_H^{-1} I \le H \le K_H I$ imply $|u_m|_{\ell^2} \le 2 K_H |u_0|_{\ell^2}$. -/
theorem coercive_forwardEuler_stability {H : Matrix n n ℂ} {K_H : ℝ} (hH : H.PosDef)
    (hK : 0 < K_H) (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H)
    (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ)) {Δt : ℝ} {L : Matrix n n ℂ}
    (hCFL : ((Δt : ℂ) • ·) '' weightedNumericalRange H L ⊆ absStabilityRegion rkPoly1)
    (u₀ : EuclideanSpace ℂ n) (m : ℕ) :
    ‖rkIterate rkPoly1 Δt L u₀ m‖ ≤ 2 * K_H * ‖u₀‖ :=
  (norm_rkIterate_le rkPoly1 Δt L u₀ m).trans (mul_le_mul_of_nonneg_right
    (l2_opNorm_pow_le_of_weightedNumericalRadius_le_one hH hK hlo hhi
      (weightedNumericalRadius_rkStep_rkPoly1_le_one hH hCFL) m) (norm_nonneg u₀))
end CoerciveFE
/-- **Example 3.3** (`\label{eq:W-of-Jq}`): numerical range of $(a \Delta t) \mathbb{D}_N^+$. -/
theorem numericalRange_oneSidedDiff_smul {N : ℕ} (hN : 0 < N) {a Δt Δx : ℝ} (ha : 0 ≤ a)
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) : ((a * Δt) • oneSidedDiff N Δx).numericalRange =
      Metric.closedBall (-(a * (Δt / Δx) : ℂ)) (a * (Δt / Δx) * Real.cos (Real.pi / ((N : ℝ) +
        1))) := by
  set c := a * (Δt / Δx) with hc_def; have hc : 0 ≤ c := mul_nonneg ha (div_nonneg hΔt hΔx.le)
  have hmat : (a * Δt) • oneSidedDiff N Δx = (c : ℂ) • nilpotentShift N + (-c : ℂ) • 1 := by
    rw [oneSidedDiff_def, smul_smul, real_smul_matrix]; ext i j; simp only [Matrix.smul_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, smul_eq_mul, hc_def]; push_cast
    field_simp [hΔx.ne']; ring
  rw [hmat, Matrix.numericalRange_smul_add_smul_one, numericalRange_nilpotentShift hN,
    show (a * (Δt / Δx) : ℂ) = (c : ℂ) by simp only [hc_def]; push_cast; rfl]
  ext w; simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]; constructor
  · rintro ⟨z, hz, rfl⟩; rw [show (c : ℂ) * z + (-c : ℂ) - -(c : ℂ) = (c : ℂ) * z by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hz hc
  · intro hw; rcases eq_or_lt_of_le hc with hc0 | hc_pos
    · exact ⟨0, by simpa using cos_pi_div_succ_nonneg hN, by simpa [← hc0, eq_comm] using hw⟩
    · refine ⟨(w - -(c : ℂ)) / (c : ℂ), ?_, by
        field_simp [Complex.ofReal_ne_zero.mpr hc_pos.ne']; ring⟩
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos,
        div_le_iff₀ hc_pos, mul_comm _ c]; exact hw
private lemma closedBall_neg_subset_neg_one_iff {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    Metric.closedBall (-(c : ℂ)) (c * ρ) ⊆ Metric.closedBall (-1 : ℂ) 1 ↔ c * (1 + ρ) ≤ 2 := by
  refine ⟨fun hsub ↦ ?_, fun hle z hz ↦ ?_⟩
  · have hmem := hsub (show ((-(c + c * ρ) : ℝ) : ℂ) ∈ Metric.closedBall (-(c : ℂ)) (c * ρ) by
      rw [Metric.mem_closedBall, dist_eq_norm, show ((-(c + c * ρ) : ℝ) : ℂ) - -(c : ℂ) =
        -((c * ρ : ℝ) : ℂ) by push_cast; ring, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hc hρ)])
    rw [Metric.mem_closedBall, dist_eq_norm, show ((-(c + c * ρ) : ℝ) : ℂ) - (-1 : ℂ) =
      ((1 - c * (1 + ρ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_le] at hmem; linarith [hmem.1]
  · rw [Metric.mem_closedBall] at hz ⊢
    have hball : |1 - c| + c * ρ ≤ 1 := by
      have := mul_le_of_le_one_right hc hρ1; rcases le_or_gt c 1 with hc1 | hc1 <;>
        [rw [abs_of_nonneg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
    have hdist : dist (-(c : ℂ)) (-1 : ℂ) = |1 - c| := by rw [Complex.dist_eq, show -(c : ℂ) -
      (-1 : ℂ) = ((1 - c : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    linarith [dist_triangle z (-(c : ℂ)) (-1 : ℂ)]
/-- Finite-$N$ CFL characterization for $(a\Delta t) \mathbb{D}_N^+$. -/
theorem oneSidedDiff_cfl_iff {N : ℕ} (hN : 0 < N) {a Δt Δx : ℝ} (ha : 0 ≤ a) (hΔt : 0 ≤ Δt)
    (hΔx : 0 < Δx) : ((a * Δt) • oneSidedDiff N Δx).numericalRange ⊆ absStabilityRegion rkPoly1 ↔
      a * (Δt / Δx) * (1 + Real.cos (Real.pi / ((N : ℝ) + 1))) ≤ 2 := by
  rw [numericalRange_oneSidedDiff_smul hN ha hΔt hΔx, absStabilityRegion_rkPoly1_eq]
  simpa [Complex.ofReal_mul, Complex.ofReal_div] using closedBall_neg_subset_neg_one_iff
    (mul_nonneg ha (div_nonneg hΔt hΔx.le)) (cos_pi_div_succ_nonneg hN) (Real.cos_le_one _)
/-- Uniform-in-$N$ CFL criterion for $(a\Delta t) \mathbb{D}_N^+$:
$a \frac{\Delta t}{\Delta x} \le 1$. -/
theorem oneSidedDiff_uniform_cfl_iff {a Δt Δx : ℝ} (ha : 0 ≤ a) (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) :
    (∀ N : ℕ, 0 < N →
      ((a * Δt) • oneSidedDiff N Δx).numericalRange ⊆ absStabilityRegion rkPoly1) ↔
        a * (Δt / Δx) ≤ 1 := by
  refine ⟨fun hforall ↦ ?_, fun hcfl N hN ↦ ?_⟩
  · have hlim := le_of_tendsto (Filter.Tendsto.const_mul (a * (Δt / Δx))
      (Filter.Tendsto.const_add 1 (Real.continuous_cos.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)))))
      (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ (oneSidedDiff_cfl_iff hN ha hΔt hΔx).mp
        (hforall N hN)⟩); rw [Real.cos_zero] at hlim; linarith
  · rw [oneSidedDiff_cfl_iff hN ha hΔt hΔx]
    nlinarith [Real.cos_le_one (Real.pi / ((N : ℝ) + 1)), mul_nonneg ha (div_nonneg hΔt hΔx.le)]
/-- **Corollary 3.4** (`\label{cor:FE}`): Forward Euler on $a \mathbb{D}_N^+$ under
$a \frac{\Delta t}{\Delta x} \le 1$ satisfies $|u_m|_{\ell^2} \le 2 |u_0|_{\ell^2}$. -/
theorem forwardEuler_oneSidedDiff_stability {N : ℕ} {a Δt Δx : ℝ} (ha : 0 ≤ a) (hΔt : 0 ≤ Δt)
    (hΔx : 0 < Δx) (hcfl : a * (Δt / Δx) ≤ 1) (u₀ : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ‖rkIterate rkPoly1 Δt (a • oneSidedDiff N Δx) u₀ m‖ ≤ 2 * ‖u₀‖ := by
  by_cases hN : 0 < N
  · have hsub : ((Δt : ℂ) • ·) '' weightedNumericalRange (1 : Matrix (Fin N) (Fin N) ℂ)
        (a • oneSidedDiff N Δx) ⊆ absStabilityRegion rkPoly1 := by
      rintro _ ⟨z, hz, rfl⟩
      rw [weightedNumericalRange_one, real_smul_matrix, Matrix.numericalRange_smul] at hz
      rcases hz with ⟨w, hw, rfl⟩; exact (oneSidedDiff_uniform_cfl_iff ha hΔt hΔx).mpr hcfl N hN
        (by rw [real_smul_matrix, Matrix.numericalRange_smul]
            exact ⟨w, hw, by simp [smul_eq_mul, mul_comm, mul_left_comm]⟩)
    simpa using coercive_forwardEuler_stability (Matrix.PosDef.one (n := Fin N) (R := ℂ))
      one_pos (by simp) (by simp) hsub u₀ m
  · have : IsEmpty (Fin N) := ⟨fun i ↦ hN i.pos⟩; rw [Subsingleton.elim (rkIterate _ _ _ _ _)
      (0 : EuclideanSpace ℂ (Fin N)), Subsingleton.elim u₀ 0, norm_zero, mul_zero]
theorem rkStep_rkPoly1_oneSidedDiff_eq_jordanBlock (N : ℕ) {a Δt Δx : ℝ} (hΔx : 0 < Δx) :
    rkStep rkPoly1 Δt (a • oneSidedDiff N Δx) = jordanBlock N (a * (Δt / Δx) - 1) := by
  rw [rkStep_apply, aeval_rkPoly1, oneSidedDiff_def, jordanBlock_def]
  simp only [real_smul_matrix]; ext i j; simp only [Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; push_cast; field_simp [hΔx.ne']; ring
/-- Uniform $\ell^2$ Jordan-block bound (`cor:FE`):
$\|\mathbb{J}_q^m\| \le 2$ for $q \in [-1, 0]$. -/
theorem jordanBlock_power_l2_bound (N : ℕ) {q : ℝ} (hq : q ∈ Set.Icc (-1 : ℝ) 0) (m : ℕ) :
    ‖(jordanBlock N q) ^ m‖ ≤ 2 := by
  have hstep : jordanBlock N q = rkStep rkPoly1 1 ((q + 1) • oneSidedDiff N 1) := by
    simpa using (rkStep_rkPoly1_oneSidedDiff_eq_jordanBlock N (a := q + 1) (Δt := 1) one_pos).symm
  rw [hstep, l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun u₀ ↦ ?_
  simpa [rkIterate_apply] using forwardEuler_oneSidedDiff_stability (by linarith [hq.1])
    zero_le_one one_pos (by linarith [hq.2]) u₀ m
private lemma colL1Norm_one {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    Matrix.colL1Norm (1 : Matrix n n ℂ) j = 1 := by
  rw [Matrix.colL1Norm_def]; simp [Matrix.one_apply, apply_ite norm]
private lemma maxColL1Norm_pow_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (m : ℕ) (hA : Matrix.maxColL1Norm A ≤ 1) : Matrix.maxColL1Norm (A ^ m) ≤ 1 := by
  induction m with
  | zero => rw [pow_zero, Matrix.maxColL1Norm_le_iff]; exact ⟨zero_le_one, fun j ↦ by
      rw [colL1Norm_one]⟩
  | succ m _ =>
    rw [pow_succ, Matrix.maxColL1Norm_le_iff]; refine ⟨zero_le_one, fun j ↦ ?_⟩
    exact ((Matrix.sum_norm_mulVec_le_maxColL1Norm_mul (A ^ m) (fun k ↦ A k j)).trans
      (mul_le_mul_of_nonneg_left (Matrix.colL1Norm_le_maxColL1Norm A j)
        (Matrix.maxColL1Norm_nonneg _))).trans
      (by nlinarith [Matrix.maxColL1Norm_nonneg (A ^ m), Matrix.maxColL1Norm_nonneg A])
theorem maxColL1Norm_jordanBlock_le_one (N : ℕ) {q : ℝ} (hq : q ∈ Set.Icc (-1 : ℝ) 0) :
    Matrix.maxColL1Norm (jordanBlock N q) ≤ 1 := by
  rw [Matrix.maxColL1Norm_le_iff]; refine ⟨zero_le_one, fun j ↦ ?_⟩
  rw [jordanBlock_def, real_smul_matrix, real_smul_matrix]
  have hle := Matrix.colL1Norm_add_le (((-q : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
    (((1 + q : ℝ) : ℂ) • nilpotentShift N) j
  rw [Matrix.colL1Norm_smul, Matrix.colL1Norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hq.2]),
    abs_of_nonneg (by linarith [hq.1]), colL1Norm_one] at hle
  have hJ : Matrix.colL1Norm (nilpotentShift N) j ≤ 1 := by
    rw [Matrix.colL1Norm_def]
    simp only [nilpotentShift_apply, apply_ite norm, norm_one, norm_zero]
    by_cases hj : (j : ℕ) = 0
    · simp [show ∀ i : Fin N, (i : ℕ) + 1 ≠ (j : ℕ) from fun i ↦ by omega]
    · simp [show ∀ i : Fin N, ((i : ℕ) + 1 = (j : ℕ)) ↔ i = (⟨(j : ℕ) - 1, by omega⟩ : Fin N)
        from fun i ↦ by rw [Fin.ext_iff]; simp; omega]
  nlinarith [hq.1]
/-- $\ell^1$ contractivity (`\label{eq:stability-ell1}`):
$\|\mathbb{J}_q^m\|_{\ell^1} \le 1$ for $q \in [-1, 0]$. -/
theorem maxColL1Norm_jordanBlock_pow_le_one (N : ℕ) {q : ℝ} (hq : q ∈ Set.Icc (-1 : ℝ) 0)
    (m : ℕ) : Matrix.maxColL1Norm ((jordanBlock N q) ^ m) ≤ 1 :=
  maxColL1Norm_pow_le _ m (maxColL1Norm_jordanBlock_le_one N hq)
/-- Non-equivalence of $\ell^1$ and $\ell^2$ uniformly in $N$ via the all-ones vector. -/
theorem l1_l2_norm_ones_growth (N : ℕ) :
    (∑ i : Fin N, ‖(fun _ : Fin N ↦ (1 : ℂ)) i‖) = (N : ℝ) ∧
      ‖(WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℂ)) : EuclideanSpace ℂ (Fin N))‖ = Real.sqrt N := by
  refine ⟨by simp, ?_⟩; rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp
section WeakCoercivity
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Weak $\beta$-coercivity (**Remark 3.5**, `\label{eq:coercivity}`): $\beta > 0$ and
$2\,\mathrm{Re}\,\langle L x, x \rangle_H \le -\beta |\langle L x, x \rangle_H|^2$ for
$|x|_H = 1$. -/
def IsWeaklyCoercive (H L : Matrix n n ℂ) (β : ℝ) : Prop := 0 < β ∧ ∀ x : EuclideanSpace ℂ n,
  weightedNorm H x = 1 → 2 * RCLike.re (weightedInner H x (L.toEuclideanLin x)) ≤
    -β * ‖weightedInner H x (L.toEuclideanLin x)‖ ^ 2
theorem isWeaklyCoercive_def (H L : Matrix n n ℂ) (β : ℝ) : IsWeaklyCoercive H L β = (0 < β ∧
    ∀ x : EuclideanSpace ℂ n, weightedNorm H x = 1 → 2 * RCLike.re (weightedInner H x
      (L.toEuclideanLin x)) ≤ -β * ‖weightedInner H x (L.toEuclideanLin x)‖ ^ 2) := by rfl
@[simp, grind =] theorem isWeaklyCoercive_iff {H L : Matrix n n ℂ} {β : ℝ} :
    IsWeaklyCoercive H L β ↔ 0 < β ∧ ∀ x : EuclideanSpace ℂ n, weightedNorm H x = 1 →
      2 * RCLike.re (weightedInner H x (L.toEuclideanLin x)) ≤
        -β * ‖weightedInner H x (L.toEuclideanLin x)‖ ^ 2 := Iff.rfl
/-- Under weak $\beta$-coercivity and $0 \le \Delta t \le \beta$,
$\Delta t\, W_H(L) \subseteq \mathscr{A}_1$. -/
theorem cfl_subset_absStabilityRegion_of_isWeaklyCoercive {H L : Matrix n n ℂ} {β Δt : ℝ}
    (hco : IsWeaklyCoercive H L β) (hΔt₀ : 0 ≤ Δt) (hΔtβ : Δt ≤ β) :
    ((Δt : ℂ) • ·) '' weightedNumericalRange H L ⊆ absStabilityRegion rkPoly1 := by
  rintro _ ⟨z, hz, rfl⟩; obtain ⟨x, hx, rfl⟩ := mem_weightedNumericalRange_iff.mp hz
  set z₀ := weightedInner H x (L.toEuclideanLin x)
  have hzre : 2 * z₀.re ≤ -β * ‖z₀‖ ^ 2 := by simpa using hco.2 x hx
  dsimp only; rw [mem_absStabilityRegion_iff, aeval_rkPoly1, smul_eq_mul]
  have hnormsq : ‖1 + (Δt : ℂ) * z₀‖ ^ 2 = 1 + Δt * (2 * z₀.re + Δt * ‖z₀‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.re_ofReal_mul, Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, zero_add]
    ring
  have hsq : ‖1 + (Δt : ℂ) * z₀‖ ^ 2 ≤ 1 := by
    rw [hnormsq]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hΔt₀
      (show 2 * z₀.re + Δt * ‖z₀‖ ^ 2 ≤ 0 by nlinarith [sq_nonneg ‖z₀‖])]
  nlinarith [norm_nonneg (1 + (Δt : ℂ) * z₀)]
theorem weightedNumericalRadius_rkStep_rkPoly1_le_one_of_isWeaklyCoercive {H : Matrix n n ℂ}
    (hH : H.PosDef) {L : Matrix n n ℂ} {β Δt : ℝ} (hco : IsWeaklyCoercive H L β) (hΔt₀ : 0 ≤ Δt)
    (hΔtβ : Δt ≤ β) : weightedNumericalRadius H (rkStep rkPoly1 Δt L) ≤ 1 :=
  weightedNumericalRadius_rkStep_rkPoly1_le_one hH
    (cfl_subset_absStabilityRegion_of_isWeaklyCoercive hco hΔt₀ hΔtβ)
/-- Strong Levy–Tadmor coercivity $L^* H + H L \le -\beta L^* H L$ (`\label{eq:coercivity-98}`)
implies weak $\beta$-coercivity (`\label{eq:coercivity}`). -/
theorem isWeaklyCoercive_of_le_neg_mul {H : Matrix n n ℂ} (hH : H.PosDef) {L : Matrix n n ℂ}
    {β : ℝ} (hβ : 0 < β) (hle : Lᴴ * H + H * L ≤ (-β : ℝ) • (Lᴴ * H * L)) :
    IsWeaklyCoercive H L β := by
  have hH0 : 0 ≤ H := Matrix.nonneg_iff_posSemidef.mpr hH.posSemidef
  refine ⟨hβ, fun x hx ↦ ?_⟩; rw [re_weightedInner_self_apply_eq hH.isHermitian L x]
  have hloew := re_weightedInner_le_of_le hle x
  have hquad : weightedInner (Lᴴ * H * L) x x = weightedInner H (L.toEuclideanLin x)
      (L.toEuclideanLin x) := by
    rw [weightedInner_apply, weightedInner_apply, Matrix.mul_assoc, toEuclideanLin,
      toLpLin_mul_same, LinearMap.comp_apply, toLpLin_mul_same, LinearMap.comp_apply,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hrhs : RCLike.re (weightedInner ((-β : ℝ) • (Lᴴ * H * L)) x x) =
      -β * weightedNorm H (L.toEuclideanLin x) ^ 2 := by
    rw [real_smul_matrix, weightedInner_apply, map_smul, LinearMap.smul_apply, inner_smul_right,
      ← weightedInner_apply, hquad, weightedInner_self_eq_sq hH0, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
  rw [hrhs] at hloew
  have hcs : ‖weightedInner H x (L.toEuclideanLin x)‖ ≤ weightedNorm H (L.toEuclideanLin x) := by
    rw [weightedInner_eq_inner_sqrt hH0, weightedNorm_eq_norm_sqrt hH0]
    simpa [show ‖(CFC.sqrt H).toEuclideanLin x‖ = 1 by
      rwa [← weightedNorm_eq_norm_sqrt hH0]] using norm_inner_le_norm
      ((CFC.sqrt H).toEuclideanLin x) ((CFC.sqrt H).toEuclideanLin (L.toEuclideanLin x))
  nlinarith [hβ.le, pow_le_pow_left₀ (norm_nonneg _) hcs 2]
end WeakCoercivity

/-! ### §3.4 SSP Runge-Kutta Decompositions, Corollary 3.6, and Centered-Difference Failure -/
theorem rkPoly2_ssp : rkPoly2 = Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) *
    (1 + Polynomial.X) ^ 2 := by
  apply mul_left_cancel₀ (show Polynomial.C (2 : ℝ) ≠ 0 by simp); rw [rkPoly2_eq]
  simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]; norm_num; simp only [map_ofNat]; ring
theorem rkPoly3_ssp : rkPoly3 = Polynomial.C (1 / 3 : ℝ) + Polynomial.C (1 / 2 : ℝ) *
    (1 + Polynomial.X) + Polynomial.C (1 / 6 : ℝ) * (1 + Polynomial.X) ^ 3 := by
  apply mul_left_cancel₀ (show Polynomial.C (6 : ℝ) ≠ 0 by simp); rw [rkPoly3_eq]
  simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]; norm_num; simp only [map_ofNat]; ring
theorem rkPoly4_ssp : rkPoly4 = Polynomial.C (3 / 8 : ℝ) + Polynomial.C (1 / 3 : ℝ) *
    (1 + Polynomial.X) + Polynomial.C (1 / 4 : ℝ) * (1 + Polynomial.X) ^ 2 +
    Polynomial.C (1 / 24 : ℝ) * (1 + Polynomial.X) ^ 4 := by
  apply mul_left_cancel₀ (show Polynomial.C (24 : ℝ) ≠ 0 by simp); rw [rkPoly4_eq]
  simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]; norm_num; simp only [map_ofNat]; ring
section SSPStep
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma wnr_ssp4 {H : Matrix n n ℂ} (hH : H.PosDef) {Δt : ℝ} {L : Matrix n n ℂ}
    (hr1 : weightedNumericalRadius H (rkStep rkPoly1 Δt L) ≤ 1) {P : ℝ[X]} (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (h0 : 0 ≤ c₀) (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃) (h4 : 0 ≤ c₄)
    (hsum : c₀ + c₁ + c₂ + c₃ + c₄ ≤ 1) (hP : P = Polynomial.C c₀ + Polynomial.C c₁ *
      (1 + Polynomial.X) + Polynomial.C c₂ * (1 + Polynomial.X) ^ 2 + Polynomial.C c₃ *
      (1 + Polynomial.X) ^ 3 + Polynomial.C c₄ * (1 + Polynomial.X) ^ 4) :
    weightedNumericalRadius H (rkStep P Δt L) ≤ 1 := by
  set G := rkStep rkPoly1 Δt L
  have hadd (A B : Matrix n n ℂ) : weightedNumericalRadius H (A + B) ≤
      weightedNumericalRadius H A + weightedNumericalRadius H B := by
    simp only [weightedNumericalRadius_eq_sqrtConj hH, sqrtConj_add]
    exact Matrix.numericalRadius_add_le _ _
  have htm (c : ℝ) (k : ℕ) (hc : 0 ≤ c) : weightedNumericalRadius H (c • G ^ k) ≤ c := by
    rw [weightedNumericalRadius_real_smul hH, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc ((weightedNumericalRadius_pow_le hH _ k).trans
      (pow_le_one₀ (weightedNumericalRadius_nonneg hH _) hr1))
  rw [show rkStep P Δt L = c₀ • G ^ 0 + c₁ • G ^ 1 + c₂ • G ^ 2 + c₃ • G ^ 3 + c₄ • G ^ 4 by
    simp [rkStep_apply, hP, G, Algebra.algebraMap_eq_smul_one]]
  linarith [hadd (c₀ • G ^ 0 + c₁ • G ^ 1 + c₂ • G ^ 2 + c₃ • G ^ 3) (c₄ • G ^ 4),
    hadd (c₀ • G ^ 0 + c₁ • G ^ 1 + c₂ • G ^ 2) (c₃ • G ^ 3),
    hadd (c₀ • G ^ 0 + c₁ • G ^ 1) (c₂ • G ^ 2), hadd (c₀ • G ^ 0) (c₁ • G ^ 1),
    htm c₀ 0 h0, htm c₁ 1 h1, htm c₂ 2 h2, htm c₃ 3 h3, htm c₄ 4 h4]
theorem weightedNumericalRadius_rkStep_rkPoly2_le_one {H : Matrix n n ℂ} (hH : H.PosDef)
    {Δt : ℝ} {L : Matrix n n ℂ} (hr1 : weightedNumericalRadius H (rkStep rkPoly1 Δt L) ≤ 1) :
    weightedNumericalRadius H (rkStep rkPoly2 Δt L) ≤ 1 :=
  wnr_ssp4 hH hr1 (1 / 2) 0 (1 / 2) 0 0 (by norm_num) le_rfl (by norm_num) le_rfl le_rfl
    (by norm_num) (by rw [rkPoly2_ssp]; simp)
theorem weightedNumericalRadius_rkStep_rkPoly3_le_one {H : Matrix n n ℂ} (hH : H.PosDef)
    {Δt : ℝ} {L : Matrix n n ℂ} (hr1 : weightedNumericalRadius H (rkStep rkPoly1 Δt L) ≤ 1) :
    weightedNumericalRadius H (rkStep rkPoly3 Δt L) ≤ 1 :=
  wnr_ssp4 hH hr1 (1 / 3) (1 / 2) 0 (1 / 6) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
    le_rfl (by norm_num) (by rw [rkPoly3_ssp]; simp)
theorem weightedNumericalRadius_rkStep_rkPoly4_le_one {H : Matrix n n ℂ} (hH : H.PosDef)
    {Δt : ℝ} {L : Matrix n n ℂ} (hr1 : weightedNumericalRadius H (rkStep rkPoly1 Δt L) ≤ 1) :
    weightedNumericalRadius H (rkStep rkPoly4 Δt L) ≤ 1 :=
  wnr_ssp4 hH hr1 (3 / 8) (1 / 3) (1 / 4) 0 (1 / 24) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by rw [rkPoly4_ssp]; simp)
/-- **Corollary 3.6** (`\label{cor:SSP}`): $r_H(I + \Delta t L) \le 1$ implies stability for
RK2, RK3, and RK4. -/
theorem ssp_rk_stability_of_rk1 {H : Matrix n n ℂ} {K_H : ℝ} (hH : H.PosDef) (hK : 0 < K_H)
    (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H) (hhi : H ≤ (K_H : ℝ) • (1 : Matrix n n ℂ))
    {Δt : ℝ} {L : Matrix n n ℂ} (hr1 : weightedNumericalRadius H (rkStep rkPoly1 Δt L) ≤ 1)
    {P : ℝ[X]} (hP : P = rkPoly2 ∨ P = rkPoly3 ∨ P = rkPoly4) (u₀ : EuclideanSpace ℂ n) (m : ℕ) :
    weightedNorm H (rkIterate P Δt L u₀ m) ≤ 2 * weightedNorm H u₀ ∧
      ‖rkIterate P Δt L u₀ m‖ ≤ 2 * K_H * ‖u₀‖ := by
  have hrP : weightedNumericalRadius H (rkStep P Δt L) ≤ 1 := by
    rcases hP with rfl | rfl | rfl
    · exact weightedNumericalRadius_rkStep_rkPoly2_le_one hH hr1
    · exact weightedNumericalRadius_rkStep_rkPoly3_le_one hH hr1
    · exact weightedNumericalRadius_rkStep_rkPoly4_le_one hH hr1
  refine ⟨?_, (norm_rkIterate_le P Δt L u₀ m).trans (mul_le_mul_of_nonneg_right
    (l2_opNorm_pow_le_of_weightedNumericalRadius_le_one hH hK hlo hhi hrP m) (norm_nonneg u₀))⟩
  rw [rkIterate_apply]; exact (weightedNorm_toEuclideanLin_le hH _ u₀).trans
    (mul_le_mul_of_nonneg_right (weightedOpNorm_pow_le_two_of_weightedNumericalRadius_le_one hH
      hrP m) (weightedNorm_nonneg H u₀))
/-- Coercive form of **Corollary 3.6** (`\label{cor:SSP}`): weak $\beta$-coercivity and
$0 \le \Delta t \le \beta$ imply stability for RK2, RK3, and RK4. -/
theorem ssp_rk_stability_of_isWeaklyCoercive {H : Matrix n n ℂ} {K_H : ℝ} (hH : H.PosDef)
    (hK : 0 < K_H) (hlo : (K_H⁻¹ : ℝ) • (1 : Matrix n n ℂ) ≤ H) (hhi : H ≤ (K_H : ℝ) • (1 :
      Matrix n n ℂ)) {Δt β : ℝ} {L : Matrix n n ℂ} (hco : IsWeaklyCoercive H L β) (hΔt₀ : 0 ≤ Δt)
    (hΔtβ : Δt ≤ β) {P : ℝ[X]} (hP : P = rkPoly2 ∨ P = rkPoly3 ∨ P = rkPoly4)
    (u₀ : EuclideanSpace ℂ n) (m : ℕ) : weightedNorm H (rkIterate P Δt L u₀ m) ≤
      2 * weightedNorm H u₀ ∧ ‖rkIterate P Δt L u₀ m‖ ≤ 2 * K_H * ‖u₀‖ :=
  ssp_rk_stability_of_rk1 hH hK hlo hhi
    (weightedNumericalRadius_rkStep_rkPoly1_le_one_of_isWeaklyCoercive hH hco hΔt₀ hΔtβ) hP u₀ m
end SSPStep
/-- The interior centered-difference operator (`\label{eq:centered}`) is skew-Hermitian. -/
theorem centeredDiffInterior_conjTranspose (N : ℕ) (Δx : ℝ) :
    (centeredDiffInterior N Δx)ᴴ = -centeredDiffInterior N Δx := by
  rw [centeredDiffInterior_def, conjTranspose_smul, star_trivial, conjTranspose_sub,
    conjTranspose_conjTranspose, ← smul_neg, neg_sub]
/-- Numerical range of $(a \Delta t) \mathbb{D}_N^0$ (`\label{eq:centered}`) for $N > 0$. -/
theorem numericalRange_centeredDiffInterior_smul {N : ℕ} (hN : 0 < N) {a Δt Δx : ℝ} (ha : 0 ≤ a)
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) : ((a * Δt) • centeredDiffInterior N Δx).numericalRange =
      (fun t : ℝ ↦ Complex.I * (t : ℂ)) ''
        Set.Icc (-(a * (Δt / Δx) * Real.cos (Real.pi / ((N : ℝ) + 1))))
          (a * (Δt / Δx) * Real.cos (Real.pi / ((N : ℝ) + 1))) := by
  set c := a * (Δt / Δx); set r := Real.cos (Real.pi / ((N : ℝ) + 1))
  have hc : 0 ≤ c := mul_nonneg ha (div_nonneg hΔt hΔx.le); have hr := cos_pi_div_succ_nonneg hN
  have hinner : ∀ x : EuclideanSpace ℂ (Fin N), ⟪x, ((a * Δt) • centeredDiffInterior N
      Δx).toEuclideanLin x⟫_ℂ = Complex.I * ((c * (⟪x, (nilpotentShift N).toEuclideanLin
        x⟫_ℂ).im : ℝ) : ℂ) := fun x ↦ by
    set z := ⟪x, (nilpotentShift N).toEuclideanLin x⟫_ℂ
    have hadj : ⟪x, (nilpotentShift N)ᴴ.toEuclideanLin x⟫_ℂ = star z := by
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        ← inner_conj_symm]; rfl
    rw [centeredDiffInterior_def, smul_smul, real_smul_matrix, map_smul, map_sub,
      LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_right, inner_sub_right, hadj,
      show z - star z = 2 * Complex.I * (z.im : ℂ) by
        apply Complex.ext <;> [simp; (simp; ring)],
      show ((a * Δt * (2 * Δx)⁻¹ : ℝ) : ℂ) * (2 * Complex.I * (z.im : ℂ)) = Complex.I *
        ((c * z.im : ℝ) : ℂ) by simp only [c]; push_cast; field_simp [hΔx.ne']]
  ext w; simp only [Matrix.mem_numericalRange_iff, Set.mem_image, Set.mem_Icc]; constructor
  · rintro ⟨x, hx, rfl⟩; rw [hinner]; obtain ⟨hlo, hhi⟩ := abs_le.mp ((Complex.abs_im_le_norm _
      ).trans (mem_numericalRange_nilpotentShift_norm_le hN (Matrix.mem_numericalRange_iff.mpr
      ⟨x, hx, rfl⟩))); exact ⟨_, ⟨by nlinarith [hlo], by nlinarith [hhi]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩; rcases eq_or_lt_of_le hc with hc0 | hc_pos
    · have ht0 : t = 0 := by nlinarith [show c * r = 0 by simp [← hc0]]
      let e : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
      refine ⟨e, by simp [e], ?_⟩; rw [hinner]; simp [← hc0, ht0]
    · obtain ⟨x, hx, hxq⟩ := Matrix.mem_numericalRange_iff.mp (show Complex.I * ((t / c : ℝ) : ℂ)
        ∈ (nilpotentShift N).numericalRange by rw [numericalRange_nilpotentShift hN,
          Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨(le_div_iff₀ hc_pos).mpr
            (by linarith [ht.1]), (div_le_iff₀ hc_pos).mpr (by linarith [ht.2])⟩)
      refine ⟨x, hx, ?_⟩
      rw [hinner, hxq, show (Complex.I * ((t / c : ℝ) : ℂ)).im = t / c by simp,
        mul_div_cancel₀ _ hc_pos.ne']
private lemma exists_unit_centeredDiffInterior_ray {N : ℕ} (hN : 2 ≤ N) :
    ∃ x : EuclideanSpace ℂ (Fin N), ‖x‖ = 1 ∧ ⟪x, (centeredDiffInterior N 1).toEuclideanLin x⟫_ℂ =
      Complex.I * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ) := by
  have hmem : Complex.I * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ) ∈
      (((1 : ℝ) * (1 : ℝ)) • centeredDiffInterior N 1).numericalRange := by
    rw [numericalRange_centeredDiffInterior_smul (by omega : 0 < N)
      zero_le_one zero_le_one one_pos]
    have hcos := cos_pi_div_succ_nonneg (N := N) (by omega)
    exact ⟨_, ⟨by simpa using neg_le_self hcos, by simp⟩, rfl⟩
  simpa using Matrix.mem_numericalRange_iff.mp hmem
private lemma centeredDiffInterior_eq_inv_smul (N : ℕ) (Δx : ℝ) :
    centeredDiffInterior N Δx = Δx⁻¹ • centeredDiffInterior N 1 := by
  rw [centeredDiffInterior_def, centeredDiffInterior_def, smul_smul]; congr 1; ring
private lemma one_lt_norm_one_add_I_mul {R : ℝ} (hR : R ≠ 0) : 1 < ‖1 + Complex.I * (R : ℂ)‖ := by
  have hsq : 1 < ‖1 + Complex.I * (R : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith [sq_pos_of_ne_zero hR]
  nlinarith [norm_nonneg (1 + Complex.I * (R : ℂ))]
/-- For $N \ge 2$, $a \ne 0$, and $\Delta x \ne 0$, $a \mathbb{D}_N^0$ is never weakly
$\beta$-coercive (with $H = I$). -/
theorem not_isWeaklyCoercive_centeredDiffInterior {N : ℕ} (hN : 2 ≤ N) {a Δx : ℝ} (ha : a ≠ 0)
    (hΔx : Δx ≠ 0) (β : ℝ) :
    ¬ IsWeaklyCoercive (1 : Matrix (Fin N) (Fin N) ℂ) (a • centeredDiffInterior N Δx) β := by
  intro hco; obtain ⟨x, hx, hxq⟩ := exists_unit_centeredDiffInterior_ray hN
  have hco_x := hco.2 x (by simpa [weightedNorm_one] using hx)
  rw [centeredDiffInterior_eq_inv_smul, smul_smul, weightedInner_one, real_smul_matrix, map_smul,
    LinearMap.smul_apply, inner_smul_right, hxq] at hco_x
  set R := a * Δx⁻¹ * Real.cos (Real.pi / ((N : ℝ) + 1))
  have hval : ((a * Δx⁻¹ : ℝ) : ℂ) * (Complex.I * (Real.cos (Real.pi / ((N : ℝ) + 1)) : ℂ)) =
      Complex.I * (R : ℂ) := by simp only [R]; push_cast; ring
  have hR : R ≠ 0 := mul_ne_zero (mul_ne_zero ha (inv_ne_zero hΔx)) (cos_pi_div_succ_pos hN).ne'
  rw [hval, show RCLike.re (Complex.I * (R : ℂ)) = 0 by change (Complex.I * (R : ℂ)).re = 0; simp,
    mul_zero, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hco_x; nlinarith [hco.1, sq_pos_of_ne_zero hR]
/-- For $N \ge 2$ and $a, \Delta t, \Delta x > 0$, Forward Euler fails CFL, numerical radius, and
the Imaginary Interval Condition on $a \mathbb{D}_N^0$. -/
theorem not_cfl_centeredDiffInterior_subset_absStabilityRegion_rkPoly1 {N : ℕ} (hN : 2 ≤ N)
    {a Δt Δx : ℝ} (ha : 0 < a) (hΔt : 0 < Δt) (hΔx : 0 < Δx) :
    ¬ (((Δt : ℂ) • ·) '' weightedNumericalRange (1 : Matrix (Fin N) (Fin N) ℂ)
        (a • centeredDiffInterior N Δx) ⊆ absStabilityRegion rkPoly1) ∧
      1 < (rkStep rkPoly1 Δt (a • centeredDiffInterior N Δx)).numericalRadius ∧
      ¬ ImaginaryIntervalCondition rkPoly1 := by
  obtain ⟨x, hx, hxq⟩ := exists_unit_centeredDiffInterior_ray hN
  set R := a * (Δt / Δx) * Real.cos (Real.pi / ((N : ℝ) + 1))
  have hR : 0 < R := mul_pos (mul_pos ha (div_pos hΔt hΔx)) (cos_pi_div_succ_pos hN)
  have hgt : 1 < (rkStep rkPoly1 Δt (a • centeredDiffInterior N Δx)).numericalRadius := by
    refine (one_lt_norm_one_add_I_mul hR.ne').trans_le (Matrix.norm_le_numericalRadius_of_mem
      (Matrix.mem_numericalRange_iff.mpr ⟨x, hx, ?_⟩))
    rw [rkStep_apply, aeval_rkPoly1, centeredDiffInterior_eq_inv_smul, smul_smul, smul_smul,
      map_add, LinearMap.add_apply, inner_add_right, inner_one_self hx, real_smul_matrix, map_smul,
      LinearMap.smul_apply, inner_smul_right, hxq]; simp only [R, div_eq_mul_inv]; push_cast; ring
  refine ⟨fun hsub ↦ absurd (by simpa using
    weightedNumericalRadius_rkStep_rkPoly1_le_one Matrix.PosDef.one hsub) hgt.not_ge, hgt, ?_⟩
  rw [imaginaryIntervalCondition_iff]; rintro ⟨R₀, hR₀⟩
  rw [imaginaryIntervalConditionAt_iff] at hR₀
  have h1 := hR₀.2 R₀ ⟨by linarith [hR₀.1], le_rfl⟩; rw [aeval_rkPoly1] at h1
  linarith [one_lt_norm_one_add_I_mul hR₀.1.ne']
/-- Counterexample to the literal $\frac{1}{\Delta x}$ prefactor in Eq. (3.13)
(`\label{eq:centered}`, line 820 vs. line 828): for $N = 2$ and all $a, \Delta t, \Delta x > 0$,
$(a \Delta t) \cdot \frac{1}{\Delta x}(\mathbb{J}_0 - \mathbb{J}_0^\top)$ contains
$i a (\Delta t / \Delta x)$ in its numerical range, lying outside
$[-i a (\Delta t / \Delta x) \cos(\pi/3),\, i a (\Delta t / \Delta x) \cos(\pi/3)]$. -/
theorem centeredDiffInterior_literal_prefactor_counterexample {a Δt Δx : ℝ}
    (ha : 0 < a) (hΔt : 0 < Δt) (hΔx : 0 < Δx) :
    let D_lit : Matrix (Fin 2) (Fin 2) ℂ :=
      (Δx⁻¹ : ℝ) • (nilpotentShift 2 - (nilpotentShift 2)ᵀ)
    Complex.I * ((a * (Δt / Δx) : ℝ) : ℂ) ∈ ((a * Δt) • D_lit).numericalRange ∧
      Complex.I * ((a * (Δt / Δx) : ℝ) : ℂ) ∉ (fun t : ℝ ↦ Complex.I * (t : ℂ)) ''
        Set.Icc (-(a * (Δt / Δx) * Real.cos (Real.pi / ((2 : ℝ) + 1))))
          (a * (Δt / Δx) * Real.cos (Real.pi / ((2 : ℝ) + 1))) := by
  intro D_lit
  let s : ℝ := (Real.sqrt 2)⁻¹
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(s : ℂ), Complex.I * (s : ℂ)]
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hx1 : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two, hs2]; norm_num
    nlinarith [norm_nonneg x]
  have hD : ⟪x, (nilpotentShift 2 - (nilpotentShift 2)ᵀ).toEuclideanLin x⟫_ℂ = Complex.I := by
    rw [inner_toEuclideanLin_eq_dotProduct, dotProduct]
    simp only [x, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Matrix.transpose_apply, nilpotentShift_apply, Pi.star_apply, Complex.star_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    have hsc : (s : ℂ) * (s : ℂ) = 1 / 2 := by
      have hs' : s * s = 1 / 2 := by simpa [sq] using hs2
      calc (s : ℂ) * (s : ℂ) = ((s * s : ℝ) : ℂ) := by push_cast; rfl
        _ = ((1 / 2 : ℝ) : ℂ) := by rw [hs']
        _ = 1 / 2 := by norm_num
    linear_combination 2 * Complex.I * hsc
  refine ⟨Matrix.mem_numericalRange_iff.mpr ⟨x, hx1, ?_⟩, ?_⟩
  · dsimp [D_lit]
    rw [smul_smul, real_smul_matrix, map_smul, LinearMap.smul_apply, inner_smul_right, hD]
    push_cast; field_simp [hΔx.ne']
  · rintro ⟨t, ht, heq⟩
    have him := congrArg Complex.im heq
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at him
    have hcos : Real.cos (Real.pi / ((2 : ℝ) + 1)) = 1 / 2 := by
      rw [show (2 : ℝ) + 1 = 3 by norm_num]; exact Real.cos_pi_div_three
    rw [hcos] at ht
    have hc : 0 < a * (Δt / Δx) := mul_pos ha (div_pos hΔt hΔx)
    linarith [ht.2, him]
end Papers.arxiv_2312_15546
