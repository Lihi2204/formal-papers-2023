module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Giovanni Samaey, Karl
   Meerbergen, "Diagonalization-Based Preconditioners and Generalized Convergence Bounds for
   ParaOpt", arXiv:2304.09235, https://arxiv.org/abs/2304.09235, DOI:
   https://doi.org/10.1137/23m1571423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2304_09235.ModalDecomposition

/-!
# Tracking ParaOpt Convergence Bound (`arXiv:2304.09235`)

Formalizes Theorem 3.6 (`src/conv/conv.tex:3-11`) and Section 5
(`src/proof-tr/proof-tr.tex:1-156`, Lemmas 5.1, 5.2, and 5.3), together with the sharp strictness
equivalence and the Erratum 3 equal-propagator counterexample, from Bouillon, Samaey, and
Meerbergen (`arXiv:2304.09235`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_09235

open scoped Matrix ENNReal ComplexOrder

/-! ### Section 5.1: Hermitian forms, Lemma 5.2 (`b² - 4ac ≤ 0`), and Lemma 5.1 -/

private lemma mem_spectrum_matrix_iff_exists_mulVec {K n : Type*} [Field K] [Fintype n]
    [DecidableEq n] (A : Matrix n n K) (μ : K) :
    μ ∈ spectrum K A ↔ ∃ v : n → K, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero, eq_comm]

private lemma dotProduct_self_nonneg_real {n : Type*} [Fintype n] (u : n → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
private lemma dotProduct_self_pos_real {n : Type*} [Fintype n] {u : n → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ u :=
  lt_of_le_of_ne (dotProduct_self_nonneg_real u) fun h ↦ hu (dotProduct_self_eq_zero.mp h.symm)
private lemma dotProduct_transpose_mulVec_real {n : Type*} [Fintype n] (X : Matrix n n ℝ)
    (u w : n → ℝ) : u ⬝ᵥ (Xᵀ *ᵥ w) = (X *ᵥ u) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma re_star_dotProduct_map_ofReal_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (v : n → ℂ) : (star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v)).re =
      (fun i ↦ (v i).re) ⬝ᵥ (M *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (M *ᵥ fun i ↦ (v i).im) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Pi.star_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    neg_mul, sub_neg_eq_add, ← Finset.sum_add_distrib]
private lemma im_star_dotProduct_map_ofReal_mulVec_of_isSymm {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (v : n → ℂ) :
    (star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v)).im = 0 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Pi.star_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have h1 : (∑ x, ((v x).re * ∑ j, M x j * (v j).im + -(v x).im * ∑ j, M x j * (v j).re)) =
      (∑ i, ∑ j, (v i).re * (M i j * (v j).im)) - ∑ i, ∑ j, (v i).im * (M i j * (v j).re) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [neg_mul, Finset.mul_sum, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rw [h1, sub_eq_zero, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hM.apply j i]; ring
private lemma coe_re_star_dotProduct_map_ofReal_mulVec {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (v : n → ℂ) :
    (((star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v)).re : ℝ) : ℂ) =
      star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v) :=
  Complex.ext rfl (by simp [im_star_dotProduct_map_ofReal_mulVec_of_isSymm hM v])
private lemma re_star_dotProduct_self {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = (fun i ↦ (v i).re) ⬝ᵥ (fun i ↦ (v i).re) +
      (fun i ↦ (v i).im) ⬝ᵥ (fun i ↦ (v i).im) := by
  simp [dotProduct, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    ← Finset.sum_add_distrib]
private lemma star_dotProduct_transpose_map_ofReal_mulVec {n : Type*} [Fintype n]
    (X : Matrix n n ℝ) (v w : n → ℂ) :
    star v ⬝ᵥ ((Xᵀ.map Complex.ofReal) *ᵥ w) = star ((X.map Complex.ofReal) *ᵥ v) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.map_apply, Pi.star_apply,
    star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma map_ofReal_add {m n : Type*} (X Y : Matrix m n ℝ) :
    (X + Y).map Complex.ofReal = X.map Complex.ofReal + Y.map Complex.ofReal := by ext; simp
private lemma map_ofReal_sub {m n : Type*} (X Y : Matrix m n ℝ) :
    (X - Y).map Complex.ofReal = X.map Complex.ofReal - Y.map Complex.ofReal := by ext; simp
private lemma map_ofReal_mul {m k n : Type*} [Fintype k] (X : Matrix m k ℝ) (Y : Matrix k n ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  ext; simp [Matrix.mul_apply]
private lemma map_ofReal_smul_one {m : Type*} [DecidableEq m] (c : ℝ) :
    (c • (1 : Matrix m m ℝ)).map Complex.ofReal = (c : ℂ) • 1 := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- Quadratic coefficient `a = v* (B̃ᵀ B̃ + ψ̃² I) v` in Eq. (5.4). -/
def trackingQuadA {Lhat : ℕ} (Btilde : Matrix (Fin Lhat) (Fin Lhat) ℝ) (ψtilde : ℝ)
    (v : Fin Lhat → ℂ) : ℝ :=
  (star v ⬝ᵥ (((Btildeᵀ * Btilde + ψtilde ^ 2 • 1).map Complex.ofReal) *ᵥ v)).re
theorem trackingQuadA_def {Lhat : ℕ} (Btilde : Matrix (Fin Lhat) (Fin Lhat) ℝ) (ψtilde : ℝ)
    (v : Fin Lhat → ℂ) : trackingQuadA Btilde ψtilde v =
      (star v ⬝ᵥ (((Btildeᵀ * Btilde + ψtilde ^ 2 • 1).map Complex.ofReal) *ᵥ v)).re := by rfl

/-- Quadratic coefficient `b = v* (Bᵀ B̃ + 2 ψ ψ̃ I + B̃ᵀ B) v` in Equation (5.4). -/
def trackingQuadB {Lhat : ℕ} (B Btilde : Matrix (Fin Lhat) (Fin Lhat) ℝ) (ψ ψtilde : ℝ)
    (v : Fin Lhat → ℂ) : ℝ :=
  (star v ⬝ᵥ (((Bᵀ * Btilde + (2 * ψ * ψtilde) • 1 + Btildeᵀ * B).map Complex.ofReal) *ᵥ v)).re
theorem trackingQuadB_def {Lhat : ℕ} (B Btilde : Matrix (Fin Lhat) (Fin Lhat) ℝ) (ψ ψtilde : ℝ)
    (v : Fin Lhat → ℂ) : trackingQuadB B Btilde ψ ψtilde v =
      (star v ⬝ᵥ (((Bᵀ * Btilde + (2 * ψ * ψtilde) • 1 + Btildeᵀ * B).map
        Complex.ofReal) *ᵥ v)).re := by rfl

/-- Quadratic coefficient `c = v* (Bᵀ B + ψ² I) v` in Eq. (5.4). -/
def trackingQuadC {Lhat : ℕ} (B : Matrix (Fin Lhat) (Fin Lhat) ℝ) (ψ : ℝ)
    (v : Fin Lhat → ℂ) : ℝ :=
  (star v ⬝ᵥ (((Bᵀ * B + ψ ^ 2 • 1).map Complex.ofReal) *ᵥ v)).re
theorem trackingQuadC_def {Lhat : ℕ} (B : Matrix (Fin Lhat) (Fin Lhat) ℝ) (ψ : ℝ)
    (v : Fin Lhat → ℂ) : trackingQuadC B ψ v =
      (star v ⬝ᵥ (((Bᵀ * B + ψ ^ 2 • 1).map Complex.ofReal) *ᵥ v)).re := by rfl

private lemma coe_trackingQuadA {Lhat : ℕ} (X : Matrix (Fin Lhat) (Fin Lhat) ℝ) (s : ℝ)
    (v : Fin Lhat → ℂ) : ((trackingQuadA X s v : ℝ) : ℂ) =
      star v ⬝ᵥ (((Xᵀ * X + s ^ 2 • 1).map Complex.ofReal) *ᵥ v) :=
  coe_re_star_dotProduct_map_ofReal_mulVec (by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]) v
private lemma coe_trackingQuadB {Lhat : ℕ} (B Btilde : Matrix (Fin Lhat) (Fin Lhat) ℝ)
    (ψ ψtilde : ℝ) (v : Fin Lhat → ℂ) : ((trackingQuadB B Btilde ψ ψtilde v : ℝ) : ℂ) =
      star v ⬝ᵥ (((Bᵀ * Btilde + (2 * ψ * ψtilde) • 1 + Btildeᵀ * B).map Complex.ofReal) *ᵥ v) :=
  coe_re_star_dotProduct_map_ofReal_mulVec (by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]; abel) v
private def quadRealVec {Lhat : ℕ} (X : Matrix (Fin Lhat) (Fin Lhat) ℝ) (s : ℝ)
    (v : Fin Lhat → ℂ) : (Fin Lhat ⊕ Fin Lhat) ⊕ (Fin Lhat ⊕ Fin Lhat) → ℝ :=
  Sum.elim (Sum.elim (X *ᵥ fun i ↦ (v i).re) (X *ᵥ fun i ↦ (v i).im))
    (Sum.elim (fun i ↦ s * (v i).re) (fun i ↦ s * (v i).im))
private lemma trackingQuadA_eq_sum_sq {Lhat : ℕ} (X : Matrix (Fin Lhat) (Fin Lhat) ℝ) (s : ℝ)
    (v : Fin Lhat → ℂ) : trackingQuadA X s v = ∑ k, (quadRealVec X s v k) ^ 2 := by
  rw [trackingQuadA_def, re_star_dotProduct_map_ofReal_mulVec]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec_real]
  simp only [quadRealVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, dotProduct]
  simp_rw [sq, mul_mul_mul_comm, ← Finset.mul_sum]; ring

/-- **Lemma 5.2** (`\label{lmm:paraopt:b^2-4ac}`, `src/proof-tr/proof-tr.tex:95-111`):
in Equation (5.4), the discriminant satisfies `b² - 4ac ≤ 0`. -/
theorem trackingQuad_discriminant_nonpos {Lhat : ℕ} (B Btilde : Matrix (Fin Lhat) (Fin Lhat) ℝ)
    (ψ ψtilde : ℝ) (v : Fin Lhat → ℂ) :
    (trackingQuadB B Btilde ψ ψtilde v) ^ 2 -
      4 * trackingQuadA Btilde ψtilde v * trackingQuadC B ψ v ≤ 0 := by
  let x := quadRealVec Btilde ψtilde v; let y := quadRealVec B ψ v
  have hb : trackingQuadB B Btilde ψ ψtilde v = 2 * ∑ k, x k * y k := by
    rw [trackingQuadB_def, re_star_dotProduct_map_ofReal_mulVec]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec_real]
    rw [dotProduct_comm (B *ᵥ fun i ↦ (v i).re), dotProduct_comm (B *ᵥ fun i ↦ (v i).im)]
    simp only [x, y, quadRealVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, dotProduct]
    have hmul : ∀ u : Fin Lhat → ℝ,
        ∑ i, ψtilde * u i * (ψ * u i) = (ψtilde * ψ) * ∑ i, u i * u i := fun u ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, hmul]; ring
  rw [trackingQuadA_eq_sum_sq, trackingQuadC_def, ← trackingQuadA_def,
    trackingQuadA_eq_sum_sq, hb]
  linarith [Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y]

private lemma trackingQuadA_pos_of_isUnit {Lhat : ℕ} {Btilde : Matrix (Fin Lhat) (Fin Lhat) ℝ}
    {ψtilde : ℝ} (hAtilde : IsUnit (Matrix.fromBlocks Btilde (ψtilde • 1) (-ψtilde • 1) Btildeᵀ))
    {v : Fin Lhat → ℂ} (hv : v ≠ 0) : 0 < trackingQuadA Btilde ψtilde v := by
  refine lt_of_le_of_ne (by
    rw [trackingQuadA_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦ hv ?_
  have hz : ∀ k, quadRealVec Btilde ψtilde v k = 0 := fun k ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (by rw [← trackingQuadA_eq_sum_sq]; exact h0.symm) k (Finset.mem_univ k))
  let Atilde := Matrix.fromBlocks Btilde (ψtilde • 1) (-ψtilde • 1) Btildeᵀ
  have hdet : IsUnit Atilde.det := (Matrix.isUnit_iff_isUnit_det Atilde).mp hAtilde
  have hinj : ∀ u : Fin Lhat → ℝ, Btilde *ᵥ u = 0 → ψtilde • u = 0 → u = 0 := fun u hBu hψu ↦ by
    have hmul : Atilde *ᵥ Sum.elim u 0 = 0 := by
      ext (_ | _) <;> simp [Atilde, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec,
        Matrix.smul_mulVec, hBu, congrFun hψu]
    have h := congrArg (Atilde⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
    exact funext fun i ↦ congrFun h (Sum.inl i)
  have hvRe := hinj (fun i ↦ (v i).re) (funext fun i ↦ hz (.inl (.inl i)))
    (funext fun i ↦ hz (.inr (.inl i)))
  have hvIm := hinj (fun i ↦ (v i).im) (funext fun i ↦ hz (.inl (.inr i)))
    (funext fun i ↦ hz (.inr (.inr i)))
  exact funext fun i ↦ Complex.ext (congrFun hvRe i) (congrFun hvIm i)

private lemma norm_one_sub_sq_of_quad_eq_zero {a b c : ℝ} {θ : ℂ} (ha : 0 < a)
    (hdisc : b ^ 2 - 4 * a * c ≤ 0) (hquad : (a : ℂ) * θ ^ 2 - (b : ℂ) * θ + (c : ℂ) = 0) :
    ‖1 - θ‖ ^ 2 = (a + c - b) / a := by
  have hre : a * (θ.re ^ 2 - θ.im ^ 2) - b * θ.re + c = 0 := by
    have h := congrArg Complex.re hquad
    simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re] at h; linarith
  have him : θ.im * (2 * a * θ.re - b) = 0 := by
    have h := congrArg Complex.im hquad
    simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at h; linarith
  have h2ax : 2 * a * θ.re = b := by
    rcases mul_eq_zero.mp him with hy0 | hlin
    · rw [hy0] at hre
      have h0 : 2 * a * θ.re - b = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
      linarith
    · linarith
  rw [Complex.sq_norm, Complex.normSq_apply, eq_div_iff ha.ne']
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]; nlinarith

private lemma coe_trackingQuadA_expand {Lhat : ℕ} (X : Matrix (Fin Lhat) (Fin Lhat) ℝ) (s : ℝ)
    (v : Fin Lhat → ℂ) : (trackingQuadA X s v : ℂ) =
      star ((X.map Complex.ofReal) *ᵥ v) ⬝ᵥ ((X.map Complex.ofReal) *ᵥ v) +
        (s : ℂ) ^ 2 * (star v ⬝ᵥ v) := by
  rw [coe_trackingQuadA, map_ofReal_add, map_ofReal_mul, map_ofReal_smul_one, Matrix.add_mulVec,
    dotProduct_add, ← Matrix.mulVec_mulVec, star_dotProduct_transpose_map_ofReal_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.ofReal_pow]

/-- **Lemma 5.1** (`\label{lmm:proof-tr:1-theta2}`, `src/proof-tr/proof-tr.tex:13-28`):
for any eigenvalue `θ` of `[[B̃, ψ̃ I], [-ψ̃ I, B̃ᵀ]]⁻¹ [[B, ψ I], [-ψ I, Bᵀ]]`, there exists
`v ≠ 0` in `ℂ^{L̂}` with positive denominator expressing `|1 - θ|²` as Equation (5.2). -/
theorem exists_rayleigh_quotient_of_mem_spectrum_pencil {Lhat : ℕ}
    (B Btilde : Matrix (Fin Lhat) (Fin Lhat) ℝ) (ψ ψtilde : ℝ)
    (hAtilde : IsUnit (Matrix.fromBlocks Btilde (ψtilde • 1) (-ψtilde • 1) Btildeᵀ)) {θ : ℂ}
    (hθ : θ ∈ spectrum ℂ (((Matrix.fromBlocks Btilde (ψtilde • 1) (-ψtilde • 1) Btildeᵀ)⁻¹ *
      Matrix.fromBlocks B (ψ • 1) (-ψ • 1) Bᵀ).map Complex.ofReal)) :
    ∃ v : Fin Lhat → ℂ, v ≠ 0 ∧
      0 < (star v ⬝ᵥ (((Btildeᵀ * Btilde + ψtilde ^ 2 • 1).map Complex.ofReal) *ᵥ v)).re ∧
      ‖1 - θ‖ ^ 2 =
        (star v ⬝ᵥ ((((B - Btilde)ᵀ * (B - Btilde) +
          (ψ - ψtilde) ^ 2 • 1).map Complex.ofReal) *ᵥ v)).re /
        (star v ⬝ᵥ (((Btildeᵀ * Btilde + ψtilde ^ 2 • 1).map Complex.ofReal) *ᵥ v)).re := by
  let Atilde := Matrix.fromBlocks Btilde (ψtilde • 1) (-ψtilde • 1) Btildeᵀ
  let A := Matrix.fromBlocks B (ψ • 1) (-ψ • 1) Bᵀ
  rcases (mem_spectrum_matrix_iff_exists_mulVec ((Atilde⁻¹ * A).map Complex.ofReal) θ).mp hθ
    with ⟨z, hz, heig⟩
  have hdet : IsUnit Atilde.det := (Matrix.isUnit_iff_isUnit_det Atilde).mp hAtilde
  have hgen : (A.map Complex.ofReal) *ᵥ z = θ • ((Atilde.map Complex.ofReal) *ᵥ z) := by
    have hmul := congrArg ((Atilde.map Complex.ofReal) *ᵥ ·) heig
    have hprod : (Atilde.map Complex.ofReal) * ((Atilde⁻¹ * A).map Complex.ofReal) =
        A.map Complex.ofReal := by
      rw [← map_ofReal_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rwa [Matrix.mulVec_mulVec, hprod, Matrix.mulVec_smul] at hmul
  let BC := B.map Complex.ofReal; let BtildeC := Btilde.map Complex.ofReal
  let v0 : Fin Lhat → ℂ := z ∘ Sum.inl; let w0 : Fin Lhat → ℂ := z ∘ Sum.inr
  let δ : ℂ := (ψ : ℂ) - θ * (ψtilde : ℂ)
  have hblk : ∀ (X : Matrix (Fin Lhat) (Fin Lhat) ℝ) (s : ℝ),
      ((Matrix.fromBlocks X (s • 1) (-s • 1) Xᵀ).map Complex.ofReal) *ᵥ z =
        Sum.elim ((X.map Complex.ofReal) *ᵥ v0 + (s : ℂ) • w0)
          ((-(s : ℂ)) • v0 + (Xᵀ.map Complex.ofReal) *ᵥ w0) := fun X s ↦ by
    rw [Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec, map_ofReal_smul_one, map_ofReal_smul_one,
      Complex.ofReal_neg, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.one_mulVec]
  rw [hblk B ψ, hblk Btilde ψtilde] at hgen
  have htop : (θ • BtildeC - BC) *ᵥ v0 = δ • w0 := by
    ext i; have hi := congrFun hgen (Sum.inl i)
    simp only [BC, BtildeC, δ, Sum.elim_inl, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination -hi
  have hbot : (Bᵀ.map Complex.ofReal - θ • Btildeᵀ.map Complex.ofReal) *ᵥ w0 = δ • v0 := by
    ext i; have hi := congrFun hgen (Sum.inr i)
    simp only [δ, Sum.elim_inr, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul] at hi ⊢; linear_combination hi
  have hex_u : ∃ u : Fin Lhat → ℂ, u ≠ 0 ∧
      (Bᵀ.map Complex.ofReal - θ • Btildeᵀ.map Complex.ofReal) *ᵥ
        ((θ • BtildeC - BC) *ᵥ u) = (δ ^ 2) • u := by
    by_cases hv0 : v0 = 0
    · have hw0 : w0 ≠ 0 := fun hw0 ↦ hz (funext fun | Sum.inl i => congrFun hv0 i
                                                    | Sum.inr i => congrFun hw0 i)
      have hδw : δ • w0 = 0 := by rw [← htop, hv0, Matrix.mulVec_zero]
      rcases Function.ne_iff.mp hw0 with ⟨i0, hi0⟩
      have hδ0 : δ = 0 := (mul_eq_zero.mp (congrFun hδw i0)).resolve_right hi0
      have hkerT : (BC - θ • BtildeC)ᵀ *ᵥ w0 = 0 := by
        have hb := hbot; rw [hδ0, zero_smul] at hb
        convert hb using 2; ext i j; simp [BC, BtildeC]
      have hdet0 : (BC - θ • BtildeC).det = 0 := by
        rw [← Matrix.det_transpose]; exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w0, hw0, hkerT⟩
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨u, hu, hker⟩
      have hker' : (θ • BtildeC - BC) *ᵥ u = 0 := by
        rw [← neg_sub BC (θ • BtildeC), Matrix.neg_mulVec, hker, neg_zero]
      exact ⟨u, hu, by rw [hker', Matrix.mulVec_zero, hδ0, zero_pow (by decide), zero_smul]⟩
    · exact ⟨v0, hv0, by rw [htop, Matrix.mulVec_smul, hbot, smul_smul, sq]⟩
  rcases hex_u with ⟨v, hv, heq_v⟩
  have hquad : (trackingQuadA Btilde ψtilde v : ℂ) * θ ^ 2 -
      (trackingQuadB B Btilde ψ ψtilde v : ℂ) * θ + (trackingQuadC B ψ v : ℂ) = 0 := by
    have hdot := congrArg (star v ⬝ᵥ ·) heq_v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, star_dotProduct_transpose_map_ofReal_mulVec B,
      star_dotProduct_transpose_map_ofReal_mulVec Btilde] at hdot
    simp only [BC, BtildeC, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at hdot
    have hCeq : trackingQuadC B ψ v = trackingQuadA B ψ v := by
      rw [trackingQuadC_def, trackingQuadA_def]
    rw [hCeq, coe_trackingQuadA_expand, coe_trackingQuadA_expand, coe_trackingQuadB]
    rw [map_ofReal_add, map_ofReal_add, map_ofReal_mul, map_ofReal_mul, map_ofReal_smul_one,
      Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      star_dotProduct_transpose_map_ofReal_mulVec B,
      star_dotProduct_transpose_map_ofReal_mulVec Btilde, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    push_cast; dsimp [δ] at hdot; linear_combination -hdot
  have ha_pos := trackingQuadA_pos_of_isUnit hAtilde hv
  have hnorm := norm_one_sub_sq_of_quad_eq_zero ha_pos
    (trackingQuad_discriminant_nonpos B Btilde ψ ψtilde v) hquad
  have hnum : trackingQuadA Btilde ψtilde v + trackingQuadC B ψ v -
      trackingQuadB B Btilde ψ ψtilde v = trackingQuadA (B - Btilde) (ψ - ψtilde) v := by
    have hmat : (Btildeᵀ * Btilde + ψtilde ^ 2 • (1 : Matrix (Fin Lhat) (Fin Lhat) ℝ)) +
        (Bᵀ * B + ψ ^ 2 • 1) - (Bᵀ * Btilde + (2 * ψ * ψtilde) • 1 + Btildeᵀ * B) =
        (B - Btilde)ᵀ * (B - Btilde) + (ψ - ψtilde) ^ 2 • 1 := by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [trackingQuadA_def, trackingQuadB_def, trackingQuadC_def, trackingQuadA_def, ← hmat,
      map_ofReal_sub, map_ofReal_add (Btildeᵀ * Btilde + ψtilde ^ 2 • 1), Matrix.sub_mulVec,
      Matrix.add_mulVec, dotProduct_sub, dotProduct_add, Complex.sub_re, Complex.add_re]
  rw [hnum, trackingQuadA_def (B - Btilde), trackingQuadA_def Btilde] at hnorm
  rw [trackingQuadA_def] at ha_pos; exact ⟨v, hv, ha_pos, hnorm⟩

/-! ### Section 5.2: Matrices `M_1`, `M_2`, `M̂_2` and Lemma 5.3 -/

/-- Matrix `M_1 := (B - B̃)ᵀ (B - B̃)` for `B = I + φ B_sub`, `B̃ = I + φ̃ B_sub` (Eq. (5.8a)). -/
def trackingM1 (Lhat : ℕ) (φ φtilde : ℝ) : Matrix (Fin Lhat) (Fin Lhat) ℝ :=
  (bidiagSub Lhat φ - bidiagSub Lhat φtilde)ᵀ * (bidiagSub Lhat φ - bidiagSub Lhat φtilde)
theorem trackingM1_def (Lhat : ℕ) (φ φtilde : ℝ) : trackingM1 Lhat φ φtilde =
    (bidiagSub Lhat φ - bidiagSub Lhat φtilde)ᵀ *
      (bidiagSub Lhat φ - bidiagSub Lhat φtilde) := by rfl

private lemma transpose_subdiagNeg_mul_self (Lhat : ℕ) [NeZero Lhat] :
    ((subdiagNeg Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ)ᵀ * subdiagNeg Lhat) =
      Matrix.diagonal (fun i : Fin Lhat ↦ if i = lastTimeIdx Lhat then (0 : ℝ) else 1) := by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply, subdiagNeg_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    by_cases hlast : i = lastTimeIdx Lhat
    · subst hlast; simp only [↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [show (k : ℕ) ≠ Lhat - 1 + 1 by have := k.isLt; have := NeZero.pos Lhat; omega]
    · simp only [hlast, ↓reduceIte]
      have hlt : (i : ℕ) + 1 < Lhat := by
        by_contra hge; exact hlast (Fin.ext (by rw [val_lastTimeIdx]; have := i.isLt; omega))
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
      · simp
      · intro k _ hk; simp [show (k : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hk (Fin.ext h)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : (k : ℕ) = (i : ℕ) + 1 <;> simp [hki, Fin.val_inj.not.mpr hij]

/-- Diagonal structure of `M_1` (Equation (5.8a)). -/
theorem trackingM1_eq_diagonal (Lhat : ℕ) [NeZero Lhat] (φ φtilde : ℝ) :
    trackingM1 Lhat φ φtilde = Matrix.diagonal (fun i : Fin Lhat ↦
      if i = lastTimeIdx Lhat then 0 else (φtilde - φ) ^ 2) := by
  have hsub : bidiagSub Lhat φ - bidiagSub Lhat φtilde =
      (φ - φtilde) • (subdiagNeg Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ) := by
    rw [bidiagSub_def, bidiagSub_def]; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [trackingM1_def, hsub, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    transpose_subdiagNeg_mul_self]; ext i j
  by_cases hij : i = j
  · subst hij; by_cases hlast : i = lastTimeIdx Lhat <;> simp [hlast]; ring
  · simp [hij]

theorem re_quadForm_trackingM1_eq (Lhat : ℕ) [NeZero Lhat] (φ φtilde : ℝ) (v : Fin Lhat → ℂ) :
    (star v ⬝ᵥ (((trackingM1 Lhat φ φtilde).map Complex.ofReal) *ᵥ v)).re =
      ((star v ⬝ᵥ v).re - ‖v (lastTimeIdx Lhat)‖ ^ 2) * (φtilde - φ) ^ 2 := by
  rw [re_star_dotProduct_map_ofReal_mulVec, re_star_dotProduct_self, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [trackingM1_eq_diagonal, dotProduct, Matrix.mulVec_diagonal]
  have hsplit : ∀ u : Fin Lhat → ℝ,
      (∑ i : Fin Lhat, u i * ((if i = lastTimeIdx Lhat then 0 else (φtilde - φ) ^ 2) * u i)) =
        ((∑ i : Fin Lhat, u i * u i) - u (lastTimeIdx Lhat) * u (lastTimeIdx Lhat)) *
          (φtilde - φ) ^ 2 := fun u ↦ by
    have hidx := Finset.mem_univ (lastTimeIdx Lhat)
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ u i * u i) hidx,
      ← Finset.add_sum_erase Finset.univ _ hidx]
    simp only [↓reduceIte, zero_mul, mul_zero, zero_add, add_sub_cancel_left, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]; ring
  rw [hsplit (fun i ↦ (v i).re), hsplit (fun i ↦ (v i).im)]; ring

theorem re_quadForm_trackingM1_le (Lhat : ℕ) [NeZero Lhat] (φ φtilde : ℝ) (v : Fin Lhat → ℂ) :
    (star v ⬝ᵥ (((trackingM1 Lhat φ φtilde).map Complex.ofReal) *ᵥ v)).re ≤
      (φtilde - φ) ^ 2 * (star v ⬝ᵥ v).re := by
  rw [re_quadForm_trackingM1_eq]
  nlinarith [sq_nonneg ‖v (lastTimeIdx Lhat)‖, sq_nonneg (φtilde - φ)]

/-- Matrix `M_2 := B̃ᵀ B̃` for `B̃ = I + φ̃ B_sub` (Equation (5.8b)). -/
def trackingM2 (Lhat : ℕ) (φtilde : ℝ) : Matrix (Fin Lhat) (Fin Lhat) ℝ :=
  (bidiagSub Lhat φtilde)ᵀ * bidiagSub Lhat φtilde
theorem trackingM2_def (Lhat : ℕ) (φtilde : ℝ) :
    trackingM2 Lhat φtilde = (bidiagSub Lhat φtilde)ᵀ * bidiagSub Lhat φtilde := by rfl
theorem isSymm_trackingM2 (Lhat : ℕ) (φtilde : ℝ) : (trackingM2 Lhat φtilde).IsSymm := by
  rw [trackingM2_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
theorem isHermitian_trackingM2 (Lhat : ℕ) (φtilde : ℝ) :
    (trackingM2 Lhat φtilde).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    (isSymm_trackingM2 Lhat φtilde).eq]

private lemma trackingM2_eq_decomp (Lhat : ℕ) [NeZero Lhat] (φtilde : ℝ) :
    trackingM2 Lhat φtilde = 1 + φtilde • (subdiagNeg Lhat + (subdiagNeg Lhat)ᵀ) +
      φtilde ^ 2 • Matrix.diagonal (fun i : Fin Lhat ↦
        if i = lastTimeIdx Lhat then (0 : ℝ) else 1) := by
  rw [trackingM2_def, bidiagSub_def, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
    transpose_subdiagNeg_mul_self]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sq]; ring

/-- Tridiagonal entry formula for `M_2` (Equation (5.8b)). -/
theorem trackingM2_apply (Lhat : ℕ) [NeZero Lhat] (φtilde : ℝ) (i j : Fin Lhat) :
    trackingM2 Lhat φtilde i j =
      (if i = j then (if i = lastTimeIdx Lhat then 1 else 1 + φtilde ^ 2) else 0) +
        if (i : ℕ) = (j : ℕ) + 1 ∨ (j : ℕ) = (i : ℕ) + 1 then -φtilde else 0 := by
  rw [trackingM2_eq_decomp]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.transpose_apply,
    subdiagNeg_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; by_cases hlast : i = lastTimeIdx Lhat <;> simp [hlast]
  · simp only [hij, ↓reduceIte, mul_zero, add_zero, zero_add]
    split_ifs with h1 h2 h3 <;> first | omega | ring

/-- Perturbed tridiagonal matrix `M̂_2 := M_2 - (φ̃ - φ̃²) E` (Equation (5.10)). -/
def trackingM2Hat (Lhat : ℕ) [NeZero Lhat] (φtilde : ℝ) : Matrix (Fin Lhat) (Fin Lhat) ℝ :=
  trackingM2 Lhat φtilde - (φtilde - φtilde ^ 2) • lastDiagUnit Lhat
theorem trackingM2Hat_def (Lhat : ℕ) [NeZero Lhat] (φtilde : ℝ) : trackingM2Hat Lhat φtilde =
    trackingM2 Lhat φtilde - (φtilde - φtilde ^ 2) • lastDiagUnit Lhat := by rfl
theorem isSymm_trackingM2Hat (Lhat : ℕ) [NeZero Lhat] (φtilde : ℝ) :
    (trackingM2Hat Lhat φtilde).IsSymm := by
  rw [trackingM2Hat_def, Matrix.IsSymm, Matrix.transpose_sub, (isSymm_trackingM2 Lhat φtilde).eq,
    Matrix.transpose_smul]; congr 2; ext i j; simp [and_comm]

/-- Tridiagonal entry formula for `M̂_2` (`1 - φ̃ + φ̃²` in the bottom-right corner). -/
theorem trackingM2Hat_apply (Lhat : ℕ) [NeZero Lhat] (φtilde : ℝ) (i j : Fin Lhat) :
    trackingM2Hat Lhat φtilde i j =
      (if i = j then (if i = lastTimeIdx Lhat then 1 - φtilde + φtilde ^ 2
        else 1 + φtilde ^ 2) else 0) +
        if (i : ℕ) = (j : ℕ) + 1 ∨ (j : ℕ) = (i : ℕ) + 1 then -φtilde else 0 := by
  rw [trackingM2Hat_def, Matrix.sub_apply, trackingM2_apply, Matrix.smul_apply,
    lastDiagUnit_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; by_cases hlast : i = lastTimeIdx Lhat <;> simp [hlast]; ring
  · simp [hij, show ¬ (i = lastTimeIdx Lhat ∧ j = lastTimeIdx Lhat) from
      fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)]

/-- Explicit `j`-th trigonometric eigenvalue `ξ̂_j = 1 + φ̃² + 2 φ̃ cos(2(j+1)π/(2L̂+1))`
of `M̂_2` (Equation (5.11)). -/
noncomputable def trackingM2HatEigenvalue (Lhat : ℕ) (φtilde : ℝ) (j : Fin Lhat) : ℝ :=
  1 + φtilde ^ 2 + 2 * φtilde * Real.cos (2 * ((j : ℝ) + 1) * Real.pi / (2 * (Lhat : ℝ) + 1))
theorem trackingM2HatEigenvalue_def (Lhat : ℕ) (φtilde : ℝ) (j : Fin Lhat) :
    trackingM2HatEigenvalue Lhat φtilde j = 1 + φtilde ^ 2 +
      2 * φtilde * Real.cos (2 * ((j : ℝ) + 1) * Real.pi / (2 * (Lhat : ℝ) + 1)) := by rfl

/-- Explicit `j`-th eigenvector of `M̂_2` associated with `trackingM2HatEigenvalue`. -/
noncomputable def trackingM2HatEigenvector (Lhat : ℕ) (j k : Fin Lhat) : ℝ :=
  Real.sin (((k : ℝ) + 1) * (Real.pi - 2 * ((j : ℝ) + 1) * Real.pi / (2 * (Lhat : ℝ) + 1)))
@[simp] theorem trackingM2HatEigenvector_apply (Lhat : ℕ) (j k : Fin Lhat) :
    trackingM2HatEigenvector Lhat j k = Real.sin (((k : ℝ) + 1) *
      (Real.pi - 2 * ((j : ℝ) + 1) * Real.pi / (2 * (Lhat : ℝ) + 1))) := by rfl

private lemma angle_bounds_trackingM2Hat {Lhat : ℕ} (j : Fin Lhat) :
    0 < 2 * ((j : ℝ) + 1) * Real.pi / (2 * (Lhat : ℝ) + 1) ∧
      2 * ((j : ℝ) + 1) * Real.pi / (2 * (Lhat : ℝ) + 1) < Real.pi := by
  have hj_lt : ((j : ℕ) : ℝ) + 1 ≤ (Lhat : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hden_pos : 0 < 2 * (Lhat : ℝ) + 1 := by positivity
  exact ⟨div_pos (mul_pos (by positivity) Real.pi_pos) hden_pos,
    (div_lt_iff₀ hden_pos).mpr (by nlinarith [Real.pi_pos])⟩

theorem trackingM2HatEigenvector_ne_zero (Lhat : ℕ) [NeZero Lhat] (j : Fin Lhat) :
    trackingM2HatEigenvector Lhat j ≠ 0 := fun h0 ↦ by
  have hval := congrFun h0 (firstTimeIdx Lhat)
  simp only [trackingM2HatEigenvector_apply, val_firstTimeIdx, Nat.cast_zero, zero_add, one_mul,
    Pi.zero_apply] at hval
  rcases angle_bounds_trackingM2Hat j with ⟨hθ0, hθpi⟩
  linarith [Real.sin_pos_of_pos_of_lt_pi (x := Real.pi -
    2 * ((j : ℝ) + 1) * Real.pi / (2 * (Lhat : ℝ) + 1)) (by linarith) (by linarith)]

private lemma lastDiagUnit_eq_diagonal (Lhat : ℕ) [NeZero Lhat] :
    (lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ) =
      Matrix.diagonal (fun i ↦ if i = lastTimeIdx Lhat then 1 else 0) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp only [lastDiagUnit_apply, Matrix.diagonal_apply, hij, ↓reduceIte, ite_eq_right_iff,
      one_ne_zero, imp_false, not_and]; rintro rfl; exact Ne.symm hij

private lemma lastDiagUnit_mulVec (Lhat : ℕ) [NeZero Lhat] (u : Fin Lhat → ℝ) (k : Fin Lhat) :
    (lastDiagUnit Lhat *ᵥ u) k = if k = lastTimeIdx Lhat then u k else 0 := by
  rw [lastDiagUnit_eq_diagonal, Matrix.mulVec_diagonal]; split_ifs <;> simp

/-- Exact trigonometric eigenpair equation `M̂_2 u_j = ξ̂_j u_j` for every `j : Fin Lhat`. -/
theorem trackingM2Hat_mulVec_eigenvector (Lhat : ℕ) [NeZero Lhat] (φtilde : ℝ) (j : Fin Lhat) :
    trackingM2Hat Lhat φtilde *ᵥ trackingM2HatEigenvector Lhat j =
      trackingM2HatEigenvalue Lhat φtilde j • trackingM2HatEigenvector Lhat j := by
  let θ : ℝ := 2 * ((j : ℝ) + 1) * Real.pi / (2 * (Lhat : ℝ) + 1)
  let α : ℝ := Real.pi - θ; let f : ℕ → ℝ := fun m ↦ Real.sin ((m : ℝ) * α)
  let u : Fin Lhat → ℝ := trackingM2HatEigenvector Lhat j
  have hu_eq : ∀ k : Fin Lhat, u k = f ((k : ℕ) + 1) := fun k ↦ by simp [u, f, α, θ, Nat.cast_add]
  have hrec : ∀ m : ℕ, f m + f (m + 2) = 2 * Real.cos α * f (m + 1) := fun m ↦ by
    dsimp [f]
    rw [show (m : ℝ) * α = ((m : ℝ) + 1) * α - α by ring,
      show ((m + 2 : ℕ) : ℝ) * α = ((m : ℝ) + 1) * α + α by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) * α = ((m : ℝ) + 1) * α by push_cast; ring,
      Real.sin_sub, Real.sin_add]; ring
  have hf_end : f (Lhat + 1) = f Lhat := by
    let d : ℕ := Lhat - ((j : ℕ) + 1)
    have hd : (d : ℝ) = (Lhat : ℝ) - ((j : ℝ) + 1) := by
      exact_mod_cast Nat.cast_sub (Nat.succ_le_of_lt j.isLt)
    have hden : (2 * (Lhat : ℝ) + 1) ≠ 0 := by positivity
    have hsum : ((Lhat + 1 : ℕ) : ℝ) * α =
        -((Lhat : ℝ) * α) + ((2 * d + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [α, θ]; push_cast; rw [hd]; field_simp [hden]; ring
    dsimp [f]; rw [hsum, Real.sin_add_nat_mul_pi, pow_add, pow_mul]; simp [Real.sin_neg]
  have hcos : Real.cos α = -Real.cos θ := Real.cos_pi_sub θ
  have hsub_u : ∀ k : Fin Lhat, (subdiagNeg Lhat *ᵥ u) k = -f (k : ℕ) := fun k ↦ by
    rw [Matrix.mulVec, dotProduct]
    by_cases hk0 : (k : ℕ) = 0
    · rw [hk0]; simp only [f, Nat.cast_zero, zero_mul, Real.sin_zero, neg_zero]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [subdiagNeg_apply, hk0]
    · let kprev : Fin Lhat := ⟨(k : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single kprev]
      · have heq : (k : ℕ) = (kprev : ℕ) + 1 := by dsimp [kprev]; omega
        rw [subdiagNeg_apply, hu_eq kprev, ← heq]; simp only [heq, ↓reduceIte]; ring
      · intro l _ hl; simp [subdiagNeg_apply, show (k : ℕ) ≠ (l : ℕ) + 1 from
          fun h ↦ hl (Fin.ext (by dsimp [kprev]; omega))]
      · exact fun h ↦ absurd (Finset.mem_univ kprev) h
  have hsup_u : ∀ k : Fin Lhat, ((subdiagNeg Lhat)ᵀ *ᵥ u) k =
      if (k : ℕ) + 1 < Lhat then -f ((k : ℕ) + 2) else 0 := fun k ↦ by
    rw [Matrix.mulVec, dotProduct]
    by_cases hlt : (k : ℕ) + 1 < Lhat
    · simp only [hlt, ↓reduceIte]; rw [Finset.sum_eq_single ⟨(k : ℕ) + 1, hlt⟩]
      · simp only [Matrix.transpose_apply, subdiagNeg_apply, ↓reduceIte, hu_eq]; ring
      · intro l _ hl; simp [Matrix.transpose_apply, subdiagNeg_apply,
          show (l : ℕ) ≠ (k : ℕ) + 1 from fun h ↦ hl (Fin.ext h)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp only [hlt, ↓reduceIte]; exact Finset.sum_eq_zero fun l _ ↦ by
        simp [Matrix.transpose_apply, subdiagNeg_apply, show (l : ℕ) ≠ (k : ℕ) + 1 by
          have := l.isLt; omega]
  ext k; change (trackingM2Hat Lhat φtilde *ᵥ u) k = trackingM2HatEigenvalue Lhat φtilde j * u k
  rw [trackingM2Hat_def, trackingM2_eq_decomp, trackingM2HatEigenvalue_def]
  change _ = (1 + φtilde ^ 2 + 2 * φtilde * Real.cos θ) * u k
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_diagonal, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hsub_u, hsup_u, lastDiagUnit_mulVec, hu_eq]
  have hrec_k := hrec (k : ℕ)
  by_cases hlt : (k : ℕ) + 1 < Lhat
  · have hnot_last : k ≠ lastTimeIdx Lhat := fun h ↦ by
      have hv := congrArg Fin.val h; rw [val_lastTimeIdx] at hv; omega
    simp only [hlt, hnot_last, ↓reduceIte]
    rw [← neg_neg (Real.cos θ), ← hcos]; linear_combination -φtilde * hrec_k
  · have hlast : k = lastTimeIdx Lhat := Fin.ext (by rw [val_lastTimeIdx]; have := k.isLt; omega)
    subst hlast
    have hk2 : f (((lastTimeIdx Lhat : Fin Lhat) : ℕ) + 2) =
        f (((lastTimeIdx Lhat : Fin Lhat) : ℕ) + 1) := by
      have h1 : ((lastTimeIdx Lhat : Fin Lhat) : ℕ) + 1 = Lhat := by
        rw [val_lastTimeIdx]; have := NeZero.pos Lhat; omega
      rw [show ((lastTimeIdx Lhat : Fin Lhat) : ℕ) + 2 = Lhat + 1 by omega, h1, hf_end]
    simp only [hlt, ↓reduceIte]
    rw [hk2] at hrec_k; rw [← neg_neg (Real.cos θ), ← hcos]; linear_combination -φtilde * hrec_k

private lemma trackingM2HatEigenvalue_inj_of_ne_zero {Lhat : ℕ} {φtilde : ℝ} (hφ : φtilde ≠ 0) :
    Function.Injective (trackingM2HatEigenvalue Lhat φtilde) := fun i j hij ↦ by
  rw [trackingM2HatEigenvalue_def, trackingM2HatEigenvalue_def] at hij
  have hcos_eq : Real.cos (2 * ((i : ℝ) + 1) * Real.pi / (2 * (Lhat : ℝ) + 1)) =
      Real.cos (2 * ((j : ℝ) + 1) * Real.pi / (2 * (Lhat : ℝ) + 1)) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero hφ) (by linarith)
  rcases angle_bounds_trackingM2Hat i with ⟨hi0, hipi⟩
  rcases angle_bounds_trackingM2Hat j with ⟨hj0, hjpi⟩
  have hinj := Real.strictAntiOn_cos.injOn ⟨hi0.le, hipi.le⟩ ⟨hj0.le, hjpi.le⟩ hcos_eq
  have hden : (2 * (Lhat : ℝ) + 1) ≠ 0 := by positivity
  have h2 := mul_right_cancel₀ Real.pi_ne_zero (mul_right_cancel₀ hden
    ((div_eq_div_iff hden hden).mp hinj))
  exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))

private lemma trackingM2HatEigenvector_orthogonal (Lhat : ℕ) [NeZero Lhat] {i j : Fin Lhat}
    (hij : i ≠ j) : trackingM2HatEigenvector Lhat i ⬝ᵥ trackingM2HatEigenvector Lhat j = 0 := by
  let ui := trackingM2HatEigenvector Lhat i; let uj := trackingM2HatEigenvector Lhat j
  have h1 : (trackingM2Hat Lhat 1 *ᵥ ui) ⬝ᵥ uj =
      trackingM2HatEigenvalue Lhat 1 i * (ui ⬝ᵥ uj) := by
    rw [trackingM2Hat_mulVec_eigenvector, smul_dotProduct, smul_eq_mul]
  have h2 : (trackingM2Hat Lhat 1 *ᵥ ui) ⬝ᵥ uj =
      trackingM2HatEigenvalue Lhat 1 j * (ui ⬝ᵥ uj) := by
    rw [dotProduct_comm, ← (isSymm_trackingM2Hat Lhat 1).eq, dotProduct_transpose_mulVec_real,
      trackingM2Hat_mulVec_eigenvector, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have hne : trackingM2HatEigenvalue Lhat 1 i ≠ trackingM2HatEigenvalue Lhat 1 j :=
    fun h ↦ hij (trackingM2HatEigenvalue_inj_of_ne_zero one_ne_zero h)
  exact (mul_eq_zero.mp (show (trackingM2HatEigenvalue Lhat 1 i -
    trackingM2HatEigenvalue Lhat 1 j) * (ui ⬝ᵥ uj) = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hne)

private lemma dotProduct_eigenvector_sum (Lhat : ℕ) [NeZero Lhat] (c : Fin Lhat → ℝ)
    (j : Fin Lhat) : trackingM2HatEigenvector Lhat j ⬝ᵥ
      (∑ i, c i • trackingM2HatEigenvector Lhat i) =
      c j * (trackingM2HatEigenvector Lhat j ⬝ᵥ trackingM2HatEigenvector Lhat j) := by
  rw [dotProduct_sum, Finset.sum_eq_single j]
  · rw [dotProduct_smul, smul_eq_mul]
  · intro i _ hi; rw [dotProduct_smul, smul_eq_mul,
      trackingM2HatEigenvector_orthogonal Lhat (Ne.symm hi), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

private lemma exists_eigenvector_expansion (Lhat : ℕ) [NeZero Lhat] (w : Fin Lhat → ℝ) :
    ∃ c : Fin Lhat → ℝ, w = ∑ j : Fin Lhat, c j • trackingM2HatEigenvector Lhat j := by
  let U : Matrix (Fin Lhat) (Fin Lhat) ℝ := Matrix.of fun k j ↦ trackingM2HatEigenvector Lhat j k
  have hmul : ∀ c : Fin Lhat → ℝ, U *ᵥ c = ∑ j, c j • trackingM2HatEigenvector Lhat j := fun c ↦
    funext fun k ↦ by
      simp [U, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hdet : IsUnit U.det := isUnit_iff_ne_zero.mpr fun hdet0 ↦ by
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨c, hc, hUc⟩
    rw [hmul] at hUc; refine hc (funext fun i ↦ ?_)
    have hdot := congrArg (trackingM2HatEigenvector Lhat i ⬝ᵥ ·) hUc
    rw [dotProduct_zero, dotProduct_eigenvector_sum] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right
      (dotProduct_self_pos_real (trackingM2HatEigenvector_ne_zero Lhat i)).ne'
  exact ⟨U⁻¹ *ᵥ w, by rw [← hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]⟩

/-- Complete eigenvalue set of `M̂_2` (Equation (5.11)):
`spectrum ℝ (trackingM2Hat Lhat φ̃) = {ξ̂_j | j : Fin L̂}`. -/
theorem spectrum_real_trackingM2Hat (Lhat : ℕ) [NeZero Lhat] (φtilde : ℝ) :
    spectrum ℝ (trackingM2Hat Lhat φtilde) =
      Set.range (trackingM2HatEigenvalue Lhat φtilde) := by
  ext ξ; rw [mem_spectrum_matrix_iff_exists_mulVec, Set.mem_range]; constructor
  · rintro ⟨w, hw, heig⟩; rcases exists_eigenvector_expansion Lhat w with ⟨c, rfl⟩
    have hex_j : ∃ j : Fin Lhat, c j ≠ 0 := by
      by_contra hall; exact hw (by simp [fun j ↦ not_ne_iff.mp (not_exists.mp hall j)])
    rcases hex_j with ⟨j, hcj⟩
    have hdot := congrArg (trackingM2HatEigenvector Lhat j ⬝ᵥ ·) heig
    rw [← (isSymm_trackingM2Hat Lhat φtilde).eq, dotProduct_transpose_mulVec_real,
      trackingM2Hat_mulVec_eigenvector, smul_dotProduct, smul_eq_mul, dotProduct_smul,
      smul_eq_mul, dotProduct_eigenvector_sum] at hdot
    exact ⟨j, mul_right_cancel₀ (mul_ne_zero hcj
      (dotProduct_self_pos_real (trackingM2HatEigenvector_ne_zero Lhat j)).ne') hdot⟩
  · rintro ⟨j, rfl⟩; exact ⟨trackingM2HatEigenvector Lhat j,
      trackingM2HatEigenvector_ne_zero Lhat j, trackingM2Hat_mulVec_eigenvector Lhat φtilde j⟩

/-- Strict lower bound `(1 - φ̃)² < ξ̂_j` on every eigenvalue of `M̂_2` when `0 < φ̃`. -/
theorem sq_one_sub_lt_trackingM2HatEigenvalue {Lhat : ℕ} {φtilde : ℝ} (hφ : 0 < φtilde)
    (j : Fin Lhat) : (1 - φtilde) ^ 2 < trackingM2HatEigenvalue Lhat φtilde j := by
  rcases angle_bounds_trackingM2Hat j with ⟨hθ0, hθpi⟩
  have hcos : -1 < Real.cos (2 * ((j : ℝ) + 1) * Real.pi / (2 * (Lhat : ℝ) + 1)) := by
    simpa [Real.cos_pi] using
      Real.strictAntiOn_cos ⟨hθ0.le, hθpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθpi
  rw [trackingM2HatEigenvalue_def]; nlinarith

/-- Positive-semidefinite rank-1 perturbation `M_2 - (1 - φ̃)² I ≻ 0` from `M̂_2`
(`src/proof-tr/proof-tr.tex:154-155`). -/
theorem posDef_trackingM2_sub_sq_one_sub (Lhat : ℕ) [NeZero Lhat] {φtilde : ℝ}
    (h0 : 0 < φtilde) (h1 : φtilde < 1) :
    (trackingM2 Lhat φtilde - (1 - φtilde) ^ 2 • 1).PosDef := by
  have hH : (trackingM2Hat Lhat φtilde - (1 - φtilde) ^ 2 • 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      (isSymm_trackingM2Hat Lhat φtilde).eq, Matrix.transpose_smul, Matrix.transpose_one]
  have hPD_hat : (trackingM2Hat Lhat φtilde - (1 - φtilde) ^ 2 • 1).PosDef := by
    rw [hH.posDef_iff_eigenvalues_pos]; intro i
    rcases (mem_spectrum_matrix_iff_exists_mulVec _ _).mp (hH.eigenvalues_mem_spectrum_real i)
      with ⟨w, hw, heig⟩
    have heig' : trackingM2Hat Lhat φtilde *ᵥ w =
        (hH.eigenvalues i + (1 - φtilde) ^ 2) • w := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at heig
      rw [heig, ← add_smul]
    have hmem : hH.eigenvalues i + (1 - φtilde) ^ 2 ∈ spectrum ℝ (trackingM2Hat Lhat φtilde) :=
      (mem_spectrum_matrix_iff_exists_mulVec _ _).mpr ⟨w, hw, heig'⟩
    rw [spectrum_real_trackingM2Hat] at hmem; rcases hmem with ⟨j, hj⟩
    linarith [sq_one_sub_lt_trackingM2HatEigenvalue (Lhat := Lhat) h0 j]
  have hPSD : Matrix.PosSemidef
      ((φtilde - φtilde ^ 2) • (lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ)) := by
    rw [lastDiagUnit_eq_diagonal]
    exact (Matrix.PosSemidef.diagonal fun _ ↦ by split_ifs <;> positivity).smul (by nlinarith)
  have hdecomp : trackingM2 Lhat φtilde - (1 - φtilde) ^ 2 • 1 =
      (trackingM2Hat Lhat φtilde - (1 - φtilde) ^ 2 • 1) +
        (φtilde - φtilde ^ 2) • lastDiagUnit Lhat := by rw [trackingM2Hat_def]; abel
  rw [hdecomp]; exact hPD_hat.add_posSemidef hPSD

private lemma quadForm_trackingM2_gt_real (Lhat : ℕ) [NeZero Lhat] {φtilde : ℝ}
    (h0 : 0 < φtilde) (h1 : φtilde < 1) {w : Fin Lhat → ℝ} (hw : w ≠ 0) :
    (1 - φtilde) ^ 2 * (w ⬝ᵥ w) < w ⬝ᵥ (trackingM2 Lhat φtilde *ᵥ w) := by
  have h := (posDef_trackingM2_sub_sq_one_sub Lhat h0 h1).re_dotProduct_pos hw
  simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h; linarith

/-- Complex Rayleigh strict lower bound `(1 - φ̃)² ‖v‖² < v* M_2 v` for `v ≠ 0`
and `0 < φ̃ < 1`. -/
theorem re_quadForm_trackingM2_gt (Lhat : ℕ) [NeZero Lhat] {φtilde : ℝ}
    (h0 : 0 < φtilde) (h1 : φtilde < 1) {v : Fin Lhat → ℂ} (hv : v ≠ 0) :
    (1 - φtilde) ^ 2 * (star v ⬝ᵥ v).re <
      (star v ⬝ᵥ (((trackingM2 Lhat φtilde).map Complex.ofReal) *ᵥ v)).re := by
  have hge : ∀ w : Fin Lhat → ℝ,
      (1 - φtilde) ^ 2 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (trackingM2 Lhat φtilde *ᵥ w) := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; simp
    · exact (quadForm_trackingM2_gt_real Lhat h0 h1 hw).le
  rw [re_star_dotProduct_map_ofReal_mulVec, re_star_dotProduct_self]
  rcases Function.ne_iff.mp hv with ⟨i, hi⟩
  by_cases hre : (v i).re = 0
  · have him : (v i).im ≠ 0 := fun him ↦ hi (Complex.ext hre him)
    linarith [hge (fun j ↦ (v j).re), quadForm_trackingM2_gt_real Lhat h0 h1
      (w := fun j ↦ (v j).im) (fun h ↦ him (congrFun h i))]
  · linarith [quadForm_trackingM2_gt_real Lhat h0 h1 (w := fun j ↦ (v j).re)
      (fun h ↦ hre (congrFun h i)), hge (fun j ↦ (v j).im)]

/-- **Lemma 5.3** (`\label{lmm:paraopt:M2eig}`, `src/proof-tr/proof-tr.tex:137-155`):
when `0 < φ̃ < 1`, every eigenvalue `ξ` of `M_2` satisfies `(1 - φ̃)² < ξ`. -/
theorem trackingM2_eigenvalue_gt_sq_one_sub (Lhat : ℕ) [NeZero Lhat] {φtilde : ℝ}
    (h0 : 0 < φtilde) (h1 : φtilde < 1) {ξ : ℝ} (hξ : ξ ∈ spectrum ℝ (trackingM2 Lhat φtilde)) :
    (1 - φtilde) ^ 2 < ξ := by
  rcases (mem_spectrum_matrix_iff_exists_mulVec (trackingM2 Lhat φtilde) ξ).mp hξ
    with ⟨w, hw, heig⟩
  have hlt := quadForm_trackingM2_gt_real Lhat h0 h1 hw
  rw [heig, dotProduct_smul, smul_eq_mul] at hlt
  exact lt_of_mul_lt_mul_right hlt (dotProduct_self_pos_real hw).le

/-- **Lemma 5.3** (`Matrix.IsHermitian.eigenvalues` form): for `0 < φ̃ < 1`, every Hermitian
eigenvalue of `M_2` strictly exceeds `(1 - φ̃)²`. -/
theorem lt_eigenvalues_trackingM2 (Lhat : ℕ) [NeZero Lhat] {φtilde : ℝ}
    (h0 : 0 < φtilde) (h1 : φtilde < 1) (i : Fin Lhat) :
    (1 - φtilde) ^ 2 < (isHermitian_trackingM2 Lhat φtilde).eigenvalues i :=
  trackingM2_eigenvalue_gt_sq_one_sub Lhat h0 h1
    ((isHermitian_trackingM2 Lhat φtilde).eigenvalues_mem_spectrum_real i)

/-! ### Section 5.3 & Theorem 3.6: Tracking Convergence Factor Bound and Erratum 3 -/

/-- Single-mode tracking convergence bound `√(((φ̃ - φ)² + (ψ̃ - ψ)²) / ((1 - φ̃)² + ψ̃²))`
in Equation (3.14). -/
noncomputable def trackingModalBound (φ ψ φtilde ψtilde : ℝ) : ℝ :=
  Real.sqrt (((φtilde - φ) ^ 2 + (ψtilde - ψ) ^ 2) / ((1 - φtilde) ^ 2 + ψtilde ^ 2))
theorem trackingModalBound_def (φ ψ φtilde ψtilde : ℝ) : trackingModalBound φ ψ φtilde ψtilde =
    Real.sqrt (((φtilde - φ) ^ 2 + (ψtilde - ψ) ^ 2) / ((1 - φtilde) ^ 2 + ψtilde ^ 2)) := by rfl
theorem trackingModalBound_nonneg (φ ψ φtilde ψtilde : ℝ) :
    0 ≤ trackingModalBound φ ψ φtilde ψtilde := Real.sqrt_nonneg _
@[simp] theorem trackingModalBound_self (φ ψ : ℝ) : trackingModalBound φ ψ φ ψ = 0 := by
  rw [trackingModalBound_def]; simp

theorem trackingModalBound_pos_iff {φ ψ φtilde ψtilde : ℝ}
    (hden : (1 - φtilde) ^ 2 + ψtilde ^ 2 ≠ 0) :
    0 < trackingModalBound φ ψ φtilde ψtilde ↔ (φtilde, ψtilde) ≠ (φ, ψ) := by
  have hden_pos : 0 < (1 - φtilde) ^ 2 + ψtilde ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hden.symm
  rw [trackingModalBound_def, Real.sqrt_pos, div_pos_iff_of_pos_right hden_pos]
  refine ⟨fun h heq ↦ by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp at h, fun hne ↦ ?_⟩
  by_contra hle
  have h0 := le_antisymm (not_lt.mp hle) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h1 : φtilde - φ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (ψtilde - ψ)]) (sq_nonneg _))
  have h2 : ψtilde - ψ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (φtilde - φ)]) (sq_nonneg _))
  exact hne (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))

/-- Global tracking convergence bound `ρ*` across `M` spatial modes (Theorem 3.6, Eq. (3.14)). -/
noncomputable def trackingRhoStar {M : ℕ} [NeZero M] (φ ψ φtilde ψtilde : Fin M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun m : Fin M ↦ trackingModalBound (φ m) (ψ m) (φtilde m) (ψtilde m))
theorem trackingRhoStar_def {M : ℕ} [NeZero M] (φ ψ φtilde ψtilde : Fin M → ℝ) :
    trackingRhoStar φ ψ φtilde ψtilde = Finset.univ.sup' Finset.univ_nonempty
      (fun m : Fin M ↦ trackingModalBound (φ m) (ψ m) (φtilde m) (ψtilde m)) := by rfl
theorem le_trackingRhoStar {M : ℕ} [NeZero M] (φ ψ φtilde ψtilde : Fin M → ℝ) (m : Fin M) :
    trackingModalBound (φ m) (ψ m) (φtilde m) (ψtilde m) ≤ trackingRhoStar φ ψ φtilde ψtilde :=
  Finset.le_sup' (fun m : Fin M ↦ trackingModalBound (φ m) (ψ m) (φtilde m) (ψtilde m))
    (Finset.mem_univ m)
@[simp] theorem trackingRhoStar_lt_iff {M : ℕ} [NeZero M] (φ ψ φtilde ψtilde : Fin M → ℝ)
    (c : ℝ) : trackingRhoStar φ ψ φtilde ψtilde < c ↔
      ∀ m : Fin M, trackingModalBound (φ m) (ψ m) (φtilde m) (ψtilde m) < c := by
  rw [trackingRhoStar_def, Finset.sup'_lt_iff]; simp
theorem trackingRhoStar_nonneg {M : ℕ} [NeZero M] (φ ψ φtilde ψtilde : Fin M → ℝ) :
    0 ≤ trackingRhoStar φ ψ φtilde ψtilde :=
  (trackingModalBound_nonneg _ _ _ _).trans (le_trackingRhoStar φ ψ φtilde ψtilde 0)
@[simp] theorem trackingRhoStar_self {M : ℕ} [NeZero M] (φ ψ : Fin M → ℝ) :
    trackingRhoStar φ ψ φ ψ = 0 := by
  rw [trackingRhoStar_def]
  exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ by simp)
    ((Finset.le_sup' (fun m : Fin M ↦ trackingModalBound (φ m) (ψ m) (φ m) (ψ m))
      (Finset.mem_univ (0 : Fin M))).trans_eq' (by simp))

/-- Equation (5.7) (`src/proof-tr/proof-tr.tex:113-116`): Rayleigh expression for `‖μ‖²`. -/
theorem exists_rayleigh_quotient_trackingModalIterMatrix (Lhat : ℕ) (φtilde ψtilde φ ψ : ℝ)
    {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((trackingModalIterMatrix Lhat φtilde ψtilde φ ψ).map Complex.ofReal)) :
    ∃ v : Fin Lhat → ℂ, v ≠ 0 ∧
      0 < (star v ⬝ᵥ (((trackingM2 Lhat φtilde).map Complex.ofReal) *ᵥ v)).re +
        ψtilde ^ 2 * (star v ⬝ᵥ v).re ∧
      ‖μ‖ ^ 2 =
        ((star v ⬝ᵥ (((trackingM1 Lhat φ φtilde).map Complex.ofReal) *ᵥ v)).re +
          (ψ - ψtilde) ^ 2 * (star v ⬝ᵥ v).re) /
        ((star v ⬝ᵥ (((trackingM2 Lhat φtilde).map Complex.ofReal) *ᵥ v)).re +
          ψtilde ^ 2 * (star v ⬝ᵥ v).re) := by
  rw [trackingModalIterMatrix_def] at hμ
  have hθ : 1 - μ ∈ spectrum ℂ (((trackingModalMatrix Lhat φtilde ψtilde)⁻¹ *
      trackingModalMatrix Lhat φ ψ).map Complex.ofReal) := by
    simp only [spectrum.mem_iff] at hμ ⊢; intro hu; apply hμ
    have heq : algebraMap ℂ (Matrix (Fin Lhat ⊕ Fin Lhat) (Fin Lhat ⊕ Fin Lhat) ℂ) μ -
        (1 - (trackingModalMatrix Lhat φtilde ψtilde)⁻¹ *
          trackingModalMatrix Lhat φ ψ).map Complex.ofReal =
        -(algebraMap ℂ _ (1 - μ) - ((trackingModalMatrix Lhat φtilde ψtilde)⁻¹ *
          trackingModalMatrix Lhat φ ψ).map Complex.ofReal) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.map_apply, Complex.ofReal_sub]
      by_cases hij : i = j <;> simp [hij]; ring
    rw [heq]; exact hu.neg
  rw [trackingModalMatrix_def Lhat φtilde ψtilde, trackingModalMatrix_def Lhat φ ψ] at hθ
  have hunit := isUnit_trackingModalMatrix Lhat φtilde ψtilde
  rw [trackingModalMatrix_def] at hunit
  rcases exists_rayleigh_quotient_of_mem_spectrum_pencil (bidiagSub Lhat φ)
    (bidiagSub Lhat φtilde) ψ ψtilde hunit hθ with ⟨v, hv, hden_pos, hnorm⟩
  rw [show 1 - (1 - μ) = μ by ring] at hnorm
  have hsplit : ∀ (M : Matrix (Fin Lhat) (Fin Lhat) ℝ) (s : ℝ),
      (star v ⬝ᵥ (((M + s ^ 2 • (1 : Matrix (Fin Lhat) (Fin Lhat) ℝ)).map
        Complex.ofReal) *ᵥ v)).re =
      (star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v)).re + s ^ 2 * (star v ⬝ᵥ v).re := fun M s ↦ by
    rw [re_star_dotProduct_map_ofReal_mulVec, re_star_dotProduct_map_ofReal_mulVec,
      re_star_dotProduct_self]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]; ring
  rw [← trackingM2_def, hsplit] at hden_pos hnorm; rw [← trackingM1_def, hsplit] at hnorm
  exact ⟨v, hv, hden_pos, hnorm⟩

/-- Strict modal spectral radius bound `ρ(S_σ) < trackingModalBound φ ψ φ̃ ψ̃` whenever
`0 < φ̃ < 1` and `(φ̃, ψ̃) ≠ (φ, ψ)` (Equation (5.9)). -/
theorem realSpectralRadius_trackingModalIterMatrix_lt_trackingModalBound (Lhat : ℕ) [NeZero Lhat]
    {φ ψ φtilde ψtilde : ℝ} (h0 : 0 < φtilde) (h1 : φtilde < 1)
    (hne : (φtilde, ψtilde) ≠ (φ, ψ)) :
    realSpectralRadius (trackingModalIterMatrix Lhat φtilde ψtilde φ ψ) <
      trackingModalBound φ ψ φtilde ψtilde := by
  have : Nonempty (Fin Lhat ⊕ Fin Lhat) := ⟨Sum.inl (firstTimeIdx Lhat)⟩
  rw [realSpectralRadius_lt_iff]; intro μ hμ
  rcases exists_rayleigh_quotient_trackingModalIterMatrix Lhat φtilde ψtilde φ ψ hμ
    with ⟨v, hv, hden1_pos, hnorm⟩
  have hM1 := re_quadForm_trackingM1_le Lhat φ φtilde v
  have hM2 := re_quadForm_trackingM2_gt Lhat h0 h1 hv
  have hden2_pos : 0 < (1 - φtilde) ^ 2 + ψtilde ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by linarith)) (sq_nonneg _)
  have hnum_pos : 0 < (φtilde - φ) ^ 2 + (ψtilde - ψ) ^ 2 := by
    have hpos := (trackingModalBound_pos_iff hden2_pos.ne').mpr hne
    rwa [trackingModalBound_def, Real.sqrt_pos, div_pos_iff_of_pos_right hden2_pos] at hpos
  have hnum_le : (star v ⬝ᵥ (((trackingM1 Lhat φ φtilde).map Complex.ofReal) *ᵥ v)).re +
      (ψ - ψtilde) ^ 2 * (star v ⬝ᵥ v).re ≤
      ((φtilde - φ) ^ 2 + (ψtilde - ψ) ^ 2) * (star v ⬝ᵥ v).re := by nlinarith
  have hden_lt : ((1 - φtilde) ^ 2 + ψtilde ^ 2) * (star v ⬝ᵥ v).re <
      (star v ⬝ᵥ (((trackingM2 Lhat φtilde).map Complex.ofReal) *ᵥ v)).re +
        ψtilde ^ 2 * (star v ⬝ᵥ v).re := by linarith
  rw [trackingModalBound_def, ← Real.sqrt_sq (norm_nonneg μ)]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  rw [hnorm, div_lt_div_iff₀ hden1_pos hden2_pos]
  calc _ ≤ (((φtilde - φ) ^ 2 + (ψtilde - ψ) ^ 2) * (star v ⬝ᵥ v).re) *
          ((1 - φtilde) ^ 2 + ψtilde ^ 2) := mul_le_mul_of_nonneg_right hnum_le hden2_pos.le
    _ = ((φtilde - φ) ^ 2 + (ψtilde - ψ) ^ 2) *
          (((1 - φtilde) ^ 2 + ψtilde ^ 2) * (star v ⬝ᵥ v).re) := by ring
    _ < _ := mul_lt_mul_of_pos_left hden_lt hnum_pos

/-- Unconditional modal spectral radius bound `ρ(S_σ) ≤ trackingModalBound φ ψ φ̃ ψ̃`
when `0 < φ̃ < 1` (Equation (5.9), non-strict general case). -/
theorem realSpectralRadius_trackingModalIterMatrix_le_trackingModalBound (Lhat : ℕ) [NeZero Lhat]
    (φ ψ : ℝ) {φtilde : ℝ} (ψtilde : ℝ) (h0 : 0 < φtilde) (h1 : φtilde < 1) :
    realSpectralRadius (trackingModalIterMatrix Lhat φtilde ψtilde φ ψ) ≤
      trackingModalBound φ ψ φtilde ψtilde := by
  by_cases hne : (φtilde, ψtilde) = (φ, ψ)
  · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩
    rw [trackingModalBound_self, realSpectralRadius_le_iff le_rfl]; intro μ hμ
    rcases exists_rayleigh_quotient_trackingModalIterMatrix Lhat φtilde ψtilde φtilde ψtilde hμ
      with ⟨v, _, hden, hnorm⟩
    have hle := re_quadForm_trackingM1_le Lhat φtilde φtilde v
    have h0' : ‖μ‖ ^ 2 ≤ 0 := hnorm ▸ div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
    exact (sq_eq_zero_iff.mp (le_antisymm h0' (sq_nonneg _))).le
  · exact (realSpectralRadius_trackingModalIterMatrix_lt_trackingModalBound Lhat h0 h1 hne).le

section GlobalBounds

variable (Lhat : ℕ) [NeZero Lhat] {M : ℕ} [NeZero M]
  {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ} {σ φ ψ φtilde ψtilde : Fin M → ℝ}

/-- **Theorem 3.6 (non-strict bound)**: `ρ ≤ ρ*`. -/
theorem realSpectralRadius_trackingIterMatrix_le_trackingRhoStar
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m)) :
    realSpectralRadius (paraOptIterMatrix (trackingSystemMatrix Lhat Φtilde Φtilde Ψtilde Ψtilde)
      (trackingSystemMatrix Lhat Φ Φ Ψ Ψ)) ≤ trackingRhoStar φ ψ φtilde ψtilde := by
  rw [realSpectralRadius_trackingIterMatrix_eq_sup' Lhat hsim]
  refine Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ ?_
  rcases (isAdmissibleModalPair_iff _ _ _ _).mp (hadm m) with ⟨_, h0, h1, _⟩
  exact (realSpectralRadius_trackingModalIterMatrix_le_trackingModalBound
    Lhat (φ m) (ψ m) (ψtilde m) h0 h1).trans (le_trackingRhoStar φ ψ φtilde ψtilde m)

/-- **Theorem 3.6 (sharp strict bound)** (`\label{thm:conv:conv:tr-gen}`,
`src/conv/conv.tex:3-11`): if `∃ m, (φ̃_m, ψ̃_m) ≠ (φ_m, ψ_m)`, then `ρ < ρ*`. -/
theorem realSpectralRadius_trackingIterMatrix_lt_trackingRhoStar
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m))
    (hne : ∃ m : Fin M, (φtilde m, ψtilde m) ≠ (φ m, ψ m)) :
    realSpectralRadius (paraOptIterMatrix (trackingSystemMatrix Lhat Φtilde Φtilde Ψtilde Ψtilde)
      (trackingSystemMatrix Lhat Φ Φ Ψ Ψ)) < trackingRhoStar φ ψ φtilde ψtilde := by
  rcases hne with ⟨m0, hm0⟩
  rcases (isAdmissibleModalPair_iff _ _ _ _).mp (hadm m0) with ⟨_, _, h1_m0, _⟩
  have hden_m0 : (1 - φtilde m0) ^ 2 + ψtilde m0 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by linarith)) (sq_nonneg _)).ne'
  have hrho_pos : 0 < trackingRhoStar φ ψ φtilde ψtilde :=
    ((trackingModalBound_pos_iff hden_m0).mpr hm0).trans_le
      (le_trackingRhoStar φ ψ φtilde ψtilde m0)
  rw [realSpectralRadius_trackingIterMatrix_eq_sup' Lhat hsim, Finset.sup'_lt_iff]; intro m _
  rcases (isAdmissibleModalPair_iff _ _ _ _).mp (hadm m) with ⟨_, h0, h1, _⟩
  by_cases hm : (φtilde m, ψtilde m) = (φ m, ψ m)
  · rcases Prod.mk.inj hm with ⟨hφm, hψm⟩
    have hmb0 : trackingModalBound (φ m) (ψ m) (φtilde m) (ψtilde m) = 0 := by
      rw [hφm, hψm, trackingModalBound_self]
    exact ((realSpectralRadius_trackingModalIterMatrix_le_trackingModalBound
      Lhat (φ m) (ψ m) (ψtilde m) h0 h1).trans_eq hmb0).trans_lt hrho_pos
  · exact (realSpectralRadius_trackingModalIterMatrix_lt_trackingModalBound
      Lhat h0 h1 hm).trans_le (le_trackingRhoStar φ ψ φtilde ψtilde m)

/-- Exact equivalence characterizing strict `<` in Theorem 3.6:
`ρ < ρ* ↔ ∃ m, (φ̃_m, ψ̃_m) ≠ (φ_m, ψ_m)`. -/
theorem realSpectralRadius_trackingIterMatrix_lt_trackingRhoStar_iff
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m)) :
    realSpectralRadius (paraOptIterMatrix (trackingSystemMatrix Lhat Φtilde Φtilde Ψtilde Ψtilde)
      (trackingSystemMatrix Lhat Φ Φ Ψ Ψ)) < trackingRhoStar φ ψ φtilde ψtilde ↔
      ∃ m : Fin M, (φtilde m, ψtilde m) ≠ (φ m, ψ m) := by
  refine ⟨fun hlt ↦ ?_, realSpectralRadius_trackingIterMatrix_lt_trackingRhoStar Lhat hsim hadm⟩
  by_contra hall
  rw [show φtilde = φ from funext fun m ↦ (Prod.mk.inj (not_ne_iff.mp (not_exists.mp hall m))).1,
    show ψtilde = ψ from funext fun m ↦ (Prod.mk.inj (not_ne_iff.mp (not_exists.mp hall m))).2,
    trackingRhoStar_self] at hlt
  exact not_lt_of_ge (realSpectralRadius_nonneg _) hlt

/-- **Theorem 3.6 (`spectralRadius ℂ` unconditional bound)**: `spectralRadius ℂ S ≤ ρ*`. -/
theorem spectralRadius_trackingIterMatrix_le_trackingRhoStar
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m)) :
    spectralRadius ℂ ((paraOptIterMatrix (trackingSystemMatrix Lhat Φtilde Φtilde Ψtilde Ψtilde)
      (trackingSystemMatrix Lhat Φ Φ Ψ Ψ)).map Complex.ofReal) ≤
      ENNReal.ofReal (trackingRhoStar φ ψ φtilde ψtilde) := by
  rw [← ennreal_ofReal_realSpectralRadius]
  exact ENNReal.ofReal_le_ofReal
    (realSpectralRadius_trackingIterMatrix_le_trackingRhoStar Lhat hsim hadm)

/-- **Theorem 3.6 (`spectralRadius ℂ` strict bound)**: `spectralRadius ℂ S < ρ*`. -/
theorem spectralRadius_trackingIterMatrix_lt_trackingRhoStar
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m))
    (hne : ∃ m : Fin M, (φtilde m, ψtilde m) ≠ (φ m, ψ m)) :
    spectralRadius ℂ ((paraOptIterMatrix (trackingSystemMatrix Lhat Φtilde Φtilde Ψtilde Ψtilde)
      (trackingSystemMatrix Lhat Φ Φ Ψ Ψ)).map Complex.ofReal) <
      ENNReal.ofReal (trackingRhoStar φ ψ φtilde ψtilde) := by
  have hlt := realSpectralRadius_trackingIterMatrix_lt_trackingRhoStar Lhat hsim hadm hne
  rw [← ennreal_ofReal_realSpectralRadius]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (realSpectralRadius_nonneg _) hlt)).mpr hlt

/-- **Theorem 3.6 (Assumption 3.2 symmetry form)**: strict bound `ρ < ρ*`. -/
theorem realSpectralRadius_trackingIterMatrix_lt_trackingRhoStar_of_symmetry
    {ΦP ΦQ ΨP ΨQ ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ : Matrix (Fin M) (Fin M) ℝ}
    (hsym : IsTrackingPropagatorSymmetry ΦP ΦQ ΨP ΨQ Φ Ψ)
    (hsymTilde : IsTrackingPropagatorSymmetry ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ Φtilde Ψtilde)
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m))
    (hne : ∃ m : Fin M, (φtilde m, ψtilde m) ≠ (φ m, ψ m)) :
    realSpectralRadius (paraOptIterMatrix
      (trackingSystemMatrix Lhat ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ)
      (trackingSystemMatrix Lhat ΦP ΦQ ΨP ΨQ)) < trackingRhoStar φ ψ φtilde ψtilde := by
  rcases (isTrackingPropagatorSymmetry_iff _ _ _ _ _ _).mp hsym with ⟨rfl, rfl, rfl, rfl⟩
  rcases (isTrackingPropagatorSymmetry_iff _ _ _ _ _ _).mp hsymTilde with ⟨rfl, rfl, rfl, rfl⟩
  exact realSpectralRadius_trackingIterMatrix_lt_trackingRhoStar Lhat hsim hadm hne

end GlobalBounds

/-- **Erratum 3 counterexample (`src/conv/conv.tex:3-8`, Theorem 3.6)**: genuine `M = 1, L̂ = 1`
linear diffusive tracking system (`K = 1 ≻ 0`) with equal admissible propagators `(1/2, 1)` where
Assumptions 3.1–3.3 hold simultaneously and `ρ = ρ* = 0`, refuting unconditional `<`. -/
theorem erratum3_thm3_6_equal_propagators_counterexample :
    ∃ (K V Φ Ψ : Matrix (Fin 1) (Fin 1) ℝ) (σ φ ψ : Fin 1 → ℝ)
      (P Q : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      K.PosDef ∧ (IsAffineForwardPropagator Φ Ψ 0 P ∧ IsAffineAdjointPropagator Φ Ψ 0 Q) ∧
      (IsTrackingPropagatorSymmetry Φ Φ Ψ Ψ Φ Ψ ∧
        IsSimultaneousEigenbasis V K Φ Ψ Φ Ψ σ φ ψ φ ψ) ∧
      (∀ m : Fin 1, IsAdmissibleModalPair (φ m) (ψ m) (φ m) (ψ m)) ∧
      realSpectralRadius (paraOptIterMatrix
        (trackingSystemMatrix 1 Φ Φ Ψ Ψ) (trackingSystemMatrix 1 Φ Φ Ψ Ψ)) = 0 ∧
      trackingRhoStar φ ψ φ ψ = 0 ∧
      ¬ (realSpectralRadius (paraOptIterMatrix
          (trackingSystemMatrix 1 Φ Φ Ψ Ψ) (trackingSystemMatrix 1 Φ Φ Ψ Ψ)) <
          trackingRhoStar φ ψ φ ψ) := by
  let Φ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let φ : Fin 1 → ℝ := fun _ ↦ 1 / 2; let ψ : Fin 1 → ℝ := fun _ ↦ 1
  have hsim : IsSimultaneousEigenbasis 1 1 Φ 1 Φ 1 (fun _ ↦ 1) φ ψ φ ψ := by
    rw [isSimultaneousEigenbasis_iff]; refine ⟨isUnit_one, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i j; fin_cases i; fin_cases j; simp [Φ, φ, ψ]
  have hadm : ∀ m : Fin 1, IsAdmissibleModalPair (φ m) (ψ m) (φ m) (ψ m) := fun _ ↦ by
    rw [isAdmissibleModalPair_iff]; dsimp [φ, ψ]; norm_num
  have hrho_eq : realSpectralRadius (paraOptIterMatrix
      (trackingSystemMatrix 1 Φ Φ 1 1) (trackingSystemMatrix 1 Φ Φ 1 1)) = 0 :=
    le_antisymm (by simpa [trackingRhoStar_self] using
      realSpectralRadius_trackingIterMatrix_le_trackingRhoStar 1 hsim hadm)
      (realSpectralRadius_nonneg _)
  refine ⟨1, 1, Φ, 1, fun _ ↦ 1, φ, ψ, fun y lam ↦ Φ *ᵥ y - (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ lam,
    fun y lam ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y + Φ *ᵥ lam, Matrix.PosDef.one,
    ⟨(isAffineForwardPropagator_iff _ _ _ _).mpr fun _ _ ↦ by simp,
      (isAffineAdjointPropagator_iff _ _ _ _).mpr fun _ _ ↦ by simp⟩,
    ⟨(isTrackingPropagatorSymmetry_iff _ _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩, hsim⟩,
    hadm, hrho_eq, trackingRhoStar_self φ ψ, ?_⟩
  rw [hrho_eq, trackingRhoStar_self]; exact lt_irrefl 0

end Papers.arxiv_2304_09235
