module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Fabian Taubert, "Nonlinear
   Approximation with Subsampled Rank-1 Lattices", arXiv:2303.17541v2,
   https://arxiv.org/abs/2303.17541v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17541/README.md.
-/

public import Papers.arxiv_2303_17541.Rank1Lattice
public import PaperLib.Probability.Concentration.MatrixChernoff
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Complex Matrix Chernoff Bridge and Subsampled Rank-1 Lattice Concentration

Establishes the real block-matrix embedding `realifyComplexMatrix` from `ℂ^{ι × ι}` into
`ℝ^{(ι ⊕ ι) × (ι ⊕ ι)}`, analyzes rank-1 trigonometric Gram matrices `rank1GramMatrix`, and
derives the lower and upper Loewner tail bounds as well as the two-sided
$L_2$-Marcinkiewicz–Zygmund inequality for subsampled reconstructing rank-1 lattices
(`[BKPU22, Lemma 2.2 & Theorem 3.1]`). Exploiting the orthogonal complex structure `J` commuting
with `realifyComplexMatrix H` pairs every real eigenvalue of `θ • realifyComplexMatrix H` with
multiplicity at least `2`, giving `2 * exp (θ * t) ≤ trace (exp (θ • realifyComplexMatrix H))` and
cancelling the dimension-doubling factor `2` in `Fintype.card (ι ⊕ ι) = 2 * Fintype.card ι` to
yield the exact `12 * |I| * (log |I| + t) ≤ n` oversampling condition.

## Main declarations

- `Papers.arxiv_2303_17541.realifyComplexMatrix`, `realifyComplexMatrix_def`,
  `realifyComplexMatrix_isSymm_of_isHermitian`, `realifyComplexMatrix_posSemidef_of_posSemidef`,
  `smul_one_le_iff_realifyComplexMatrix`, `le_smul_one_iff_realifyComplexMatrix`,
  `norm_realifyComplexMatrix_le`: real block embedding
  `A ↦ [[Re A, -Im A], [Im A, Re A]]` and its spectral/norm properties.
- `Papers.arxiv_2303_17541.rank1GramMatrix`, `rank1GramMatrix_apply`,
  `rank1GramMatrix_posSemidef`, `norm_rank1GramMatrix_le`,
  `fourierMatrix_conjTranspose_mul_eq_sum`, `sum_rank1GramMatrix_eq_card_smul_one`: rank-1
  trigonometric Gram matrices and reconstructing averages.
- `Papers.arxiv_2303_17541.measureReal_subsampled_gram_loewner_ge`,
  `measureReal_subsampled_gram_loewner_le`: lower `(n / 2) • 1 ≤ Lᴴ * L` and upper
  `Lᴴ * L ≤ (3 * n / 2) • 1` Loewner tail bounds under `12 * |I| * (log |I| + t) ≤ n`.
- `Papers.arxiv_2303_17541.measureReal_subsampled_mz_inequality`: two-sided
  $L_2$-Marcinkiewicz–Zygmund inequality holding with probability at least `1 - 2 * exp (-t)`.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`): Section 2.2
  (`\label{eq:MZ}`, line 214) and Appendix A (`\label{eq:ldskjf}`, line 576), citing
  `[BKPU22, Lemma 2.2 & Theorem 3.1]`.

## Formalization notes

None.
-/

public section
noncomputable section

open scoped ComplexConjugate BigOperators Matrix MatrixOrder ComplexOrder ENNReal
  Matrix.Norms.L2Operator

open MeasureTheory Finset ProbabilityTheory

namespace Papers.arxiv_2303_17541

section Realification

/-- Real block embedding `A ↦ [[Re A, -Im A], [Im A, Re A]]` mapping a complex `ι × ι` matrix to
a real `(ι ⊕ ι) × (ι ⊕ ι)` matrix. -/
def realifyComplexMatrix {ι : Type*} (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (A.map Complex.re) (-A.map Complex.im) (A.map Complex.im) (A.map Complex.re)

/-- Definitional unfolding of `realifyComplexMatrix`. -/
lemma realifyComplexMatrix_def {ι : Type*} (A : Matrix ι ι ℂ) :
    realifyComplexMatrix A =
      Matrix.fromBlocks (A.map Complex.re) (-A.map Complex.im)
        (A.map Complex.im) (A.map Complex.re) := by
  unfold realifyComplexMatrix; rfl

private lemma realifyComplexMatrix_sub {ι : Type*} (A B : Matrix ι ι ℂ) :
    realifyComplexMatrix (A - B) = realifyComplexMatrix A - realifyComplexMatrix B := by
  ext (i | i) (j | j) <;>
    simp [realifyComplexMatrix_def, Matrix.fromBlocks, sub_eq_add_neg, add_comm]

private lemma realifyComplexMatrix_ofReal_smul {ι : Type*} (c : ℝ) (A : Matrix ι ι ℂ) :
    realifyComplexMatrix (Complex.ofReal c • A) = c • realifyComplexMatrix A := by
  ext (i | i) (j | j) <;> simp [realifyComplexMatrix_def, Matrix.fromBlocks]

private lemma realifyComplexMatrix_one {ι : Type*} [DecidableEq ι] :
    realifyComplexMatrix (1 : Matrix ι ι ℂ) = (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  ext (i | i) (j | j) <;>
    simp [realifyComplexMatrix_def, Matrix.fromBlocks, Matrix.one_apply] <;> split_ifs <;> simp

private lemma realifyComplexMatrix_sum {ι κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ) :
    realifyComplexMatrix (∑ k ∈ s, f k) = ∑ k ∈ s, realifyComplexMatrix (f k) := by
  classical
  ext (i | i) (j | j) <;>
    simp [realifyComplexMatrix_def, Matrix.fromBlocks, Matrix.sum_apply, Complex.re_sum,
      Complex.im_sum]

private def realifyVec {ι : Type*} (v : ι ⊕ ι → ℝ) : ι → ℂ :=
  fun i ↦ ⟨v (Sum.inl i), v (Sum.inr i)⟩

private def unrealifyVec {ι : Type*} (z : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)

private lemma realifyComplexMatrix_mulVec_inl {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : ι ⊕ ι → ℝ) (i : ι) :
    (realifyComplexMatrix A *ᵥ v) (Sum.inl i) = ((A *ᵥ realifyVec v) i).re := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, realifyComplexMatrix_def,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.neg_apply,
    Complex.re_sum, Complex.mul_re, realifyVec, sub_eq_add_neg, neg_mul, Finset.sum_add_distrib]

private lemma realifyComplexMatrix_mulVec_inr {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : ι ⊕ ι → ℝ) (i : ι) :
    (realifyComplexMatrix A *ᵥ v) (Sum.inr i) = ((A *ᵥ realifyVec v) i).im := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, realifyComplexMatrix_def,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Complex.im_sum,
    Complex.mul_im, realifyVec, Finset.sum_add_distrib, add_comm]

private lemma dotProduct_realifyComplexMatrix_mulVec {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : ι ⊕ ι → ℝ) :
    v ⬝ᵥ (realifyComplexMatrix A *ᵥ v) = (star (realifyVec v) ⬝ᵥ (A *ᵥ realifyVec v)).re := by
  simp only [dotProduct, Fintype.sum_sum_type, realifyComplexMatrix_mulVec_inl,
    realifyComplexMatrix_mulVec_inr, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, realifyVec, neg_mul, sub_neg_eq_add,
    Finset.sum_add_distrib]

/-- The realification of a complex Hermitian matrix is real symmetric. -/
theorem realifyComplexMatrix_isSymm_of_isHermitian {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : (realifyComplexMatrix A).IsSymm := by
  have hij : ∀ a b : ι, conj (A b a) = A a b := fun a b ↦ congr_fun (congr_fun hA a) b
  ext (i | i) (j | j) <;>
    simp [realifyComplexMatrix_def, Matrix.fromBlocks, ← hij i j]

/-- The realification of a complex positive-semidefinite matrix is positive semidefinite. -/
theorem realifyComplexMatrix_posSemidef_of_posSemidef {ι : Type*} [Finite ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (realifyComplexMatrix A).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (realifyComplexMatrix_isSymm_of_isHermitian hA.isHermitian))
    fun v ↦ ?_
  simp only [star_trivial, dotProduct_realifyComplexMatrix_mulVec]
  exact hA.re_dotProduct_nonneg (realifyVec v)

private lemma realifyComplexMatrix_posSemidef_iff {ι : Type*} [Finite ι]
    (A : Matrix ι ι ℂ) :
    (realifyComplexMatrix A).PosSemidef ↔ A.PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun hR ↦ ?_, realifyComplexMatrix_posSemidef_of_posSemidef⟩
  have hsymm : (realifyComplexMatrix A).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hHerm : A.IsHermitian := by
    ext i j
    have h1 := congr_fun (congr_fun hsymm (Sum.inl i)) (Sum.inl j)
    have h2 := congr_fun (congr_fun hsymm (Sum.inr i)) (Sum.inl j)
    apply Complex.ext <;> simp_all [realifyComplexMatrix_def]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
  have hre : 0 ≤ (star z ⬝ᵥ (A *ᵥ z)).re := by
    have hv : realifyVec (unrealifyVec z) = z := by ext i; simp [realifyVec, unrealifyVec]
    simpa only [RCLike.re_to_real, star_trivial, dotProduct_realifyComplexMatrix_mulVec, hv]
      using hR.re_dotProduct_nonneg (unrealifyVec z)
  have him : (star z ⬝ᵥ (A *ᵥ z)).im = 0 := Complex.conj_eq_iff_im.mp <| by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
      starRingEnd_self_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show starRingEnd ℂ (A i j) = A j i from congr_fun (congr_fun hHerm j) i]; ring
  rw [Complex.le_def]; exact ⟨hre, him.symm⟩

/-- Scalar Loewner lower bounds `c • 1 ≤ A` are preserved and reflected by
`realifyComplexMatrix`. -/
theorem smul_one_le_iff_realifyComplexMatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (c : ℝ) :
    Complex.ofReal c • (1 : Matrix ι ι ℂ) ≤ A ↔
      c • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) ≤ realifyComplexMatrix A := by
  rw [Matrix.le_iff, Matrix.le_iff, ← realifyComplexMatrix_one,
    ← realifyComplexMatrix_ofReal_smul, ← realifyComplexMatrix_sub,
    realifyComplexMatrix_posSemidef_iff]

/-- Scalar Loewner upper bounds `A ≤ c • 1` are preserved and reflected by
`realifyComplexMatrix`. -/
theorem le_smul_one_iff_realifyComplexMatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (c : ℝ) :
    A ≤ Complex.ofReal c • (1 : Matrix ι ι ℂ) ↔
      realifyComplexMatrix A ≤ c • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  rw [Matrix.le_iff, Matrix.le_iff, ← realifyComplexMatrix_one,
    ← realifyComplexMatrix_ofReal_smul, ← realifyComplexMatrix_sub,
    realifyComplexMatrix_posSemidef_iff]

private lemma norm_sq_unrealifyVec_eq {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    ‖WithLp.toLp 2 (unrealifyVec w)‖ ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Fintype.sum_sum_type, unrealifyVec, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- The Euclidean operator norm of `realifyComplexMatrix A` is at most `‖A‖`. -/
theorem norm_realifyComplexMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ‖realifyComplexMatrix A‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  set T := Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℝ) (realifyComplexMatrix A)
  refine T.opNorm_le_bound (norm_nonneg A) fun v ↦ ?_
  set z : EuclideanSpace ℂ ι := WithLp.toLp 2 (realifyVec v)
  have hv_norm : ‖v‖ = ‖z‖ := by
    have hun : unrealifyVec (realifyVec v) = v := by ext (i | i) <;> rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [hun] using norm_sq_unrealifyVec_eq (realifyVec v))
  have hAv_eq : realifyComplexMatrix A *ᵥ v = unrealifyVec (A *ᵥ z) := by
    ext (i | i)
    · exact realifyComplexMatrix_mulVec_inl A v i
    · exact realifyComplexMatrix_mulVec_inr A v i
  have hAv_norm : ‖T v‖ = ‖(EuclideanSpace.equiv ι ℂ).symm (A *ᵥ z)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖WithLp.toLp 2 (realifyComplexMatrix A *ᵥ v)‖ ^ 2 = ‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2
    rw [hAv_eq, norm_sq_unrealifyVec_eq]
  rw [hAv_norm, hv_norm]; exact A.l2_opNorm_mulVec z

end Realification

section Rank1Gram

/-- Rank-1 Gram matrix `G(x)_{k, l} = \overline{e_k(x)} e_l(x)` at a torus point
`x : UnitAddTorus (Fin d)`. -/
def rank1GramMatrix {d : ℕ} (I : Finset (Fin d → ℤ)) (x : UnitAddTorus (Fin d)) :
    Matrix I I ℂ :=
  Matrix.of fun k l ↦ conj (UnitAddTorus.mFourier k.1 x) * UnitAddTorus.mFourier l.1 x

/-- Entrywise evaluation of `rank1GramMatrix`. -/
@[simp, grind =]
lemma rank1GramMatrix_apply {d : ℕ} (I : Finset (Fin d → ℤ)) (x : UnitAddTorus (Fin d))
    (k l : I) :
    rank1GramMatrix I x k l =
      conj (UnitAddTorus.mFourier k.1 x) * UnitAddTorus.mFourier l.1 x := by
  unfold rank1GramMatrix; rfl

/-- Every rank-1 trigonometric Gram matrix `rank1GramMatrix I x` is positive semidefinite. -/
theorem rank1GramMatrix_posSemidef {d : ℕ} (I : Finset (Fin d → ℤ)) (x : UnitAddTorus (Fin d)) :
    (rank1GramMatrix I x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext k l; simp only [Matrix.conjTranspose_apply, rank1GramMatrix_apply]
    rw [Complex.star_def, map_mul, starRingEnd_self_apply, mul_comm]) fun v ↦ ?_
  set s : ℂ := ∑ k : I, v k * UnitAddTorus.mFourier k.1 x
  have hquad : star v ⬝ᵥ (rank1GramMatrix I x *ᵥ v) = conj s * s := by
    simp only [dotProduct, Matrix.mulVec, rank1GramMatrix_apply, Pi.star_apply,
      Complex.star_def, s, map_sum, map_mul]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hquad, Complex.conj_mul']; positivity

private lemma norm_mFourier_apply_eq_one {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  have hsq : ‖UnitAddTorus.mFourier k x‖ ^ 2 = 1 := Complex.ofReal_injective <| by
    rw [Complex.ofReal_pow, Complex.ofReal_one, ← Complex.conj_mul', ← UnitAddTorus.mFourier_neg,
      ← UnitAddTorus.mFourier_add, neg_add_cancel, UnitAddTorus.mFourier_zero]; rfl
  nlinarith [norm_nonneg (UnitAddTorus.mFourier k x)]

/-- The Euclidean operator norm of `rank1GramMatrix I x` is at most `I.card`. -/
theorem norm_rank1GramMatrix_le {d : ℕ} (I : Finset (Fin d → ℤ)) (x : UnitAddTorus (Fin d)) :
    ‖rank1GramMatrix I x‖ ≤ (I.card : ℝ) := by
  classical
  rw [Matrix.cstar_norm_def]
  set T := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (rank1GramMatrix I x)
  refine T.opNorm_le_bound (Nat.cast_nonneg _) fun v ↦ ?_
  set s : ℂ := ∑ l : I, v l * UnitAddTorus.mFourier l.1 x
  have hentry : ∀ k : I, (rank1GramMatrix I x *ᵥ v) k =
      conj (UnitAddTorus.mFourier k.1 x) * s := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, rank1GramMatrix_apply, s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hnorm_lhs : ‖T v‖ ^ 2 = (I.card : ℝ) * ‖s‖ ^ 2 := by
    change ‖WithLp.toLp 2 (rank1GramMatrix I x *ᵥ v)‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hentry, norm_mul, Complex.norm_conj, norm_mFourier_apply_eq_one, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hs_sq : ‖s‖ ^ 2 ≤ (I.card : ℝ) * ‖v‖ ^ 2 := calc
    ‖s‖ ^ 2 ≤ (∑ l : I, ‖v l‖ * (1 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
        rw [norm_mul, norm_mFourier_apply_eq_one])) 2
    _ ≤ (∑ l : I, ‖v l‖ ^ 2) * (∑ _l : I, (1 : ℝ) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (I.card : ℝ) * ‖v‖ ^ 2 := by rw [← EuclideanSpace.norm_sq_eq v]; simp [mul_comm]
  have hsq_le : ‖T v‖ ^ 2 ≤ ((I.card : ℝ) * ‖v‖) ^ 2 := by
    rw [hnorm_lhs]; nlinarith [Nat.cast_nonneg (α := ℝ) I.card]
  nlinarith [norm_nonneg (T v), mul_nonneg (Nat.cast_nonneg (α := ℝ) I.card) (norm_nonneg v)]

/-- Decomposition of the sample Gram matrix `Lᴴ * L` as a sum of rank-1 Gram matrices. -/
theorem fourierMatrix_conjTranspose_mul_eq_sum {d n : ℕ} (I : Finset (Fin d → ℤ))
    (X : Fin n → UnitAddTorus (Fin d)) :
    (fourierMatrix I X)ᴴ * fourierMatrix I X = ∑ r : Fin n, rank1GramMatrix I (X r) := by
  ext k l; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]

/-- On a reconstructing point set `X_M` for `I_M` (`I ⊆ I_M`), the sum of rank-1 Gram matrices
equals `M • 1`. -/
theorem sum_rank1GramMatrix_eq_card_smul_one {d M : ℕ}
    {X_M : Fin M → UnitAddTorus (Fin d)} {I I_M : Finset (Fin d → ℤ)}
    (hrec : IsReconstructingOn X_M I_M) (hsub : I ⊆ I_M) :
    ∑ j : Fin M, rank1GramMatrix I (X_M j) = Complex.ofReal (M : ℝ) • (1 : Matrix I I ℂ) := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  rw [isReconstructingOn_def] at hrec
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext k l
  simp only [Matrix.sum_apply, rank1GramMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have hrew : (∑ j : Fin M, conj (UnitAddTorus.mFourier k.1 (X_M j)) *
      UnitAddTorus.mFourier l.1 (X_M j)) =
      ∑ j : Fin M, UnitAddTorus.mFourier (l.1 - k.1) (X_M j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add, neg_add_eq_sub]
  have hquad := hrec (l.1 - k.1) (sub_mem_diffSet (hsub l.2) (hsub k.2))
  simp only [show (l.1 - k.1 = 0) ↔ (k = l) by rw [sub_eq_zero, Subtype.ext_iff, eq_comm]]
    at hquad
  rw [hrew]
  conv_lhs =>
    rw [← mul_one (∑ j : Fin M, _), ← inv_mul_cancel₀ hM_ne, ← mul_assoc,
      mul_comm _ (M : ℂ)⁻¹, hquad, mul_comm]
  rw [Complex.ofReal_natCast]

end Rank1Gram

section SubsampledLowerTail

private def realifyJ {ι : Type*} (w : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun k ↦ -w (Sum.inr k)) (fun k ↦ w (Sum.inl k))

private lemma realifyJ_dotProduct_self {ι : Type*} [Fintype ι] (w : ι ⊕ ι → ℝ) :
    realifyJ w ⬝ᵥ realifyJ w = w ⬝ᵥ w := by
  simp only [dotProduct, Fintype.sum_sum_type, realifyJ, Sum.elim_inl, Sum.elim_inr,
    neg_mul, mul_neg, neg_neg, add_comm]

private lemma dotProduct_realifyJ {ι : Type*} [Fintype ι] (w : ι ⊕ ι → ℝ) :
    w ⬝ᵥ realifyJ w = 0 := by
  simp only [dotProduct, Fintype.sum_sum_type, realifyJ, Sum.elim_inl, Sum.elim_inr,
    mul_neg, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ ↦ by ring

private lemma realifyComplexMatrix_mulVec_realifyJ {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (w : ι ⊕ ι → ℝ) :
    realifyComplexMatrix H *ᵥ realifyJ w = realifyJ (realifyComplexMatrix H *ᵥ w) := by
  have hv : realifyVec (realifyJ w) = Complex.I • realifyVec w := by
    ext k; apply Complex.ext <;> simp [realifyVec, realifyJ]
  ext (i | i)
  · rw [realifyComplexMatrix_mulVec_inl, hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Complex.I_mul_re, realifyJ, Sum.elim_inl, realifyComplexMatrix_mulVec_inr]
  · rw [realifyComplexMatrix_mulVec_inr, hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Complex.I_mul_im, realifyJ, Sum.elim_inr, realifyComplexMatrix_mulVec_inl]

private lemma posSemidef_exp_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) : (NormedSpace.exp A).PosSemidef := by
  let B : Matrix n n ℝ := NormedSpace.exp ((1 / 2 : ℝ) • A)
  have hB_symm : B.IsSymm := Matrix.IsSymm.exp (hA.smul (1 / 2 : ℝ))
  have hBt : Bᴴ = Bᵀ := by ext i j; rfl
  have hexp : NormedSpace.exp A = Bᴴ * B := by
    rw [show A = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • A by rw [← add_smul]; norm_num,
      Matrix.exp_add_of_commute _ _ (Commute.refl _), hBt]
    conv_rhs => rw [hB_symm.eq]
  rw [hexp]
  exact Matrix.posSemidef_conjTranspose_mul_self B

private lemma exp_mulVec_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {u : n → ℝ} {lam : ℝ} (hu : A *ᵥ u = lam • u) :
    NormedSpace.exp A *ᵥ u = Real.exp lam • u := by
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ (Matrix n n ℝ)
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ u = (lam ^ k) • u := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul, ih, smul_smul,
        mul_comm, ← pow_succ]
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ u, map_add' := fun M N ↦ Matrix.add_mulVec M N u,
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M u }
  let Lu : ℝ →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap (LinearMap.smulRight LinearMap.id u)
  rw [show NormedSpace.exp A *ᵥ u = L (NormedSpace.exp A) from rfl,
    NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Matrix n n ℝ),
    L.map_tsum (NormedSpace.expSeries_summable' A)]
  have h2 : Real.exp lam • u = ∑' k : ℕ, Lu ((k.factorial⁻¹ : ℝ) • lam ^ k) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)]
    change Lu _ = _
    exact Lu.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) lam)
  rw [h2]; refine tsum_congr fun k ↦ ?_
  rw [L.map_smul]; change (k.factorial⁻¹ : ℝ) • ((A ^ k) *ᵥ u) = _; rw [hpow k, smul_smul]; rfl

private lemma two_mul_le_trace_of_two_orth_eigvecs {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) {v u : n → ℝ}
    (hv : v ⬝ᵥ v = 1) (hu : u ⬝ᵥ u = 1) (hvu : v ⬝ᵥ u = 0)
    {α : ℝ} (hPv : P *ᵥ v = α • v) (hPu : P *ᵥ u = α • u) :
    2 * α ≤ P.trace := by
  classical
  have hPs : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have huv : u ⬝ᵥ v = 0 := (dotProduct_comm u v).trans hvu
  let Q : Matrix n n ℝ := P - α • (Matrix.vecMulVec v v + Matrix.vecMulVec u u)
  have hQ_quad : ∀ w : n → ℝ, 0 ≤ w ⬝ᵥ (Q *ᵥ w) := fun w ↦ by
    let c₁ : ℝ := v ⬝ᵥ w; let c₂ : ℝ := u ⬝ᵥ w; let wp : n → ℝ := w - c₁ • v - c₂ • u
    have hv_wp : v ⬝ᵥ wp = 0 := by simp [wp, c₁, dotProduct_sub, dotProduct_smul, hv, hvu]
    have hu_wp : u ⬝ᵥ wp = 0 := by simp [wp, c₂, dotProduct_sub, dotProduct_smul, hu, huv]
    have hP_sym : ∀ x y : n → ℝ, x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := fun x y ↦ by
      conv_lhs => rw [Matrix.dotProduct_mulVec, ← hPs.eq, Matrix.vecMul_transpose, dotProduct_comm]
    have hP_exp : w ⬝ᵥ (P *ᵥ w) = wp ⬝ᵥ (P *ᵥ wp) + α * (c₁ ^ 2 + c₂ ^ 2) := by
      conv_lhs => rw [show w = wp + (c₁ • v + c₂ • u) by simp [wp, sub_eq_add_neg, add_assoc]]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, hPv, hPu, hv, hu, hvu, huv,
        (dotProduct_comm wp v).trans hv_wp, (dotProduct_comm wp u).trans hu_wp,
        hP_sym v wp, hP_sym u wp, smul_eq_mul]; ring
    have hQ_eq : w ⬝ᵥ (Q *ᵥ w) = wp ⬝ᵥ (P *ᵥ wp) := by
      have hvv : ∀ z : n → ℝ, w ⬝ᵥ (Matrix.vecMulVec z z *ᵥ w) = (z ⬝ᵥ w) ^ 2 := fun z ↦ by
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, sq, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [Q, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_sub,
        dotProduct_smul, dotProduct_add, hvv, hP_exp, c₁, c₂, smul_eq_mul]; ring
    rw [hQ_eq]; simpa only [star_trivial, RCLike.re_to_real] using hP.re_dotProduct_nonneg wp
  have hQ_tr : 0 ≤ Q.trace := Finset.sum_nonneg fun a _ ↦ by
    simpa [Matrix.mulVec_single_one] using hQ_quad (Pi.single a 1)
  have htr_eq : Q.trace = P.trace - 2 * α := by
    simp only [Q, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_vecMulVec, hv, hu, smul_eq_mul]; ring
  linarith

private lemma two_mul_exp_mul_eigenvalue_le_trace_exp_realify {ι : Type*} [Fintype ι]
    [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hΦHh : (realifyComplexMatrix H).IsHermitian) (θ : ℝ) (i₀ : ι ⊕ ι) :
    2 * Real.exp (θ * hΦHh.eigenvalues i₀) ≤
      (NormedSpace.exp (θ • realifyComplexMatrix H)).trace := by
  let v : ι ⊕ ι → ℝ := ⇑(hΦHh.eigenvectorBasis i₀)
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hΦHh.eigenvectorBasis i₀‖ ^ 2 = 1 := by
      rw [hΦHh.eigenvectorBasis.orthonormal.1 i₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa only [v, dotProduct, Real.norm_eq_abs, abs_mul_abs_self, sq] using h1
  have hv_eig : (θ • realifyComplexMatrix H) *ᵥ v = (θ * hΦHh.eigenvalues i₀) • v := by
    rw [Matrix.smul_mulVec, hΦHh.mulVec_eigenvectorBasis i₀, smul_smul]
  have hJv_eig : (θ • realifyComplexMatrix H) *ᵥ realifyJ v =
      (θ * hΦHh.eigenvalues i₀) • realifyJ v := by
    have hJsmul : ∀ (c : ℝ) (w : ι ⊕ ι → ℝ), realifyJ (c • w) = c • realifyJ w :=
      fun c w ↦ by ext (k | k) <;> simp [realifyJ]
    rw [Matrix.smul_mulVec, realifyComplexMatrix_mulVec_realifyJ, ← hJsmul,
      ← Matrix.smul_mulVec, hv_eig, hJsmul]
  exact two_mul_le_trace_of_two_orth_eigvecs
    (posSemidef_exp_of_isSymm ((realifyComplexMatrix_isSymm_of_isHermitian hH).smul θ)) hv_norm
    ((realifyJ_dotProduct_self v).trans hv_norm) (dotProduct_realifyJ v)
    (exp_mulVec_of_mulVec_eq hv_eig) (exp_mulVec_of_mulVec_eq hJv_eig)

private lemma two_mul_exp_mul_le_trace_exp_realify {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {θ t : ℝ} (hθ : θ ≤ 0)
    (ht : (realifyComplexMatrix H).lambdaMin ≤ t) :
    2 * Real.exp (θ * t) ≤ (NormedSpace.exp (θ • realifyComplexMatrix H)).trace := by
  have hΦHh := Matrix.isHermitian_iff_isSymm.mpr (realifyComplexMatrix_isSymm_of_isHermitian hH)
  obtain ⟨i₀, hi₀⟩ := hΦHh.exists_eigenvalues_eq_lambdaMin
  linarith [two_mul_exp_mul_eigenvalue_le_trace_exp_realify hH hΦHh θ i₀,
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hi₀ ▸ ht) hθ)]

private lemma two_mul_exp_mul_le_trace_exp_realify_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {θ t : ℝ} (hθ : 0 ≤ θ)
    (ht : t ≤ (realifyComplexMatrix H).lambdaMax) :
    2 * Real.exp (θ * t) ≤ (NormedSpace.exp (θ • realifyComplexMatrix H)).trace := by
  have hΦHh := Matrix.isHermitian_iff_isSymm.mpr (realifyComplexMatrix_isSymm_of_isHermitian hH)
  obtain ⟨i₀, hi₀⟩ := hΦHh.exists_eigenvalues_eq_lambdaMax
  linarith [two_mul_exp_mul_eigenvalue_le_trace_exp_realify hH hΦHh θ i₀,
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ ht) hθ)]

private lemma one_div_twelve_le_chernoffLowerRate_half :
    (1 / 12 : ℝ) ≤ Matrix.chernoffLowerRate (1 / 2) := by
  rw [Matrix.chernoffLowerRate_def, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  linarith [Real.log_two_lt_d9]

private lemma one_div_twelve_le_chernoffUpperRate_half :
    (1 / 12 : ℝ) ≤ Matrix.chernoffUpperRate (1 / 2) := by
  rw [Matrix.chernoffUpperRate_eq_bennettRate]
  exact le_trans (by norm_num) (ProbabilityTheory.bernstein_rate_le_bennettRate (by norm_num))

private lemma pos_of_oversampling_bound {d n : ℕ} {I : Finset (Fin d → ℤ)} (hI : I.Nonempty)
    {t : ℝ} (ht : 0 < t)
    (hn_bound : 12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ)) :
    0 < n :=
  Nat.cast_pos.mp ((mul_pos (by positivity) (add_pos_of_nonneg_of_pos
    (Real.log_nonneg (by exact_mod_cast Finset.one_le_card.mpr hI)) ht)).trans_le hn_bound)

private lemma measureReal_subsampled_gram_event_ge {d M n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_M : Fin M → UnitAddTorus (Fin d)} {I I_M : Finset (Fin d → ℤ)}
    (hrec : IsReconstructingOn X_M I_M) (hsub : I ⊆ I_M) (hI : I.Nonempty)
    (hn : 0 < n) {t : ℝ}
    (hn_bound : 12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ))
    {idx : Fin n → Ω → Fin M} (hind : ProbabilityTheory.iIndepFun idx μ)
    (hunif : ∀ r : Fin n, ProbabilityTheory.IsUniformFintype (idx r) μ)
    (S_good : Set (Fin n → Fin M)) (θ b rate : ℝ)
    (hcompl_sub : ∀ σ ∈ S_goodᶜ, 2 * Real.exp (θ * b) ≤
      (NormedSpace.exp (θ • realifyComplexMatrix
        ((fourierMatrix I (fun r ↦ X_M (σ r)))ᴴ *
          fourierMatrix I (fun r ↦ X_M (σ r))))).trace)
    (hmgf_eq : ((Real.exp (θ * (I.card : ℝ)) - 1) / (I.card : ℝ)) * (n : ℝ) - θ * b =
      -((n : ℝ) / (I.card : ℝ)) * rate)
    (hrate : (1 / 12 : ℝ) ≤ rate) :
    1 - Real.exp (-t) ≤ μ.real ((fun ω (r : Fin n) ↦ idx r ω) ⁻¹' S_good) := by
  classical
  have ⟨k₀, hk₀⟩ := hI
  let _ : Nonempty I := hI.to_subtype
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun hM ↦ by
    subst hM; rw [isReconstructingOn_def] at hrec
    simpa using hrec 0 (sub_self k₀ ▸ sub_mem_diffSet (hsub hk₀) (hsub hk₀))
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  let g : Fin M → Matrix (I ⊕ I) (I ⊕ I) ℝ :=
    fun j ↦ realifyComplexMatrix (rank1GramMatrix I (X_M j))
  let Y : Fin n → Ω → Matrix (I ⊕ I) (I ⊕ I) ℝ := fun r ω ↦ g (idx r ω)
  have hY_ind : iIndepFun Y μ := hind.comp (fun _ ↦ g) (fun _ ↦ measurable_of_finite g)
  have hY_meas : ∀ r, AEMeasurable (Y r) μ := fun r ↦
    ((measurable_of_finite g).comp (hunif r).measurable_of_discrete).aemeasurable
  have hY_psd : ∀ r ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, (Y r ω).PosSemidef :=
    fun r _ ↦ Filter.Eventually.of_forall fun ω ↦
      realifyComplexMatrix_posSemidef_of_posSemidef (rank1GramMatrix_posSemidef _ _)
  have hY_bdd : ∀ r ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, ‖Y r ω‖ ≤ (I.card : ℝ) :=
    fun r _ ↦ Filter.Eventually.of_forall fun ω ↦
      (norm_realifyComplexMatrix_le _).trans (norm_rank1GramMatrix_le _ _)
  have hY_mean : ∀ r : Fin n, ∫ ω, Y r ω ∂μ = (1 : Matrix (I ⊕ I) (I ⊕ I) ℝ) := fun r ↦ by
    rw [(hunif r).integral_comp g, Fintype.card_fin]
    simp only [g, ← realifyComplexMatrix_sum, sum_rank1GramMatrix_eq_card_smul_one hrec hsub,
      realifyComplexMatrix_ofReal_smul, realifyComplexMatrix_one, smul_smul,
      inv_mul_cancel₀ hM_ne, one_smul]
  have hgram : ∀ ω : Ω, realifyComplexMatrix ((fourierMatrix I (fun r ↦ X_M (idx r ω)))ᴴ *
      fourierMatrix I (fun r ↦ X_M (idx r ω))) = ∑ r ∈ (Finset.univ : Finset (Fin n)), Y r ω :=
    fun ω ↦ by simp only [fourierMatrix_conjTranspose_mul_eq_sum, realifyComplexMatrix_sum, Y, g]
  have hmgf : ∫ ω, (NormedSpace.exp (θ • ∑ r ∈ (Finset.univ : Finset (Fin n)), Y r ω)).trace ∂μ ≤
      2 * (I.card : ℝ) *
        Real.exp (((Real.exp (θ * (I.card : ℝ)) - 1) / (I.card : ℝ)) * (n : ℝ)) := by
    have hsum : (∑ r ∈ (Finset.univ : Finset (Fin n)), ∫ ω, Y r ω ∂μ) =
        (n : ℝ) • (1 : Matrix (I ⊕ I) (I ⊕ I) ℝ) := by
      simp only [hY_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]
    have hcard : (Fintype.card (I ⊕ I) : ℝ) = 2 * (I.card : ℝ) := by simp [two_mul]
    rcases le_total θ 0 with hθ | hθ
    · exact (Matrix.integral_trace_exp_smul_sum_le_lower hY_ind hY_meas hY_psd hI_pos hY_bdd
        (by rw [hsum, Matrix.isSymm_one.lambdaMin_smul (Nat.cast_nonneg n),
          Matrix.lambdaMin_one, mul_one]) hθ).trans_eq (by rw [hcard])
    · exact (Matrix.integral_trace_exp_smul_sum_le_upper hY_ind hY_meas hY_psd hI_pos hY_bdd
        (by rw [hsum, Matrix.isSymm_one.lambdaMax_smul (Nat.cast_nonneg n),
          Matrix.lambdaMax_one, mul_one]) hθ).trans_eq (by rw [hcard])
  let idxTuple : Ω → (Fin n → Fin M) := fun ω r ↦ idx r ω
  have hmeas_tuple : Measurable idxTuple :=
    Measurable.of_eval fun r ↦ (hunif r).measurable_of_discrete
  let F : (Fin n → Fin M) → ℝ := fun σ ↦
    (NormedSpace.exp (θ • realifyComplexMatrix
      ((fourierMatrix I (fun r ↦ X_M (σ r)))ᴴ *
        fourierMatrix I (fun r ↦ X_M (σ r))))).trace
  let f : Ω → ℝ := fun ω ↦ F (idxTuple ω)
  have hf_eq : f = fun ω ↦
      (NormedSpace.exp (θ • ∑ r ∈ (Finset.univ : Finset (Fin n)), Y r ω)).trace := by
    ext ω; simp only [f, F, ← hgram ω, idxTuple]
  have hf_nonneg : ∀ᵐ ω ∂μ, 0 ≤ f ω := Filter.Eventually.of_forall fun ω ↦
    (posSemidef_exp_of_isSymm ((realifyComplexMatrix_isSymm_of_isHermitian
      (Matrix.isHermitian_conjTranspose_mul_self _)).smul θ)).trace_nonneg
  have hf_int : Integrable f μ := Integrable.of_bound
    ((measurable_of_finite F).comp hmeas_tuple).aestronglyMeasurable
    (∑ τ : Fin n → Fin M, ‖F τ‖) (Filter.Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun τ _ ↦ norm_nonneg (F τ)) (Finset.mem_univ (idxTuple ω)))
  have hmarkov := (mul_le_mul_of_nonneg_left
    (measureReal_mono (fun ω (hω : ω ∈ (idxTuple ⁻¹' S_good)ᶜ) ↦ hcompl_sub (idxTuple ω) hω))
    (by positivity)).trans
    (mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (2 * Real.exp (θ * b)))
  rw [← hf_eq] at hmgf
  have hchernoff : μ.real (idxTuple ⁻¹' S_good)ᶜ ≤
      (I.card : ℝ) * Real.exp (-((n : ℝ) / (I.card : ℝ)) * rate) := by
    have h0 := div_le_div_of_nonneg_right (hmarkov.trans hmgf)
      (by positivity : (0 : ℝ) ≤ 2 * Real.exp (θ * b))
    rw [mul_div_cancel_left₀ _ (by positivity)] at h0
    refine h0.trans_eq ?_
    rw [mul_assoc, mul_div_mul_left _ _ (by norm_num), mul_div_assoc, ← Real.exp_sub, hmgf_eq]
  have hlog_le : Real.log (I.card : ℝ) + t ≤ ((n : ℝ) / (I.card : ℝ)) * (1 / 12) := by
    have h1 := (le_div_iff₀' (by linarith : (0 : ℝ) < 12 * (I.card : ℝ))).mpr hn_bound
    linarith [show (n : ℝ) / (12 * (I.card : ℝ)) = ((n : ℝ) / (I.card : ℝ)) * (1 / 12) by ring]
  have hrate_le := hlog_le.trans
    (mul_le_mul_of_nonneg_left hrate (div_nonneg (Nat.cast_pos.mpr hn).le hI_pos.le))
  have hexp_le : μ.real (idxTuple ⁻¹' S_good)ᶜ ≤ Real.exp (-t) := by
    have hexp : Real.exp (-((n : ℝ) / (I.card : ℝ)) * rate) ≤
        Real.exp (-Real.log (I.card : ℝ) + (-t)) := Real.exp_le_exp.mpr (by linarith)
    refine hchernoff.trans ((mul_le_mul_of_nonneg_left hexp hI_pos.le).trans_eq ?_)
    rw [Real.exp_add, Real.exp_neg, ← mul_assoc, Real.exp_log hI_pos,
      mul_inv_cancel₀ hI_pos.ne', one_mul]
  have hprob := measureReal_add_measureReal_compl (μ := μ)
    (hmeas_tuple S_good.toFinite.measurableSet)
  rw [probReal_univ] at hprob; change 1 - Real.exp (-t) ≤ μ.real (idxTuple ⁻¹' S_good); linarith

/-- **Subsampled rank-1 lattice singular-value / Loewner lower tail** (`[BKPU22, Lemma 2.2 &
Theorem 3.1]`, eq. 214 & eq. 576): if `X_M` is reconstructing on `I_M`, `∅ ≠ I ⊆ I_M`,
`0 < t`, `12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ)`, and
`idx : Fin n → Ω → Fin M` are i.i.d. uniform on `Fin M`, then with probability at least
`1 - Real.exp (-t)`, the subsampled Fourier matrix `L = fourierMatrix I (fun r ↦ X_M (idx r ω))`
satisfies `Complex.ofReal ((n : ℝ) / 2) • (1 : Matrix I I ℂ) ≤ Lᴴ * L`. -/
theorem measureReal_subsampled_gram_loewner_ge {d M n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_M : Fin M → UnitAddTorus (Fin d)} {I I_M : Finset (Fin d → ℤ)}
    (hrec : IsReconstructingOn X_M I_M) (hsub : I ⊆ I_M) (hI : I.Nonempty)
    {t : ℝ} (ht : 0 < t)
    (hn_bound : 12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ))
    {idx : Fin n → Ω → Fin M} (hind : ProbabilityTheory.iIndepFun idx μ)
    (hunif : ∀ r : Fin n, ProbabilityTheory.IsUniformFintype (idx r) μ) :
    1 - Real.exp (-t) ≤
      μ.real {ω | Complex.ofReal ((n : ℝ) / 2) • (1 : Matrix I I ℂ) ≤
        (fourierMatrix I (fun r ↦ X_M (idx r ω)))ᴴ *
          fourierMatrix I (fun r ↦ X_M (idx r ω))} := by
  classical
  let _ : Nonempty I := hI.to_subtype
  have hn : 0 < n := pos_of_oversampling_bound hI ht hn_bound
  have hI_card_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  let θ : ℝ := Real.log (1 / 2) / (I.card : ℝ)
  have hθ : θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (by norm_num) (by norm_num)) hI_card_pos.le
  refine measureReal_subsampled_gram_event_ge hrec hsub hI hn hn_bound hind hunif
    {σ : Fin n → Fin M | Complex.ofReal ((n : ℝ) / 2) • (1 : Matrix I I ℂ) ≤
      (fourierMatrix I (fun r ↦ X_M (σ r)))ᴴ * fourierMatrix I (fun r ↦ X_M (σ r))}
    θ ((n : ℝ) / 2) (Matrix.chernoffLowerRate (1 / 2))
    (fun σ hσ ↦ ?_) ?_ one_div_twelve_le_chernoffLowerRate_half
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hσ
    have hHσ := Matrix.isHermitian_conjTranspose_mul_self (fourierMatrix I (fun r ↦ X_M (σ r)))
    rw [smul_one_le_iff_realifyComplexMatrix,
      ← (realifyComplexMatrix_isSymm_of_isHermitian hHσ).le_lambdaMin_iff_smul_one_le
        ((n : ℝ) / 2), not_le] at hσ
    exact two_mul_exp_mul_le_trace_exp_realify hHσ hθ hσ.le
  · rw [div_mul_cancel₀ _ hI_card_pos.ne', Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2),
      show θ * ((n : ℝ) / 2) = ((n : ℝ) / (I.card : ℝ)) * ((1 / 2) * Real.log (1 / 2)) by
        dsimp only [θ]; field_simp [hI_card_pos.ne'], Matrix.chernoffLowerRate_def,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    ring

/-- **Subsampled rank-1 lattice singular-value / Loewner upper tail** (`[BKPU22, Lemma 2.2 &
Theorem 3.1]`, eq. 214 & eq. 576): if `X_M` is reconstructing on `I_M`, `∅ ≠ I ⊆ I_M`,
`0 < t`, `12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ)`, and
`idx : Fin n → Ω → Fin M` are i.i.d. uniform on `Fin M`, then with probability at least
`1 - Real.exp (-t)`, the subsampled Fourier matrix `L = fourierMatrix I (fun r ↦ X_M (idx r ω))`
satisfies `Lᴴ * L ≤ Complex.ofReal (3 * (n : ℝ) / 2) • (1 : Matrix I I ℂ)`. -/
theorem measureReal_subsampled_gram_loewner_le {d M n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_M : Fin M → UnitAddTorus (Fin d)} {I I_M : Finset (Fin d → ℤ)}
    (hrec : IsReconstructingOn X_M I_M) (hsub : I ⊆ I_M) (hI : I.Nonempty)
    {t : ℝ} (ht : 0 < t)
    (hn_bound : 12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ))
    {idx : Fin n → Ω → Fin M} (hind : ProbabilityTheory.iIndepFun idx μ)
    (hunif : ∀ r : Fin n, ProbabilityTheory.IsUniformFintype (idx r) μ) :
    1 - Real.exp (-t) ≤
      μ.real {ω |
        (fourierMatrix I (fun r ↦ X_M (idx r ω)))ᴴ *
          fourierMatrix I (fun r ↦ X_M (idx r ω)) ≤
        Complex.ofReal (3 * (n : ℝ) / 2) • (1 : Matrix I I ℂ)} := by
  classical
  let _ : Nonempty I := hI.to_subtype
  have hn : 0 < n := pos_of_oversampling_bound hI ht hn_bound
  have hI_card_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  let θ : ℝ := Real.log (3 / 2) / (I.card : ℝ)
  have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg (by norm_num)) hI_card_pos.le
  refine measureReal_subsampled_gram_event_ge hrec hsub hI hn hn_bound hind hunif
    {σ : Fin n → Fin M |
      (fourierMatrix I (fun r ↦ X_M (σ r)))ᴴ * fourierMatrix I (fun r ↦ X_M (σ r)) ≤
        Complex.ofReal (3 * (n : ℝ) / 2) • (1 : Matrix I I ℂ)}
    θ (3 * (n : ℝ) / 2) (Matrix.chernoffUpperRate (1 / 2))
    (fun σ hσ ↦ ?_) ?_ one_div_twelve_le_chernoffUpperRate_half
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hσ
    have hHσ := Matrix.isHermitian_conjTranspose_mul_self (fourierMatrix I (fun r ↦ X_M (σ r)))
    rw [le_smul_one_iff_realifyComplexMatrix,
      ← (realifyComplexMatrix_isSymm_of_isHermitian hHσ).lambdaMax_le_iff_le_smul_one
        (3 * (n : ℝ) / 2), not_le] at hσ
    exact two_mul_exp_mul_le_trace_exp_realify_upper hHσ hθ hσ.le
  · rw [div_mul_cancel₀ _ hI_card_pos.ne', Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2),
      show θ * (3 * (n : ℝ) / 2) = ((n : ℝ) / (I.card : ℝ)) * ((3 / 2) * Real.log (3 / 2)) by
        dsimp only [θ]; field_simp [hI_card_pos.ne'], Matrix.chernoffUpperRate_def,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
    ring

private lemma mz_inequality_of_loewner {d n : ℕ} (hn : 0 < n) (I : Finset (Fin d → ℤ))
    (X : Fin n → UnitAddTorus (Fin d))
    (hlo : Complex.ofReal ((n : ℝ) / 2) • (1 : Matrix I I ℂ) ≤
      (fourierMatrix I X)ᴴ * fourierMatrix I X)
    (hhi : (fourierMatrix I X)ᴴ * fourierMatrix I X ≤
      Complex.ofReal (3 * (n : ℝ) / 2) • (1 : Matrix I I ℂ))
    (c : I → ℂ) :
    (1 / 2 : ℝ) * l2NormSq (fun x ↦ ∑ k : I, c k * UnitAddTorus.mFourier k.1 x) ≤
      ((n : ℝ)⁻¹) * ∑ r : Fin n,
        ‖∑ k : I, c k * UnitAddTorus.mFourier k.1 (X r)‖ ^ 2 ∧
    ((n : ℝ)⁻¹) * ∑ r : Fin n,
      ‖∑ k : I, c k * UnitAddTorus.mFourier k.1 (X r)‖ ^ 2 ≤
      (3 / 2 : ℝ) * l2NormSq (fun x ↦ ∑ k : I, c k * UnitAddTorus.mFourier k.1 x) := by
  classical
  set L : Matrix (Fin n) I ℂ := fourierMatrix I X
  set G : Matrix I I ℂ := Lᴴ * L
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstar_sum : ∀ {m : Type} [Fintype m] (z : m → ℂ),
      (star z ⬝ᵥ z).re = ∑ k : m, ‖z k‖ ^ 2 := fun {m} _ z ↦ by
    have hdot : star z ⬝ᵥ z = ∑ k : m, ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def]
      exact Finset.sum_congr rfl fun k _ ↦ by push_cast; exact Complex.conj_mul' (z k)
    rw [hdot]; norm_cast
  have hc_self : (star c ⬝ᵥ c).re = ∑ k : I, ‖c k‖ ^ 2 := hstar_sum c
  have hquad_le : ∀ {A B : Matrix I I ℂ}, A ≤ B →
      (star c ⬝ᵥ (A *ᵥ c)).re ≤ (star c ⬝ᵥ (B *ᵥ c)).re := fun hAB ↦ by
    have hre := (Matrix.le_iff.mp hAB).re_dotProduct_nonneg c
    rw [RCLike.re_eq_complex_re, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hre
    linarith
  have hquad_lo := hquad_le hlo
  have hquad_hi := hquad_le hhi
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, Complex.re_ofReal_mul,
    hc_self] at hquad_lo hquad_hi
  have hgram_sum : (star c ⬝ᵥ (G *ᵥ c)).re =
      ∑ r : Fin n, ‖∑ k : I, c k * UnitAddTorus.mFourier k.1 (X r)‖ ^ 2 := by
    have h1 : star c ⬝ᵥ (G *ᵥ c) = star (L *ᵥ c) ⬝ᵥ (L *ᵥ c) := by
      rw [show G = Lᴴ * L from rfl, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.star_mulVec]
    rw [h1, hstar_sum (L *ᵥ c)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [L, Matrix.mulVec, dotProduct, fourierMatrix_apply]
    rw [Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]
  have hl2_sum : l2NormSq (fun x ↦ ∑ k : I, c k * UnitAddTorus.mFourier k.1 x) =
      ∑ k : I, ‖c k‖ ^ 2 := by
    let cExt : (Fin d → ℤ) → ℂ := fun k ↦ if hk : k ∈ I then c ⟨k, hk⟩ else 0
    rw [show (fun x ↦ ∑ k : I, c k * UnitAddTorus.mFourier k.1 x) =
        fun x ↦ ∑ k ∈ I, cExt k * UnitAddTorus.mFourier k x from by
          ext x; rw [← Finset.sum_coe_sort I fun k ↦ cExt k * UnitAddTorus.mFourier k x]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [cExt],
      l2NormSq_trigPoly, ← Finset.sum_coe_sort I fun k ↦ ‖cExt k‖ ^ 2]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [cExt]
  rw [hgram_sum, ← hl2_sum] at hquad_lo hquad_hi
  set E := l2NormSq (fun x ↦ ∑ k : I, c k * UnitAddTorus.mFourier k.1 x)
  set S := ∑ r : Fin n, ‖∑ k : I, c k * UnitAddTorus.mFourier k.1 (X r)‖ ^ 2
  exact ⟨(mul_le_mul_of_nonneg_left hquad_lo (inv_nonneg.mpr hn_pos.le)).trans_eq'
      (by field_simp [hn_pos.ne']),
    (mul_le_mul_of_nonneg_left hquad_hi (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by field_simp [hn_pos.ne'])⟩

/-- **Two-sided $L_2$-Marcinkiewicz–Zygmund inequality** (`\label{eq:MZ}`, line 214): if `X_M` is
reconstructing on `I_M`, `∅ ≠ I ⊆ I_M`, `0 < t`,
`12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ)`, and `idx : Fin n → Ω → Fin M` are
i.i.d. uniform on `Fin M`, then with probability at least `1 - 2 * Real.exp (-t)`, every
trigonometric polynomial `p = ∑ k : I, c k * mFourier k.1` satisfies
`(1 / 2) * ‖p‖_{L^2}^2 ≤ (1 / n) * ∑ r, ‖p (X_M (idx r ω))‖^2 ≤ (3 / 2) * ‖p‖_{L^2}^2`. -/
theorem measureReal_subsampled_mz_inequality {d M n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_M : Fin M → UnitAddTorus (Fin d)} {I I_M : Finset (Fin d → ℤ)}
    (hrec : IsReconstructingOn X_M I_M) (hsub : I ⊆ I_M) (hI : I.Nonempty)
    {t : ℝ} (ht : 0 < t)
    (hn_bound : 12 * (I.card : ℝ) * (Real.log (I.card : ℝ) + t) ≤ (n : ℝ))
    {idx : Fin n → Ω → Fin M} (hind : ProbabilityTheory.iIndepFun idx μ)
    (hunif : ∀ r : Fin n, ProbabilityTheory.IsUniformFintype (idx r) μ) :
    1 - 2 * Real.exp (-t) ≤
      μ.real {ω | ∀ c : I → ℂ,
        (1 / 2 : ℝ) * l2NormSq (fun x ↦ ∑ k : I, c k * UnitAddTorus.mFourier k.1 x) ≤
          ((n : ℝ)⁻¹) * ∑ r : Fin n,
            ‖∑ k : I, c k * UnitAddTorus.mFourier k.1 (X_M (idx r ω))‖ ^ 2 ∧
        ((n : ℝ)⁻¹) * ∑ r : Fin n,
          ‖∑ k : I, c k * UnitAddTorus.mFourier k.1 (X_M (idx r ω))‖ ^ 2 ≤
          (3 / 2 : ℝ) * l2NormSq (fun x ↦ ∑ k : I, c k * UnitAddTorus.mFourier k.1 x)} := by
  have hn : 0 < n := pos_of_oversampling_bound hI ht hn_bound
  let idxTuple : Ω → (Fin n → Fin M) := fun ω r ↦ idx r ω
  have hcompl_eq : ∀ S : Set (Fin n → Fin M),
      μ.real (idxTuple ⁻¹' S)ᶜ = 1 - μ.real (idxTuple ⁻¹' S) := fun S ↦ by
    have h := measureReal_add_measureReal_compl (μ := μ)
      ((Measurable.of_eval fun r ↦ (hunif r).measurable_of_discrete) S.toFinite.measurableSet)
    rw [probReal_univ] at h; linarith
  let S_lo : Set (Fin n → Fin M) := {σ | Complex.ofReal ((n : ℝ) / 2) • (1 : Matrix I I ℂ) ≤
    (fourierMatrix I (fun r ↦ X_M (σ r)))ᴴ * fourierMatrix I (fun r ↦ X_M (σ r))}
  let S_hi : Set (Fin n → Fin M) := {σ | (fourierMatrix I (fun r ↦ X_M (σ r)))ᴴ *
    fourierMatrix I (fun r ↦ X_M (σ r)) ≤ Complex.ofReal (3 * (n : ℝ) / 2) • (1 : Matrix I I ℂ)}
  let S_mz : Set (Fin n → Fin M) := {σ | ∀ c : I → ℂ,
    (1 / 2 : ℝ) * l2NormSq (fun x ↦ ∑ k : I, c k * UnitAddTorus.mFourier k.1 x) ≤
      ((n : ℝ)⁻¹) * ∑ r : Fin n,
        ‖∑ k : I, c k * UnitAddTorus.mFourier k.1 (X_M (σ r))‖ ^ 2 ∧
    ((n : ℝ)⁻¹) * ∑ r : Fin n,
      ‖∑ k : I, c k * UnitAddTorus.mFourier k.1 (X_M (σ r))‖ ^ 2 ≤
      (3 / 2 : ℝ) * l2NormSq (fun x ↦ ∑ k : I, c k * UnitAddTorus.mFourier k.1 x)}
  have hlo_prob : 1 - Real.exp (-t) ≤ μ.real (idxTuple ⁻¹' S_lo) :=
    measureReal_subsampled_gram_loewner_ge hrec hsub hI ht hn_bound hind hunif
  have hhi_prob : 1 - Real.exp (-t) ≤ μ.real (idxTuple ⁻¹' S_hi) :=
    measureReal_subsampled_gram_loewner_le hrec hsub hI ht hn_bound hind hunif
  have hsub_compl : (idxTuple ⁻¹' S_mz)ᶜ ⊆ (idxTuple ⁻¹' S_lo)ᶜ ∪ (idxTuple ⁻¹' S_hi)ᶜ :=
    fun ω hω ↦ by
      by_cases h1 : ω ∈ idxTuple ⁻¹' S_lo
      · by_cases h2 : ω ∈ idxTuple ⁻¹' S_hi
        · exact False.elim (hω (mz_inequality_of_loewner hn I (fun r ↦ X_M (idx r ω)) h1 h2))
        · exact Or.inr h2
      · exact Or.inl h1
  have hcompl_le : μ.real (idxTuple ⁻¹' S_mz)ᶜ ≤ 2 * Real.exp (-t) := by
    have h1 := (measureReal_mono (μ := μ) hsub_compl).trans
      (measureReal_union_le (μ := μ) ((idxTuple ⁻¹' S_lo)ᶜ) ((idxTuple ⁻¹' S_hi)ᶜ))
    rw [hcompl_eq S_lo, hcompl_eq S_hi] at h1; linarith
  have hmz := hcompl_eq S_mz; change 1 - 2 * Real.exp (-t) ≤ μ.real (idxTuple ⁻¹' S_mz); linarith

end SubsampledLowerTail

end Papers.arxiv_2303_17541
