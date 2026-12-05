module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedict Bauer, Stefan Gerhold, "The
   Fan-Taussky-Todd inequalities and the Lumer-Phillips theorem", arXiv:2305.14015,
   https://arxiv.org/abs/2305.14015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Jordan Block Dissipativity and the Fan-Taussky-Todd Inequalities

This module formalizes the classical Fan-Taussky-Todd inequalities, their Milovanović-Milovanović
converse inequalities, and their characterizations via the dissipativity of upper Jordan blocks and
corner-perturbed Jordan blocks under standard Lean axioms.

For a real parameter `x`, let `J_n(x)` denote the `n × n` upper Jordan block
`Matrix.upperJordanBlock n x` and let `J̃_n(x)` denote the corner-perturbed upper Jordan block
`perturbedJordanBlock n x` obtained by subtracting `1 / 2` from the bottom-right `(n - 1, n - 1)`
entry. Their symmetrizations `J_n(x)ᵀ + J_n(x)` and `J̃_n(x)ᵀ + J̃_n(x)` are symmetric tridiagonal
matrices whose determinants evaluate to the Chebyshev polynomials of the second kind `U_n(x)` and
`U_n(x) - U_{n-1}(x)`. Computing all zeros of both polynomials yields exact cosine thresholds for
the dissipativity of `±J_n(α)` and `±J̃_n(α)`, from which the four discrete quadratic difference
inequalities follow directly.

## Main declarations

* `Papers.arxiv_2305_14015.isDissipative_iff_inner_left`,
  `Papers.arxiv_2305_14015.inner_upperJordanBlock_toEuclideanLin`: left-argument Euclidean inner
  product characterization of `Matrix.IsDissipative` and quadratic form expansion for `J_n(α)`.
* `Papers.arxiv_2305_14015.perturbedJordanBlock`,
  `Papers.arxiv_2305_14015.perturbedJordanBlock_def`,
  `Papers.arxiv_2305_14015.perturbedJordanBlock_apply`,
  `Papers.arxiv_2305_14015.inner_perturbedJordanBlock_toEuclideanLin`: the corner-perturbed
  Jordan block `J̃_n(x)`, its entrywise and shift API, and its Euclidean quadratic form identity.
* `Papers.arxiv_2305_14015.det_transpose_add_upperJordanBlock`,
  `Papers.arxiv_2305_14015.eval_chebyshevU_eq_zero_iff`,
  `Papers.arxiv_2305_14015.isDissipative_upperJordanBlock_iff`,
  `Papers.arxiv_2305_14015.isDissipative_neg_upperJordanBlock_iff`: Chebyshev determinant and root
  formulas for `J_n(x)ᵀ + J_n(x)` and sharp dissipativity thresholds for `J_n(α)` and `-J_n(α)`.
* `Papers.arxiv_2305_14015.det_transpose_add_perturbedJordanBlock`,
  `Papers.arxiv_2305_14015.eval_chebyshevU_sub_eq_zero_iff`,
  `Papers.arxiv_2305_14015.inf'_chebyshevU_sub_roots`,
  `Papers.arxiv_2305_14015.sup'_chebyshevU_sub_roots`,
  `Papers.arxiv_2305_14015.isDissipative_perturbedJordanBlock_iff`,
  `Papers.arxiv_2305_14015.isDissipative_neg_perturbedJordanBlock_iff`: Chebyshev difference
  determinant, complete root characterization, extremal root identities, and sharp dissipativity
  thresholds for `J̃_n(α)` and `-J̃_n(α)`.
* `Papers.arxiv_2305_14015.fan_taussky_todd_first`,
  `Papers.arxiv_2305_14015.fan_taussky_todd_second`,
  `Papers.arxiv_2305_14015.milovanovic_converse_first`,
  `Papers.arxiv_2305_14015.milovanovic_converse_second_repaired`,
  `Papers.arxiv_2305_14015.fan_taussky_todd_first_fin`,
  `Papers.arxiv_2305_14015.fan_taussky_todd_second_fin`,
  `Papers.arxiv_2305_14015.milovanovic_converse_first_fin`,
  `Papers.arxiv_2305_14015.milovanovic_converse_second_repaired_fin`: the two Fan-Taussky-Todd
  inequalities and their two converse inequalities in both `ℕ → ℝ` boundary-value form and
  unconstrained `Fin n → ℝ` form.

## Source correspondence

Corresponds to Sections 1 and 2 of Bauer and Gerhold, `arXiv:2305.14015v1`:
* Section 1: `\label{thm:ftt1}` (`fan_taussky_todd_first`), `\label{thm:ftt2}`
  (`fan_taussky_todd_second`), `\label{thm:ftt conv1}` (`milovanovic_converse_first`), and
  `\label{thm:ftt conv2}` (`milovanovic_converse_second_repaired`).
* Section 2: left-inner-product dissipativity criterion (`isDissipative_iff_inner_left`),
  `\label{le:main}` (`isDissipative_upperJordanBlock_iff`,
  `isDissipative_neg_upperJordanBlock_iff`), `\label{le:det}`
  (`det_transpose_add_perturbedJordanBlock`), `\label{le:zeros}`
  (`eval_chebyshevU_sub_eq_zero_iff`), and `\label{le:main2}`
  (`isDissipative_perturbedJordanBlock_iff`, `isDissipative_neg_perturbedJordanBlock_iff`).

## Formalization Notes

In `arXiv:2305.14015v1`, `\label{thm:ftt conv2}` prints the upper-bound constant
`2 (1 - \cos(2\pi / (2n + 1)))` in place of the sharp constant `2 (1 + \cos(2\pi / (2n + 1)))`
established by the proof via `\label{le:main2}`(i) at `\alpha = -\cos(2\pi / (2n + 1))` (with the
sign-alternated vector `b_k = (-1)^k a_k`). For example, at `n = 3` and
`(a_0, a_1, a_2, a_3) = (0, -1, 1, -1)`, the left-hand side equals `9` whereas
`2 (1 - \cos(2\pi / 7)) \sum_{k=1}^3 a_k^2 = 6 (1 - \cos(2\pi / 7)) < 6` because
`\cos(2\pi / 7) > 0` (`not_forall_milovanovic_converse_second_printed`). The repaired statement is
formalized as `milovanovic_converse_second_repaired`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Polynomial

namespace Papers.arxiv_2305_14015

/-! ### 1. Dissipativity and the Quadratic Form of an Upper Jordan Block -/

/-- Characterization of matrix dissipativity with the linear operator in the left slot of the
Euclidean inner product: `A` is dissipative if and only if `⟪A a, a⟫_ℝ ≤ 0` for all `a ∈ ℝ^n`. -/
theorem isDissipative_iff_inner_left {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A.IsDissipative ↔ ∀ a : EuclideanSpace ℝ (Fin n), ⟪A.toEuclideanLin a, a⟫_ℝ ≤ 0 := by
  rw [Matrix.isDissipative_iff]
  exact forall_congr' fun a ↦ by rw [real_inner_comm]

private theorem inner_toEuclideanLin_left_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    ⟪A.toEuclideanLin a, a⟫_ℝ = (A *ᵥ a.ofLp) ⬝ᵥ a.ofLp := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.toLpLin_apply, dotProduct_comm]

/-- Dot-product quadratic form expansion for the upper Jordan block `Matrix.upperJordanBlock n α`
on `Fin n → ℝ`. -/
theorem dotProduct_upperJordanBlock_mulVec (n : ℕ) (α : ℝ) (v : Fin n → ℝ) :
    (Matrix.upperJordanBlock n α *ᵥ v) ⬝ᵥ v =
      α * (∑ k : Fin n, (v k) ^ 2) +
        ∑ k : Fin (n - 1),
          v ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ * v ⟨k.1, Nat.lt_of_lt_pred k.2⟩ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Matrix.upperJordanBlock_def, Matrix.add_mulVec, add_dotProduct]
    have hdiag : (Matrix.scalar (Fin n) α *ᵥ v) ⬝ᵥ v = α * ∑ k : Fin n, (v k) ^ 2 := by
      simp only [Matrix.scalar_apply, dotProduct, Matrix.mulVec_diagonal, mul_assoc,
        ← Finset.mul_sum, sq]
    have hshift :
        (TauCeti.superdiagonalShift n *ᵥ v) ⬝ᵥ v =
          ∑ k : Fin (n - 1),
            v ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ * v ⟨k.1, Nat.lt_of_lt_pred k.2⟩ := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) with ⟨m, rfl⟩
      rw [dotProduct, Fin.sum_univ_castSucc]
      have hlast : (TauCeti.superdiagonalShift (m + 1) *ᵥ v) (Fin.last m) * v (Fin.last m) = 0 := by
        have hrow : (TauCeti.superdiagonalShift (m + 1) *ᵥ v) (Fin.last m) = 0 := by
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj : (j : ℕ) ≠ m + 1 := ne_of_lt j.2
          simp [TauCeti.superdiagonalShift_apply, hj]
        rw [hrow, zero_mul]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrow : (TauCeti.superdiagonalShift (m + 1) *ᵥ v) k.castSucc = v k.succ := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k.succ]
        · simp [TauCeti.superdiagonalShift_apply, Fin.val_succ, Fin.val_castSucc]
        · intro j _ hne
          have hj : (j : ℕ) ≠ k.1 + 1 := fun h ↦ hne (Fin.ext h)
          simp [TauCeti.superdiagonalShift_apply, Fin.val_castSucc, hj]
        · intro hmem
          exact absurd (Finset.mem_univ k.succ) hmem
      rw [hrow]
      rfl
    rw [hdiag, hshift]

/-- Euclidean inner-product quadratic form identity for the upper Jordan block
`Matrix.upperJordanBlock n α`:
`⟪J_n(α) a, a⟫_ℝ = α ∑_{k=0}^{n-1} a_k^2 + ∑_{k=0}^{n-2} a_{k+1} a_k`. -/
theorem inner_upperJordanBlock_toEuclideanLin (n : ℕ) (α : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    ⟪(Matrix.upperJordanBlock n α).toEuclideanLin a, a⟫_ℝ =
      α * (∑ k : Fin n, (a k) ^ 2) +
        ∑ k : Fin (n - 1),
          a ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ * a ⟨k.1, Nat.lt_of_lt_pred k.2⟩ := by
  rw [inner_toEuclideanLin_left_eq_dotProduct, dotProduct_upperJordanBlock_mulVec]

/-! ### 2. Perturbed Upper Jordan Block and its Quadratic Form -/

/-- The `n × n` corner-perturbed upper Jordan block `J̃_n(x)`, obtained from
`Matrix.upperJordanBlock n x` by subtracting `1 / 2` from the bottom-right `(n - 1, n - 1)` entry.
-/
def perturbedJordanBlock (n : ℕ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.upperJordanBlock n x -
    Matrix.of fun i j : Fin n ↦ if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then (1 / 2 : ℝ) else 0

/-- Definitional expansion of `perturbedJordanBlock`. -/
theorem perturbedJordanBlock_def (n : ℕ) (x : ℝ) :
    perturbedJordanBlock n x =
      Matrix.upperJordanBlock n x -
        Matrix.of fun i j : Fin n ↦
          if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then (1 / 2 : ℝ) else 0 := by
  rfl

/-- Entrywise evaluation of `perturbedJordanBlock n x`. -/
@[simp, grind =]
theorem perturbedJordanBlock_apply (n : ℕ) (x : ℝ) (i j : Fin n) :
    perturbedJordanBlock n x i j =
      (if i = j then x else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) -
        if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then (1 / 2 : ℝ) else 0 := by
  rw [perturbedJordanBlock_def, Matrix.sub_apply, Matrix.upperJordanBlock_apply, Matrix.of_apply]

/-- Interior main-diagonal entries of `perturbedJordanBlock n x` equal `x`. -/
theorem perturbedJordanBlock_apply_diag_of_lt {n : ℕ} (x : ℝ) {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    perturbedJordanBlock n x i i = x := by
  have hne : (i : ℕ) + 1 ≠ n := ne_of_lt hi
  simp [hne]

/-- The bottom-right corner entry of `perturbedJordanBlock n x` equals `x - 1 / 2`. -/
theorem perturbedJordanBlock_apply_corner {n : ℕ} (x : ℝ) {i : Fin n} (hi : (i : ℕ) + 1 = n) :
    perturbedJordanBlock n x i i = x - 1 / 2 := by
  simp [hi]

/-- Superdiagonal entries of `perturbedJordanBlock n x` equal `1`. -/
theorem perturbedJordanBlock_apply_superdiag {n : ℕ} (x : ℝ) {i j : Fin n}
    (hij : (j : ℕ) = (i : ℕ) + 1) :
    perturbedJordanBlock n x i j = 1 := by
  have hcorner : ¬ ((i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n) := by
    have hjlt : (j : ℕ) < n := j.2
    omega
  rw [perturbedJordanBlock_def, Matrix.sub_apply, Matrix.upperJordanBlock_apply_superdiag n x hij,
    Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcorner, sub_zero]

/-- Entries of `perturbedJordanBlock n x` off the main diagonal and first superdiagonal vanish. -/
theorem perturbedJordanBlock_apply_of_ne {n : ℕ} (x : ℝ) {i j : Fin n}
    (h1 : i ≠ j) (h2 : (j : ℕ) ≠ (i : ℕ) + 1) :
    perturbedJordanBlock n x i j = 0 := by
  have hcorner : ¬ ((i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n) := by
    rintro ⟨hi, hj⟩
    exact h1 (Fin.ext (by omega))
  rw [perturbedJordanBlock_def, Matrix.sub_apply, Matrix.upperJordanBlock_apply_of_ne n x h1 h2,
    Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcorner, sub_zero]

/-- Shifting the spectral parameter of `perturbedJordanBlock` adds a scalar multiple of `1`. -/
theorem perturbedJordanBlock_add_eq_add_smul_one (n : ℕ) (x c : ℝ) :
    perturbedJordanBlock n (x + c) =
      perturbedJordanBlock n x + c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [perturbedJordanBlock_apply, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    ring
  · simp [perturbedJordanBlock_apply, hij, Matrix.one_apply_ne hij]

/-- Dot-product quadratic form expansion for `perturbedJordanBlock n α` when `1 ≤ n`. -/
theorem dotProduct_perturbedJordanBlock_mulVec {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (v : Fin n → ℝ) :
    (perturbedJordanBlock n α *ᵥ v) ⬝ᵥ v =
      α * (∑ k : Fin n, (v k) ^ 2) -
        (1 / 2 : ℝ) * (v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ^ 2 +
        ∑ k : Fin (n - 1),
          v ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ * v ⟨k.1, Nat.lt_of_lt_pred k.2⟩ := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let C : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j : Fin n ↦ if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then (1 / 2 : ℝ) else 0
  rw [perturbedJordanBlock_def, Matrix.sub_mulVec, sub_dotProduct,
    dotProduct_upperJordanBlock_mulVec]
  have hcorner : (C *ᵥ v) ⬝ᵥ v = (1 / 2 : ℝ) * (v lastIdx) ^ 2 := by
    rw [dotProduct, Finset.sum_eq_single lastIdx]
    · have hrow : (C *ᵥ v) lastIdx = (1 / 2 : ℝ) * v lastIdx := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single lastIdx]
        · have hlast : (lastIdx : ℕ) + 1 = n := Nat.sub_add_cancel hn
          simp [C, hlast]
        · intro j _ hjne
          have hj : (j : ℕ) + 1 ≠ n := fun h ↦ hjne (Fin.ext (by change (j : ℕ) = n - 1; omega))
          simp [C, hj]
        · intro hmem
          exact absurd (Finset.mem_univ lastIdx) hmem
      rw [hrow, sq]
      ring
    · intro i _ hine
      have hrow : (C *ᵥ v) i = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hi : (i : ℕ) + 1 ≠ n := fun h ↦ hine (Fin.ext (by change (i : ℕ) = n - 1; omega))
        simp [C, hi]
      rw [hrow, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ lastIdx) hmem
  rw [hcorner]
  ring

/-- Euclidean inner-product quadratic form identity for `perturbedJordanBlock n α` when `1 ≤ n`:
`⟪J̃_n(α) a, a⟫_ℝ = α ∑_{k=0}^{n-1} a_k^2 - (1 / 2) a_{n-1}^2 + ∑_{k=0}^{n-2} a_{k+1} a_k`. -/
theorem inner_perturbedJordanBlock_toEuclideanLin {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    ⟪(perturbedJordanBlock n α).toEuclideanLin a, a⟫_ℝ =
      α * (∑ k : Fin n, (a k) ^ 2) -
        (1 / 2 : ℝ) * (a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ^ 2 +
        ∑ k : Fin (n - 1),
          a ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ * a ⟨k.1, Nat.lt_of_lt_pred k.2⟩ := by
  rw [inner_toEuclideanLin_left_eq_dotProduct, dotProduct_perturbedJordanBlock_mulVec hn]

/-! ### 3. Symmetrized Jordan Block Determinant, Chebyshev Roots, and Dissipativity -/

private theorem isDissipative_iff_neg_transpose_add_posSemidef {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    A.IsDissipative ↔ (-(Aᵀ + A)).PosSemidef := by
  rw [Matrix.isDissipative_iff_neg_infinitesimalStrain_posSemidef]
  have heq : -A.infinitesimalStrain = (1 / 2 : ℝ) • -(Aᵀ + A) := by
    rw [Matrix.infinitesimalStrain_def, add_comm, smul_neg]
  rw [heq]
  exact ⟨fun h ↦ by simpa [smul_smul] using h.smul (zero_le_two : (0 : ℝ) ≤ 2),
    fun h ↦ h.smul (by positivity)⟩

private theorem isDissipative_neg_iff_transpose_add_posSemidef {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    (-A).IsDissipative ↔ (Aᵀ + A).PosSemidef := by
  rw [isDissipative_iff_neg_transpose_add_posSemidef, Matrix.transpose_neg, ← neg_add, neg_neg]

private theorem isHermitian_transpose_add_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Aᵀ + A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

private theorem det_transpose_add_sub_smul_one_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : (Aᵀ + A).IsHermitian) (i : Fin n) :
    ((Aᵀ + A) - (hA.eigenvalues i) • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0 := by
  have heq :
      (Aᵀ + A) - (hA.eigenvalues i) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        -((hA.eigenvalues i) • (1 : Matrix (Fin n) (Fin n) ℝ) - (Aᵀ + A)) := by
    abel
  rw [heq, Matrix.det_neg]
  have hmem : hA.eigenvalues i ∈ spectrum ℝ (Aᵀ + A) := hA.eigenvalues_mem_spectrum_real i
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one] at hmem
  rw [hmem, mul_zero]

private theorem neg_posSemidef_iff_eigenvalues_nonpos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) :
    (-B).PosSemidef ↔ ∀ i : Fin n, hB.eigenvalues i ≤ 0 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ i ↦ ?_, fun h ↦ ⟨hB.neg, fun x ↦ ?_⟩⟩
  · let v := hB.eigenvectorBasis i
    have hv := hquad v.ofLp
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Left.nonneg_neg_iff] at hv
    rw [hB.eigenvalues_eq i]
    simpa [star_trivial] using hv
  · simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Left.nonneg_neg_iff]
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hexp : u = ∑ j : Fin n, ⟪hB.eigenvectorBasis j, u⟫_ℝ • hB.eigenvectorBasis j :=
      (hB.eigenvectorBasis.sum_repr' u).symm
    have hinner : x ⬝ᵥ (B *ᵥ x) = ⟪u, B.toEuclideanLin u⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
        dotProduct_comm]
    rw [hinner, hexp, Matrix.IsHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis hB]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg (h j) (sq_nonneg _)

private theorem isDissipative_iff_le_of_shifted_hermitian {n : ℕ}
    (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hshift : ∀ x μ : ℝ,
      ((F x)ᵀ + F x) - μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (F (x - μ / 2))ᵀ + F (x - μ / 2))
    {c : ℝ} (hdet_c : ((F c)ᵀ + F c).det = 0)
    (hroot_low : ∀ y : ℝ, ((F y)ᵀ + F y).det = 0 → c ≤ y) (α : ℝ) :
    (F α).IsDissipative ↔ α ≤ c := by
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun x ↦ (F x)ᵀ + F x
  have hHerm : ∀ x, (B x).IsHermitian := fun x ↦ isHermitian_transpose_add_self (F x)
  rw [isDissipative_iff_neg_transpose_add_posSemidef,
    neg_posSemidef_iff_eigenvalues_nonpos (hHerm α)]
  refine ⟨fun hle ↦ ?_, fun hα i ↦ ?_⟩
  · by_contra! hgt
    rw [(hHerm c).det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at hdet_c
    rcases hdet_c with ⟨i₀, _, hi₀⟩
    have hBc : B α = B c + (2 * (α - c)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have h := hshift α (2 * (α - c))
      have harg : α - 2 * (α - c) / 2 = c := by ring
      rw [harg] at h
      calc
        B α = (B α - (2 * (α - c)) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
            (2 * (α - c)) • (1 : Matrix (Fin n) (Fin n) ℝ) := (sub_add_cancel _ _).symm
        _ = B c + (2 * (α - c)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [h]
    let v := (hHerm c).eigenvectorBasis i₀
    have hv_norm : ‖v‖ = 1 := (hHerm c).eigenvectorBasis.orthonormal.1 i₀
    have hv_mul : B c *ᵥ v.ofLp = 0 := by
      have hv_eig := (hHerm c).mulVec_eigenvectorBasis i₀
      have hi₀' : (hHerm c).eigenvalues i₀ = 0 := by exact_mod_cast hi₀
      rw [hi₀', zero_smul] at hv_eig
      exact hv_eig
    have hquad_pos : 0 < v.ofLp ⬝ᵥ (B α *ᵥ v.ofLp) := by
      rw [hBc, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_mul, zero_add,
        dotProduct_smul, smul_eq_mul]
      have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have h1 : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
      rw [hvv, mul_one]
      linarith
    have hpsd : (-B α).PosSemidef := (neg_posSemidef_iff_eigenvalues_nonpos (hHerm α)).mpr hle
    have hquad_nonpos : v.ofLp ⬝ᵥ (B α *ᵥ v.ofLp) ≤ 0 := by
      have hv_psd := hpsd.dotProduct_mulVec_nonneg v.ofLp
      simpa [star_trivial, Matrix.neg_mulVec, dotProduct_neg] using hv_psd
    linarith
  · have hdet0 := det_transpose_add_sub_smul_one_eq_zero (F α) (hHerm α) i
    rw [hshift] at hdet0
    have hlow := hroot_low (α - (hHerm α).eigenvalues i / 2) hdet0
    linarith

private theorem isDissipative_neg_iff_ge_of_shifted_hermitian {n : ℕ}
    (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hshift : ∀ x μ : ℝ,
      ((F x)ᵀ + F x) - μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (F (x - μ / 2))ᵀ + F (x - μ / 2))
    {c : ℝ} (hdet_c : ((F c)ᵀ + F c).det = 0)
    (hroot_high : ∀ y : ℝ, ((F y)ᵀ + F y).det = 0 → y ≤ c) (α : ℝ) :
    (-F α).IsDissipative ↔ c ≤ α := by
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun x ↦ (F x)ᵀ + F x
  have hHerm : ∀ x, (B x).IsHermitian := fun x ↦ isHermitian_transpose_add_self (F x)
  rw [isDissipative_neg_iff_transpose_add_posSemidef, (hHerm α).posSemidef_iff_eigenvalues_nonneg,
    Pi.le_def]
  simp only [Pi.zero_apply]
  refine ⟨fun hge ↦ ?_, fun hα i ↦ ?_⟩
  · by_contra! hlt
    rw [(hHerm c).det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at hdet_c
    rcases hdet_c with ⟨i₀, _, hi₀⟩
    have hBc : B α = B c + (2 * (α - c)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have h := hshift α (2 * (α - c))
      have harg : α - 2 * (α - c) / 2 = c := by ring
      rw [harg] at h
      calc
        B α = (B α - (2 * (α - c)) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
            (2 * (α - c)) • (1 : Matrix (Fin n) (Fin n) ℝ) := (sub_add_cancel _ _).symm
        _ = B c + (2 * (α - c)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [h]
    let v := (hHerm c).eigenvectorBasis i₀
    have hv_norm : ‖v‖ = 1 := (hHerm c).eigenvectorBasis.orthonormal.1 i₀
    have hv_mul : B c *ᵥ v.ofLp = 0 := by
      have hv_eig := (hHerm c).mulVec_eigenvectorBasis i₀
      have hi₀' : (hHerm c).eigenvalues i₀ = 0 := by exact_mod_cast hi₀
      rw [hi₀', zero_smul] at hv_eig
      exact hv_eig
    have hquad_neg : v.ofLp ⬝ᵥ (B α *ᵥ v.ofLp) < 0 := by
      rw [hBc, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_mul, zero_add,
        dotProduct_smul, smul_eq_mul]
      have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have h1 : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
      rw [hvv, mul_one]
      linarith
    have hpsd : (B α).PosSemidef :=
      (hHerm α).posSemidef_iff_eigenvalues_nonneg.mpr (Pi.le_def.mpr hge)
    have hquad_nonneg : 0 ≤ v.ofLp ⬝ᵥ (B α *ᵥ v.ofLp) := by
      have hv_psd := hpsd.dotProduct_mulVec_nonneg v.ofLp
      simpa [star_trivial] using hv_psd
    linarith
  · have hdet0 := det_transpose_add_sub_smul_one_eq_zero (F α) (hHerm α) i
    rw [hshift] at hdet0
    have hup := hroot_high (α - (hHerm α).eigenvalues i / 2) hdet0
    linarith

private theorem upperJordanBlock_add_eq_add_smul_one (n : ℕ) (x c : ℝ) :
    Matrix.upperJordanBlock n (x + c) =
      Matrix.upperJordanBlock n x + c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.upperJordanBlock_apply]
  · simp [Matrix.upperJordanBlock_apply, hij, Matrix.one_apply_ne hij]

private theorem transpose_add_upperJordanBlock_sub_smul_one (n : ℕ) (α μ : ℝ) :
    ((Matrix.upperJordanBlock n α)ᵀ + Matrix.upperJordanBlock n α) -
        μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (Matrix.upperJordanBlock n (α - μ / 2))ᵀ + Matrix.upperJordanBlock n (α - μ / 2) := by
  have hshift := upperJordanBlock_add_eq_add_smul_one n α (-μ / 2)
  rw [show α - μ / 2 = α + (-μ / 2) by ring, hshift, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem transpose_add_perturbedJordanBlock_sub_smul_one (n : ℕ) (α μ : ℝ) :
    ((perturbedJordanBlock n α)ᵀ + perturbedJordanBlock n α) -
        μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (perturbedJordanBlock n (α - μ / 2))ᵀ + perturbedJordanBlock n (α - μ / 2) := by
  have hshift := perturbedJordanBlock_add_eq_add_smul_one n α (-μ / 2)
  rw [show α - μ / 2 = α + (-μ / 2) by ring, hshift, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem transpose_add_upperJordanBlock_eq_tridiagonalMatrix (n : ℕ) (x : ℝ) :
    (Matrix.upperJordanBlock n x)ᵀ + Matrix.upperJordanBlock n x =
      Matrix.tridiagonalMatrix (fun _ ↦ (1 : ℝ)) (fun _ ↦ 2 * x) (fun _ ↦ (1 : ℝ)) n := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.upperJordanBlock_apply,
    Matrix.upperJordanBlock_apply, Matrix.tridiagonalMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp [two_mul]
  · have hji : j ≠ i := fun h ↦ hij h.symm
    have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      ite_eq_right_iff.mpr fun h ↦ absurd h hval]
    by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
    · have hsup' : (j : ℕ) = (i : ℕ) + 1 := hsup.symm
      have hsub : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub,
        ite_eq_left_iff.mpr fun h ↦ absurd hsup' h,
        ite_eq_left_iff.mpr fun h ↦ absurd hsup h, zero_add]
    · have hsup' : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hsup h.symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsup',
        ite_eq_right_iff.mpr fun h ↦ absurd h hsup, add_zero]

/-- The determinant of the symmetrized upper Jordan block `J_n(x)ᵀ + J_n(x)` equals the `n`-th
Chebyshev polynomial of the second kind `U_n(x)` evaluated at `x`. -/
theorem det_transpose_add_upperJordanBlock (n : ℕ) (x : ℝ) :
    ((Matrix.upperJordanBlock n x)ᵀ + Matrix.upperJordanBlock n x).det =
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x := by
  rw [transpose_add_upperJordanBlock_eq_tridiagonalMatrix]
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm
    (u := fun k ↦ (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) ?_ ?_ ?_
  · simp
  · intro _
    simp
  · intro k _
    have hrec := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two ℝ (k : ℤ))
    have hk2 : ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    have hk1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hk2, hk1] at hrec
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hrec
    linarith

private theorem eval_eq_zero_iff_mem_of_card_roots {P : ℝ[X]} {S : Finset ℝ}
    (hP : P ≠ 0) (hdeg : P.natDegree ≤ S.card) (hroot : ∀ y ∈ S, P.eval y = 0) (x : ℝ) :
    P.eval x = 0 ↔ x ∈ S := by
  have hsub : S.val ⊆ P.roots := fun y hy ↦
    (Polynomial.mem_roots hP).mpr (hroot y hy)
  have hle : S.val ≤ P.roots := Finset.val_le_iff_val_subset.mpr hsub
  have heq : S.val = P.roots :=
    Multiset.eq_of_le_of_card_le hle
      ((Polynomial.card_roots' P).trans (hdeg.trans_eq (Finset.card_def S).symm))
  change P.IsRoot x ↔ x ∈ S
  rw [← Polynomial.mem_roots hP, ← heq, Finset.mem_def]

/-- Complete real root characterization for the `n`-th Chebyshev polynomial of the second kind
`U_n`: `U_n(x) = 0` if and only if `x = cos(k π / (n + 1))` for some `k ∈ {1, ..., n}`. -/
theorem eval_chebyshevU_eq_zero_iff (n : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x = 0 ↔
      ∃ k ∈ Finset.Icc 1 n, x = Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
  let r : ℕ → ℝ := fun k ↦ Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) + 1))
  have hroot : ∀ k ∈ Finset.Icc 1 n, (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (r k) = 0 := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    let θ : ℝ := (k : ℝ) * Real.pi / ((n : ℝ) + 1)
    have hθ0 : 0 < θ := by
      dsimp [θ]
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      positivity
    have hθpi : θ < Real.pi := by
      dsimp [θ]
      rw [div_lt_iff₀ (by positivity)]
      have hlt : (k : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : k < n + 1)
      nlinarith [Real.pi_pos]
    have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne'
    change (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos θ) = 0
    rw [PaperLib.Polynomial.Chebyshev.U_real_cos_eq_div hsin n]
    have hmul : ((n : ℝ) + 1) * θ = (k : ℝ) * Real.pi := by
      dsimp [θ]
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hmul, Real.sin_nat_mul_pi, zero_div]
  let S : Finset ℝ := (Finset.Icc 1 n).image r
  have hinj : Set.InjOn r (Finset.Icc 1 n : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rcases Finset.mem_Icc.mp hk₁ with ⟨_, hk₁n⟩
    rcases Finset.mem_Icc.mp hk₂ with ⟨_, hk₂n⟩
    have hmem₁ : (k₁ : ℝ) * Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hle : (k₁ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : k₁ ≤ n + 1)
      nlinarith [Real.pi_pos]
    have hmem₂ : (k₂ : ℝ) * Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hle : (k₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : k₂ ≤ n + 1)
      nlinarith [Real.pi_pos]
    have hθeq := Real.strictAntiOn_cos.injOn hmem₁ hmem₂ heq
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) := by
      have h1 := congrArg (fun t ↦ t * ((n : ℝ) + 1)) hθeq
      field_simp at h1
      exact h1
    exact_mod_cast hk_eq
  have hcardS : S.card = n := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hP_ne : Polynomial.Chebyshev.U ℝ (n : ℤ) ≠ 0 :=
    Polynomial.Chebyshev.U_ne_zero ℝ (n : ℤ) (by omega)
  have hdeg : (Polynomial.Chebyshev.U ℝ (n : ℤ)).natDegree ≤ S.card := by
    rw [Polynomial.Chebyshev.natDegree_U_natCast ℝ n, hcardS]
  rw [eval_eq_zero_iff_mem_of_card_roots hP_ne hdeg
    (fun y hy ↦ by rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩; exact hroot k hk)]
  simp only [S, Finset.mem_image]
  exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk, hxk.symm⟩, fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk, hxk.symm⟩⟩

private theorem cos_chebyshevU_root_bounds {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    -Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) + 1)) ∧
      Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) + 1)) ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
  have hmem1 : Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hmemk : (k : ℝ) * Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hle : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ n + 1)
    nlinarith [Real.pi_pos]
  have hmemn : (n : ℝ) * Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hle1 : Real.pi / ((n : ℝ) + 1) ≤ (k : ℝ) * Real.pi / ((n : ℝ) + 1) := by
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith [Real.pi_pos]
  have hlen : (k : ℝ) * Real.pi / ((n : ℝ) + 1) ≤ (n : ℝ) * Real.pi / ((n : ℝ) + 1) := by
    gcongr
  have hupper := Real.strictAntiOn_cos.antitoneOn hmem1 hmemk hle1
  have hlower := Real.strictAntiOn_cos.antitoneOn hmemk hmemn hlen
  have hcosn : Real.cos ((n : ℝ) * Real.pi / ((n : ℝ) + 1)) =
      -Real.cos (Real.pi / ((n : ℝ) + 1)) := by
    have harg : (n : ℝ) * Real.pi / ((n : ℝ) + 1) = Real.pi - Real.pi / ((n : ℝ) + 1) := by
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [harg, Real.cos_pi_sub]
  rw [hcosn] at hlower
  exact ⟨hlower, hupper⟩

/-- For `1 ≤ n`, the upper Jordan block `Matrix.upperJordanBlock n α` is dissipative if and only if
`α ≤ -cos(π / (n + 1))`. -/
theorem isDissipative_upperJordanBlock_iff {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    (Matrix.upperJordanBlock n α).IsDissipative ↔
      α ≤ -Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  refine isDissipative_iff_le_of_shifted_hermitian (Matrix.upperJordanBlock n)
    (transpose_add_upperJordanBlock_sub_smul_one n) ?_ ?_ α
  · rw [det_transpose_add_upperJordanBlock, eval_chebyshevU_eq_zero_iff]
    refine ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, ?_⟩
    have harg : (n : ℝ) * Real.pi / ((n : ℝ) + 1) = Real.pi - Real.pi / ((n : ℝ) + 1) := by
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [harg, Real.cos_pi_sub]
  · intro y hy
    rw [det_transpose_add_upperJordanBlock, eval_chebyshevU_eq_zero_iff] at hy
    rcases hy with ⟨k, hk, rfl⟩
    exact (cos_chebyshevU_root_bounds hk).1

/-- For `1 ≤ n`, the negated upper Jordan block `-Matrix.upperJordanBlock n α` is dissipative if and
only if `cos(π / (n + 1)) ≤ α`. -/
theorem isDissipative_neg_upperJordanBlock_iff {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    (-Matrix.upperJordanBlock n α).IsDissipative ↔
      Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ α := by
  refine isDissipative_neg_iff_ge_of_shifted_hermitian (Matrix.upperJordanBlock n)
    (transpose_add_upperJordanBlock_sub_smul_one n) ?_ ?_ α
  · rw [det_transpose_add_upperJordanBlock, eval_chebyshevU_eq_zero_iff]
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, by simp⟩
  · intro y hy
    rw [det_transpose_add_upperJordanBlock, eval_chebyshevU_eq_zero_iff] at hy
    rcases hy with ⟨k, hk, rfl⟩
    exact (cos_chebyshevU_root_bounds hk).2

/-! ### 4. Symmetrized Perturbed Jordan Block, Chebyshev Difference Roots, and Dissipativity -/

private theorem transpose_add_perturbedJordanBlock_eq_tridiagonalMatrix (n : ℕ) (x : ℝ) :
    (perturbedJordanBlock n x)ᵀ + perturbedJordanBlock n x =
      Matrix.tridiagonalMatrix (fun _ ↦ (1 : ℝ))
        (fun i ↦ if i + 1 = n then 2 * x - 1 else 2 * x) (fun _ ↦ (1 : ℝ)) n := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, perturbedJordanBlock_apply,
    perturbedJordanBlock_apply, Matrix.tridiagonalMatrix_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hlast : (i : ℕ) + 1 = n
    · simp [hlast]
      ring
    · simp [hlast]
      ring
  · have hji : j ≠ i := fun h ↦ hij h.symm
    have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    have hnot : ¬ ((i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n) := by
      rintro ⟨hi, hj⟩; exact hval (by omega)
    have hnot' : ¬ ((j : ℕ) + 1 = n ∧ (i : ℕ) + 1 = n) := by
      rintro ⟨hj, hi⟩; exact hval (by omega)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      ite_eq_right_iff.mpr fun h ↦ absurd h hval,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot',
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot, sub_zero, sub_zero]
    by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
    · have hsup' : (j : ℕ) = (i : ℕ) + 1 := hsup.symm
      have hsub : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub,
        ite_eq_left_iff.mpr fun h ↦ absurd hsup' h,
        ite_eq_left_iff.mpr fun h ↦ absurd hsup h, zero_add]
    · have hsup' : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hsup h.symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsup',
        ite_eq_right_iff.mpr fun h ↦ absurd h hsup, add_zero]

/-- For `1 ≤ n`, the determinant of the symmetrized corner-perturbed Jordan block
`J̃_n(x)ᵀ + J̃_n(x)` equals `U_n(x) - U_{n-1}(x)`. -/
theorem det_transpose_add_perturbedJordanBlock {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((perturbedJordanBlock n x)ᵀ + perturbedJordanBlock n x).det =
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x -
        (Polynomial.Chebyshev.U ℝ (((n - 1 : ℕ) : ℤ))).eval x := by
  rw [transpose_add_perturbedJordanBlock_eq_tridiagonalMatrix]
  let u : ℕ → ℝ := fun k ↦
    if k = n then
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x -
        (Polynomial.Chebyshev.U ℝ (((n - 1 : ℕ) : ℤ))).eval x
    else
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x
  have hdet := Matrix.det_tridiagonalMatrix_eq_of_threeTerm
    (a := fun _ ↦ (1 : ℝ))
    (b := fun i ↦ if i + 1 = n then 2 * x - 1 else 2 * x)
    (c := fun _ ↦ (1 : ℝ))
    (u := u) (n := n) ?_ ?_ ?_
  · simpa [u] using hdet
  · have h0 : (0 : ℕ) ≠ n := by omega
    simp [u, h0]
  · intro _
    by_cases h1 : 1 = n
    · subst h1
      simp [u]
    · simp [u, h1]
  · intro k hk
    have hk_ne : k ≠ n := by omega
    have hk1_ne : k + 1 ≠ n := by omega
    by_cases hk2 : k + 2 = n
    · subst hk2
      simp only [u, ↓reduceIte, hk1_ne, hk_ne]
      have hsub_idx : k + 2 - 1 = k + 1 := by omega
      rw [hsub_idx]
      have hrec := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two ℝ (k : ℤ))
      have hcast2 : ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have hcast1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast2, hcast1] at hrec
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] at hrec
      linarith
    · simp only [u, hk2, hk1_ne, hk_ne, ↓reduceIte]
      have hrec := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two ℝ (k : ℤ))
      have hcast2 : ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have hcast1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast2, hcast1] at hrec
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] at hrec
      linarith

private def chebyshevUSubAngle (n k : ℕ) : ℝ :=
  if Even k then ((2 * n + 1 - k : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ) + 1)
  else (k : ℝ) * Real.pi / (2 * (n : ℝ) + 1)

private theorem cos_chebyshevUSubAngle {n k : ℕ} (hkn : k ≤ n) :
    Real.cos (chebyshevUSubAngle n k) =
      (-1 : ℝ) ^ (k + 1) * Real.cos ((k : ℝ) * Real.pi / (2 * (n : ℝ) + 1)) := by
  dsimp [chebyshevUSubAngle]
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_even h]
    have hpow : (-1 : ℝ) ^ (k + 1) = -1 := by
      rcases hk_even with ⟨m, rfl⟩
      rw [pow_add, pow_one, ← two_mul, pow_mul]
      norm_num
    have harg :
        ((2 * n + 1 - k : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ) + 1) =
          Real.pi - (k : ℝ) * Real.pi / (2 * (n : ℝ) + 1) := by
      have hk_le : k ≤ 2 * n + 1 := by omega
      rw [Nat.cast_sub hk_le]
      push_cast
      have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [harg, Real.cos_pi_sub, hpow]
    ring
  · have hnot_even : ¬ Even k := Nat.not_even_iff_odd.mpr hk_odd
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_even]
    have hpow : (-1 : ℝ) ^ (k + 1) = 1 := by
      rcases hk_odd with ⟨m, rfl⟩
      have hexp : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [hexp, pow_mul]
      norm_num
    rw [hpow, one_mul]

private theorem chebyshevUSubAngle_pos_lt_pi {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    0 < chebyshevUSubAngle n k ∧ chebyshevUSubAngle n k < Real.pi := by
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
  dsimp [chebyshevUSubAngle]
  split_ifs with hev
  · have hm_pos : 0 < 2 * n + 1 - k := by omega
    have hm_lt : 2 * n + 1 - k < 2 * n + 1 := by omega
    refine ⟨?_, ?_⟩
    · have hm_pos' : (0 : ℝ) < ((2 * n + 1 - k : ℕ) : ℝ) := by exact_mod_cast hm_pos
      positivity
    · rw [div_lt_iff₀ (by positivity)]
      have hm_lt' : ((2 * n + 1 - k : ℕ) : ℝ) < 2 * (n : ℝ) + 1 := by
        exact_mod_cast hm_lt
      nlinarith [Real.pi_pos]
  · refine ⟨?_, ?_⟩
    · have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      positivity
    · rw [div_lt_iff₀ (by positivity)]
      have hk_lt : (k : ℝ) < 2 * (n : ℝ) + 1 := by
        exact_mod_cast (by omega : k < 2 * n + 1)
      nlinarith [Real.pi_pos]

/-- For `1 ≤ n`, the zeros of `U_n(x) - U_{n-1}(x)` are precisely
`(-1)^{k+1} cos(k π / (2n + 1))` for `1 ≤ k ≤ n`. -/
theorem eval_chebyshevU_sub_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (Polynomial.Chebyshev.U ℝ (n : ℤ) -
        Polynomial.Chebyshev.U ℝ (((n - 1 : ℕ) : ℤ))).eval x = 0 ↔
      ∃ k ∈ Finset.Icc 1 n,
        x = (-1 : ℝ) ^ (k + 1) * Real.cos ((k : ℝ) * Real.pi / (2 * (n : ℝ) + 1)) := by
  let r : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ (k + 1) * Real.cos ((k : ℝ) * Real.pi / (2 * (n : ℝ) + 1))
  let P : ℝ[X] :=
    Polynomial.Chebyshev.U ℝ (n : ℤ) - Polynomial.Chebyshev.U ℝ (((n - 1 : ℕ) : ℤ))
  have hroot : ∀ k ∈ Finset.Icc 1 n, P.eval (r k) = 0 := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hcos := (cos_chebyshevUSubAngle hkn).symm
    dsimp [P, r]
    rw [hcos, Polynomial.eval_sub]
    obtain ⟨hθ0, hθpi⟩ := chebyshevUSubAngle_pos_lt_pi hk
    have hsin : Real.sin (chebyshevUSubAngle n k) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne'
    rw [PaperLib.Polynomial.Chebyshev.U_real_cos_eq_div hsin n,
      PaperLib.Polynomial.Chebyshev.U_real_cos_eq_div hsin (n - 1)]
    have hn1_cast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
      rw [Nat.cast_sub hn]
      ring
    rw [hn1_cast, sub_eq_zero]
    congr 1
    let m : ℕ := if Even k then 2 * n + 1 - k else k
    have hm_odd : Odd m := by
      dsimp [m]
      split_ifs with hev
      · rcases hev with ⟨j, rfl⟩
        have hj_le : j ≤ n := by omega
        refine ⟨n - j, ?_⟩
        omega
      · exact Nat.not_even_iff_odd.mp hev
    have hθ_eq : chebyshevUSubAngle n k = (m : ℝ) * Real.pi / (2 * (n : ℝ) + 1) := by
      dsimp [chebyshevUSubAngle, m]
      split_ifs <;> rfl
    rcases hm_odd with ⟨j, hj_eq⟩
    have hsum_angles :
        ((n : ℝ) + 1) * chebyshevUSubAngle n k + (n : ℝ) * chebyshevUSubAngle n k =
          (2 * (j : ℝ) + 1) * Real.pi := by
      rw [hθ_eq, hj_eq]
      push_cast
      have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have harg_rel :
        ((n : ℝ) + 1) * chebyshevUSubAngle n k =
          (j : ℝ) * (2 * Real.pi) + (Real.pi - (n : ℝ) * chebyshevUSubAngle n k) := by
      linarith
    rw [harg_rel]
    have hper :
        Real.sin ((j : ℝ) * (2 * Real.pi) + (Real.pi - (n : ℝ) * chebyshevUSubAngle n k)) =
          Real.sin (Real.pi - (n : ℝ) * chebyshevUSubAngle n k) := by
      simpa [add_comm] using
        Real.sin_add_nat_mul_two_pi (Real.pi - (n : ℝ) * chebyshevUSubAngle n k) j
    rw [hper, Real.sin_pi_sub]
  let S : Finset ℝ := (Finset.Icc 1 n).image r
  have hinj : Set.InjOn r (Finset.Icc 1 n : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rcases Finset.mem_Icc.mp hk₁ with ⟨_, hk₁n⟩
    rcases Finset.mem_Icc.mp hk₂ with ⟨_, hk₂n⟩
    dsimp [r] at heq
    rw [← cos_chebyshevUSubAngle hk₁n, ← cos_chebyshevUSubAngle hk₂n] at heq
    obtain ⟨h1_0, h1_pi⟩ := chebyshevUSubAngle_pos_lt_pi hk₁
    obtain ⟨h2_0, h2_pi⟩ := chebyshevUSubAngle_pos_lt_pi hk₂
    have hθ_eq :=
      Real.strictAntiOn_cos.injOn ⟨h1_0.le, h1_pi.le⟩ ⟨h2_0.le, h2_pi.le⟩ heq
    dsimp [chebyshevUSubAngle] at hθ_eq
    have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul := congrArg (fun t ↦ t * (2 * (n : ℝ) + 1)) hθ_eq
    split_ifs at hmul with hev1 hev2 hev2
    · field_simp at hmul
      have hnat : 2 * n + 1 - k₁ = 2 * n + 1 - k₂ := by exact_mod_cast hmul
      omega
    · field_simp at hmul
      have hnat : 2 * n + 1 - k₁ = k₂ := by exact_mod_cast hmul
      rcases hev1 with ⟨m₁, rfl⟩
      rcases Nat.not_even_iff_odd.mp hev2 with ⟨m₂, rfl⟩
      omega
    · field_simp at hmul
      have hnat : k₁ = 2 * n + 1 - k₂ := by exact_mod_cast hmul
      rcases Nat.not_even_iff_odd.mp hev1 with ⟨m₁, rfl⟩
      rcases hev2 with ⟨m₂, rfl⟩
      omega
    · field_simp at hmul
      exact_mod_cast hmul
  have hcardS : S.card = n := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hdeg_lt :
      (Polynomial.Chebyshev.U ℝ (((n - 1 : ℕ) : ℤ))).degree <
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).degree := by
    rw [Polynomial.Chebyshev.degree_U_natCast, Polynomial.Chebyshev.degree_U_natCast]
    exact_mod_cast Nat.sub_lt hn zero_lt_one
  have hdegP : P.degree = (n : WithBot ℕ) := by
    dsimp [P]
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt,
      Polynomial.Chebyshev.degree_U_natCast]
  have hP_ne : P ≠ 0 := Polynomial.degree_ne_bot.mp (by rw [hdegP]; exact WithBot.coe_ne_bot)
  have hnatDegP : P.natDegree ≤ S.card := by
    rw [Polynomial.natDegree_eq_of_degree_eq_some hdegP, hcardS]
  change P.eval x = 0 ↔ _
  rw [eval_eq_zero_iff_mem_of_card_roots hP_ne hnatDegP
    (fun y hy ↦ by rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩; exact hroot k hk)]
  simp only [S, Finset.mem_image]
  exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk, hxk.symm⟩, fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk, hxk.symm⟩⟩

private theorem chebyshevUSub_root_bounds {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    -Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1)) ≤
        (-1 : ℝ) ^ (k + 1) * Real.cos ((k : ℝ) * Real.pi / (2 * (n : ℝ) + 1)) ∧
      (-1 : ℝ) ^ (k + 1) * Real.cos ((k : ℝ) * Real.pi / (2 * (n : ℝ) + 1)) ≤
        Real.cos (Real.pi / (2 * (n : ℝ) + 1)) := by
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
  have hn_le : 1 ≤ n := hk1.trans hkn
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn_le
  rw [← cos_chebyshevUSubAngle hkn]
  obtain ⟨hθ0, hθpi⟩ := chebyshevUSubAngle_pos_lt_pi hk
  have hmem_θ : chebyshevUSubAngle n k ∈ Set.Icc 0 Real.pi := ⟨hθ0.le, hθpi.le⟩
  have hmem_min : Real.pi / (2 * (n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hmem_max : ((2 * (n : ℝ) - 1) * Real.pi) / (2 * (n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    refine ⟨?_, ?_⟩
    · exact div_nonneg (mul_nonneg (by linarith) Real.pi_pos.le) (by positivity)
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  have hθ_ge : Real.pi / (2 * (n : ℝ) + 1) ≤ chebyshevUSubAngle n k := by
    dsimp [chebyshevUSubAngle]
    split_ifs with hev
    · rw [div_le_div_iff_of_pos_right (by positivity)]
      have hm_ge : (1 : ℝ) ≤ ((2 * n + 1 - k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * n + 1 - k)
      nlinarith [Real.pi_pos]
    · rw [div_le_div_iff_of_pos_right (by positivity)]
      have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith [Real.pi_pos]
  have hθ_le : chebyshevUSubAngle n k ≤ ((2 * (n : ℝ) - 1) * Real.pi) / (2 * (n : ℝ) + 1) := by
    dsimp [chebyshevUSubAngle]
    split_ifs with hev
    · rw [div_le_div_iff_of_pos_right (by positivity)]
      have hk_ge2 : 2 ≤ k := by
        rcases hev with ⟨m, rfl⟩
        omega
      have hm_le : ((2 * n + 1 - k : ℕ) : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have hk_le : k ≤ 2 * n + 1 := by omega
        rw [Nat.cast_sub hk_le]
        push_cast
        have hk_ge2' : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
        linarith
      exact mul_le_mul_of_nonneg_right hm_le Real.pi_pos.le
    · rw [div_le_div_iff_of_pos_right (by positivity)]
      have hk_le : (k : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
        linarith
      exact mul_le_mul_of_nonneg_right hk_le Real.pi_pos.le
  have hup := Real.strictAntiOn_cos.antitoneOn hmem_min hmem_θ hθ_ge
  have hlow := Real.strictAntiOn_cos.antitoneOn hmem_θ hmem_max hθ_le
  have hcos_max :
      Real.cos (((2 * (n : ℝ) - 1) * Real.pi) / (2 * (n : ℝ) + 1)) =
        -Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1)) := by
    have harg :
        ((2 * (n : ℝ) - 1) * Real.pi) / (2 * (n : ℝ) + 1) =
          Real.pi - 2 * Real.pi / (2 * (n : ℝ) + 1) := by
      have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [harg, Real.cos_pi_sub]
  rw [hcos_max] at hlow
  exact ⟨hlow, hup⟩

/-- Minimum of the zeros `(-1)^{k+1} cos(k π / (2n + 1))` over `1 ≤ k ≤ n`: for every `1 ≤ n`
(including `n = 1`, since `-cos(2π / 3) = 1 / 2 = cos(π / 3)`), the minimum equals
`-cos(2π / (2n + 1))`. -/
theorem inf'_chebyshevU_sub_roots {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn)
        (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * Real.cos ((k : ℝ) * Real.pi / (2 * (n : ℝ) + 1))) =
      -Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1)) := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · have h1 : (1 : ℕ) ∈ Finset.Icc 1 1 := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
      refine (Finset.inf'_le _ h1).trans_eq ?_
      have harg : (2 * Real.pi / (2 * ((1 : ℕ) : ℝ) + 1)) =
          Real.pi - (((1 : ℕ) : ℝ) * Real.pi / (2 * ((1 : ℕ) : ℝ) + 1)) := by
        push_cast
        ring
      rw [harg, Real.cos_pi_sub]
      norm_num
    · have h2 : (2 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hn2⟩
      refine (Finset.inf'_le _ h2).trans_eq ?_
      norm_num
  · rw [Finset.le_inf'_iff]
    intro k hk
    exact (chebyshevUSub_root_bounds hk).1

/-- Maximum of the zeros `(-1)^{k+1} cos(k π / (2n + 1))` over `1 ≤ k ≤ n`: for every `1 ≤ n`, the
maximum equals `cos(π / (2n + 1))`. -/
theorem sup'_chebyshevU_sub_roots {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * Real.cos ((k : ℝ) * Real.pi / (2 * (n : ℝ) + 1))) =
      Real.cos (Real.pi / (2 * (n : ℝ) + 1)) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro k hk
    exact (chebyshevUSub_root_bounds hk).2
  · have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    refine (le_trans ?_ (Finset.le_sup'
      (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * Real.cos ((k : ℝ) * Real.pi / (2 * (n : ℝ) + 1))) h1))
    norm_num

/-- For `1 ≤ n`, the corner-perturbed upper Jordan block `perturbedJordanBlock n α` is dissipative
if and only if `α ≤ -cos(2π / (2n + 1))`. -/
theorem isDissipative_perturbedJordanBlock_iff {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    (perturbedJordanBlock n α).IsDissipative ↔
      α ≤ -Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1)) := by
  refine isDissipative_iff_le_of_shifted_hermitian (perturbedJordanBlock n)
    (transpose_add_perturbedJordanBlock_sub_smul_one n) ?_ ?_ α
  · rw [det_transpose_add_perturbedJordanBlock hn, ← Polynomial.eval_sub,
      eval_chebyshevU_sub_eq_zero_iff hn]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_⟩
      have harg : (2 * Real.pi / (2 * ((1 : ℕ) : ℝ) + 1)) =
          Real.pi - (((1 : ℕ) : ℝ) * Real.pi / (2 * ((1 : ℕ) : ℝ) + 1)) := by
        push_cast
        ring
      rw [harg, Real.cos_pi_sub]
      norm_num
    · refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, hn2⟩, ?_⟩
      norm_num
  · intro y hy
    rw [det_transpose_add_perturbedJordanBlock hn, ← Polynomial.eval_sub,
      eval_chebyshevU_sub_eq_zero_iff hn] at hy
    rcases hy with ⟨k, hk, rfl⟩
    exact (chebyshevUSub_root_bounds hk).1

/-- For `1 ≤ n`, the negated corner-perturbed upper Jordan block `-perturbedJordanBlock n α` is
dissipative if and only if `cos(π / (2n + 1)) ≤ α`. -/
theorem isDissipative_neg_perturbedJordanBlock_iff {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    (-perturbedJordanBlock n α).IsDissipative ↔
      Real.cos (Real.pi / (2 * (n : ℝ) + 1)) ≤ α := by
  refine isDissipative_neg_iff_ge_of_shifted_hermitian (perturbedJordanBlock n)
    (transpose_add_perturbedJordanBlock_sub_smul_one n) ?_ ?_ α
  · rw [det_transpose_add_perturbedJordanBlock hn, ← Polynomial.eval_sub,
      eval_chebyshevU_sub_eq_zero_iff hn]
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩
    norm_num
  · intro y hy
    rw [det_transpose_add_perturbedJordanBlock hn, ← Polynomial.eval_sub,
      eval_chebyshevU_sub_eq_zero_iff hn] at hy
    rcases hy with ⟨k, hk, rfl⟩
    exact (chebyshevUSub_root_bounds hk).2

/-! ### 5. Classical Fan-Taussky-Todd Inequalities and Converse Inequalities -/

private theorem sum_Icc_eq_sum_fin (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k : Fin n, f (k.1 + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = Insert.insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

private theorem sum_Icc_sq_sub_one_boundary {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (ha₀ : a 0 = 0) :
    ∑ k ∈ Finset.Icc 1 n, (a k - a (k - 1)) ^ 2 =
      2 * (∑ k : Fin n, (a (k.1 + 1)) ^ 2) - (a n) ^ 2 -
        2 * ∑ k : Fin (n - 1), a (k.1 + 2) * a (k.1 + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) with ⟨m, rfl⟩
  clear hn
  induction m with
  | zero =>
    have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_singleton, Fin.sum_univ_one]
    have hempty : (∑ k : Fin 0, a (k.1 + 2) * a (k.1 + 1)) = 0 := by simp
    rw [hempty]
    simp only [Fin.val_zero, zero_add, Nat.sub_self, ha₀, sub_zero]
    ring
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 2) = Insert.insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    change (a (m + 2) - a (m + 2 - 1)) ^ 2 +
        (2 * (∑ k : Fin (m + 1), (a (k.1 + 1)) ^ 2) - (a (m + 1)) ^ 2 -
          2 * ∑ k : Fin m, a (k.1 + 2) * a (k.1 + 1)) =
      2 * (∑ k : Fin (m + 2), (a (k.1 + 1)) ^ 2) - (a (m + 2)) ^ 2 -
        2 * ∑ k : Fin (m + 1), a (k.1 + 2) * a (k.1 + 1)
    have hsq :
        (∑ k : Fin (m + 2), (a (k.1 + 1)) ^ 2) =
          (∑ k : Fin (m + 1), (a (k.1 + 1)) ^ 2) + (a (m + 2)) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last]
    have hprod :
        (∑ k : Fin (m + 1), a (k.1 + 2) * a (k.1 + 1)) =
          (∑ k : Fin m, a (k.1 + 2) * a (k.1 + 1)) + a (m + 2) * a (m + 1) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last]
    rw [hsq, hprod, show m + 2 - 1 = m + 1 by omega]
    ring

private theorem sum_Icc_sq_sub_boundary {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha₀ : a 0 = 0) (haₙ : a (n + 1) = 0) :
    ∑ k ∈ Finset.Icc 1 (n + 1), (a k - a (k - 1)) ^ 2 =
      2 * (∑ k : Fin n, (a (k.1 + 1)) ^ 2) -
        2 * ∑ k : Fin (n - 1), a (k.1 + 2) * a (k.1 + 1) := by
  have hIcc : Finset.Icc 1 (n + 1) = Insert.insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), sum_Icc_sq_sub_one_boundary hn a ha₀, haₙ,
    Nat.add_sub_cancel]
  ring

private theorem altVec_sum_sq (n : ℕ) (a : ℕ → ℝ) :
    (∑ k : Fin n, ((-1 : ℝ) ^ k.1 * a (k.1 + 1)) ^ 2) = ∑ k : Fin n, (a (k.1 + 1)) ^ 2 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

private theorem altVec_sum_prod (n : ℕ) (a : ℕ → ℝ) :
    (∑ k : Fin (n - 1),
        ((-1 : ℝ) ^ (k.1 + 1) * a (k.1 + 2)) * ((-1 : ℝ) ^ k.1 * a (k.1 + 1))) =
      -∑ k : Fin (n - 1), a (k.1 + 2) * a (k.1 + 1) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : (-1 : ℝ) ^ (k.1 + 1) * (-1 : ℝ) ^ k.1 = -1 := by
    rw [← pow_add, show k.1 + 1 + k.1 = 2 * k.1 + 1 by omega, pow_add, pow_mul]
    norm_num
  calc
    ((-1 : ℝ) ^ (k.1 + 1) * a (k.1 + 2)) * ((-1 : ℝ) ^ k.1 * a (k.1 + 1))
      = ((-1 : ℝ) ^ (k.1 + 1) * (-1 : ℝ) ^ k.1) * (a (k.1 + 2) * a (k.1 + 1)) := by ring
    _ = -(a (k.1 + 2) * a (k.1 + 1)) := by rw [hpow]; ring

/-- The first Fan-Taussky-Todd inequality: for every `n : ℕ` and `a : ℕ → ℝ` with `a 0 = 0` and
`a (n + 1) = 0`,
`2 (1 - cos(π / (n + 1))) ∑_{k=1}^n a_k^2 ≤ ∑_{k=1}^{n+1} (a_k - a_{k-1})^2`. -/
theorem fan_taussky_todd_first (n : ℕ) (a : ℕ → ℝ) (ha₀ : a 0 = 0) (haₙ : a (n + 1) = 0) :
    2 * (1 - Real.cos (Real.pi / ((n : ℝ) + 1))) * (∑ k ∈ Finset.Icc 1 n, (a k) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 (n + 1), (a k - a (k - 1)) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha₀, haₙ]
  · let α : ℝ := -Real.cos (Real.pi / ((n : ℝ) + 1))
    have hdiss : (Matrix.upperJordanBlock n α).IsDissipative :=
      (isDissipative_upperJordanBlock_iff hn α).mpr le_rfl
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k : Fin n ↦ a (k.1 + 1))
    have hquad := isDissipative_iff_inner_left.mp hdiss v
    rw [inner_upperJordanBlock_toEuclideanLin] at hquad
    have hv_sq : (∑ k : Fin n, (v k) ^ 2) = ∑ k : Fin n, (a (k.1 + 1)) ^ 2 := rfl
    have hv_prod :
        (∑ k : Fin (n - 1),
            v ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ * v ⟨k.1, Nat.lt_of_lt_pred k.2⟩) =
          ∑ k : Fin (n - 1), a (k.1 + 2) * a (k.1 + 1) :=
      Finset.sum_congr rfl fun k _ ↦ rfl
    rw [hv_sq, hv_prod] at hquad
    rw [sum_Icc_eq_sum_fin n (fun k ↦ (a k) ^ 2), sum_Icc_sq_sub_boundary hn a ha₀ haₙ]
    dsimp [α] at hquad
    linarith

/-- The second Fan-Taussky-Todd inequality: for every `n : ℕ` and `a : ℕ → ℝ` with `a 0 = 0`,
`2 (1 - cos(π / (2n + 1))) ∑_{k=1}^n a_k^2 ≤ ∑_{k=1}^n (a_k - a_{k-1})^2`. -/
theorem fan_taussky_todd_second (n : ℕ) (a : ℕ → ℝ) (ha₀ : a 0 = 0) :
    2 * (1 - Real.cos (Real.pi / (2 * (n : ℝ) + 1))) * (∑ k ∈ Finset.Icc 1 n, (a k) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 n, (a k - a (k - 1)) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let α : ℝ := Real.cos (Real.pi / (2 * (n : ℝ) + 1))
    have hdiss : (-perturbedJordanBlock n α).IsDissipative :=
      (isDissipative_neg_perturbedJordanBlock_iff hn α).mpr le_rfl
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k : Fin n ↦ (-1 : ℝ) ^ k.1 * a (k.1 + 1))
    have hquad := isDissipative_iff_inner_left.mp hdiss v
    rw [map_neg, LinearMap.neg_apply, inner_neg_left, neg_nonpos,
      inner_perturbedJordanBlock_toEuclideanLin hn] at hquad
    have hv_sq : (∑ k : Fin n, (v k) ^ 2) = ∑ k : Fin n, (a (k.1 + 1)) ^ 2 := altVec_sum_sq n a
    have hv_last : (v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ^ 2 = (a n) ^ 2 := by
      change ((-1 : ℝ) ^ (n - 1) * a (n - 1 + 1)) ^ 2 = (a n) ^ 2
      rw [Nat.sub_add_cancel hn, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
      norm_num
    have hv_prod :
        (∑ k : Fin (n - 1),
            v ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ * v ⟨k.1, Nat.lt_of_lt_pred k.2⟩) =
          -∑ k : Fin (n - 1), a (k.1 + 2) * a (k.1 + 1) := altVec_sum_prod n a
    rw [hv_sq, hv_last, hv_prod] at hquad
    rw [sum_Icc_eq_sum_fin n (fun k ↦ (a k) ^ 2), sum_Icc_sq_sub_one_boundary hn a ha₀]
    dsimp [α] at hquad
    linarith

/-- First Milovanović-Milovanović converse inequality: for every `n : ℕ` and `a : ℕ → ℝ` with
`a 0 = 0` and `a (n + 1) = 0`,
`∑_{k=1}^{n+1} (a_k - a_{k-1})^2 ≤ 2 (1 + cos(π / (n + 1))) ∑_{k=1}^n a_k^2`. -/
theorem milovanovic_converse_first (n : ℕ) (a : ℕ → ℝ) (ha₀ : a 0 = 0) (haₙ : a (n + 1) = 0) :
    ∑ k ∈ Finset.Icc 1 (n + 1), (a k - a (k - 1)) ^ 2 ≤
      2 * (1 + Real.cos (Real.pi / ((n : ℝ) + 1))) * (∑ k ∈ Finset.Icc 1 n, (a k) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha₀, haₙ]
  · let α : ℝ := -Real.cos (Real.pi / ((n : ℝ) + 1))
    have hdiss : (Matrix.upperJordanBlock n α).IsDissipative :=
      (isDissipative_upperJordanBlock_iff hn α).mpr le_rfl
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k : Fin n ↦ (-1 : ℝ) ^ k.1 * a (k.1 + 1))
    have hquad := isDissipative_iff_inner_left.mp hdiss v
    rw [inner_upperJordanBlock_toEuclideanLin] at hquad
    have hv_sq : (∑ k : Fin n, (v k) ^ 2) = ∑ k : Fin n, (a (k.1 + 1)) ^ 2 := altVec_sum_sq n a
    have hv_prod :
        (∑ k : Fin (n - 1),
            v ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ * v ⟨k.1, Nat.lt_of_lt_pred k.2⟩) =
          -∑ k : Fin (n - 1), a (k.1 + 2) * a (k.1 + 1) := altVec_sum_prod n a
    rw [hv_sq, hv_prod] at hquad
    rw [sum_Icc_eq_sum_fin n (fun k ↦ (a k) ^ 2), sum_Icc_sq_sub_boundary hn a ha₀ haₙ]
    dsimp [α] at hquad
    linarith

/-- Repaired second Milovanović-Milovanović converse inequality: for every `n : ℕ` and `a : ℕ → ℝ`
with `a 0 = 0`,
`∑_{k=1}^n (a_k - a_{k-1})^2 ≤ 2 (1 + cos(2π / (2n + 1))) ∑_{k=1}^n a_k^2`. -/
theorem milovanovic_converse_second_repaired (n : ℕ) (a : ℕ → ℝ) (ha₀ : a 0 = 0) :
    ∑ k ∈ Finset.Icc 1 n, (a k - a (k - 1)) ^ 2 ≤
      2 * (1 + Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) *
        (∑ k ∈ Finset.Icc 1 n, (a k) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let α : ℝ := -Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))
    have hdiss : (perturbedJordanBlock n α).IsDissipative :=
      (isDissipative_perturbedJordanBlock_iff hn α).mpr le_rfl
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k : Fin n ↦ (-1 : ℝ) ^ k.1 * a (k.1 + 1))
    have hquad := isDissipative_iff_inner_left.mp hdiss v
    rw [inner_perturbedJordanBlock_toEuclideanLin hn] at hquad
    have hv_sq : (∑ k : Fin n, (v k) ^ 2) = ∑ k : Fin n, (a (k.1 + 1)) ^ 2 := altVec_sum_sq n a
    have hv_last : (v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ^ 2 = (a n) ^ 2 := by
      change ((-1 : ℝ) ^ (n - 1) * a (n - 1 + 1)) ^ 2 = (a n) ^ 2
      rw [Nat.sub_add_cancel hn, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
      norm_num
    have hv_prod :
        (∑ k : Fin (n - 1),
            v ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ * v ⟨k.1, Nat.lt_of_lt_pred k.2⟩) =
          -∑ k : Fin (n - 1), a (k.1 + 2) * a (k.1 + 1) := altVec_sum_prod n a
    rw [hv_sq, hv_last, hv_prod] at hquad
    rw [sum_Icc_eq_sum_fin n (fun k ↦ (a k) ^ 2), sum_Icc_sq_sub_one_boundary hn a ha₀]
    dsimp [α] at hquad
    linarith

private def zeroExtendFin {n : ℕ} (v : Fin n → ℝ) (j : ℕ) : ℝ :=
  if _ : 0 < j then
    if h1 : j - 1 < n then v ⟨j - 1, h1⟩ else 0
  else 0

private theorem zeroExtendFin_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, (zeroExtendFin v k) ^ 2 = ∑ k : Fin n, (v k) ^ 2 := by
  rw [sum_Icc_eq_sum_fin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [zeroExtendFin, k.2]

private theorem zeroExtendFin_sum_diff_succ {n : ℕ} (v : Fin n → ℝ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), (zeroExtendFin v k - zeroExtendFin v (k - 1)) ^ 2 =
      ∑ k : Fin (n + 1),
        ((if h1 : k.1 < n then v ⟨k.1, h1⟩ else 0) -
          (if _ : 0 < k.1 then
            if h2 : k.1 - 1 < n then v ⟨k.1 - 1, h2⟩ else 0
          else 0)) ^ 2 := by
  rw [sum_Icc_eq_sum_fin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [zeroExtendFin]

private theorem zeroExtendFin_sum_diff {n : ℕ} (v : Fin n → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, (zeroExtendFin v k - zeroExtendFin v (k - 1)) ^ 2 =
      ∑ k : Fin n, (v k - if _ : 0 < k.1 then v ⟨k.1 - 1, by omega⟩ else 0) ^ 2 := by
  rw [sum_Icc_eq_sum_fin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk0 : 0 < k.1
  · have hklt : k.1 - 1 < n := by have := k.2; omega
    simp [zeroExtendFin, k.2, hk0, hklt]
  · simp [zeroExtendFin, k.2, hk0]

/-- Unconstrained `Fin n → ℝ` form of the first Fan-Taussky-Todd inequality via zero-extended
boundary values `k = 0` and `k = n`. -/
theorem fan_taussky_todd_first_fin (n : ℕ) (v : Fin n → ℝ) :
    2 * (1 - Real.cos (Real.pi / ((n : ℝ) + 1))) * (∑ k : Fin n, (v k) ^ 2) ≤
      ∑ k : Fin (n + 1),
        ((if h1 : k.1 < n then v ⟨k.1, h1⟩ else 0) -
          (if _ : 0 < k.1 then
            if h2 : k.1 - 1 < n then v ⟨k.1 - 1, h2⟩ else 0
          else 0)) ^ 2 := by
  simpa only [zeroExtendFin_sum_sq, zeroExtendFin_sum_diff_succ] using
    fan_taussky_todd_first n (zeroExtendFin v) (by simp [zeroExtendFin]) (by simp [zeroExtendFin])

/-- Unconstrained `Fin n → ℝ` form of the second Fan-Taussky-Todd inequality via zero-extended left
boundary value. -/
theorem fan_taussky_todd_second_fin (n : ℕ) (v : Fin n → ℝ) :
    2 * (1 - Real.cos (Real.pi / (2 * (n : ℝ) + 1))) * (∑ k : Fin n, (v k) ^ 2) ≤
      ∑ k : Fin n,
        (v k - if _ : 0 < k.1 then v ⟨k.1 - 1, by omega⟩ else 0) ^ 2 := by
  simpa only [zeroExtendFin_sum_sq, zeroExtendFin_sum_diff] using
    fan_taussky_todd_second n (zeroExtendFin v) (by simp [zeroExtendFin])

/-- Unconstrained `Fin n → ℝ` form of the first Milovanović-Milovanović converse inequality. -/
theorem milovanovic_converse_first_fin (n : ℕ) (v : Fin n → ℝ) :
    ∑ k : Fin (n + 1),
        ((if h1 : k.1 < n then v ⟨k.1, h1⟩ else 0) -
          (if _ : 0 < k.1 then
            if h2 : k.1 - 1 < n then v ⟨k.1 - 1, h2⟩ else 0
          else 0)) ^ 2 ≤
      2 * (1 + Real.cos (Real.pi / ((n : ℝ) + 1))) * (∑ k : Fin n, (v k) ^ 2) := by
  simpa only [zeroExtendFin_sum_sq, zeroExtendFin_sum_diff_succ] using
    milovanovic_converse_first n (zeroExtendFin v)
      (by simp [zeroExtendFin]) (by simp [zeroExtendFin])

/-- Unconstrained `Fin n → ℝ` form of the repaired second Milovanović-Milovanović converse
inequality. -/
theorem milovanovic_converse_second_repaired_fin (n : ℕ) (v : Fin n → ℝ) :
    ∑ k : Fin n,
        (v k - if _ : 0 < k.1 then v ⟨k.1 - 1, by omega⟩ else 0) ^ 2 ≤
      2 * (1 + Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) * (∑ k : Fin n, (v k) ^ 2) := by
  simpa only [zeroExtendFin_sum_sq, zeroExtendFin_sum_diff] using
    milovanovic_converse_second_repaired n (zeroExtendFin v) (by simp [zeroExtendFin])

/-- Counterexample to the literal printed sign `2 (1 - cos(2π / (2n + 1)))` in the second converse
inequality: at `n = 3` and `(a_0, a_1, a_2, a_3) = (0, -1, 1, -1)`, the left-hand side equals `9`
while `2 (1 - cos(2π / 7)) (a_1^2 + a_2^2 + a_3^2) = 6 (1 - cos(2π / 7)) < 6` since
`cos(2π / 7) > 0`. -/
theorem not_forall_milovanovic_converse_second_printed :
    ∃ (n : ℕ) (a : ℕ → ℝ), 1 ≤ n ∧ a 0 = 0 ∧
      2 * (1 - Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) *
          (∑ k ∈ Finset.Icc 1 n, (a k) ^ 2) <
        ∑ k ∈ Finset.Icc 1 n, (a k - a (k - 1)) ^ 2 := by
  refine ⟨3, fun k ↦ if k = 0 then 0 else (-1 : ℝ) ^ k, by decide, by simp, ?_⟩
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc]
  have hsq :
      (∑ k ∈ ({1, 2, 3} : Finset ℕ), (if k = 0 then (0 : ℝ) else (-1 : ℝ) ^ k) ^ 2) = 3 := by
    norm_num
  have hdiff :
      (∑ k ∈ ({1, 2, 3} : Finset ℕ),
          ((if k = 0 then (0 : ℝ) else (-1 : ℝ) ^ k) -
            (if k - 1 = 0 then (0 : ℝ) else (-1 : ℝ) ^ (k - 1))) ^ 2) = 9 := by
    norm_num
  rw [hsq, hdiff]
  have hcos_pos : 0 < Real.cos (2 * Real.pi / (2 * ((3 : ℕ) : ℝ) + 1)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos]
    · push_cast
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
      linarith [Real.pi_pos]
  linarith

end Papers.arxiv_2305_14015
