module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.SparseEntropic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Data.Matrix.EntropicTransport

/-!
# Single- and Multi-Block Transport Polytopes and Frobenius Geometry

Single- and multi-block transport polytopes, outer-product couplings, Frobenius inner product and
norm on matrices and block matrices, and the canonical inner-product-preserving linear equivalence
with finite-dimensional Euclidean space.

## Main declarations

* `transportPolytope`, `outerProd`, `sparseTransportPolytope_univ_eq`, `convex_transportPolytope`,
  `isCompact_transportPolytope`, `nonempty_transportPolytope`: single-block transport polytope
  (`Matrix.transportPolytope`) and outer-product coupling (`Matrix.vecMulVec`).
* `matInner`, `matNorm`, `matInner_eq_frobenius_inner`, `matNorm_eq_frobenius_norm`,
  `abs_matInner_le_matNorm_mul`, `matNorm_add_le`, `matNorm_mul_le`: Frobenius inner product and
  norm wrappers bridged directly to `TauCeti.Analysis.Matrix.Frobenius` (`Matrix.Norms.Frobenius`).
* `BlockMatrix`, `multiTransportPolytope`, `blockInner`, `blockNorm`, `BlockEuclidean`,
  `blockEquivEuclidean`: multi-block product carrier, feasible polytope, and Euclidean equivalence.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):

* Section 1 (inline transport polytope, line 214, and `\label{eqn:multi-block OTP}`):
  `transportPolytope`, `outerProd`, `BlockMatrix`, `multiTransportPolytope`, `matInner`, `matNorm`,
  `blockInner`, `blockNorm`, `blockEquivEuclidean`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2306_16763

/-! ### Transport polytopes and outer product -/

section TransportPolytope

variable {m n : ℕ}

/-- The transport polytope `U(a, b)` of nonnegative `m × n` real matrices with row sums `a` and
column sums `b` (`Matrix.transportPolytope a b`). -/
abbrev transportPolytope (a : Fin m → ℝ) (b : Fin n → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  Matrix.transportPolytope a b

theorem transportPolytope_def (a : Fin m → ℝ) (b : Fin n → ℝ) :
    transportPolytope a b = Matrix.transportPolytope a b := rfl

/-- Full-support `Matrix.sparseTransportPolytope Finset.univ a b` coincides with
`Matrix.transportPolytope a b`. -/
@[scoped simp]
theorem sparseTransportPolytope_univ_eq (a : Fin m → ℝ) (b : Fin n → ℝ) :
    Matrix.sparseTransportPolytope Finset.univ a b = Matrix.transportPolytope a b := by
  ext T
  simp [Matrix.mem_sparseTransportPolytope_iff, Matrix.mem_transportPolytope]

/-- Membership characterization for `transportPolytope`. -/
theorem mem_transportPolytope_iff {a : Fin m → ℝ} {b : Fin n → ℝ}
    {T : Matrix (Fin m) (Fin n) ℝ} :
    T ∈ transportPolytope a b ↔ (∀ j k, 0 ≤ T j k) ∧ Matrix.HasMarginals T a b :=
  Matrix.mem_transportPolytope

/-- Membership in `transportPolytope` is equivalent to membership in the full-support sparse
transport polytope. -/
theorem mem_transportPolytope_iff_mem_sparse {a : Fin m → ℝ} {b : Fin n → ℝ}
    {T : Matrix (Fin m) (Fin n) ℝ} :
    T ∈ transportPolytope a b ↔ T ∈ Matrix.sparseTransportPolytope Finset.univ a b := by
  rw [sparseTransportPolytope_univ_eq]

/-- Every sparse transport polytope is a subset of the full transport polytope. -/
theorem sparseTransportPolytope_subset_transportPolytope (S : Finset (Fin m × Fin n))
    (a : Fin m → ℝ) (b : Fin n → ℝ) :
    Matrix.sparseTransportPolytope S a b ⊆ transportPolytope a b := by
  rw [transportPolytope_def, ← sparseTransportPolytope_univ_eq]
  exact Matrix.sparseTransportPolytope_mono (Finset.subset_univ S) a b

/-- The transport polytope `transportPolytope a b` is convex. -/
theorem convex_transportPolytope (a : Fin m → ℝ) (b : Fin n → ℝ) :
    Convex ℝ (transportPolytope a b) := by
  rw [transportPolytope_def, ← sparseTransportPolytope_univ_eq]
  exact Matrix.convex_sparseTransportPolytope Finset.univ a b

/-- The transport polytope `transportPolytope a b` is compact. -/
theorem isCompact_transportPolytope (a : Fin m → ℝ) (b : Fin n → ℝ) :
    IsCompact (transportPolytope a b) := by
  rw [transportPolytope_def, ← sparseTransportPolytope_univ_eq]
  exact Matrix.isCompact_sparseTransportPolytope Finset.univ a b

/-- The transport polytope `transportPolytope a b` is closed. -/
theorem isClosed_transportPolytope (a : Fin m → ℝ) (b : Fin n → ℝ) :
    IsClosed (transportPolytope a b) := by
  rw [transportPolytope_def, ← sparseTransportPolytope_univ_eq]
  exact Matrix.isClosed_sparseTransportPolytope Finset.univ a b

/-- Outer product matrix `(outerProd a b) j k = a j * b k` (`Matrix.vecMulVec a b`). -/
abbrev outerProd (a : Fin m → ℝ) (b : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.vecMulVec a b

theorem outerProd_def (a : Fin m → ℝ) (b : Fin n → ℝ) :
    outerProd a b = Matrix.vecMulVec a b := rfl

@[scoped simp]
theorem outerProd_apply (a : Fin m → ℝ) (b : Fin n → ℝ) (j : Fin m) (k : Fin n) :
    outerProd a b j k = a j * b k := rfl

/-- For nonnegative unit-mass marginals `a` and `b`, the outer product `a bᵀ` lies in
`transportPolytope a b`. -/
theorem outerProd_mem_transportPolytope {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ k, 0 ≤ b k) (ha1 : ∑ j, a j = 1) (hb1 : ∑ k, b k = 1) :
    outerProd a b ∈ transportPolytope a b := by
  refine Matrix.mem_transportPolytope.2 ⟨fun j k ↦ mul_nonneg (ha j) (hb k),
    (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ ?_, fun k ↦ ?_⟩⟩
  · simp [← Finset.mul_sum, hb1]
  · simp [← Finset.sum_mul, ha1]

/-- For nonnegative unit-mass marginals `a` and `b`, `transportPolytope a b` is nonempty. -/
theorem nonempty_transportPolytope {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ k, 0 ≤ b k) (ha1 : ∑ j, a j = 1) (hb1 : ∑ k, b k = 1) :
    (transportPolytope a b).Nonempty :=
  ⟨outerProd a b, outerProd_mem_transportPolytope ha hb ha1 hb1⟩

end TransportPolytope

/-! ### Frobenius inner product and norm -/

section FrobeniusGeometry

open scoped Matrix.Norms.Frobenius

variable {m n : ℕ}

/-- Frobenius inner product `∑ j, ∑ k, A j k * B j k` on real matrices, equal to `⟪A, B⟫_ℝ` under
`Matrix.Norms.Frobenius` (`matInner_eq_frobenius_inner`) while remaining computable and avoiding
instance diamonds in modules opening `Matrix.Norms.L2Operator`. -/
def matInner (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j, ∑ k, A j k * B j k

/-- `matInner` equals the canonical `Matrix.Norms.Frobenius` inner product `⟪A, B⟫_ℝ`. -/
theorem matInner_eq_frobenius_inner (A B : Matrix (Fin m) (Fin n) ℝ) :
    matInner A B = ⟪A, B⟫_ℝ :=
  (Matrix.frobenius_real_inner_eq_sum_mul A B).symm

theorem matInner_def (A B : Matrix (Fin m) (Fin n) ℝ) :
    matInner A B = ∑ j, ∑ k, A j k * B j k := rfl

@[simp, grind =]
theorem matInner_zero_left (B : Matrix (Fin m) (Fin n) ℝ) : matInner 0 B = 0 := by
  rw [matInner_eq_frobenius_inner, inner_zero_left]

@[simp, grind =]
theorem matInner_zero_right (A : Matrix (Fin m) (Fin n) ℝ) : matInner A 0 = 0 := by
  rw [matInner_eq_frobenius_inner, inner_zero_right]

/-- Symmetry of the Frobenius inner product. -/
theorem matInner_comm (A B : Matrix (Fin m) (Fin n) ℝ) : matInner A B = matInner B A := by
  rw [matInner_eq_frobenius_inner, matInner_eq_frobenius_inner, real_inner_comm]

/-- Left additivity of `matInner`. -/
theorem matInner_add_left (A B C : Matrix (Fin m) (Fin n) ℝ) :
    matInner (A + B) C = matInner A C + matInner B C := by
  simp only [matInner_eq_frobenius_inner, inner_add_left]

/-- Right additivity of `matInner`. -/
theorem matInner_add_right (A B C : Matrix (Fin m) (Fin n) ℝ) :
    matInner A (B + C) = matInner A B + matInner A C := by
  simp only [matInner_eq_frobenius_inner, inner_add_right]

/-- Left subtraction linearity of `matInner`. -/
theorem matInner_sub_left (A B C : Matrix (Fin m) (Fin n) ℝ) :
    matInner (A - B) C = matInner A C - matInner B C := by
  simp only [matInner_eq_frobenius_inner, inner_sub_left]

/-- Right subtraction linearity of `matInner`. -/
theorem matInner_sub_right (A B C : Matrix (Fin m) (Fin n) ℝ) :
    matInner A (B - C) = matInner A B - matInner A C := by
  simp only [matInner_eq_frobenius_inner, inner_sub_right]

/-- Left negation of `matInner`. -/
theorem matInner_neg_left (A B : Matrix (Fin m) (Fin n) ℝ) :
    matInner (-A) B = -matInner A B := by
  simp only [matInner_eq_frobenius_inner, inner_neg_left]

/-- Right negation of `matInner`. -/
theorem matInner_neg_right (A B : Matrix (Fin m) (Fin n) ℝ) :
    matInner A (-B) = -matInner A B := by
  simp only [matInner_eq_frobenius_inner, inner_neg_right]

/-- Left scalar linearity of `matInner`. -/
theorem matInner_smul_left (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    matInner (c • A) B = c * matInner A B := by
  simp only [matInner_eq_frobenius_inner, Matrix.frobenius_inner_smul_left, conj_trivial]

/-- Right scalar linearity of `matInner`. -/
theorem matInner_smul_right (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    matInner A (c • B) = c * matInner A B := by
  rw [matInner_comm, matInner_smul_left, matInner_comm]

/-- Nonnegativity of `matInner A A`. -/
theorem matInner_self_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matInner A A := by
  rw [matInner_eq_frobenius_inner]
  exact real_inner_self_nonneg

/-- Continuity of `T ↦ matInner W T` on `Matrix (Fin m) (Fin n) ℝ`. -/
theorem continuous_matInner_right (W : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun T : Matrix (Fin m) (Fin n) ℝ ↦ matInner W T) := by
  change Continuous fun T : Matrix (Fin m) (Fin n) ℝ ↦ ∑ j, ∑ k, W j k * T j k
  fun_prop

/-- Frobenius norm `‖A‖` on real matrices (`Matrix.frobeniusNormedAddCommGroup`, exposed as a named
wrapper alongside `Matrix.Norms.L2Operator`). -/
noncomputable def matNorm (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖A‖

/-- `matNorm` coincides definitionally with the `Matrix.Norms.Frobenius` norm. -/
theorem matNorm_eq_frobenius_norm (A : Matrix (Fin m) (Fin n) ℝ) :
    matNorm A = ‖A‖ := rfl

theorem matNorm_def (A : Matrix (Fin m) (Fin n) ℝ) :
    matNorm A = Real.sqrt (∑ j, ∑ k, (A j k) ^ 2) := by
  rw [matNorm_eq_frobenius_norm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [sq_abs]

@[simp, grind =]
theorem matNorm_zero : matNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 :=
  norm_zero

/-- Nonnegativity of `matNorm`. -/
theorem matNorm_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matNorm A :=
  norm_nonneg A

/-- Square of the Frobenius norm equals the sum of squared entries. -/
theorem matNorm_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    (matNorm A) ^ 2 = ∑ j, ∑ k, (A j k) ^ 2 := by
  rw [matNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Self Frobenius inner product equals the squared Frobenius norm. -/
theorem matInner_self_eq_matNorm_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    matInner A A = (matNorm A) ^ 2 := by
  rw [matInner_eq_frobenius_inner, matNorm_eq_frobenius_norm]
  exact real_inner_self_eq_norm_sq A

/-- `matNorm A = 0` iff `A = 0`. -/
theorem matNorm_eq_zero {A : Matrix (Fin m) (Fin n) ℝ} : matNorm A = 0 ↔ A = 0 :=
  norm_eq_zero

/-- Negation invariance of `matNorm`. -/
theorem matNorm_neg (A : Matrix (Fin m) (Fin n) ℝ) : matNorm (-A) = matNorm A :=
  norm_neg A

/-- Symmetry of Frobenius distance `matNorm (A - B) = matNorm (B - A)`. -/
theorem matNorm_sub_comm (A B : Matrix (Fin m) (Fin n) ℝ) :
    matNorm (A - B) = matNorm (B - A) :=
  norm_sub_rev A B

/-- Positive homogeneity of `matNorm`. -/
theorem matNorm_smul (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    matNorm (c • A) = |c| * matNorm A := by
  simpa [matNorm_eq_frobenius_norm, Real.norm_eq_abs] using norm_smul c A

/-- Cauchy–Schwarz inequality for the Frobenius inner product and norm. -/
theorem abs_matInner_le_matNorm_mul (A B : Matrix (Fin m) (Fin n) ℝ) :
    |matInner A B| ≤ matNorm A * matNorm B := by
  rw [matInner_eq_frobenius_inner, matNorm_eq_frobenius_norm, matNorm_eq_frobenius_norm]
  exact abs_real_inner_le_norm A B

/-- One-sided Cauchy–Schwarz inequality for the Frobenius inner product. -/
theorem matInner_le_matNorm_mul (A B : Matrix (Fin m) (Fin n) ℝ) :
    matInner A B ≤ matNorm A * matNorm B := by
  rw [matInner_eq_frobenius_inner, matNorm_eq_frobenius_norm, matNorm_eq_frobenius_norm]
  exact real_inner_le_norm A B

/-- Triangle inequality for the Frobenius norm. -/
theorem matNorm_add_le (A B : Matrix (Fin m) (Fin n) ℝ) :
    matNorm (A + B) ≤ matNorm A + matNorm B :=
  norm_add_le A B

/-- Triangle inequality for matrix subtraction in the Frobenius norm. -/
theorem matNorm_sub_le (A B : Matrix (Fin m) (Fin n) ℝ) :
    matNorm (A - B) ≤ matNorm A + matNorm B :=
  norm_sub_le A B

/-- Transpose invariance of the Frobenius norm. -/
theorem matNorm_transpose (A : Matrix (Fin m) (Fin n) ℝ) : matNorm Aᵀ = matNorm A :=
  Matrix.frobenius_norm_transpose A

/-- Submultiplicativity of the Frobenius norm: `matNorm (A * B) ≤ matNorm A * matNorm B`. -/
theorem matNorm_mul_le {p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    matNorm (A * B) ≤ matNorm A * matNorm B :=
  Matrix.frobenius_norm_mul A B

end FrobeniusGeometry

/-! ### Multi-block matrices and canonical Euclidean space equivalence -/

section MultiBlock

variable {N : ℕ} {m n : Fin N → ℕ}

/-- Multi-block real matrix carrier `∏_{i : Fin N} ℝ^{m i × n i}`. -/
abbrev BlockMatrix {N : ℕ} (m n : Fin N → ℕ) :=
  ∀ i : Fin N, Matrix (Fin (m i)) (Fin (n i)) ℝ

/-- Multi-block transport polytope `∏_{i : Fin N} U(a i, b i)`. -/
def multiTransportPolytope (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) :
    Set (BlockMatrix m n) :=
  {X | ∀ i, X i ∈ transportPolytope (a i) (b i)}

theorem multiTransportPolytope_def (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) :
    multiTransportPolytope a b = {X | ∀ i, X i ∈ transportPolytope (a i) (b i)} := rfl

@[simp, grind =]
theorem mem_multiTransportPolytope_iff {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {X : BlockMatrix m n} :
    X ∈ multiTransportPolytope a b ↔ ∀ i, X i ∈ transportPolytope (a i) (b i) := Iff.rfl

/-- The multi-block transport polytope is convex. -/
theorem convex_multiTransportPolytope (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) :
    Convex ℝ (multiTransportPolytope a b) := by
  intro X hX Y hY s t hs ht hst i
  exact convex_transportPolytope (a i) (b i) (hX i) (hY i) hs ht hst

/-- The multi-block transport polytope is compact. -/
theorem isCompact_multiTransportPolytope (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) :
    IsCompact (multiTransportPolytope a b) := by
  have hEq : multiTransportPolytope a b =
      Set.pi Set.univ fun i ↦ transportPolytope (a i) (b i) := by
    ext X; simp
  rw [hEq]
  exact isCompact_univ_pi fun i ↦ isCompact_transportPolytope (a i) (b i)

/-- Nonemptiness of `multiTransportPolytope` for nonnegative unit-mass marginals. -/
theorem nonempty_multiTransportPolytope {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i k, 0 ≤ b i k)
    (ha1 : ∀ i, ∑ j, a i j = 1) (hb1 : ∀ i, ∑ k, b i k = 1) :
    (multiTransportPolytope a b).Nonempty :=
  ⟨fun i ↦ outerProd (a i) (b i), fun i ↦
    outerProd_mem_transportPolytope (ha i) (hb i) (ha1 i) (hb1 i)⟩

/-- Multi-block Frobenius inner product `∑ i, matInner (X i) (Y i)`. -/
def blockInner (X Y : BlockMatrix m n) : ℝ :=
  ∑ i, matInner (X i) (Y i)

theorem blockInner_def (X Y : BlockMatrix m n) :
    blockInner X Y = ∑ i, matInner (X i) (Y i) := rfl

@[simp, grind =]
theorem blockInner_zero_left (Y : BlockMatrix m n) : blockInner 0 Y = 0 := by
  simp [blockInner_def]

@[simp, grind =]
theorem blockInner_zero_right (X : BlockMatrix m n) : blockInner X 0 = 0 := by
  simp [blockInner_def]

/-- Symmetry of `blockInner`. -/
theorem blockInner_comm (X Y : BlockMatrix m n) : blockInner X Y = blockInner Y X := by
  simp only [blockInner_def, matInner_comm]

/-- Left additivity of `blockInner`. -/
theorem blockInner_add_left (X Y Z : BlockMatrix m n) :
    blockInner (X + Y) Z = blockInner X Z + blockInner Y Z := by
  simp only [blockInner_def, Pi.add_apply, matInner_add_left, Finset.sum_add_distrib]

/-- Right additivity of `blockInner`. -/
theorem blockInner_add_right (X Y Z : BlockMatrix m n) :
    blockInner X (Y + Z) = blockInner X Y + blockInner X Z := by
  simp only [blockInner_def, Pi.add_apply, matInner_add_right, Finset.sum_add_distrib]

/-- Left subtraction linearity of `blockInner`. -/
theorem blockInner_sub_left (X Y Z : BlockMatrix m n) :
    blockInner (X - Y) Z = blockInner X Z - blockInner Y Z := by
  simp only [blockInner_def, Pi.sub_apply, matInner_sub_left, Finset.sum_sub_distrib]

/-- Right subtraction linearity of `blockInner`. -/
theorem blockInner_sub_right (X Y Z : BlockMatrix m n) :
    blockInner X (Y - Z) = blockInner X Y - blockInner X Z := by
  simp only [blockInner_def, Pi.sub_apply, matInner_sub_right, Finset.sum_sub_distrib]

/-- Left scalar linearity of `blockInner`. -/
theorem blockInner_smul_left (c : ℝ) (X Y : BlockMatrix m n) :
    blockInner (c • X) Y = c * blockInner X Y := by
  simp only [blockInner_def, Pi.smul_apply, matInner_smul_left, Finset.mul_sum]

/-- Right scalar linearity of `blockInner`. -/
theorem blockInner_smul_right (c : ℝ) (X Y : BlockMatrix m n) :
    blockInner X (c • Y) = c * blockInner X Y := by
  rw [blockInner_comm, blockInner_smul_left, blockInner_comm]

/-- Multi-block Frobenius norm `√(∑ i, (matNorm (X i)) ^ 2)`. -/
noncomputable def blockNorm (X : BlockMatrix m n) : ℝ :=
  Real.sqrt (∑ i, (matNorm (X i)) ^ 2)

theorem blockNorm_def (X : BlockMatrix m n) :
    blockNorm X = Real.sqrt (∑ i, (matNorm (X i)) ^ 2) := rfl

@[simp, grind =]
theorem blockNorm_zero : blockNorm (0 : BlockMatrix m n) = 0 := by
  simp [blockNorm_def]

/-- Nonnegativity of `blockNorm`. -/
theorem blockNorm_nonneg (X : BlockMatrix m n) : 0 ≤ blockNorm X :=
  Real.sqrt_nonneg _

/-- Square of `blockNorm` equals the sum of squared block Frobenius norms. -/
theorem blockNorm_sq (X : BlockMatrix m n) :
    (blockNorm X) ^ 2 = ∑ i, (matNorm (X i)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Self `blockInner` equals squared `blockNorm`. -/
theorem blockInner_self_eq_blockNorm_sq (X : BlockMatrix m n) :
    blockInner X X = (blockNorm X) ^ 2 := by
  simp only [blockInner_def, blockNorm_sq, matInner_self_eq_matNorm_sq]

/-- Symmetry of multi-block Frobenius distance. -/
theorem blockNorm_sub_comm (X Y : BlockMatrix m n) :
    blockNorm (X - Y) = blockNorm (Y - X) := by
  simp only [blockNorm_def, Pi.sub_apply, matNorm_sub_comm]

/-- Positive homogeneity of `blockNorm`. -/
theorem blockNorm_smul (c : ℝ) (X : BlockMatrix m n) :
    blockNorm (c • X) = |c| * blockNorm X := by
  rw [blockNorm_def, blockNorm_def, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
  congr 1
  simp only [Pi.smul_apply, matNorm_smul, mul_pow, sq_abs, Finset.mul_sum]

/-- Each single-block norm is bounded above by the multi-block norm. -/
theorem matNorm_le_blockNorm (X : BlockMatrix m n) (i : Fin N) :
    matNorm (X i) ≤ blockNorm X := by
  refine le_of_sq_le_sq ?_ (blockNorm_nonneg X)
  rw [blockNorm_sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (matNorm (X j))) (Finset.mem_univ i)

/-- If a block matrix vanishes on all blocks other than `i`, its multi-block norm equals the
Frobenius norm of block `i`. -/
theorem blockNorm_eq_matNorm_of_single {X : BlockMatrix m n} {i : Fin N}
    (h : ∀ j, j ≠ i → X j = 0) : blockNorm X = matNorm (X i) := by
  rw [blockNorm_def, Finset.sum_eq_single i (fun j _ hj ↦ by simp [h j hj])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Real.sqrt_sq (matNorm_nonneg _)]

/-- Cauchy–Schwarz bound relating the sum of block norms to `√N * blockNorm X`. -/
theorem sum_matNorm_le_sqrt_mul_blockNorm (X : BlockMatrix m n) :
    ∑ i, matNorm (X i) ≤ Real.sqrt N * blockNorm X := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (blockNorm_nonneg X))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), blockNorm_sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ matNorm (X i))
  simpa using hcs

/-- Canonical real Euclidean ambient space `EuclideanSpace ℝ (Σ i, Fin (m i) × Fin (n i))`
for multi-block matrices. -/
abbrev BlockEuclidean {N : ℕ} (m n : Fin N → ℕ) :=
  EuclideanSpace ℝ (Σ i : Fin N, Fin (m i) × Fin (n i))

/-- Canonical linear equivalence between `BlockMatrix m n` and `BlockEuclidean m n` preserving the
Frobenius inner product and norm. -/
noncomputable def blockEquivEuclidean : BlockMatrix m n ≃ₗ[ℝ] BlockEuclidean m n where
  toFun X := WithLp.toLp 2 (fun p : Σ i : Fin N, Fin (m i) × Fin (n i) ↦ X p.1 p.2.1 p.2.2)
  invFun v := fun i ↦ Matrix.of fun j k ↦ v.ofLp ⟨i, (j, k)⟩
  map_add' _ _ := by apply WithLp.ofLp_injective 2; ext ⟨i, j, k⟩; rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; ext ⟨i, j, k⟩; rfl
  left_inv _ := by funext i; ext j k; rfl
  right_inv _ := by apply WithLp.ofLp_injective 2; ext ⟨i, j, k⟩; rfl

@[simp, grind =]
theorem blockEquivEuclidean_apply (X : BlockMatrix m n) (i : Fin N)
    (j : Fin (m i)) (k : Fin (n i)) :
    (blockEquivEuclidean X).ofLp ⟨i, (j, k)⟩ = X i j k := rfl

@[simp, grind =]
theorem blockEquivEuclidean_symm_apply (v : BlockEuclidean m n) (i : Fin N)
    (j : Fin (m i)) (k : Fin (n i)) :
    blockEquivEuclidean.symm v i j k = v.ofLp ⟨i, (j, k)⟩ := rfl

/-- `blockEquivEuclidean` preserves the inner product. -/
theorem inner_blockEquivEuclidean (X Y : BlockMatrix m n) :
    ⟪blockEquivEuclidean X, blockEquivEuclidean Y⟫_ℝ = blockInner X Y := by
  rw [PiLp.inner_apply, blockInner_def, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, matInner_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [blockEquivEuclidean_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- `blockEquivEuclidean` preserves the Euclidean/Frobenius norm. -/
theorem norm_blockEquivEuclidean (X : BlockMatrix m n) :
    ‖blockEquivEuclidean X‖ = blockNorm X := by
  have hsq : ‖blockEquivEuclidean X‖ ^ 2 = (blockNorm X) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_blockEquivEuclidean, blockInner_self_eq_blockNorm_sq]
  nlinarith [norm_nonneg (blockEquivEuclidean X), blockNorm_nonneg X]

end MultiBlock

end Papers.arxiv_2306_16763
