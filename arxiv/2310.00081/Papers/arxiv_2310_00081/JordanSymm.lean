module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington de Oliveira, Valentina Sessa,
   David Sossa, "Computing critical angles between two convex cones", arXiv:2310.00081,
   https://arxiv.org/abs/2310.00081v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmetricBarrier
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Papers.arxiv_2310_00081.LiscCones
public import Papers.arxiv_2310_00081.Stationarity

import Mathlib.Analysis.Matrix.Spectrum
import Papers.arxiv_2310_00081.PolyhedralCones
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric Matrix Jordan Algebra, PSD Cone, and SDP Spectraplex Projection

This module formalizes the Euclidean Jordan algebra of real symmetric matrices `𝒮^n`, the positive
semidefinite cone `𝒫_n`, and its spectral spectraplex projection from Section 3 of Welington de
Oliveira, Valentina Sessa, and David Sossa, *"Computing critical angles between two convex cones"*
(`arXiv:2310.00081v1`), in Lean with standard Lean axioms:

1. **Symmetric matrix Jordan algebra (`JordanSymm n`)**: wrapper around `Matrix.SymmFrobenius n`
   equipped with the Jordan product `X ∘ Y = (1 / 2) • (X * Y + Y * X)` (`Matrix.symmJordanMul`),
   satisfying `CommJordan.EuclideanJordanAlgebra` and `CommJordan.IsCanonicalTraceInner`.
2. **Symmetric cone & LISC representation**: rank `Fintype.card n`, `1`-scalarizability,
   identification `symmetricCone (JordanSymm n) ↔ ProperCone.psdCone n`, canonical LISC
   representation of `ProperCone.psdCone n`, and nontriviality of `ProperCone.psdCone (Fin n)` for
   `n > 0` (Examples 1(c) and 2).
3. **SDP spectraplex projection**: `sdpSpectraplex n`, reduction of minimization over
   `sdpSpectraplex (Fin n)` to simplex projection `Optimization.projSimplex` on ordered eigenvalues
   via orthonormal eigenvector bases (Example 3(c)).

## Main declarations

- `Papers.arxiv_2310_00081.JordanSymm`,
  `Papers.arxiv_2310_00081.JordanSymm.instEuclideanJordanAlgebra`,
  `Papers.arxiv_2310_00081.JordanSymm.toSymmFrobeniusEquiv`,
  `Papers.arxiv_2310_00081.JordanSymm.jordanFrameOfOrthonormalBasis`,
  `Papers.arxiv_2310_00081.JordanSymm.jordanRank_jordanSymm`,
  `Papers.arxiv_2310_00081.JordanSymm.instIsCanonicalTraceInner`,
  `Papers.arxiv_2310_00081.JordanSymm.isScalarizable_one_jordanSymm`,
  `Papers.arxiv_2310_00081.JordanSymm.mem_symmetricCone_jordanSymm_iff`,
  `Papers.arxiv_2310_00081.JordanSymm.isLiscRep_psdCone`,
  `Papers.arxiv_2310_00081.JordanSymm.isLiscCone_psdCone`.
- `Papers.arxiv_2310_00081.isNontrivialCone_psdCone`,
  `Papers.arxiv_2310_00081.sdpSpectraplex`,
  `Papers.arxiv_2310_00081.mem_spectraplex_jordanSymm_iff`,
  `Papers.arxiv_2310_00081.isMinOn_sdpSpectraplex_of_orthonormal`,
  `Papers.arxiv_2310_00081.exists_eigenvector_proj_sdpSpectraplex`.

## Source correspondence

`main.tex`, Section 3:
- Example 1(c): `JordanSymm`, `JordanSymm.instIsCanonicalTraceInner`,
  `JordanSymm.mem_symmetricCone_jordanSymm_iff`, `JordanSymm.isLiscRep_psdCone`.
- Example 3(c) (, `\eqref{projsym}`): `sdpSpectraplex`,
  `isMinOn_sdpSpectraplex_of_orthonormal`, `exists_eigenvector_proj_sdpSpectraplex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2310_00081

/-! ### 1. Symmetric Matrix Jordan Algebra `JordanSymm n` -/

/-- Wrapper around `Matrix.SymmFrobenius n` equipping symmetric `n × n` real matrices with the
Euclidean Jordan product `X ∘ Y = (1 / 2) • (X * Y + Y * X)` (`Matrix.symmJordanMul`). -/
@[ext]
structure JordanSymm (n : Type*) where
  /-- Underlying symmetric Frobenius matrix. -/
  val : Matrix.SymmFrobenius n

namespace JordanSymm

section Instances
variable {n : Type*} [Fintype n]

/-- Canonical `CommJordan.EuclideanJordanAlgebra` structure on `JordanSymm n`. -/
noncomputable instance instEuclideanJordanAlgebra [DecidableEq n] :
    CommJordan.EuclideanJordanAlgebra (JordanSymm n) where
  zero := ⟨0⟩
  one := ⟨Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one⟩
  add X Y := ⟨X.val + Y.val⟩
  neg X := ⟨-X.val⟩
  sub X Y := ⟨X.val - Y.val⟩
  nsmul k X := ⟨k • X.val⟩
  zsmul k X := ⟨k • X.val⟩
  smul r X := ⟨r • X.val⟩
  natCast k := ⟨(k : ℝ) • Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one⟩
  intCast k := ⟨(k : ℝ) • Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one⟩
  mul X Y := ⟨Matrix.SymmFrobenius.ofIsSymm
    (Matrix.symmJordanMul X.val.toMatrix Y.val.toMatrix)
    (Matrix.symmJordanMul_isSymm X.val.toMatrix Y.val.toMatrix)⟩
  dist X Y := dist X.val Y.val
  norm X := ‖X.val‖
  inner X Y := ⟪X.val, Y.val⟫_ℝ
  add_assoc X Y Z := JordanSymm.ext (add_assoc X.val Y.val Z.val)
  zero_add X := JordanSymm.ext (zero_add X.val)
  add_zero X := JordanSymm.ext (add_zero X.val)
  nsmul_zero X := JordanSymm.ext (zero_nsmul X.val)
  nsmul_succ k X := JordanSymm.ext (succ_nsmul X.val k)
  zsmul_zero' X := JordanSymm.ext (zero_zsmul X.val)
  zsmul_succ' k X := JordanSymm.ext (SubNegMonoid.zsmul_succ' k X.val)
  zsmul_neg' k X := JordanSymm.ext (SubNegMonoid.zsmul_neg' k X.val)
  neg_add_cancel X := JordanSymm.ext (neg_add_cancel X.val)
  sub_eq_add_neg X Y := JordanSymm.ext (sub_eq_add_neg X.val Y.val)
  add_comm X Y := JordanSymm.ext (add_comm X.val Y.val)
  left_distrib X Y Z := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change Matrix.symmJordanMul X.val.toMatrix (Y.val + Z.val).toMatrix =
      Matrix.symmJordanMul X.val.toMatrix Y.val.toMatrix +
        Matrix.symmJordanMul X.val.toMatrix Z.val.toMatrix
    simp only [Matrix.symmJordanMul_def, map_add, Matrix.transpose_add, Matrix.mul_add,
      Matrix.add_mul, smul_add]
    abel_nf
  right_distrib X Y Z := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change Matrix.symmJordanMul (X.val + Y.val).toMatrix Z.val.toMatrix =
      Matrix.symmJordanMul X.val.toMatrix Z.val.toMatrix +
        Matrix.symmJordanMul Y.val.toMatrix Z.val.toMatrix
    simp only [Matrix.symmJordanMul_def, map_add, Matrix.transpose_add, Matrix.mul_add,
      Matrix.add_mul, smul_add]
    abel_nf
  zero_mul X := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change Matrix.symmJordanMul (0 : Matrix.SymmFrobenius n).toMatrix X.val.toMatrix = 0
    simp [Matrix.symmJordanMul_def]
  mul_zero X := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change Matrix.symmJordanMul X.val.toMatrix (0 : Matrix.SymmFrobenius n).toMatrix = 0
    simp [Matrix.symmJordanMul_def]
  one_mul X := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change Matrix.symmJordanMul 1 X.val.toMatrix = X.val.toMatrix
    rw [Matrix.symmJordanMul_comm]; exact Matrix.symmJordanMul_one_of_isSymm X.val.isSymm_toMatrix
  mul_one X := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change Matrix.symmJordanMul X.val.toMatrix 1 = X.val.toMatrix
    exact Matrix.symmJordanMul_one_of_isSymm X.val.isSymm_toMatrix
  mul_comm X Y := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change Matrix.symmJordanMul X.val.toMatrix Y.val.toMatrix =
      Matrix.symmJordanMul Y.val.toMatrix X.val.toMatrix
    exact Matrix.symmJordanMul_comm _ _
  natCast_zero := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change ((0 : ℕ) : ℝ) • (1 : Matrix n n ℝ) = 0; simp
  natCast_succ k := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change ((k + 1 : ℕ) : ℝ) • (1 : Matrix n n ℝ) = ((k : ℕ) : ℝ) • 1 + 1; simp [add_smul]
  intCast_ofNat k := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change ((k : ℤ) : ℝ) • (1 : Matrix n n ℝ) = ((k : ℕ) : ℝ) • 1; simp
  intCast_negSucc k := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change ((Int.negSucc k : ℤ) : ℝ) • (1 : Matrix n n ℝ) = -(((k + 1 : ℕ) : ℝ) • 1)
    push_cast; simp [add_smul, neg_add_rev]
  dist_self X := dist_self X.val
  dist_comm X Y := dist_comm X.val Y.val
  dist_triangle X Y Z := dist_triangle X.val Y.val Z.val
  eq_of_dist_eq_zero h := JordanSymm.ext (eq_of_dist_eq_zero h)
  dist_eq X Y := NormedAddCommGroup.dist_eq X.val Y.val
  one_smul X := JordanSymm.ext (_root_.one_smul ℝ X.val)
  mul_smul a b X := JordanSymm.ext (mul_smul a b X.val)
  smul_zero a := JordanSymm.ext (_root_.smul_zero a)
  smul_add a X Y := JordanSymm.ext (_root_.smul_add a X.val Y.val)
  add_smul a b X := JordanSymm.ext (_root_.add_smul a b X.val)
  zero_smul X := JordanSymm.ext (_root_.zero_smul ℝ X.val)
  norm_smul_le a X := norm_smul_le a X.val
  norm_sq_eq_re_inner X := InnerProductSpace.norm_sq_eq_re_inner X.val
  conj_inner_symm X Y := InnerProductSpace.conj_inner_symm X.val Y.val
  add_left X Y Z := InnerProductSpace.add_left X.val Y.val Z.val
  smul_left X Y a := InnerProductSpace.smul_left X.val Y.val a
  smul_comm a X Y := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change a • Matrix.symmJordanMul X.val.toMatrix Y.val.toMatrix =
      Matrix.symmJordanMul X.val.toMatrix (a • Y.val).toMatrix
    simp only [Matrix.symmJordanMul_def, map_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.transpose_smul, smul_add, smul_comm a (1 / 2 : ℝ)]
  smul_assoc a X Y := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| by
    change Matrix.symmJordanMul (a • X.val).toMatrix Y.val.toMatrix =
      a • Matrix.symmJordanMul X.val.toMatrix Y.val.toMatrix
    simp only [Matrix.symmJordanMul_def, map_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.transpose_smul, smul_add, smul_comm a (1 / 2 : ℝ)]
  lmul_comm_rmul_rmul X Y := JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <|
    Matrix.symmJordanMul_jordan_identity_of_isSymm X.val.isSymm_toMatrix Y.val.isSymm_toMatrix
  inner_mul_left X Y Z := by
    change ⟪Matrix.SymmFrobenius.ofIsSymm
        (Matrix.symmJordanMul X.val.toMatrix Y.val.toMatrix)
        (Matrix.symmJordanMul_isSymm X.val.toMatrix Y.val.toMatrix), Z.val⟫_ℝ =
      ⟪X.val, Matrix.SymmFrobenius.ofIsSymm
        (Matrix.symmJordanMul Y.val.toMatrix Z.val.toMatrix)
        (Matrix.symmJordanMul_isSymm Y.val.toMatrix Z.val.toMatrix)⟫_ℝ
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.inner_eq_trace_mul,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.symmJordanMul_eq_half_mul_add_mul_of_isSymm X.val.isSymm_toMatrix
        Y.val.isSymm_toMatrix,
      Matrix.symmJordanMul_eq_half_mul_add_mul_of_isSymm Y.val.isSymm_toMatrix
        Z.val.isSymm_toMatrix,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.trace_add, Matrix.trace_add]
    have hcyc2 := Matrix.trace_mul_cycle X.val.toMatrix Z.val.toMatrix Y.val.toMatrix
    simp only [Matrix.mul_assoc] at hcyc2 ⊢
    rw [hcyc2]

@[simp] theorem zero_val [DecidableEq n] : (0 : JordanSymm n).val = 0 := rfl
@[simp] theorem one_toMatrix [DecidableEq n] : (1 : JordanSymm n).val.toMatrix = 1 := rfl
@[simp] theorem add_val [DecidableEq n] (X Y : JordanSymm n) : (X + Y).val = X.val + Y.val := rfl
@[simp] theorem neg_val [DecidableEq n] (X : JordanSymm n) : (-X).val = -X.val := rfl
@[simp] theorem sub_val [DecidableEq n] (X Y : JordanSymm n) : (X - Y).val = X.val - Y.val := rfl
@[simp] theorem smul_val [DecidableEq n] (r : ℝ) (X : JordanSymm n) :
    (r • X).val = r • X.val := rfl

@[simp] theorem mul_toMatrix [DecidableEq n] (X Y : JordanSymm n) :
    (X * Y).val.toMatrix =
      (1 / 2 : ℝ) • (X.val.toMatrix * Y.val.toMatrix + Y.val.toMatrix * X.val.toMatrix) :=
  Matrix.symmJordanMul_eq_half_mul_add_mul_of_isSymm X.val.isSymm_toMatrix Y.val.isSymm_toMatrix

/-- Frobenius inner product identity `⟪X, Y⟫_ℝ = (X.val.toMatrix * Y.val.toMatrix).trace`. -/
theorem inner_eq [DecidableEq n] (X Y : JordanSymm n) :
    ⟪X, Y⟫_ℝ = (X.val.toMatrix * Y.val.toMatrix).trace :=
  Matrix.SymmFrobenius.inner_eq_trace_mul X.val Y.val

end Instances

/-- Linear isometry equivalence `JordanSymm n ≃ₗᵢ[ℝ] Matrix.SymmFrobenius n`. -/
noncomputable def toSymmFrobeniusEquiv (n : Type*) [Fintype n] [DecidableEq n] :
    JordanSymm n ≃ₗᵢ[ℝ] Matrix.SymmFrobenius n where
  toFun := JordanSymm.val; invFun := JordanSymm.mk
  left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

@[simp] theorem toSymmFrobeniusEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (X : JordanSymm n) : toSymmFrobeniusEquiv n X = X.val := rfl

@[simp] theorem toSymmFrobeniusEquiv_symm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.SymmFrobenius n) : (toSymmFrobeniusEquiv n).symm A = ⟨A⟩ := rfl

instance instFiniteDimensional {n : Type*} [Fintype n] [DecidableEq n] :
    FiniteDimensional ℝ (JordanSymm n) :=
  (toSymmFrobeniusEquiv n).symm.toLinearEquiv.finiteDimensional

@[simp] theorem sum_val {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*}
    (s : Finset ι) (f : ι → JordanSymm n) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (toSymmFrobeniusEquiv n).toLinearMap f s

/-! ### 2. Spectral Decomposition, Primitive Idempotents, and `𝒫_n` LISC Representation -/

/-- Matrix product formula for rank-one symmetric outer products `(u uᵀ) * (v vᵀ)`. -/
theorem outerSelf_mul_outerSelf {n : Type*} [Fintype n] (u v : EuclideanSpace ℝ n) :
    (Matrix.SymmFrobenius.outerSelf u).toMatrix * (Matrix.SymmFrobenius.outerSelf v).toMatrix =
      ⟪u, v⟫_ℝ • Matrix.vecMulVec u.ofLp v.ofLp := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ k : n, (u.ofLp i * u.ofLp k) * (v.ofLp k * v.ofLp j)
      = ∑ k : n, (v.ofLp k * u.ofLp k) * (u.ofLp i * v.ofLp j) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k : n, v.ofLp k * u.ofLp k) * (u.ofLp i * v.ofLp j) := (Finset.sum_mul _ _ _).symm

/-- Frobenius inner product of two rank-one symmetric outer products `⟪u uᵀ, v vᵀ⟫ = ⟪u, v⟫²`. -/
theorem inner_outerSelf_outerSelf {n : Type*} [Fintype n] (u v : EuclideanSpace ℝ n) :
    ⟪Matrix.SymmFrobenius.outerSelf u, Matrix.SymmFrobenius.outerSelf v⟫_ℝ = ⟪u, v⟫_ℝ ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, outerSelf_mul_outerSelf]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i : n, u.ofLp i * v.ofLp i = ∑ i : n, v.ofLp i * u.ofLp i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum, sq]

/-- Orthogonal vectors produce Jordan-orthogonal rank-one outer products in `JordanSymm n`. -/
theorem outerSelf_jordanMul_of_inner_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {u v : EuclideanSpace ℝ n} (huv : ⟪u, v⟫_ℝ = 0) :
    (⟨Matrix.SymmFrobenius.outerSelf u⟩ : JordanSymm n) * ⟨Matrix.SymmFrobenius.outerSelf v⟩ =
      0 := by
  have huv' : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
  refine JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective ?_
  rw [mul_toMatrix]
  dsimp only
  rw [outerSelf_mul_outerSelf u v, outerSelf_mul_outerSelf v u]
  simp [huv, huv']

/-- Unit vectors produce idempotent rank-one outer products in `JordanSymm n`. -/
theorem outerSelf_isIdempotentElem {n : Type*} [Fintype n] [DecidableEq n]
    {v : EuclideanSpace ℝ n} (hv : ‖v‖ = 1) :
    IsIdempotentElem (⟨Matrix.SymmFrobenius.outerSelf v⟩ : JordanSymm n) := by
  refine JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective ?_
  rw [mul_toMatrix]; dsimp only
  rw [outerSelf_mul_outerSelf v v, real_inner_self_eq_norm_sq, hv, one_pow,
    one_smul, ← two_smul ℝ, smul_smul]; norm_num; rfl

/-- Spectral reconstruction `A = ∑ k, μ k • outerSelf (b k)` from an orthonormal eigenbasis. -/
theorem sum_outerSelf_eigenbasis {n : Type*} [Fintype n]
    (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) {A : Matrix.SymmFrobenius n} (μ : n → ℝ)
    (hA : ∀ k : n, A.toMatrix *ᵥ (b k).ofLp = μ k • (b k).ofLp) :
    A = ∑ k : n, μ k • Matrix.SymmFrobenius.outerSelf (b k) := by
  classical
  refine Matrix.SymmFrobenius.toMatrix_injective ?_
  rw [map_sum]; simp_rw [map_smul]; refine Matrix.ext fun i j ↦ ?_
  let ei := EuclideanSpace.single i (1 : ℝ); let ej := EuclideanSpace.single j (1 : ℝ)
  have h1 : ⟪ei, WithLp.toLp 2 (A.toMatrix *ᵥ ej.ofLp)⟫_ℝ = A.toMatrix i j := by
    simp [ei, ej, PiLp.inner_apply]
  have h2 : ∑ k : n, ⟪b k, ej⟫_ℝ • (μ k • b k) = WithLp.toLp 2 (A.toMatrix *ᵥ ej.ofLp) := by
    have hlin := congrArg A.toMatrix.toEuclideanLin (b.sum_repr' ej)
    rw [map_sum] at hlin
    have hterm : ∀ k : n, A.toMatrix.toEuclideanLin (⟪b k, ej⟫_ℝ • b k) =
        ⟪b k, ej⟫_ℝ • (μ k • b k) := fun k ↦ by
      rw [map_smul]; congr 1; ext p; exact congrFun (hA k) p
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k] at hlin
    have hev : A.toMatrix.toEuclideanLin ej = WithLp.toLp 2 (A.toMatrix *ᵥ ej.ofLp) := by
      ext p; rfl
    exact hlin.trans hev
  have hinner := congrArg (fun w ↦ ⟪ei, w⟫_ℝ) h2
  rw [inner_sum] at hinner; rw [← h1, ← hinner]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hki : ⟪ei, b k⟫_ℝ = (b k).ofLp i := by simp [ei, PiLp.inner_apply]
  have hkj : ⟪b k, ej⟫_ℝ = (b k).ofLp j := by simp [ej, PiLp.inner_apply]
  rw [real_inner_smul_right, real_inner_smul_right, hki, hkj]; ring

/-- Every rank-one symmetric outer product `⟨outerSelf v⟩` (`‖v‖ = 1`) is primitive in
`JordanSymm n`. -/
theorem isPrimitiveIdempotent_outerSelf_of_norm_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {v : EuclideanSpace ℝ n} (hv : ‖v‖ = 1) :
    CommJordan.IsPrimitiveIdempotent (⟨Matrix.SymmFrobenius.outerSelf v⟩ : JordanSymm n) := by
  let c : JordanSymm n := ⟨Matrix.SymmFrobenius.outerSelf v⟩
  refine ⟨outerSelf_isIdempotentElem hv, fun h0 ↦ ?_, fun a b ha hb _ hadd ↦ ?_⟩
  · have hv0 := congrArg JordanSymm.val h0
    rw [zero_val, Matrix.SymmFrobenius.outerSelf_eq_zero_iff] at hv0; simp [hv0] at hv
  · have hmv_sq : ∀ (z : JordanSymm n) (w : EuclideanSpace ℝ n), IsIdempotentElem z →
        w.ofLp ⬝ᵥ (z.val.toMatrix *ᵥ w.ofLp) =
          ‖WithLp.toLp 2 (z.val.toMatrix *ᵥ w.ofLp)‖ ^ 2 := by
      intro z w hz
      have hsq : z.val.toMatrix * z.val.toMatrix = z.val.toMatrix := by
        have hm := congrArg (fun q : JordanSymm n ↦ q.val.toMatrix) hz.eq
        rw [mul_toMatrix, ← two_smul ℝ, smul_smul] at hm; norm_num at hm; exact hm
      rw [EuclideanSpace.real_norm_sq_eq]
      calc w.ofLp ⬝ᵥ (z.val.toMatrix *ᵥ w.ofLp)
          = (w.ofLp ᵥ* z.val.toMatrix) ⬝ᵥ (z.val.toMatrix *ᵥ w.ofLp) := by
              conv_lhs => rw [← hsq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = ∑ i : n, (z.val.toMatrix *ᵥ w.ofLp) i ^ 2 := by
              rw [← Matrix.mulVec_transpose, z.val.transpose_toMatrix]; simp [dotProduct, sq]
    have hkill : ∀ w : EuclideanSpace ℝ n, ⟪v, w⟫_ℝ = 0 → a.val.toMatrix *ᵥ w.ofLp = 0 := by
      intro w hw
      have hw' : ⟪w, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw
      have hdot : w.ofLp ⬝ᵥ (c.val.toMatrix *ᵥ w.ofLp) = 0 := by
        rw [← Matrix.SymmFrobenius.inner_outerSelf_left w c.val]
        change ⟪Matrix.SymmFrobenius.outerSelf w, Matrix.SymmFrobenius.outerSelf v⟫_ℝ = 0
        rw [inner_outerSelf_outerSelf, hw', zero_pow two_ne_zero]
      have hsum : a.val.toMatrix + b.val.toMatrix = c.val.toMatrix := by
        have := congrArg (fun q : JordanSymm n ↦ q.val.toMatrix) hadd
        simpa [add_val, map_add] using this
      have hquad : w.ofLp ⬝ᵥ (a.val.toMatrix *ᵥ w.ofLp) +
          w.ofLp ⬝ᵥ (b.val.toMatrix *ᵥ w.ofLp) = 0 := by
        rw [← hdot, ← dotProduct_add, ← Matrix.add_mulVec, hsum]
      rw [hmv_sq a w ha, hmv_sq b w hb] at hquad
      have ha_sq : ‖WithLp.toLp 2 (a.val.toMatrix *ᵥ w.ofLp)‖ ^ 2 = 0 := by
        linarith [sq_nonneg ‖WithLp.toLp 2 (a.val.toMatrix *ᵥ w.ofLp)‖,
          sq_nonneg ‖WithLp.toLp 2 (b.val.toMatrix *ᵥ w.ofLp)‖]
      exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp ha_sq))
    let α : ℝ := v.ofLp ⬝ᵥ (a.val.toMatrix *ᵥ v.ofLp)
    have ha_eq : a = α • c := by
      refine JordanSymm.ext <| Matrix.SymmFrobenius.toMatrix_injective <| Matrix.ext fun i j ↦ ?_
      let ei := EuclideanSpace.single i (1 : ℝ); let ej := EuclideanSpace.single j (1 : ℝ)
      let wi := ei - ⟪v, ei⟫_ℝ • v; let wj := ej - ⟪v, ej⟫_ℝ • v
      have hwi : ⟪v, wi⟫_ℝ = 0 := by
        simp [wi, inner_sub_right, real_inner_smul_right, hv]
      have hwj : ⟪v, wj⟫_ℝ = 0 := by
        simp [wj, inner_sub_right, real_inner_smul_right, hv]
      have hwi_dot : wi.ofLp ⬝ᵥ (a.val.toMatrix *ᵥ v.ofLp) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, a.val.transpose_toMatrix,
          hkill wi hwi, zero_dotProduct]
      have hdot : ei.ofLp ⬝ᵥ (a.val.toMatrix *ᵥ ej.ofLp) = ⟪v, ei⟫_ℝ * ⟪v, ej⟫_ℝ * α := by
        conv_lhs =>
          rw [show ej = wj + ⟪v, ej⟫_ℝ • v by simp [wj], WithLp.ofLp_add, WithLp.ofLp_smul,
            Matrix.mulVec_add, Matrix.mulVec_smul, hkill wj hwj, zero_add, dotProduct_smul,
            smul_eq_mul, show ei = wi + ⟪v, ei⟫_ℝ • v by simp [wi], WithLp.ofLp_add,
            WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, hwi_dot, zero_add]
        dsimp [α]; ring
      have hlhs : ei.ofLp ⬝ᵥ (a.val.toMatrix *ᵥ ej.ofLp) = a.val.toMatrix i j := by
        simp [ei, ej, dotProduct, Matrix.mulVec]
      rw [← hlhs, hdot, show ⟪v, ei⟫_ℝ = v.ofLp i by simp [ei, PiLp.inner_apply],
        show ⟪v, ej⟫_ℝ = v.ofLp j by simp [ej, PiLp.inner_apply]]
      simp only [c, smul_val, map_smul, Matrix.smul_apply,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, smul_eq_mul]; ring
    have hα : α * α = α := by
      have hmul : a * a = (α * α) • c := by
        rw [ha_eq, smul_mul_assoc, mul_smul_comm, smul_smul, (outerSelf_isIdempotentElem hv).eq]
      rw [ha.eq, ha_eq] at hmul
      have hc0 : c ≠ 0 := fun h ↦ by
        have hv0 := congrArg JordanSymm.val h
        rw [zero_val, Matrix.SymmFrobenius.outerSelf_eq_zero_iff] at hv0; simp [hv0] at hv
      linarith [(smul_eq_zero.mp (by rw [sub_smul, hmul, sub_self] :
        ((α * α - α) • c) = 0)).resolve_right hc0]
    rcases mul_eq_zero.mp (show α * (α - 1) = 0 by linarith) with h0 | h1
    · left; rw [ha_eq, h0, zero_smul]
    · right; rw [ha_eq, sub_eq_zero.mp h1, one_smul] at hadd
      exact add_left_cancel (hadd.trans (add_zero c).symm)

/-- Constructs a `JordanFrame (JordanSymm n) (Fintype.card n)` from an orthonormal basis. -/
noncomputable def jordanFrameOfOrthonormalBasis {n : Type*} [Fintype n] [DecidableEq n]
    (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) :
    CommJordan.JordanFrame (JordanSymm n) (Fintype.card n) :=
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  { idem := fun i ↦ ⟨Matrix.SymmFrobenius.outerSelf (b (e i))⟩
    isPrimitive := fun i ↦ isPrimitiveIdempotent_outerSelf_of_norm_eq_one (b.orthonormal.1 (e i))
    orthogonal := fun i j hij ↦
      outerSelf_jordanMul_of_inner_eq_zero (b.orthonormal.2 (e.injective.ne hij))
    sum_eq_one := JordanSymm.ext <| by
      rw [sum_val, e.sum_comp fun k ↦ Matrix.SymmFrobenius.outerSelf (b k)]
      simpa only [one_smul] using
        (sum_outerSelf_eigenbasis (A := (1 : JordanSymm n).val) b (fun _ ↦ 1) fun k ↦ by
          simp [one_toMatrix]).symm }

/-- `CommJordan.jordanRank (JordanSymm n) = Fintype.card n`. -/
@[simp]
theorem jordanRank_jordanSymm (n : Type*) [Fintype n] [DecidableEq n] :
    CommJordan.jordanRank (JordanSymm n) = Fintype.card n :=
  (CommJordan.jordanFrame_card_eq_rank
    (jordanFrameOfOrthonormalBasis (EuclideanSpace.basisFun n ℝ))).symm

/-- `JordanSymm n` carries the canonical trace inner product `⟪X, Y⟫ = jordanTrace (X * Y)`. -/
instance instIsCanonicalTraceInner (n : Type*) [Fintype n] [DecidableEq n] :
    CommJordan.IsCanonicalTraceInner (JordanSymm n) := by
  rw [CommJordan.isCanonicalTraceInner_iff_norm_primitive]
  intro c hc
  have hM : c.val.toMatrix.IsHermitian := c.val.isHermitian_toMatrix
  let b := hM.eigenvectorBasis; let μ := hM.eigenvalues
  have hc_sum : c = ∑ k : n, μ k • ⟨Matrix.SymmFrobenius.outerSelf (b k)⟩ := JordanSymm.ext <| by
    simp only [sum_val, smul_val]; exact sum_outerSelf_eigenbasis b μ hM.mulVec_eigenvectorBasis
  have hsq : c * c = ∑ k : n, (μ k * μ k) • ⟨Matrix.SymmFrobenius.outerSelf (b k)⟩ := by
    conv_lhs => rw [hc_sum]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [smul_mul_smul_comm, (outerSelf_isIdempotentElem (b.orthonormal.1 k)).eq]
    · intro l _ hlk; rw [smul_mul_smul_comm,
        outerSelf_jordanMul_of_inner_eq_zero (b.orthonormal.2 hlk.symm), smul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hpair : ∀ (β : n → ℝ) (k : n),
      ⟪∑ l : n, β l • (⟨Matrix.SymmFrobenius.outerSelf (b l)⟩ : JordanSymm n),
        ⟨Matrix.SymmFrobenius.outerSelf (b k)⟩⟫_ℝ = β k := fun β k ↦ by
    rw [sum_inner, Finset.sum_eq_single k]
    · rw [real_inner_smul_left]; change β k * ⟪Matrix.SymmFrobenius.outerSelf (b k),
        Matrix.SymmFrobenius.outerSelf (b k)⟫_ℝ = β k
      rw [inner_outerSelf_outerSelf, real_inner_self_eq_norm_sq, b.orthonormal.1 k]; ring
    · intro l _ hlk; rw [real_inner_smul_left]; change β l * ⟪Matrix.SymmFrobenius.outerSelf (b l),
        Matrix.SymmFrobenius.outerSelf (b k)⟫_ℝ = 0
      rw [inner_outerSelf_outerSelf, b.orthonormal.2 hlk]; ring
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hμ_idem : ∀ k : n, μ k = 0 ∨ μ k = 1 := fun k ↦ by
    have hinner : ⟪c * c, (⟨Matrix.SymmFrobenius.outerSelf (b k)⟩ : JordanSymm n)⟫_ℝ =
        ⟪c, ⟨Matrix.SymmFrobenius.outerSelf (b k)⟩⟫_ℝ := by rw [hc.1.eq]
    conv_lhs at hinner => rw [hsq, hpair]
    conv_rhs at hinner => rw [hc_sum, hpair]
    rcases mul_eq_zero.mp (show μ k * (μ k - 1) = 0 by linarith) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  classical
  let S : Finset n := Finset.univ.filter fun k ↦ μ k = 1
  have hc_S : c = ∑ k ∈ S, (⟨Matrix.SymmFrobenius.outerSelf (b k)⟩ : JordanSymm n) := by
    rw [hc_sum, ← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, one_smul]
    · intro k _ hkS
      rw [(hμ_idem k).resolve_right (fun h1 ↦ hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩)),
        zero_smul]
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, Finset.sum_empty] at hc_S
    exact hc.2.1 hc_S
  obtain ⟨k₀, hk₀⟩ := hS_ne
  have hS_card : S = {k₀} := by
    by_contra hne
    have hne_em : (S.erase k₀).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      have heq := Finset.insert_erase hk₀; rw [hem] at heq; exact hne (by simpa using heq.symm)
    let e₀ : JordanSymm n := ⟨Matrix.SymmFrobenius.outerSelf (b k₀)⟩
    let rem : JordanSymm n := ∑ k ∈ S.erase k₀, ⟨Matrix.SymmFrobenius.outerSelf (b k)⟩
    have hrem_idem : IsIdempotentElem rem := by
      rw [IsIdempotentElem]; dsimp [rem]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single k]
      · exact (outerSelf_isIdempotentElem (b.orthonormal.1 k)).eq
      · intro l _ hlk; exact outerSelf_jordanMul_of_inner_eq_zero (b.orthonormal.2 hlk.symm)
      · intro h; exact (h hk).elim
    have horth : e₀ * rem = 0 := by
      dsimp [e₀, rem]; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      exact outerSelf_jordanMul_of_inner_eq_zero (b.orthonormal.2 (Finset.ne_of_mem_erase hk).symm)
    have hadd : e₀ + rem = c := by
      rw [hc_S]
      exact Finset.add_sum_erase S (fun k ↦ (⟨Matrix.SymmFrobenius.outerSelf (b k)⟩ : JordanSymm n))
        hk₀
    rcases hc.2.2 e₀ rem (outerSelf_isIdempotentElem (b.orthonormal.1 k₀)) hrem_idem horth hadd
        with h0 | h0
    · exact (isPrimitiveIdempotent_outerSelf_of_norm_eq_one (b.orthonormal.1 k₀)).2.1 h0
    · obtain ⟨k₁, hk₁⟩ := hne_em
      have h1 : ⟪rem, (⟨Matrix.SymmFrobenius.outerSelf (b k₁)⟩ : JordanSymm n)⟫_ℝ = 1 := by
        dsimp [rem]; rw [sum_inner, Finset.sum_eq_single k₁]
        · change ⟪Matrix.SymmFrobenius.outerSelf (b k₁),
            Matrix.SymmFrobenius.outerSelf (b k₁)⟫_ℝ = 1
          rw [inner_outerSelf_outerSelf, real_inner_self_eq_norm_sq, b.orthonormal.1 k₁]; norm_num
        · intro k _ hkk₁; change ⟪Matrix.SymmFrobenius.outerSelf (b k),
            Matrix.SymmFrobenius.outerSelf (b k₁)⟫_ℝ = 0
          rw [inner_outerSelf_outerSelf, b.orthonormal.2 hkk₁]; norm_num
        · intro hk; exact (hk hk₁).elim
      rw [h0, inner_zero_left] at h1; exact zero_ne_one h1
  rw [hc_S, hS_card, Finset.sum_singleton]
  change ‖Matrix.SymmFrobenius.outerSelf (b k₀)‖ = 1
  rw [Matrix.SymmFrobenius.norm_outerSelf, b.orthonormal.1 k₀, one_pow]

/-- `JordanSymm n` is scalarizable with scaling factor `κ = 1`. -/
theorem isScalarizable_one_jordanSymm (n : Type*) [Fintype n] [DecidableEq n] :
    IsScalarizable 1 (JordanSymm n) :=
  isScalarizable_one_of_isCanonicalTraceInner (JordanSymm n)

/-- The symmetric cone of `JordanSymm n` identifies with `ProperCone.psdCone n`. -/
theorem mem_symmetricCone_jordanSymm_iff {n : Type*} [Fintype n] [DecidableEq n]
    {X : JordanSymm n} : X ∈ symmetricCone (JordanSymm n) ↔ X.val ∈ ProperCone.psdCone n := by
  rw [mem_symmetricCone_iff_exists_sq, ProperCone.mem_psdCone_iff]
  refine ⟨?_, fun hX ↦ ?_⟩
  · rintro ⟨Y, rfl⟩
    rw [mul_toMatrix, ← two_smul ℝ, smul_smul]; norm_num
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Y.val.transpose_toMatrix] using
      Matrix.posSemidef_conjTranspose_mul_self Y.val.toMatrix
  · open scoped MatrixOrder in
    let R : Matrix n n ℝ := CFC.sqrt X.val.toMatrix
    have hR : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X.val.toMatrix)).isHermitian
    refine ⟨⟨Matrix.SymmFrobenius.ofIsSymm R hR⟩, JordanSymm.ext <|
      Matrix.SymmFrobenius.toMatrix_injective ?_⟩
    rw [mul_toMatrix, Matrix.SymmFrobenius.toMatrix_ofIsSymm, ← two_smul ℝ, smul_smul]; norm_num
    exact CFC.sqrt_mul_sqrt_self X.val.toMatrix hX.nonneg

/-- Canonical LISC representation of `ProperCone.psdCone n` on `JordanSymm n`. -/
theorem isLiscRep_psdCone (n : Type*) [Fintype n] [DecidableEq n] :
    IsLiscRep (toSymmFrobeniusEquiv n).toLinearMap (ProperCone.psdCone n) := by
  refine ⟨?_, fun _ hc h0 ↦ hc.ne_zero ((toSymmFrobeniusEquiv n).injective h0),
    ProperCone.isSalient_psdCone n⟩
  ext X; simp only [Set.mem_image, SetLike.mem_coe, mem_symmetricCone_jordanSymm_iff]
  exact ⟨fun ⟨Y, hY, hYX⟩ ↦ hYX ▸ hY, fun hX ↦ ⟨⟨X⟩, hX, rfl⟩⟩

/-- `ProperCone.psdCone n` is a LISC cone for every finite type `n`. -/
theorem isLiscCone_psdCone (n : Type*) [Fintype n] : IsLiscCone (ProperCone.psdCone n) := by
  classical exact (isLiscRep_psdCone n).isLiscCone

end JordanSymm

/-! ### 3. SDP Spectraplex Projection (`Example 3(c)`) -/

/-- For `n > 0`, `ProperCone.psdCone (Fin n)` is a nontrivial closed convex cone. -/
theorem isNontrivialCone_psdCone {n : ℕ} (hn : 0 < n) :
    IsNontrivialCone (ProperCone.psdCone (Fin n)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem := ProperCone.symmSingle_self_mem_psdCone i₀
    rw [hbot, ClosedSubmodule.mem_bot] at hmem
    exact Matrix.SymmFrobenius.symmSingle_ne_zero i₀ i₀ hmem
  · have hmem : (-Matrix.SymmFrobenius.symmSingle i₀ i₀) ∈
        (⊤ : ProperCone ℝ (Matrix.SymmFrobenius (Fin n))) := trivial
    rw [← htop, ProperCone.mem_psdCone_iff] at hmem
    have hdiag : 0 ≤ (-Matrix.SymmFrobenius.symmSingle i₀ i₀).toMatrix i₀ i₀ := hmem.diag_nonneg
    simp only [map_neg, Matrix.neg_apply,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left] at hdiag
    norm_num at hdiag

/-- The SDP spectraplex `{X : Matrix.SymmFrobenius n | X ∈ ProperCone.psdCone n ∧
X.toMatrix.trace = 1}`. -/
def sdpSpectraplex (n : Type*) [Fintype n] : Set (Matrix.SymmFrobenius n) :=
  {X | X ∈ ProperCone.psdCone n ∧ X.toMatrix.trace = 1}

/-- Definitional unfolding of `sdpSpectraplex`. -/
theorem sdpSpectraplex_def (n : Type*) [Fintype n] :
    sdpSpectraplex n = {X | X ∈ ProperCone.psdCone n ∧ X.toMatrix.trace = 1} := rfl

/-- Membership characterization for `sdpSpectraplex n`. -/
@[simp, grind =]
theorem mem_sdpSpectraplex_iff {n : Type*} [Fintype n] {X : Matrix.SymmFrobenius n} :
    X ∈ sdpSpectraplex n ↔ X ∈ ProperCone.psdCone n ∧ X.toMatrix.trace = 1 := .rfl

/-- Identification of `spectraplex (JordanSymm n)` with `sdpSpectraplex n`. -/
theorem mem_spectraplex_jordanSymm_iff {n : Type*} [Fintype n] [DecidableEq n]
    {X : JordanSymm n} : X ∈ spectraplex (JordanSymm n) ↔ X.val ∈ sdpSpectraplex n := by
  rw [mem_spectraplex_iff, JordanSymm.mem_symmetricCone_jordanSymm_iff, mem_sdpSpectraplex_iff,
    JordanSymm.inner_eq, JordanSymm.one_toMatrix, Matrix.one_mul]

/-- **SDP spectraplex projection (Example 3(c))**: given an orthonormal eigenbasis `u` and
nonincreasing eigenvalues `lam` of `B`, the unique projection of `B` onto `sdpSpectraplex (Fin n)`
is `∑ i, (projSimplex lam i) • outerSelf (u i)`. -/
theorem isMinOn_sdpSpectraplex_of_orthonormal {n : ℕ} [NeZero n]
    {B : Matrix.SymmFrobenius (Fin n)} (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {lam : Fin n → ℝ} (hanti : Antitone lam)
    (hB : B = ∑ i : Fin n, lam i • Matrix.SymmFrobenius.outerSelf (u i)) :
    let xiBar := Optimization.projSimplex (WithLp.toLp 2 lam)
    let XBar := ∑ i : Fin n, xiBar i • Matrix.SymmFrobenius.outerSelf (u i)
    XBar ∈ sdpSpectraplex (Fin n) ∧
      IsMinOn (fun X ↦ (1 / 2 : ℝ) * ‖X - B‖ ^ 2) (sdpSpectraplex (Fin n)) XBar ∧
      ∀ X ∈ sdpSpectraplex (Fin n),
        IsMinOn (fun Z ↦ (1 / 2 : ℝ) * ‖Z - B‖ ^ 2) (sdpSpectraplex (Fin n)) X → X = XBar := by
  intro xiBar XBar
  let hcard : CommJordan.jordanRank (JordanSymm (Fin n)) = n :=
    (JordanSymm.jordanRank_jordanSymm (Fin n)).trans (Fintype.card_fin n)
  let e : Fin (CommJordan.jordanRank (JordanSymm (Fin n))) ≃ Fin n := finCongr hcard
  let F : CommJordan.JordanFrame (JordanSymm (Fin n))
      (CommJordan.jordanRank (JordanSymm (Fin n))) :=
    { idem := fun i ↦ ⟨Matrix.SymmFrobenius.outerSelf (u (e i))⟩
      isPrimitive := fun i ↦ JordanSymm.isPrimitiveIdempotent_outerSelf_of_norm_eq_one
        (u.orthonormal.1 (e i))
      orthogonal := fun i j hij ↦
        JordanSymm.outerSelf_jordanMul_of_inner_eq_zero (u.orthonormal.2 (e.injective.ne hij))
      sum_eq_one := JordanSymm.ext <| by
        rw [JordanSymm.sum_val, e.sum_comp fun k ↦ Matrix.SymmFrobenius.outerSelf (u k)]
        simpa only [one_smul] using
          (JordanSymm.sum_outerSelf_eigenbasis (A := (1 : JordanSymm (Fin n)).val) u
            (fun _ ↦ 1) fun k ↦ by simp [JordanSymm.one_toMatrix]).symm }
  let lamLp : EuclideanSpace ℝ (Fin (CommJordan.jordanRank (JordanSymm (Fin n)))) :=
    WithLp.toLp 2 fun i ↦ lam (e i)
  have hB_eq : (⟨B⟩ : JordanSymm (Fin n)) = ∑ i, (lamLp i) • F.idem i := JordanSymm.ext <| by
    simp only [JordanSymm.sum_val, JordanSymm.smul_val]
    exact ((e.sum_comp fun k ↦ lam k • Matrix.SymmFrobenius.outerSelf (u k)).trans hB.symm).symm
  have heig : orderedEigvals (⟨B⟩ : JordanSymm (Fin n)) = lamLp := by
    conv_lhs => rw [hB_eq]; exact orderedEigvals_sum_idem F fun i j hij ↦ hanti hij
  let xiBar' : EuclideanSpace ℝ (Fin (CommJordan.jordanRank (JordanSymm (Fin n)))) :=
    WithLp.toLp 2 fun i ↦ xiBar (e i)
  have hxi_mem : xiBar' ∈ scaledSimplex (CommJordan.jordanRank (JordanSymm (Fin n))) 1 := by
    rw [mem_scaledSimplex_iff, one_div_one]
    have hmem := Optimization.projSimplex_mem (WithLp.toLp 2 lam)
    rw [Optimization.mem_stdSimplex_iff] at hmem
    exact ⟨fun i ↦ hmem.1 (e i), (e.sum_comp xiBar.ofLp).trans hmem.2⟩
  have hxi_min : IsMinOn (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - orderedEigvals (⟨B⟩ : JordanSymm (Fin n))‖ ^ 2)
      (scaledSimplex (CommJordan.jordanRank (JordanSymm (Fin n))) 1) xiBar' := by
    intro ξ hξ; rw [mem_scaledSimplex_iff, one_div_one] at hξ
    let ξ' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ ξ (e.symm j)
    have hξ'_mem : ξ' ∈ Optimization.stdSimplex (Fin n) := by
      rw [Optimization.mem_stdSimplex_iff]
      exact ⟨fun j ↦ hξ.1 (e.symm j), (e.symm.sum_comp ξ.ofLp).trans hξ.2⟩
    have hvi := Optimization.inner_sub_projSimplex_nonpos (WithLp.toLp 2 lam) hξ'_mem
    have hnorm_eq : ∀ w : EuclideanSpace ℝ (Fin (CommJordan.jordanRank (JordanSymm (Fin n)))),
        ‖w - orderedEigvals (⟨B⟩ : JordanSymm (Fin n))‖ ^ 2 =
          ‖WithLp.toLp 2 (fun j ↦ w (e.symm j)) - WithLp.toLp 2 lam‖ ^ 2 := fun w ↦ by
      rw [heig, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      calc ∑ i, (w - lamLp).ofLp i ^ 2
          = ∑ i, (w (e.symm (e i)) - lam (e i)) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by simp [lamLp]
        _ = ∑ j, (w (e.symm j) - lam j) ^ 2 :=
              e.sum_comp fun j ↦ (w (e.symm j) - lam j) ^ 2
    change (1 / 2 : ℝ) * ‖xiBar' - orderedEigvals (⟨B⟩ : JordanSymm (Fin n))‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖ξ - orderedEigvals (⟨B⟩ : JordanSymm (Fin n))‖ ^ 2
    rw [hnorm_eq xiBar', hnorm_eq ξ]
    have hxiBar'_eq : WithLp.toLp 2 (fun j ↦ xiBar' (e.symm j)) = xiBar := by ext j; simp [xiBar']
    rw [hxiBar'_eq]
    have hdiff : ξ' - WithLp.toLp 2 lam = (ξ' - xiBar) - (WithLp.toLp 2 lam - xiBar) := by abel
    have hsq : ‖ξ' - WithLp.toLp 2 lam‖ ^ 2 =
        ‖ξ' - xiBar‖ ^ 2 + ‖xiBar - WithLp.toLp 2 lam‖ ^ 2 -
          2 * ⟪WithLp.toLp 2 lam - xiBar, ξ' - xiBar⟫_ℝ := by
      rw [hdiff, norm_sub_sq_real, norm_sub_rev (WithLp.toLp 2 lam) xiBar, real_inner_comm]; ring
    rw [hsq]; nlinarith [sq_nonneg ‖ξ' - xiBar‖]
  have hproj := isMinOn_spectraplex_of_isMinOn_scaledSimplex
    (JordanSymm.isScalarizable_one_jordanSymm (Fin n)) (hb := by rw [heig]; exact hB_eq)
    hxi_mem hxi_min
  have hXBar_eq : (∑ i, (xiBar' i) • F.idem i).val = XBar := by
    simp only [JordanSymm.sum_val, JordanSymm.smul_val]
    exact e.sum_comp fun j ↦ xiBar j • Matrix.SymmFrobenius.outerSelf (u j)
  have hmem : XBar ∈ sdpSpectraplex (Fin n) := by
    rw [← hXBar_eq, ← mem_spectraplex_jordanSymm_iff]; exact hproj.1
  have hmin : IsMinOn (fun X ↦ (1 / 2 : ℝ) * ‖X - B‖ ^ 2) (sdpSpectraplex (Fin n)) XBar := by
    intro X hX; have hle := hproj.2 (mem_spectraplex_jordanSymm_iff.mpr hX)
    change (1 / 2 : ℝ) * ‖(∑ i, (xiBar' i) • F.idem i).val - B‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖X - B‖ ^ 2 at hle
    rwa [hXBar_eq] at hle
  have hconv : Convex ℝ (sdpSpectraplex (Fin n)) := fun A hA C hC a b ha hb hab ↦
    ⟨(ProperCone.psdCone (Fin n)).add_mem ((ProperCone.psdCone (Fin n)).smul_mem hA.1 ha)
        ((ProperCone.psdCone (Fin n)).smul_mem hC.1 hb),
      by simp only [map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        hA.2, hC.2, mul_one, hab]⟩
  exact ⟨hmem, hmin, fun X hX hXmin ↦ unique_isMinOn_hilbert hconv hX hmem hXmin hmin⟩

/-- Existence form of SDP spectraplex projection (Example 3(c)). -/
theorem exists_eigenvector_proj_sdpSpectraplex {n : ℕ} [NeZero n]
    (B : Matrix.SymmFrobenius (Fin n)) :
    ∃ (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ),
      Antitone lam ∧ B = ∑ i : Fin n, lam i • Matrix.SymmFrobenius.outerSelf (u i) ∧
      (let XBar := ∑ i : Fin n,
        (Optimization.projSimplex (WithLp.toLp 2 lam) i) • Matrix.SymmFrobenius.outerSelf (u i)
       XBar ∈ sdpSpectraplex (Fin n) ∧
        IsMinOn (fun X ↦ (1 / 2 : ℝ) * ‖X - B‖ ^ 2) (sdpSpectraplex (Fin n)) XBar) := by
  have hT : B.toMatrix.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr B.isHermitian_toMatrix
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let u := hT.eigenvectorBasis hcard
  let lam : Fin n → ℝ := hT.eigenvalues hcard
  have hanti : Antitone lam := hT.eigenvalues_antitone hcard
  have hB : B = ∑ i : Fin n, lam i • Matrix.SymmFrobenius.outerSelf (u i) :=
    JordanSymm.sum_outerSelf_eigenbasis u lam fun i ↦ by
      have happly := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hcard i)
      exact happly
  have hproj := isMinOn_sdpSpectraplex_of_orthonormal u hanti hB
  exact ⟨u, lam, hanti, hB, hproj.1, hproj.2.1⟩

end Papers.arxiv_2310_00081
