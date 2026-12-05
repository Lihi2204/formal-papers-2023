module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import PaperLib.LinearAlgebra.GeneralLinearGroup.ScalarCenter
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.RootsOfUnity.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finite.Perm
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Simultaneous Diagonalization, Eigenspace Splitting, and Stabilizer Index Bounds

Linear-algebraic and group-theoretic infrastructure from Sections 1–2 of Emmanuel Breuillard's
exposition of Jordan's theorem on finite subgroups of $\mathrm{GL}_n(\mathbb{C})$
(`arXiv:2305.00722`):

1. **Conjugation and diagonal matrix units**: `conjSubgroup`, `glDiagonal`, and
   `IsSimultaneouslyDiagonalizable`.
2. **Simultaneous diagonalization**: `isSimultaneouslyDiagonalizable_of_commute` and
   `isSimultaneouslyDiagonalizable_of_isMulCommutative`.
3. **Finite-order diagonalizability and $\mathrm{char}(K) \nmid |G|$**
   (Remarks 2–3, lines 223, 238):
   `isDiagonalizable_of_finite_order`, `isDiagonalizable_of_mem_finite_subgroup_complex`, and
   `natCast_card_ne_zero_of_forall_isDiagonalizable`.
4. **Weight-space action and normalizer-to-centralizer bound** (`\eqref{normali}`, line 359):
   `normalizer_centralizer_relIndex_le_factorial` and
   `normalizer_inf_centralizer_relIndex_le_factorial` ($[N_G(F) : C_G(F)] \le n!$).
5. **Scalar subgroup $\Phi$ and $\Phi$-coset stabilizer bound** (line 349):
   `scalarSubgroup`, `scalarSubgroup_le_center`, `scalarSubgroup_le_center_subgroup`,
   `cosetStabilizer`, and `centralizer_relIndex_cosetStabilizer_le` ($[N_G(g\Phi) : C_G(g)] \le n$).
6. **Non-scalar eigenspace decomposition and algebraic-closure descent** (lines 177, 287):
   `exists_block_decomposition_of_not_scalar` and `isDiagonalizable_map_algClosed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Matrix

/-- A square matrix `A : Matrix n n R` is diagonalizable if it is conjugate by an invertible matrix
`P : (Matrix n n R)ˣ` to a diagonal matrix `Matrix.diagonal d`. -/
def IsDiagonalizable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) : Prop :=
  ∃ (P : (Matrix n n R)ˣ) (d : n → R),
    (↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R) = Matrix.diagonal d

/-- Definitional characterization of `Matrix.IsDiagonalizable`. -/
theorem isDiagonalizable_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) :
    A.IsDiagonalizable ↔
      ∃ (P : (Matrix n n R)ˣ) (d : n → R),
        (↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R) = Matrix.diagonal d :=
  Iff.rfl

/-- Every diagonal matrix is diagonalizable. -/
theorem isDiagonalizable_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (d : n → R) : (Matrix.diagonal d).IsDiagonalizable :=
  ⟨1, d, by simp⟩

/-- The identity matrix is diagonalizable. -/
theorem isDiagonalizable_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    (1 : Matrix n n R).IsDiagonalizable :=
  ⟨1, 1, by simp⟩

/-- Diagonalizability is invariant under conjugation by invertible matrices. -/
theorem isDiagonalizable_conj_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (P : (Matrix n n R)ˣ) :
    ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)).IsDiagonalizable ↔ A.IsDiagonalizable := by
  constructor
  · rintro ⟨Q, d, hQ⟩
    refine ⟨P * Q, d, ?_⟩
    simpa [mul_assoc] using hQ
  · rintro ⟨Q, d, hQ⟩
    refine ⟨P⁻¹ * Q, d, ?_⟩
    calc (↑(P⁻¹ * Q)⁻¹ : Matrix n n R) * ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) *
          ((P⁻¹ * Q : (Matrix n n R)ˣ) : Matrix n n R)
        = (↑Q⁻¹ : Matrix n n R) * ((P : Matrix n n R) * (↑P⁻¹ : Matrix n n R)) * A *
            ((P : Matrix n n R) * (↑P⁻¹ : Matrix n n R)) * (Q : Matrix n n R) := by
          simp [mul_assoc]
      _ = (↑Q⁻¹ : Matrix n n R) * A * (Q : Matrix n n R) := by simp [mul_assoc]
      _ = Matrix.diagonal d := hQ

/-- Diagonalizability is invariant under reindexing by an equivalence. -/
theorem isDiagonalizable_submatrix_equiv_iff {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) (e : m ≃ n) :
    (A.submatrix e e).IsDiagonalizable ↔ A.IsDiagonalizable := by
  let φ : Matrix n n R ≃ₐ[R] Matrix m m R := Matrix.reindexAlgEquiv R R e.symm
  have hφ : ∀ M : Matrix n n R, φ M = M.submatrix e e := fun _ ↦ rfl
  have hφ_symm : ∀ M : Matrix m m R, φ.symm M = M.submatrix e.symm e.symm := fun _ ↦ rfl
  constructor
  · rintro ⟨P, d, hP⟩
    let Q : (Matrix n n R)ˣ := Units.mapEquiv φ.symm.toMulEquiv P
    refine ⟨Q, d ∘ e.symm, ?_⟩
    have h1 : (↑Q⁻¹ : Matrix n n R) * A * (Q : Matrix n n R) =
        φ.symm ((↑P⁻¹ : Matrix m m R) * A.submatrix e e * (P : Matrix m m R)) := by
      rw [map_mul, map_mul, ← hφ, φ.symm_apply_apply]
      rfl
    rw [h1, hP, hφ_symm]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, e.symm.injective.ne hij]
  · rintro ⟨P, d, hP⟩
    let Q : (Matrix m m R)ˣ := Units.mapEquiv φ.toMulEquiv P
    refine ⟨Q, d ∘ e, ?_⟩
    have h1 : (↑Q⁻¹ : Matrix m m R) * A.submatrix e e * (Q : Matrix m m R) =
        φ ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) := by
      rw [map_mul, map_mul, ← hφ]
      rfl
    rw [h1, hP, hφ]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, e.injective.ne hij]

/-- Shifting a matrix by a scalar multiple of the identity preserves diagonalizability. -/
theorem isDiagonalizable_sub_smul_one_iff {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) (c : R) :
    (A - c • (1 : Matrix n n R)).IsDiagonalizable ↔ A.IsDiagonalizable := by
  constructor
  · rintro ⟨P, d, hP⟩
    refine ⟨P, fun i ↦ d i + c, ?_⟩
    have h : (↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R) - c • (1 : Matrix n n R) =
        Matrix.diagonal d := by
      simpa [mul_sub, sub_mul, mul_assoc] using hP
    rw [sub_eq_iff_eq_add.mp h]
    ext i j
    rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
  · rintro ⟨P, d, hP⟩
    refine ⟨P, fun i ↦ d i - c, ?_⟩
    have h : (↑P⁻¹ : Matrix n n R) * (A - c • (1 : Matrix n n R)) * (P : Matrix n n R) =
        Matrix.diagonal d - c • (1 : Matrix n n R) := by
      rw [← hP]
      simp [mul_sub, sub_mul, mul_assoc]
    rw [h]
    ext i j
    rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]

/-- Over a reduced commutative ring, a diagonalizable nilpotent matrix is zero. -/
theorem IsDiagonalizable.eq_zero_of_isNilpotent {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsReduced R] {A : Matrix n n R} (hA : A.IsDiagonalizable)
    (hnil : IsNilpotent A) : A = 0 := by
  obtain ⟨P, d, hP⟩ := hA
  obtain ⟨k, hk⟩ := hnil
  have hpow : ∀ m : ℕ, ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) ^ m =
      (↑P⁻¹ : Matrix n n R) * A ^ m * (P : Matrix n n R) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc (↑P⁻¹ : Matrix n n R) * A ^ m * (P : Matrix n n R) *
            ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R))
          = (↑P⁻¹ : Matrix n n R) * A ^ m *
              ((P : Matrix n n R) * (↑P⁻¹ : Matrix n n R)) * A * (P : Matrix n n R) := by
            simp [mul_assoc]
        _ = (↑P⁻¹ : Matrix n n R) * (A ^ m * A) * (P : Matrix n n R) := by simp [mul_assoc]
  have hdk : Matrix.diagonal (d ^ k) = 0 := by
    rw [← Matrix.diagonal_pow, ← hP, hpow k, hk, mul_zero, zero_mul]
  have hd0 : d = 0 := by
    ext i
    have hi : d i ^ k = 0 := by simpa using congrFun (congrFun hdk i) i
    exact IsReduced.eq_zero (d i) ⟨k, hi⟩
  have h0 : (↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R) = 0 := by
    rw [hP, hd0]; simp
  calc A = (P : Matrix n n R) * ((↑P⁻¹ : Matrix n n R) * A * (P : Matrix n n R)) *
        (↑P⁻¹ : Matrix n n R) := by simp [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

/-- Over a field, a matrix is diagonalizable iff the eigenspaces of `A.mulVecLin` span the whole
space. -/
theorem isDiagonalizable_iff_iSup_eigenspace_eq_top {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] (A : Matrix n n K) :
    A.IsDiagonalizable ↔ ⨆ μ : K, Module.End.eigenspace A.mulVecLin μ = ⊤ := by
  constructor
  · rintro ⟨P, d, hP⟩
    rw [eq_top_iff]
    intro v _
    have hAP : A * (P : Matrix n n K) = (P : Matrix n n K) * Matrix.diagonal d := by
      calc A * (P : Matrix n n K)
          = (P : Matrix n n K) * ((↑P⁻¹ : Matrix n n K) * A * (P : Matrix n n K)) := by
            simp [mul_assoc]
        _ = (P : Matrix n n K) * Matrix.diagonal d := by rw [hP]
    let w : n → K := (↑P⁻¹ : Matrix n n K) *ᵥ v
    have hv : v = ∑ j : n, w j • ((P : Matrix n n K) *ᵥ Pi.single j 1) := by
      have hw : (P : Matrix n n K) *ᵥ w = v := by
        simp [w, Matrix.mulVec_mulVec]
      rw [← hw]
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsingle : Pi.single j (w j) = w j • (Pi.single j (1 : K) : n → K) := by
        ext i; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
      rw [hsingle, Matrix.mulVec_smul]
    rw [hv]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem (d j) ?_
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAP,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    congr 1
    ext i
    rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
  · intro htop
    classical
    let S : Set (n → K) := ⋃ μ : K, (Module.End.eigenspace A.mulVecLin μ : Set (n → K))
    have hspanS : Submodule.span K S = ⊤ := by
      rw [Submodule.span_iUnion]
      simpa using htop
    obtain ⟨b, hbS, hspan_b, hli_b⟩ := exists_linearIndependent K S
    rw [hspanS] at hspan_b
    let bas : Module.Basis b K (n → K) := Module.Basis.mk hli_b (by simpa using hspan_b.ge)
    have : Finite b := Module.Finite.finite_basis bas
    have : Fintype b := Fintype.ofFinite b
    have hcard : Fintype.card n = Fintype.card b := by
      have h1 := Module.finrank_eq_card_basis bas
      rw [Module.finrank_pi] at h1
      exact h1
    let bas' : Module.Basis n K (n → K) := bas.reindex (Fintype.equivOfCardEq hcard).symm
    have hmem : ∀ j : n, ∃ μ : K, A *ᵥ bas' j = μ • bas' j := by
      intro j
      have hj : bas' j ∈ S := by
        have h1 : bas' j = ((Fintype.equivOfCardEq hcard j : b) : n → K) := by
          simp [bas', bas]
        rw [h1]
        exact hbS (Fintype.equivOfCardEq hcard j).2
      rcases Set.mem_iUnion.mp hj with ⟨μ, hμ⟩
      exact ⟨μ, by simpa [Matrix.mulVecLin_apply] using Module.End.mem_eigenspace_iff.mp hμ⟩
    choose d hd using hmem
    let f : (n → K) ≃ₗ[K] (n → K) := bas'.equivFun.symm
    let Pmat : Matrix n n K := LinearMap.toMatrix' f.toLinearMap
    let Qmat : Matrix n n K := LinearMap.toMatrix' f.symm.toLinearMap
    have hPQ : Pmat * Qmat = 1 := by
      rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_id]
      congr 1
      apply LinearMap.ext
      intro v
      exact f.apply_symm_apply v
    have hQP : Qmat * Pmat = 1 := by
      rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_id]
      congr 1
      apply LinearMap.ext
      intro v
      exact f.symm_apply_apply v
    let P : (Matrix n n K)ˣ := ⟨Pmat, Qmat, hPQ, hQP⟩
    refine ⟨P, d, ?_⟩
    have hAP : A * Pmat = Pmat * Matrix.diagonal d := by
      have hmul : ∀ j : n, (A * Pmat) *ᵥ Pi.single j 1 =
          (Pmat * Matrix.diagonal d) *ᵥ Pi.single j 1 := by
        intro j
        have hPsingle : Pmat *ᵥ Pi.single j (1 : K) = bas' j := by
          have h1 : Pmat.mulVecLin (Pi.single j 1) = f (Pi.single j 1) := by
            simp [Pmat, ← Matrix.toLin'_apply']
          simpa [Matrix.mulVecLin_apply, f] using h1
        have hdiag : Matrix.diagonal d *ᵥ Pi.single j (1 : K) = d j • Pi.single j 1 := by
          ext i; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]
        rw [← Matrix.mulVec_mulVec, hPsingle, hd j, ← Matrix.mulVec_mulVec, hdiag,
          Matrix.mulVec_smul, hPsingle]
      ext i j
      have hij := congrFun (hmul j) i
      simpa [Matrix.mulVec_single_one] using hij
    change Qmat * A * Pmat = Matrix.diagonal d
    rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

/-- Over an algebraically closed field, a matrix is diagonalizable iff `A.mulVecLin` is
semisimple. -/
theorem isDiagonalizable_iff_isSemisimple {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [IsAlgClosed K] (A : Matrix n n K) :
    A.IsDiagonalizable ↔ Module.End.IsSemisimple A.mulVecLin := by
  rw [isDiagonalizable_iff_iSup_eigenspace_eq_top]
  exact ⟨TauCeti.isSemisimple_of_iSup_eigenspace_eq_top,
    Module.End.IsSemisimple.iSup_eigenspace_eq_top⟩

/-- Over a field, a block-diagonal matrix `fromBlocks A 0 0 B` is diagonalizable iff both blocks
`A` and `B` are diagonalizable. -/
theorem isDiagonalizable_fromBlocks_zero_iff {m n K : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Field K] (A : Matrix m m K) (B : Matrix n n K) :
    (Matrix.fromBlocks A 0 0 B).IsDiagonalizable ↔ A.IsDiagonalizable ∧ B.IsDiagonalizable := by
  constructor
  · intro h
    rw [isDiagonalizable_iff_iSup_eigenspace_eq_top] at h
    rw [isDiagonalizable_iff_iSup_eigenspace_eq_top, isDiagonalizable_iff_iSup_eigenspace_eq_top]
    constructor
    · rw [eq_top_iff]
      intro v _
      let v' : m ⊕ n → K := Sum.elim v 0
      have hv' : v' ∈ ⨆ μ : K, Module.End.eigenspace (Matrix.fromBlocks A 0 0 B).mulVecLin μ := by
        rw [h]; trivial
      let π : (m ⊕ n → K) →ₗ[K] (m → K) :=
        { toFun := fun w ↦ w ∘ Sum.inl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hmap : ∀ μ : K,
          (Module.End.eigenspace (Matrix.fromBlocks A 0 0 B).mulVecLin μ).map π ≤
            Module.End.eigenspace A.mulVecLin μ := by
        rintro μ _ ⟨w, hw, rfl⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hw
        rw [Module.End.mem_eigenspace_iff]
        ext i
        have hi := congrFun hw (Sum.inl i)
        simpa [π, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec] using hi
      have hmem : π v' ∈
          (⨆ μ : K, Module.End.eigenspace (Matrix.fromBlocks A 0 0 B).mulVecLin μ).map π :=
        Submodule.mem_map_of_mem hv'
      rw [Submodule.map_iSup] at hmem
      exact (iSup_mono hmap) hmem
    · rw [eq_top_iff]
      intro v _
      let v' : m ⊕ n → K := Sum.elim 0 v
      have hv' : v' ∈ ⨆ μ : K, Module.End.eigenspace (Matrix.fromBlocks A 0 0 B).mulVecLin μ := by
        rw [h]; trivial
      let π : (m ⊕ n → K) →ₗ[K] (n → K) :=
        { toFun := fun w ↦ w ∘ Sum.inr
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hmap : ∀ μ : K,
          (Module.End.eigenspace (Matrix.fromBlocks A 0 0 B).mulVecLin μ).map π ≤
            Module.End.eigenspace B.mulVecLin μ := by
        rintro μ _ ⟨w, hw, rfl⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hw
        rw [Module.End.mem_eigenspace_iff]
        ext j
        have hj := congrFun hw (Sum.inr j)
        simpa [π, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec] using hj
      have hmem : π v' ∈
          (⨆ μ : K, Module.End.eigenspace (Matrix.fromBlocks A 0 0 B).mulVecLin μ).map π :=
        Submodule.mem_map_of_mem hv'
      rw [Submodule.map_iSup] at hmem
      exact (iSup_mono hmap) hmem
  · rintro ⟨⟨PA, dA, hPA⟩, ⟨PB, dB, hPB⟩⟩
    let P : (Matrix (m ⊕ n) (m ⊕ n) K)ˣ :=
      { val := Matrix.fromBlocks (PA : Matrix m m K) 0 0 (PB : Matrix n n K)
        inv := Matrix.fromBlocks (↑PA⁻¹ : Matrix m m K) 0 0 (↑PB⁻¹ : Matrix n n K)
        val_inv := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
        inv_val := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one] }
    refine ⟨P, Sum.elim dA dB, ?_⟩
    have hblk : Matrix.fromBlocks (↑PA⁻¹ : Matrix m m K) 0 0 (↑PB⁻¹ : Matrix n n K) *
        Matrix.fromBlocks A 0 0 B *
        Matrix.fromBlocks (PA : Matrix m m K) 0 0 (PB : Matrix n n K) =
      Matrix.fromBlocks ((↑PA⁻¹ : Matrix m m K) * A * (PA : Matrix m m K)) 0 0
        ((↑PB⁻¹ : Matrix n n K) * B * (PB : Matrix n n K)) := by
      simp [Matrix.fromBlocks_multiply]
    change Matrix.fromBlocks (↑PA⁻¹ : Matrix m m K) 0 0 (↑PB⁻¹ : Matrix n n K) *
        Matrix.fromBlocks A 0 0 B *
        Matrix.fromBlocks (PA : Matrix m m K) 0 0 (PB : Matrix n n K) =
      Matrix.diagonal (Sum.elim dA dB)
    rw [hblk, hPA, hPB]
    ext (a | b) (a' | b') <;> simp [Matrix.diagonal_apply]

end Matrix

namespace Papers.arxiv_2305_00722

open Matrix
open scoped Polynomial

/-! ### Conjugation and diagonal helpers on `GL (Fin n) K` -/

section Helpers

variable {n : ℕ} {K : Type*} [Field K]

/-- Conjugation `P * H * P⁻¹` of a subgroup `H ≤ GL (Fin n) K` by `P : GL (Fin n) K`. -/
def conjSubgroup (P : GL (Fin n) K) (H : Subgroup (GL (Fin n) K)) : Subgroup (GL (Fin n) K) :=
  H.map (MulAut.conj P).toMonoidHom

/-- Definitional unfolding of `conjSubgroup`. -/
theorem conjSubgroup_def (P : GL (Fin n) K) (H : Subgroup (GL (Fin n) K)) :
    conjSubgroup P H = H.map (MulAut.conj P).toMonoidHom :=
  rfl

@[simp]
theorem mem_conjSubgroup_iff {P g : GL (Fin n) K} {H : Subgroup (GL (Fin n) K)} :
    g ∈ conjSubgroup P H ↔ P⁻¹ * g * P ∈ H := by
  simp only [conjSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨?_, fun hg ↦ ⟨P⁻¹ * g * P, hg, by simp [mul_assoc]⟩⟩
  rintro ⟨h, hh, rfl⟩; simpa [mul_assoc] using hh

/-- Conjugation preserves subgroup cardinality. -/
theorem card_conjSubgroup (P : GL (Fin n) K) (H : Subgroup (GL (Fin n) K)) :
    Nat.card (conjSubgroup P H) = Nat.card H :=
  Nat.card_congr
    (H.equivMapOfInjective (MulAut.conj P).toMonoidHom (MulAut.conj P).injective).toEquiv.symm

/-- Conjugation preserves relative subgroup indices. -/
theorem relIndex_conjSubgroup (P : GL (Fin n) K) (H L : Subgroup (GL (Fin n) K)) :
    (conjSubgroup P H).relIndex (conjSubgroup P L) = H.relIndex L := by
  have hker : (MulAut.conj P).toMonoidHom.ker = ⊥ :=
    (MonoidHom.ker_eq_bot_iff (MulAut.conj P).toMonoidHom).mpr (MulAut.conj P).injective
  rw [conjSubgroup, conjSubgroup, Subgroup.relIndex_map_map, hker, sup_bot_eq, sup_bot_eq]

/-- Diagonal invertible matrix in `GL (Fin n) K` with unit entries `d : Fin n → Kˣ`. -/
def glDiagonal (d : Fin n → Kˣ) : GL (Fin n) K where
  val := Matrix.diagonal fun i ↦ (d i : K)
  inv := Matrix.diagonal fun i ↦ ((d i)⁻¹ : K)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.diagonal_one]
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.diagonal_one]

/-- Definitional unfolding of `glDiagonal`. -/
theorem glDiagonal_def (d : Fin n → Kˣ) :
    (glDiagonal d : Matrix (Fin n) (Fin n) K) = Matrix.diagonal fun i ↦ (d i : K) :=
  rfl

@[simp]
theorem coe_glDiagonal (d : Fin n → Kˣ) :
    (glDiagonal d : Matrix (Fin n) (Fin n) K) = Matrix.diagonal fun i ↦ (d i : K) :=
  rfl

@[simp]
theorem glDiagonal_mul (d₁ d₂ : Fin n → Kˣ) :
    glDiagonal d₁ * glDiagonal d₂ = glDiagonal (d₁ * d₂) := by
  ext i j; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]

@[simp]
theorem glDiagonal_inv (d : Fin n → Kˣ) : (glDiagonal d)⁻¹ = glDiagonal d⁻¹ := by
  apply Units.ext; ext i j; simp [glDiagonal]

@[simp]
theorem glDiagonal_one : glDiagonal (1 : Fin n → Kˣ) = 1 := by
  ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]

@[simp]
theorem glDiagonal_const (c : Kˣ) :
    glDiagonal (fun _ : Fin n ↦ c) = Matrix.GeneralLinearGroup.scalar (Fin n) c := by
  ext i j; simp [Matrix.diagonal_apply, Matrix.scalar_apply]

/-- A subset `S ⊆ GL (Fin n) K` is simultaneously diagonalizable if a single element
`P : GL (Fin n) K` conjugates every `g ∈ S` to a diagonal matrix `glDiagonal (d g)`. -/
def IsSimultaneouslyDiagonalizable (S : Set (GL (Fin n) K)) : Prop :=
  ∃ (P : GL (Fin n) K) (d : GL (Fin n) K → (Fin n → Kˣ)),
    ∀ g ∈ S, P⁻¹ * g * P = glDiagonal (d g)

/-- Definitional unfolding of `IsSimultaneouslyDiagonalizable`. -/
theorem isSimultaneouslyDiagonalizable_def (S : Set (GL (Fin n) K)) :
    IsSimultaneouslyDiagonalizable S =
      ∃ (P : GL (Fin n) K) (d : GL (Fin n) K → (Fin n → Kˣ)),
        ∀ g ∈ S, P⁻¹ * g * P = glDiagonal (d g) :=
  rfl

/-- Simultaneous diagonalizability passes to subsets. -/
theorem IsSimultaneouslyDiagonalizable.mono {S T : Set (GL (Fin n) K)}
    (hT : IsSimultaneouslyDiagonalizable T) (hST : S ⊆ T) :
    IsSimultaneouslyDiagonalizable S := by
  obtain ⟨P, d, hPd⟩ := hT; exact ⟨P, d, fun g hg ↦ hPd g (hST hg)⟩

/-- Every element of a simultaneously diagonalizable set is diagonalizable. -/
theorem IsSimultaneouslyDiagonalizable.isDiagonalizable_of_mem {S : Set (GL (Fin n) K)}
    (hS : IsSimultaneouslyDiagonalizable S) {g : GL (Fin n) K} (hg : g ∈ S) :
    (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable := by
  rw [Matrix.isDiagonalizable_iff]
  obtain ⟨P, d, hPd⟩ := hS
  refine ⟨P, fun i ↦ (d g i : K), ?_⟩
  simpa [Units.val_mul, coe_glDiagonal] using congrArg Units.val (hPd g hg)

end Helpers

/-! ### Block-diagonal units and eigenspace splitting -/

section BlockDecomp

variable {K : Type*} [Field K]

private def fromBlocksGL {r m : ℕ} (A : GL (Fin r) K) (B : GL (Fin m) K) :
    GL (Fin r ⊕ Fin m) K where
  val := Matrix.fromBlocks (A : Matrix (Fin r) (Fin r) K) 0 0 (B : Matrix (Fin m) (Fin m) K)
  inv := Matrix.fromBlocks (↑A⁻¹ : Matrix (Fin r) (Fin r) K) 0 0
    (↑B⁻¹ : Matrix (Fin m) (Fin m) K)
  val_inv := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  inv_val := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

private lemma coe_fromBlocksGL {r m : ℕ} (A : GL (Fin r) K) (B : GL (Fin m) K) :
    (fromBlocksGL A B : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) K) =
      Matrix.fromBlocks (A : Matrix (Fin r) (Fin r) K) 0 0 (B : Matrix (Fin m) (Fin m) K) :=
  rfl

private lemma fromBlocksGL_one {r m : ℕ} :
    fromBlocksGL (1 : GL (Fin r) K) (1 : GL (Fin m) K) = 1 := by
  ext (a | b) (a' | b') <;> simp [coe_fromBlocksGL, Matrix.one_apply]

private lemma fromBlocksGL_mul {r m : ℕ} (A₁ A₂ : GL (Fin r) K) (B₁ B₂ : GL (Fin m) K) :
    fromBlocksGL (A₁ * A₂) (B₁ * B₂) = fromBlocksGL A₁ B₁ * fromBlocksGL A₂ B₂ := by
  apply Units.ext; simp [coe_fromBlocksGL, Matrix.fromBlocks_multiply]

private lemma fromBlocksGL_inv {r m : ℕ} (A : GL (Fin r) K) (B : GL (Fin m) K) :
    (fromBlocksGL A B)⁻¹ = fromBlocksGL A⁻¹ B⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← fromBlocksGL_mul, mul_inv_cancel, mul_inv_cancel, fromBlocksGL_one]

private lemma fromBlocksGL_injective {r m : ℕ} {A₁ A₂ : GL (Fin r) K} {B₁ B₂ : GL (Fin m) K}
    (h : fromBlocksGL A₁ B₁ = fromBlocksGL A₂ B₂) : A₁ = A₂ ∧ B₁ = B₂ := by
  have hmat := congrArg Units.val h
  simp only [coe_fromBlocksGL] at hmat
  refine ⟨?_, ?_⟩ <;> ext i j
  · exact congrFun (congrFun (congrArg (fun M ↦ M.submatrix Sum.inl Sum.inl) hmat) i) j
  · exact congrFun (congrFun (congrArg (fun M ↦ M.submatrix Sum.inr Sum.inr) hmat) i) j

private lemma blocks_isDiagonalizable_of_conj {n r m : ℕ} {g P₀ : GL (Fin n) K}
    {e : Fin r ⊕ Fin m ≃ Fin n} {A : GL (Fin r) K} {B : GL (Fin m) K}
    (hdiag : (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    (hblk : Units.mapEquiv (Matrix.reindexAlgEquiv K K e.symm).toMulEquiv (P₀⁻¹ * g * P₀) =
      fromBlocksGL A B) :
    (A : Matrix (Fin r) (Fin r) K).IsDiagonalizable ∧
      (B : Matrix (Fin m) (Fin m) K).IsDiagonalizable := by
  have hd1 : ((P₀⁻¹ * g * P₀ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).IsDiagonalizable :=
    (Matrix.isDiagonalizable_conj_iff (g : Matrix (Fin n) (Fin n) K) P₀).mpr hdiag
  have hd2 : ((Units.mapEquiv (Matrix.reindexAlgEquiv K K e.symm).toMulEquiv (P₀⁻¹ * g * P₀) :
      GL (Fin r ⊕ Fin m) K) : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) K).IsDiagonalizable :=
    (Matrix.isDiagonalizable_submatrix_equiv_iff _ e).mpr hd1
  rw [hblk, coe_fromBlocksGL, Matrix.isDiagonalizable_fromBlocks_zero_iff] at hd2
  exact hd2

private lemma exists_fromBlocksGL_of_offDiag_zero {r m : ℕ} (X : GL (Fin r ⊕ Fin m) K)
    (h12 : ∀ a b, (X : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) K) (Sum.inl a) (Sum.inr b) = 0)
    (h21 : ∀ b a, (X : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) K) (Sum.inr b) (Sum.inl a) = 0) :
    ∃ (A : GL (Fin r) K) (B : GL (Fin m) K), X = fromBlocksGL A B := by
  let M := (X : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) K)
  let N := (↑X⁻¹ : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) K)
  let A₀ := M.submatrix Sum.inl Sum.inl; let B₀ := M.submatrix Sum.inr Sum.inr
  let C₁ := N.submatrix Sum.inl Sum.inl; let C₂ := N.submatrix Sum.inl Sum.inr
  let C₃ := N.submatrix Sum.inr Sum.inl; let C₄ := N.submatrix Sum.inr Sum.inr
  have hM : M = Matrix.fromBlocks A₀ 0 0 B₀ := by
    ext (a | b) (a' | b') <;> simp [A₀, B₀, M, h12, h21]
  have hN : N = Matrix.fromBlocks C₁ C₂ C₃ C₄ := by ext (a | b) (a' | b') <;> rfl
  have hMN : M * N = 1 := Units.mul_inv X
  have hNM : N * M = 1 := Units.inv_mul X
  rw [hM, hN, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hMN hNM
  have hAC1 : A₀ * C₁ = 1 := by ext i j; simpa using congrFun (congrFun hMN (Sum.inl i)) (Sum.inl j)
  have hC1A : C₁ * A₀ = 1 := by ext i j; simpa using congrFun (congrFun hNM (Sum.inl i)) (Sum.inl j)
  have hBC4 : B₀ * C₄ = 1 := by ext i j; simpa using congrFun (congrFun hMN (Sum.inr i)) (Sum.inr j)
  have hC4B : C₄ * B₀ = 1 := by ext i j; simpa using congrFun (congrFun hNM (Sum.inr i)) (Sum.inr j)
  have hAC2 : A₀ * C₂ = 0 := by ext i j; simpa using congrFun (congrFun hMN (Sum.inl i)) (Sum.inr j)
  have hBC3 : B₀ * C₃ = 0 := by ext i j; simpa using congrFun (congrFun hMN (Sum.inr i)) (Sum.inl j)
  have hC2 : C₂ = 0 := by
    rw [← Matrix.one_mul C₂, ← hC1A, Matrix.mul_assoc, hAC2, Matrix.mul_zero]
  have hC3 : C₃ = 0 := by
    rw [← Matrix.one_mul C₃, ← hC4B, Matrix.mul_assoc, hBC3, Matrix.mul_zero]
  exact ⟨⟨A₀, C₁, hAC1, hC1A⟩, ⟨B₀, C₄, hBC4, hC4B⟩, Units.ext hM⟩

private lemma commute_diagonal_entry_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) K} {d : Fin n → K}
    (hcomm : Commute M (Matrix.diagonal d)) {i j : Fin n} (hd : d i ≠ d j) : M i j = 0 := by
  have hij := congrFun (congrFun hcomm i) j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  rw [mul_comm (d i)] at hij
  by_contra hM
  exact hd (mul_left_cancel₀ hM hij).symm

private lemma exists_eigenspace_split {n : ℕ} {g : GL (Fin n) K}
    (hdiag : (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    (hns : g ∉ (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K).range) :
    ∃ (r : ℕ) (_ : 0 < r ∧ r < n) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
      (P₀ : GL (Fin n) K) (u₀ : Fin n → Kˣ),
      P₀⁻¹ * g * P₀ = glDiagonal u₀ ∧
      ∀ h : GL (Fin n) K, Commute g h →
        ∃ (A : GL (Fin r) K) (B : GL (Fin (n - r)) K),
          Units.mapEquiv (Matrix.reindexAlgEquiv K K e.symm).toMulEquiv (P₀⁻¹ * h * P₀) =
            fromBlocksGL A B := by
  classical
  have hn_pos : 0 < n := by
    by_contra hn0; have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0; subst hn_eq
    exact hns ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨P₀, d₀, hP₀mat⟩ := (Matrix.isDiagonalizable_iff _).mp hdiag
  have hdet_ne : ((↑P₀⁻¹ : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) *
      (P₀ : Matrix (Fin n) (Fin n) K)).det ≠ 0 := by
    rw [← Units.val_mul, ← Units.val_mul]
    let u := P₀⁻¹ * g * P₀
    exact (Matrix.GeneralLinearGroup.det u).ne_zero
  rw [hP₀mat, Matrix.det_diagonal] at hdet_ne
  let u₀ : Fin n → Kˣ := fun i ↦ Units.mk0 (d₀ i)
    fun hdi0 ↦ hdet_ne (Finset.prod_eq_zero (Finset.mem_univ i) hdi0)
  have hg_diag : P₀⁻¹ * g * P₀ = glDiagonal u₀ := Units.ext hP₀mat
  let i₀ : Fin n := ⟨0, hn_pos⟩
  let p : Fin n → Prop := fun i ↦ u₀ i = u₀ i₀
  let I₁ := Finset.univ.filter p; let I₂ := Finset.univ.filter (fun i ↦ ¬ p i)
  let r := I₁.card; let m := I₂.card
  have hrm : r + m = n := by
    simpa [r, m, I₁, I₂] using Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  have hr_pos : 0 < r := Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have hI2_empty : I₂ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hm0)
    have hall_eq : ∀ i : Fin n, u₀ i = u₀ i₀ := by
      intro i; by_contra hne
      have hi : i ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hI2_empty] at hi; exact Finset.notMem_empty i hi
    have hdiag_const : glDiagonal u₀ = Matrix.GeneralLinearGroup.scalar (Fin n) (u₀ i₀) := by
      have hu : u₀ = fun _ ↦ u₀ i₀ := funext hall_eq; rw [hu, glDiagonal_const]
    refine hns ⟨u₀ i₀, ?_⟩
    calc Matrix.GeneralLinearGroup.scalar (Fin n) (u₀ i₀)
        = P₀ * Matrix.GeneralLinearGroup.scalar (Fin n) (u₀ i₀) * P₀⁻¹ := by
            rw [← Matrix.GeneralLinearGroup.scalar_commute]; group
      _ = P₀ * (P₀⁻¹ * g * P₀) * P₀⁻¹ := by rw [← hdiag_const, ← hg_diag]
      _ = g := by group
  have hr_lt : r < n := by omega
  have hm_eq : m = n - r := by omega
  let e₁ : Fin r ≃ {i : Fin n // p i} :=
    (Finset.equivFin I₁).symm.trans (Equiv.subtypeEquivRight fun i ↦ by simp [I₁])
  let e₂ : Fin (n - r) ≃ {i : Fin n // ¬ p i} :=
    ((Finset.equivFinOfCardEq hm_eq).symm).trans (Equiv.subtypeEquivRight fun i ↦ by simp [I₂])
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p)
  refine ⟨r, ⟨hr_pos, hr_lt⟩, e, P₀, u₀, hg_diag, fun h hgh ↦ ?_⟩
  have hcomm_conj : Commute (P₀⁻¹ * h * P₀) (P₀⁻¹ * g * P₀) := by
    rw [Commute, SemiconjBy]
    calc (P₀⁻¹ * h * P₀) * (P₀⁻¹ * g * P₀) = P₀⁻¹ * (h * g) * P₀ := by group
      _ = P₀⁻¹ * (g * h) * P₀ := by rw [hgh.eq.symm]
      _ = (P₀⁻¹ * g * P₀) * (P₀⁻¹ * h * P₀) := by group
  have hu₀_val : (fun i ↦ (u₀ i : K)) = d₀ := rfl
  have hcomm_mat : Commute ((P₀⁻¹ * h * P₀ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      (Matrix.diagonal d₀) := by
    rw [Commute, SemiconjBy]
    simpa [Units.val_mul, hg_diag, coe_glDiagonal, hu₀_val] using congrArg Units.val hcomm_conj
  let φ := Units.mapEquiv (Matrix.reindexAlgEquiv K K e.symm).toMulEquiv
  refine exists_fromBlocksGL_of_offDiag_zero (φ (P₀⁻¹ * h * P₀)) ?_ ?_
  · intro a b; exact commute_diagonal_entry_eq_zero hcomm_mat fun hEq ↦
      (e₂ b).2 ((Units.ext hEq).symm.trans (e₁ a).2)
  · intro b a; exact commute_diagonal_entry_eq_zero hcomm_mat fun hEq ↦
      (e₂ b).2 ((Units.ext hEq).trans (e₁ a).2)

end BlockDecomp

/-! ### Simultaneous diagonalization of commuting families and abelian subgroups -/

section SimDiagThms

variable {K : Type*} [Field K]

/-- Over any field `K`, any family `S ⊆ GL (Fin n) K` of pairwise commuting diagonalizable
elements is simultaneously diagonalizable. -/
theorem isSimultaneouslyDiagonalizable_of_commute {n : ℕ} {S : Set (GL (Fin n) K)}
    (hcomm : ∀ g ∈ S, ∀ h ∈ S, Commute g h)
    (hdiag : ∀ g ∈ S, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable) :
    IsSimultaneouslyDiagonalizable S := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hall_scalar : ∀ g ∈ S, ∃ c : Kˣ, g = Matrix.GeneralLinearGroup.scalar (Fin n) c
    · choose c hc using fun g : S ↦ hall_scalar g.1 g.2
      refine ⟨1, fun g ↦ if hg : g ∈ S then fun _ ↦ c ⟨g, hg⟩ else 1, fun g hg ↦ ?_⟩
      simp only [hg, ↓reduceDIte]; simpa using hc ⟨g, hg⟩
    · push Not at hall_scalar
      obtain ⟨g₀, hg₀S, hg₀_ns⟩ := hall_scalar
      have hg₀_not_range :
          g₀ ∉ (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K).range := by
        rintro ⟨c, rfl⟩; exact hg₀_ns c rfl
      obtain ⟨r, ⟨_, hr_lt⟩, e, P₀, _, _, hsplit⟩ :=
        exists_eigenspace_split (hdiag g₀ hg₀S) hg₀_not_range
      let φ := Units.mapEquiv (Matrix.reindexAlgEquiv K K e.symm).toMulEquiv
      choose uA uB huAB using fun g : S ↦ hsplit g.1 (hcomm g₀ hg₀S g.1 g.2)
      have huAB_comm : ∀ g₁ g₂ : S, Commute (uA g₁) (uA g₂) ∧ Commute (uB g₁) (uB g₂) := by
        intro g₁ g₂
        have hc : Commute (φ (P₀⁻¹ * g₁.1 * P₀)) (φ (P₀⁻¹ * g₂.1 * P₀)) := by
          rw [Commute, SemiconjBy, ← map_mul, ← map_mul]; congr 1
          calc (P₀⁻¹ * g₁.1 * P₀) * (P₀⁻¹ * g₂.1 * P₀) = P₀⁻¹ * (g₁.1 * g₂.1) * P₀ := by group
            _ = P₀⁻¹ * (g₂.1 * g₁.1) * P₀ := by rw [(hcomm g₁.1 g₁.2 g₂.1 g₂.2).eq]
            _ = (P₀⁻¹ * g₂.1 * P₀) * (P₀⁻¹ * g₁.1 * P₀) := by group
        rw [huAB g₁, huAB g₂, Commute, SemiconjBy, ← fromBlocksGL_mul, ← fromBlocksGL_mul] at hc
        exact fromBlocksGL_injective hc
      have huAB_diag : ∀ g : S,
          (uA g : Matrix (Fin r) (Fin r) K).IsDiagonalizable ∧
            (uB g : Matrix (Fin (n - r)) (Fin (n - r)) K).IsDiagonalizable :=
        fun g ↦ blocks_isDiagonalizable_of_conj (hdiag g.1 g.2) (huAB g)
      obtain ⟨PA, dA, hdA⟩ := ih r hr_lt (S := Set.range uA)
        (by rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩; exact (huAB_comm g₁ g₂).1)
        (by rintro _ ⟨g, rfl⟩; exact (huAB_diag g).1)
      obtain ⟨PB, dB, hdB⟩ := ih (n - r) (by omega) (S := Set.range uB)
        (by rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩; exact (huAB_comm g₁ g₂).2)
        (by rintro _ ⟨g, rfl⟩; exact (huAB_diag g).2)
      let Q : GL (Fin n) K := φ.symm (fromBlocksGL PA PB)
      refine ⟨P₀ * Q, fun g ↦ if hg : g ∈ S then
        (Sum.elim (dA (uA ⟨g, hg⟩)) (dB (uB ⟨g, hg⟩))) ∘ e.symm else 1, fun g hg ↦ ?_⟩
      simp only [hg, ↓reduceDIte]; apply φ.injective
      have hdiag_e : φ (glDiagonal ((Sum.elim (dA (uA ⟨g, hg⟩)) (dB (uB ⟨g, hg⟩))) ∘ e.symm)) =
          fromBlocksGL (glDiagonal (dA (uA ⟨g, hg⟩))) (glDiagonal (dB (uB ⟨g, hg⟩))) := by
        ext (a | b) (a' | b') <;>
          simp [φ, coe_fromBlocksGL, reindex_apply, submatrix_apply, Matrix.diagonal_apply,
            e.injective.eq_iff]
      calc φ ((P₀ * Q)⁻¹ * g * (P₀ * Q)) = φ (Q⁻¹ * (P₀⁻¹ * g * P₀) * Q) := by congr 1; group
        _ = (φ Q)⁻¹ * φ (P₀⁻¹ * g * P₀) * φ Q := by simp [map_mul, map_inv]
        _ = (fromBlocksGL PA PB)⁻¹ * fromBlocksGL (uA ⟨g, hg⟩) (uB ⟨g, hg⟩) *
              fromBlocksGL PA PB := by rw [φ.apply_symm_apply, huAB ⟨g, hg⟩]
        _ = fromBlocksGL (PA⁻¹ * uA ⟨g, hg⟩ * PA) (PB⁻¹ * uB ⟨g, hg⟩ * PB) := by
            rw [fromBlocksGL_inv, ← fromBlocksGL_mul, ← fromBlocksGL_mul]
        _ = fromBlocksGL (glDiagonal (dA (uA ⟨g, hg⟩))) (glDiagonal (dB (uB ⟨g, hg⟩))) := by
            rw [hdA (uA ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩, hdB (uB ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩]
        _ = φ (glDiagonal ((Sum.elim (dA (uA ⟨g, hg⟩)) (dB (uB ⟨g, hg⟩))) ∘ e.symm)) :=
            hdiag_e.symm

/-- Every abelian subgroup `A ≤ GL (Fin n) K` whose elements are diagonalizable is
simultaneously diagonalizable. -/
theorem isSimultaneouslyDiagonalizable_of_isMulCommutative {n : ℕ}
    (A : Subgroup (GL (Fin n) K)) [IsMulCommutative A]
    (hdiag : ∀ g ∈ A, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable) :
    IsSimultaneouslyDiagonalizable (A : Set (GL (Fin n) K)) :=
  isSimultaneouslyDiagonalizable_of_commute
    (fun g hg h hh ↦ congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨g, hg⟩ : A) ⟨h, hh⟩))
    hdiag

end SimDiagThms

/-! ### Finite-order diagonalizability and characteristic prime to `|G|` -/

section FiniteOrder

/-- Over an algebraically closed field `K`, any element `g : GL (Fin n) K` of finite order `k`
with `(k : K) ≠ 0` is diagonalizable. -/
theorem isDiagonalizable_of_finite_order {n k : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (hk : (k : K) ≠ 0) {g : GL (Fin n) K} (hgk : g ^ k = 1) :
    (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable := by
  rw [Matrix.isDiagonalizable_iff_isSemisimple]
  let p : K[X] := Polynomial.X ^ k - Polynomial.C 1
  have hp_sq : Squarefree p :=
    (Polynomial.separable_X_pow_sub_C (1 : K) hk one_ne_zero).squarefree
  have hp_ann : Polynomial.aeval (g : Matrix (Fin n) (Fin n) K).mulVecLin p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero]
    have hpow : ∀ m : ℕ, ((g : Matrix (Fin n) (Fin n) K).mulVecLin) ^ m =
        (((g ^ m : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).mulVecLin := by
      intro m; induction m with
      | zero => ext v; simp
      | succ m ih => ext v; simp [pow_succ, ih]
    rw [hpow k, hgk, Units.val_one]; ext v; simp
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp_sq hp_ann

/-- Every element of a finite subgroup `G ≤ GL (Fin n) ℂ` is diagonalizable. -/
theorem isDiagonalizable_of_mem_finite_subgroup_complex {n : ℕ}
    (G : Subgroup (GL (Fin n) ℂ)) [Finite G] {g : GL (Fin n) ℂ} (hg : g ∈ G) :
    (g : Matrix (Fin n) (Fin n) ℂ).IsDiagonalizable := by
  let x : G := ⟨g, hg⟩
  exact isDiagonalizable_of_finite_order
    (Nat.cast_ne_zero.mpr (orderOf_pos x).ne') (congrArg Subtype.val (pow_orderOf_eq_one x))

/-- Over any field `K`, if every element of a finite subgroup `G ≤ GL (Fin n) K` is
diagonalizable, then `Nat.card G` is invertible in `K` (i.e., $\mathrm{char}(K) \nmid |G|$). -/
theorem natCast_card_ne_zero_of_forall_isDiagonalizable {n : ℕ} {K : Type*} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable) :
    (Nat.card G : K) ≠ 0 := by
  by_cases hn0 : n = 0
  · subst hn0; have : Inhabited G := ⟨⟨1, G.one_mem⟩⟩; have : Unique G := Unique.mk' G
    rw [Nat.card_unique, Nat.cast_one]; exact one_ne_zero
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    intro hcard0
    let p : ℕ := ringChar K
    have hdvd : p ∣ Nat.card G := ringChar.dvd hcard0
    have hp_ne : p ≠ 0 := by
      intro hp0; rw [hp0, zero_dvd_iff] at hdvd
      exact Nat.card_ne_zero.mpr ⟨⟨1, G.one_mem⟩, ‹Finite G›⟩ hdvd
    have : NeZero p := ⟨hp_ne⟩; have : CharP K p := ringChar.charP K
    have : Fact p.Prime := CharP.char_is_prime_of_pos K p
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' p hdvd
    let g : GL (Fin n) K := x.1
    have hgp : g ^ p = 1 := congrArg Subtype.val (hx_ord ▸ pow_orderOf_eq_one x)
    have hg_ne : g ≠ 1 := by
      intro hg1; have hx1 : x = 1 := Subtype.ext hg1
      rw [hx1, orderOf_one] at hx_ord; exact (Fact.out : p.Prime).ne_one hx_ord.symm
    have : CharP (Matrix (Fin n) (Fin n) K) p :=
      charP_of_injective_algebraMap (algebraMap K (Matrix (Fin n) (Fin n) K)).injective p
    have hnil : IsNilpotent ((g : Matrix (Fin n) (Fin n) K) - 1) := by
      refine ⟨p, ?_⟩
      rw [sub_pow_char_of_commute p (Commute.one_right _), one_pow]
      have hmatp : (g : Matrix (Fin n) (Fin n) K) ^ p = 1 := by simpa using congrArg Units.val hgp
      rw [hmatp, sub_self]
    have hsub_diag : ((g : Matrix (Fin n) (Fin n) K) - 1).IsDiagonalizable := by
      simpa using (Matrix.isDiagonalizable_sub_smul_one_iff (g : Matrix (Fin n) (Fin n) K) 1).mpr
        (hdiag g x.2)
    exact hg_ne (Units.ext (sub_eq_zero.mp (hsub_diag.eq_zero_of_isNilpotent hnil)))

end FiniteOrder

/-! ### Weight-space action and normalizer-to-centralizer bound -/

section WeightSpaces

variable {n : ℕ} {K : Type*} [Field K]

private lemma normalizer_centralizer_relIndex_le_factorial_of_diagonal
    (F G : Subgroup (GL (Fin n) K))
    (hdiag : ∀ f ∈ F, ∃ d : Fin n → Kˣ, f = glDiagonal d) :
    (Subgroup.centralizer (F : Set (GL (Fin n) K)) ⊓ G).relIndex (Subgroup.normalizer F ⊓ G) ≤
      Nat.factorial n := by
  classical
  choose d hd using fun f : F ↦ hdiag f.1 f.2
  let wt : Fin n → (F → Kˣ) := fun i f ↦ d f i
  let W := Set.range wt
  let NF : Subgroup (GL (Fin n) K) := Subgroup.normalizer (F : Set (GL (Fin n) K))
  have hNF_eq : Subgroup.normalizer F = NF := by ext x; simp [NF, Subgroup.mem_normalizer_iff]
  let conjF : NF → F → F := fun g f ↦
    ⟨g.1⁻¹ * f.1 * g.1,
      (Subgroup.mem_normalizer_iff.mp g.2 (g.1⁻¹ * f.1 * g.1)).mpr (by simp [mul_assoc, f.2])⟩
  have hwt_mem : ∀ (g : NF) (w : W), (fun f : F ↦ w.1 (conjF g f)) ∈ W := by
    rintro g ⟨_, j, rfl⟩
    have hcol : ∃ i : Fin n, (g.1 : Matrix (Fin n) (Fin n) K) i j ≠ 0 := by
      by_contra hall; push Not at hall
      have hmul : (g.1 : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single j 1 = 0 := by ext i; simp [hall i]
      have h0 : (Pi.single j (1 : K) : Fin n → K) = 0 :=
        g.1.toLin.toLinearEquiv.injective (by simpa using hmul)
      have h0j := congrFun h0 j; simp at h0j
    obtain ⟨i, hij⟩ := hcol
    refine ⟨i, funext fun f ↦ ?_⟩
    have hfg : (f.1 : Matrix (Fin n) (Fin n) K) * (g.1 : Matrix (Fin n) (Fin n) K) =
        (g.1 : Matrix (Fin n) (Fin n) K) * ((conjF g f).1 : Matrix (Fin n) (Fin n) K) := by
      have h1 : f.1 * g.1 = g.1 * (conjF g f).1 := by
        change f.1 * g.1 = g.1 * (g.1⁻¹ * f.1 * g.1); group
      simpa [Units.val_mul] using congrArg Units.val h1
    have hentry := congrFun (congrFun hfg i) j
    rw [hd f, hd (conjF g f), coe_glDiagonal, coe_glDiagonal,
      Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (g.1 i j)] at hentry
    exact Units.ext (mul_right_cancel₀ hij hentry)
  let act : NF →* Equiv.Perm W :=
    { toFun := fun g ↦
        { toFun := fun w ↦ ⟨fun f ↦ w.1 (conjF g f), hwt_mem g w⟩
          invFun := fun w ↦ ⟨fun f ↦ w.1 (conjF g⁻¹ f), hwt_mem g⁻¹ w⟩
          left_inv := fun w ↦ Subtype.ext <| funext fun f ↦
            congrArg w.1 (Subtype.ext (by simp [conjF, mul_assoc]))
          right_inv := fun w ↦ Subtype.ext <| funext fun f ↦
            congrArg w.1 (Subtype.ext (by simp [conjF, mul_assoc])) }
      map_one' := Equiv.ext fun w ↦ Subtype.ext <| funext fun f ↦
        congrArg w.1 (Subtype.ext (by simp [conjF]))
      map_mul' := fun g₁ g₂ ↦ Equiv.ext fun w ↦ Subtype.ext <| funext fun f ↦
        congrArg w.1 (Subtype.ext (by simp [conjF, mul_assoc])) }
  let actG : (NF ⊓ G : Subgroup (GL (Fin n) K)) →* Equiv.Perm W :=
    act.comp (Subgroup.inclusion inf_le_left)
  have hker : actG.ker = (Subgroup.centralizer (F : Set (GL (Fin n) K)) ⊓ G).subgroupOf
      (NF ⊓ G) := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    have hgG : g.1 ∈ G := g.2.2
    rw [and_iff_left hgG, Subgroup.mem_centralizer_iff]
    refine ⟨fun hact f hfF ↦ ?_, fun hcent ↦ ?_⟩
    · let f' : F := ⟨f, hfF⟩
      have hw : ∀ i : Fin n, d (conjF ⟨g.1, g.2.1⟩ f') i = d f' i := fun i ↦
        congrFun (congrArg Subtype.val (DFunLike.congr_fun hact ⟨wt i, i, rfl⟩)) f'
      have hconj_eq : conjF ⟨g.1, g.2.1⟩ f' = f' := Subtype.ext <| by
        rw [hd (conjF ⟨g.1, g.2.1⟩ f'), hd f', funext hw]
      have h1 : g.1⁻¹ * f * g.1 = f := congrArg Subtype.val hconj_eq
      calc f * g.1 = g.1 * (g.1⁻¹ * f * g.1) := by group
        _ = g.1 * f := by rw [h1]
    · refine Equiv.ext fun w ↦ Subtype.ext <| funext fun f' ↦ ?_
      rcases w with ⟨_, i, rfl⟩
      have h1 : conjF ⟨g.1, g.2.1⟩ f' = f' := Subtype.ext <| by
        change g.1⁻¹ * f'.1 * g.1 = f'.1
        calc g.1⁻¹ * f'.1 * g.1 = g.1⁻¹ * (f'.1 * g.1) := by group
          _ = g.1⁻¹ * (g.1 * f'.1) := by rw [hcent f'.1 f'.2]
          _ = f'.1 := by group
      exact congrArg (fun x : F ↦ d x i) h1
  have htop : (NF ⊓ G).subgroupOf (NF ⊓ G) = ⊤ := Subgroup.subgroupOf_self _
  rw [hNF_eq, ← Subgroup.relIndex_subgroupOf (le_refl (NF ⊓ G)),
    htop, ← hker, Subgroup.relIndex_ker]
  calc Nat.card ((⊤ : Subgroup ↥(NF ⊓ G)).map actG) ≤
        Nat.card (⊤ : Subgroup (Equiv.Perm W)) := Subgroup.card_le_of_le le_top
    _ = Nat.card (Equiv.Perm W) := Nat.card_congr (Equiv.Set.univ _)
    _ = Fintype.card (Equiv.Perm W) := Nat.card_eq_fintype_card
    _ = Nat.factorial (Fintype.card W) := Fintype.card_perm
    _ ≤ Nat.factorial n := Nat.factorial_le (by simpa [W] using Fintype.card_range_le wt)

/-- If `F ≤ GL (Fin n) K` is simultaneously diagonalizable and `G ≤ GL (Fin n) K`, then
`[N_G(F) : C_G(F)] ≤ n!`. -/
theorem normalizer_inf_centralizer_relIndex_le_factorial (F G : Subgroup (GL (Fin n) K))
    (hF : IsSimultaneouslyDiagonalizable (F : Set (GL (Fin n) K))) :
    (Subgroup.centralizer (F : Set (GL (Fin n) K)) ⊓ G).relIndex (Subgroup.normalizer F ⊓ G) ≤
      Nat.factorial n := by
  obtain ⟨P, d, hPd⟩ := hF
  let F' := conjSubgroup P⁻¹ F; let G' := conjSubgroup P⁻¹ G
  have hF'_diag : ∀ f' ∈ F', ∃ df : Fin n → Kˣ, f' = glDiagonal df := by
    intro f' hf'; rw [mem_conjSubgroup_iff, inv_inv] at hf'
    refine ⟨d (P * f' * P⁻¹), ?_⟩; simpa [mul_assoc] using hPd (P * f' * P⁻¹) hf'
  have hnorm : conjSubgroup P⁻¹ (Subgroup.normalizer F) = Subgroup.normalizer F' := by
    ext x; simp only [mem_conjSubgroup_iff, inv_inv, Subgroup.mem_normalizer_iff]
    refine ⟨fun hx f' ↦ ?_, fun hx f ↦ ?_⟩
    · rw [mem_conjSubgroup_iff, inv_inv, hx]; simp [F', mul_assoc]
    · have h1 := hx (P⁻¹ * f * P); simp only [F', mem_conjSubgroup_iff, inv_inv] at h1
      simpa [mul_assoc] using h1
  have hcent : conjSubgroup P⁻¹ (Subgroup.centralizer (F : Set (GL (Fin n) K))) =
      Subgroup.centralizer (F' : Set (GL (Fin n) K)) := by
    ext x; simp only [mem_conjSubgroup_iff, inv_inv, SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    refine ⟨fun hx f' hf' ↦ ?_, fun hx f hf ↦ ?_⟩
    · rw [mem_conjSubgroup_iff, inv_inv] at hf'
      have h1 := hx (P * f' * P⁻¹) hf'
      calc f' * x = P⁻¹ * ((P * f' * P⁻¹) * (P * x * P⁻¹)) * P := by group
        _ = P⁻¹ * ((P * x * P⁻¹) * (P * f' * P⁻¹)) * P := by rw [h1]
        _ = x * f' := by group
    · have hf' : P⁻¹ * f * P ∈ F' := by simpa [F', mul_assoc] using hf
      have h1 := hx (P⁻¹ * f * P) hf'
      calc f * (P * x * P⁻¹) = P * ((P⁻¹ * f * P) * x) * P⁻¹ := by group
        _ = P * (x * (P⁻¹ * f * P)) * P⁻¹ := by rw [h1]
        _ = (P * x * P⁻¹) * f := by group
  have hinf_norm : conjSubgroup P⁻¹ (Subgroup.normalizer F ⊓ G) = Subgroup.normalizer F' ⊓ G' := by
    ext x; simp [← hnorm, G']
  have hinf_cent : conjSubgroup P⁻¹ (Subgroup.centralizer (F : Set (GL (Fin n) K)) ⊓ G) =
      Subgroup.centralizer (F' : Set (GL (Fin n) K)) ⊓ G' := by
    ext x; simp [← hcent, G']
  rw [← relIndex_conjSubgroup P⁻¹, hinf_cent, hinf_norm]
  exact normalizer_centralizer_relIndex_le_factorial_of_diagonal F' G' hF'_diag

/-- If `F ≤ GL (Fin n) K` is simultaneously diagonalizable, then
`[N_{\mathrm{GL}_n(K)}(F) : C_{\mathrm{GL}_n(K)}(F)] ≤ n!`. -/
theorem normalizer_centralizer_relIndex_le_factorial (F : Subgroup (GL (Fin n) K))
    (hF : IsSimultaneouslyDiagonalizable (F : Set (GL (Fin n) K))) :
    (Subgroup.centralizer (F : Set (GL (Fin n) K))).relIndex (Subgroup.normalizer F) ≤
      Nat.factorial n := by
  simpa using normalizer_inf_centralizer_relIndex_le_factorial F ⊤ hF

end WeightSpaces

/-! ### Scalar subgroup `Φ` and coset stabilizer bound -/

section CosetStabilizer

variable {n : ℕ} {K : Type*} [Field K]

/-- The subgroup `Φ = Z(GL (Fin n) K) ∩ G` of scalar matrices in `G ≤ GL (Fin n) K`. -/
def scalarSubgroup (G : Subgroup (GL (Fin n) K)) : Subgroup (GL (Fin n) K) :=
  (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K).range ⊓ G

/-- Definitional unfolding of `scalarSubgroup`. -/
theorem scalarSubgroup_def (G : Subgroup (GL (Fin n) K)) :
    scalarSubgroup G =
      (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K).range ⊓ G :=
  rfl

@[simp]
theorem mem_scalarSubgroup_iff {G : Subgroup (GL (Fin n) K)} {g : GL (Fin n) K} :
    g ∈ scalarSubgroup G ↔
      (∃ c : Kˣ, Matrix.GeneralLinearGroup.scalar (Fin n) c = g) ∧ g ∈ G :=
  Iff.rfl

/-- Every element of `scalarSubgroup G` lies in the center of `GL (Fin n) K`. -/
theorem scalarSubgroup_le_center (G : Subgroup (GL (Fin n) K)) :
    scalarSubgroup G ≤ Subgroup.center (GL (Fin n) K) := by
  rintro _ ⟨⟨c, rfl⟩, _⟩
  exact Subgroup.mem_center_iff.mpr fun g ↦ (Matrix.GeneralLinearGroup.scalar_commute c g).symm

/-- Every element of `scalarSubgroup G` is central in `G`. -/
theorem scalarSubgroup_le_center_subgroup (G : Subgroup (GL (Fin n) K)) :
    (scalarSubgroup G).subgroupOf G ≤ Subgroup.center G := by
  intro x hx; rw [Subgroup.mem_center_iff]; intro y
  exact Subtype.ext (Subgroup.mem_center_iff.mp (scalarSubgroup_le_center G hx) y.1)

/-- The stabilizer `N_G(gΦ) = {h ∈ G | ∃ φ ∈ Φ, h * g * h⁻¹ = g * φ}` of the coset `gΦ` under
conjugation by `G`. -/
def cosetStabilizer (G : Subgroup (GL (Fin n) K)) (g : GL (Fin n) K) :
    Subgroup (GL (Fin n) K) where
  carrier := {h ∈ G | ∃ φ ∈ scalarSubgroup G, h * g * h⁻¹ = g * φ}
  mul_mem' := by
    rintro a b ⟨haG, φ₁, hφ₁, ha⟩ ⟨hbG, φ₂, hφ₂, hb⟩
    refine ⟨G.mul_mem haG hbG, φ₁ * φ₂, (scalarSubgroup G).mul_mem hφ₁ hφ₂, ?_⟩
    have hcomm : a * φ₂ * a⁻¹ = φ₂ := by
      have h := Subgroup.mem_center_iff.mp (scalarSubgroup_le_center G hφ₂) a
      calc a * φ₂ * a⁻¹ = (φ₂ * a) * a⁻¹ := by rw [h]
        _ = φ₂ := by group
    calc (a * b) * g * (a * b)⁻¹ = a * (b * g * b⁻¹) * a⁻¹ := by group
      _ = a * (g * φ₂) * a⁻¹ := by rw [hb]
      _ = (a * g * a⁻¹) * (a * φ₂ * a⁻¹) := by group
      _ = g * (φ₁ * φ₂) := by rw [ha, hcomm]; group
  one_mem' := ⟨G.one_mem, 1, (scalarSubgroup G).one_mem, by simp⟩
  inv_mem' := by
    rintro a ⟨haG, φ, hφ, ha⟩
    refine ⟨G.inv_mem haG, φ⁻¹, (scalarSubgroup G).inv_mem hφ, ?_⟩
    have hcomm : a⁻¹ * φ * a = φ := by
      rw [Subgroup.mem_center_iff.mp (scalarSubgroup_le_center G hφ) a⁻¹]; group
    have hconj : a⁻¹ * (g * φ) * a = a⁻¹ * g * a * φ := by
      calc a⁻¹ * (g * φ) * a = a⁻¹ * g * (a * (a⁻¹ * φ * a)) := by group
        _ = a⁻¹ * g * a * φ := by rw [hcomm]; group
    calc a⁻¹ * g * a⁻¹⁻¹ = a⁻¹ * g * a := by group
      _ = a⁻¹ * g * a * φ * φ⁻¹ := by group
      _ = a⁻¹ * (g * φ) * a * φ⁻¹ := by rw [← hconj]
      _ = a⁻¹ * (a * g * a⁻¹) * a * φ⁻¹ := by rw [ha]
      _ = g * φ⁻¹ := by group

/-- Definitional unfolding of `cosetStabilizer`. -/
theorem cosetStabilizer_def (G : Subgroup (GL (Fin n) K)) (g : GL (Fin n) K) :
    (cosetStabilizer G g : Set (GL (Fin n) K)) =
      {h ∈ G | ∃ φ ∈ scalarSubgroup G, h * g * h⁻¹ = g * φ} :=
  rfl

@[simp]
theorem mem_cosetStabilizer_iff {G : Subgroup (GL (Fin n) K)} {g h : GL (Fin n) K} :
    h ∈ cosetStabilizer G g ↔ h ∈ G ∧ ∃ φ ∈ scalarSubgroup G, h * g * h⁻¹ = g * φ :=
  Iff.rfl

/-- For `1 ≤ n`, the centralizer `C_G(g)` has index at most `n` in the coset stabilizer
`N_G(gΦ)`. -/
theorem centralizer_relIndex_cosetStabilizer_le (hn : 1 ≤ n)
    (G : Subgroup (GL (Fin n) K)) (g : GL (Fin n) K) :
    (Subgroup.centralizer ({g} : Set (GL (Fin n) K))).relIndex (cosetStabilizer G g) ≤ n := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  have hscalar_inj :
      Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K) := by
    intro c₁ c₂ hc
    have h00 :
        (Matrix.GeneralLinearGroup.scalar (Fin n) c₁ : Matrix (Fin n) (Fin n) K) i₀ i₀ =
          (Matrix.GeneralLinearGroup.scalar (Fin n) c₂ : Matrix (Fin n) (Fin n) K) i₀ i₀ :=
      congrFun (congrFun
        (congrArg (fun x : GL (Fin n) K ↦ (x : Matrix (Fin n) (Fin n) K)) hc) i₀) i₀
    change (c₁ : K) = (c₂ : K) at h00; exact Units.ext h00
  have hex_c : ∀ h : cosetStabilizer G g, ∃ c : Kˣ,
      h.1 * g * h.1⁻¹ = g * Matrix.GeneralLinearGroup.scalar (Fin n) c := by
    rintro ⟨h, _, φ, ⟨⟨c, rfl⟩, _⟩, hh⟩; exact ⟨c, hh⟩
  choose c hc using hex_c
  have hc_pow : ∀ h : cosetStabilizer G g, c h ∈ rootsOfUnity n K := by
    intro h; rw [mem_rootsOfUnity]
    have hdet := congrArg Matrix.GeneralLinearGroup.det (hc h)
    simp only [map_mul, map_inv, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hdet
    have hdet_lhs : Matrix.GeneralLinearGroup.det h.1 * Matrix.GeneralLinearGroup.det g *
        (Matrix.GeneralLinearGroup.det h.1)⁻¹ = Matrix.GeneralLinearGroup.det g := by
      rw [mul_comm (Matrix.GeneralLinearGroup.det h.1), mul_assoc, mul_inv_cancel, mul_one]
    rw [hdet_lhs] at hdet
    exact mul_left_cancel (hdet.symm.trans (mul_one _).symm)
  let ψ : cosetStabilizer G g →* rootsOfUnity n K :=
    { toFun := fun h ↦ ⟨c h, hc_pow h⟩
      map_one' := by
        apply Subtype.ext; apply hscalar_inj; apply mul_left_cancel (a := g); rw [← hc 1]; simp
      map_mul' := fun h₁ h₂ ↦ by
        apply Subtype.ext; apply hscalar_inj; apply mul_left_cancel (a := g)
        simp only [Subgroup.coe_mul, map_mul]
        rw [← hc (h₁ * h₂), ← mul_assoc, ← hc h₁]
        calc (h₁ * h₂ : cosetStabilizer G g).1 * g * (h₁ * h₂ : cosetStabilizer G g).1⁻¹
            = h₁.1 * (h₂.1 * g * h₂.1⁻¹) * h₁.1⁻¹ := by
                change (h₁.1 * h₂.1) * g * (h₁.1 * h₂.1)⁻¹ = h₁.1 * (h₂.1 * g * h₂.1⁻¹) * h₁.1⁻¹
                group
          _ = h₁.1 * (g * Matrix.GeneralLinearGroup.scalar (Fin n) (c h₂)) * h₁.1⁻¹ := by
                rw [hc h₂]
          _ = (h₁.1 * g * h₁.1⁻¹) *
                (h₁.1 * Matrix.GeneralLinearGroup.scalar (Fin n) (c h₂) * h₁.1⁻¹) := by group
          _ = (h₁.1 * g * h₁.1⁻¹) * Matrix.GeneralLinearGroup.scalar (Fin n) (c h₂) := by
                rw [← Matrix.GeneralLinearGroup.scalar_commute]; group }
  have hker : ψ.ker =
      (Subgroup.centralizer ({g} : Set (GL (Fin n) K))).subgroupOf (cosetStabilizer G g) := by
    ext h
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq]
    rw [Subtype.ext_iff]; change c h = 1 ↔ g * h.1 = h.1 * g
    refine ⟨fun hc1 ↦ ?_, fun hcomm ↦ ?_⟩
    · have hconj : h.1 * g * h.1⁻¹ = g := by simpa [hc1] using hc h
      calc g * h.1 = (h.1 * g * h.1⁻¹) * h.1 := by rw [hconj]
        _ = h.1 * g := by group
    · apply hscalar_inj; apply mul_left_cancel (a := g); rw [← hc h, map_one, mul_one]
      calc h.1 * g * h.1⁻¹ = (g * h.1) * h.1⁻¹ := by rw [hcomm]
        _ = g := by group
  have : NeZero n := ⟨by omega⟩
  have htop : (cosetStabilizer G g).subgroupOf (cosetStabilizer G g) = ⊤ :=
    Subgroup.subgroupOf_self _
  rw [← Subgroup.relIndex_subgroupOf (le_refl (cosetStabilizer G g)),
    htop, ← hker, Subgroup.relIndex_ker]
  calc Nat.card ((⊤ : Subgroup (cosetStabilizer G g)).map ψ) ≤
        Nat.card (⊤ : Subgroup (rootsOfUnity n K)) := Subgroup.card_le_of_le le_top
    _ = Nat.card (rootsOfUnity n K) := Nat.card_congr (Equiv.Set.univ _)
    _ ≤ n := card_rootsOfUnity K n

end CosetStabilizer

/-! ### Non-scalar eigenspace decomposition and algebraic-closure descent -/

section SplittingAndClosure

/-- If `g : GL (Fin n) K` is diagonalizable and non-scalar, then its centralizer
`C_{\mathrm{GL}_n(K)}(g)` embeds into `GL (Fin r) K × GL (Fin (n - r)) K` for some
`0 < r < n` via diagonalizability-preserving block projections. -/
theorem exists_block_decomposition_of_not_scalar {n : ℕ} {K : Type*} [Field K]
    {g : GL (Fin n) K}
    (hdiag : (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    (hns : g ∉ (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K).range) :
    ∃ (r : ℕ) (_ : 0 < r ∧ r < n)
      (projLeft : Subgroup.centralizer ({g} : Set (GL (Fin n) K)) →* GL (Fin r) K)
      (projRight : Subgroup.centralizer ({g} : Set (GL (Fin n) K)) →* GL (Fin (n - r)) K),
      Function.Injective (projLeft.prod projRight) ∧
        ∀ h : Subgroup.centralizer ({g} : Set (GL (Fin n) K)),
          (h.1 : Matrix (Fin n) (Fin n) K).IsDiagonalizable →
          (projLeft h : Matrix (Fin r) (Fin r) K).IsDiagonalizable ∧
            (projRight h : Matrix (Fin (n - r)) (Fin (n - r)) K).IsDiagonalizable := by
  classical
  obtain ⟨r, hr, e, P₀, _, _, hsplit⟩ := exists_eigenspace_split hdiag hns
  let φ := Units.mapEquiv (Matrix.reindexAlgEquiv K K e.symm).toMulEquiv
  choose uA uB huAB using fun h : Subgroup.centralizer ({g} : Set (GL (Fin n) K)) ↦
    hsplit h.1 (Subgroup.mem_centralizer_iff.mp h.2 g rfl)
  have hmul_blk : ∀ h₁ h₂ : Subgroup.centralizer ({g} : Set (GL (Fin n) K)),
      uA (h₁ * h₂) = uA h₁ * uA h₂ ∧ uB (h₁ * h₂) = uB h₁ * uB h₂ := by
    intro h₁ h₂; refine fromBlocksGL_injective ?_
    rw [← huAB (h₁ * h₂), fromBlocksGL_mul, ← huAB h₁, ← huAB h₂, ← map_mul]; congr 1
    change P₀⁻¹ * (h₁.1 * h₂.1) * P₀ = (P₀⁻¹ * h₁.1 * P₀) * (P₀⁻¹ * h₂.1 * P₀); group
  have hone_blk : uA 1 = 1 ∧ uB 1 = 1 :=
    fromBlocksGL_injective (by rw [← huAB 1, fromBlocksGL_one]; simp)
  let projLeft : Subgroup.centralizer ({g} : Set (GL (Fin n) K)) →* GL (Fin r) K :=
    { toFun := uA, map_one' := hone_blk.1, map_mul' := fun h₁ h₂ ↦ (hmul_blk h₁ h₂).1 }
  let projRight : Subgroup.centralizer ({g} : Set (GL (Fin n) K)) →* GL (Fin (n - r)) K :=
    { toFun := uB, map_one' := hone_blk.2, map_mul' := fun h₁ h₂ ↦ (hmul_blk h₁ h₂).2 }
  refine ⟨r, hr, projLeft, projRight, ?_, ?_⟩
  · intro h₁ h₂ hprod
    have hA : uA h₁ = uA h₂ := congrArg Prod.fst hprod
    have hB : uB h₁ = uB h₂ := congrArg Prod.snd hprod
    have hconj : P₀⁻¹ * h₁.1 * P₀ = P₀⁻¹ * h₂.1 * P₀ :=
      φ.injective (by rw [huAB h₁, huAB h₂, hA, hB])
    ext1
    calc h₁.1 = P₀ * (P₀⁻¹ * h₁.1 * P₀) * P₀⁻¹ := by group
      _ = P₀ * (P₀⁻¹ * h₂.1 * P₀) * P₀⁻¹ := by rw [hconj]
      _ = h₂.1 := by group
  · exact fun h hh_diag ↦ blocks_isDiagonalizable_of_conj hh_diag (huAB h)

/-- Mapping a diagonalizable matrix along a commutative-ring homomorphism preserves
diagonalizability. -/
theorem isDiagonalizable_map {m R S : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [CommRing S] (f : R →+* S) {A : Matrix m m R}
    (hA : A.IsDiagonalizable) :
    (A.map f).IsDiagonalizable := by
  obtain ⟨P, d, hP⟩ := (Matrix.isDiagonalizable_iff A).mp hA
  rw [Matrix.isDiagonalizable_iff]
  let Pf : (Matrix m m S)ˣ := Units.map f.mapMatrix.toMonoidHom P
  refine ⟨Pf, f ∘ d, ?_⟩
  have h1 : (↑Pf⁻¹ : Matrix m m S) * A.map f * (Pf : Matrix m m S) =
      ((↑P⁻¹ : Matrix m m R) * A * (P : Matrix m m R)).map f := by
    change f.mapMatrix (↑P⁻¹ : Matrix m m R) * f.mapMatrix A * f.mapMatrix (P : Matrix m m R) =
      f.mapMatrix ((↑P⁻¹ : Matrix m m R) * A * (P : Matrix m m R))
    simp [map_mul]
  rw [h1, hP]
  ext i j; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij]]

/-- A diagonalizable matrix over `K` remains diagonalizable over `AlgebraicClosure K`. -/
theorem isDiagonalizable_map_algClosed {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsDiagonalizable) :
    (A.map (algebraMap K (AlgebraicClosure K))).IsDiagonalizable :=
  isDiagonalizable_map (algebraMap K (AlgebraicClosure K)) hA

end SplittingAndClosure

end Papers.arxiv_2305_00722
