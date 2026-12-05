module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnat Masalkar, Anil Khairnar, Anita
   Lande, Lata Kadam, "On spectrum of the zero-divisor graph of matrix ring", arXiv:2312.09934,
   https://arxiv.org/abs/2312.09934. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.WeightedSpectrum.Equitable
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2312_09934.Defs

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Adjacency Spectra of Induced Subgraphs `H₁` and `H₂` (`arXiv:2312.09934`)

Formalizes the block determinant lemma and the spectra of `H₁` and `H₂` from Section 2 of
Masalkar–Khairnar–Lande–Kadam, *"On spectrum of the zero-divisor graph of matrix ring"*
(`arXiv:2312.09934v1`, lines 241–328; `H₃` is in `Papers/arxiv_2312_09934/SubgraphH3Spectrum.lean`):
- **Constant-diagonal block determinant (`\label{lem1.5}`, lines 241–246)**: defines
  `blockConstDiag n C B` and proves `(blockConstDiag n C B).det = (C + (n - 1 : R) • B).det *
  (C - B).det ^ (n - 1)` over every commutative ring `R` for `1 ≤ n`.
- **Spectrum and bipartiteness of `H₁` (lines 268–286)**: derives the exact characteristic
  polynomial `(X - (n + 1)) * (X + (n + 1)) * (X - (n - 1)) * (X + (n - 1)) * (X - 1)^(2n - 2) *
  (X + 1)^(2n - 2)` and real eigenvalue multiset of `(subgraphH1 F).adjMatrix ℝ` for every finite
  field `F`, proves `2`-colorability `Nonempty ((subgraphH1 F).Coloring (Fin 2))` for every field
  `F`, and refutes the paper's misstated multiset on `F = ZMod 2` (`n = 1`).
- **Spectrum of `H₂` (`\label{lem3.9}`, lines 295–328)**: proves the closed-form characteristic
  polynomial `(X - 1)^(2n - 1) * (X + 1)^(2n - 2) * (X + n + 1)^2 * (X^2 - (n - 1) X - 2n) *
  (X^3 - (n + 2) X^2 - (3n + 3) X - (2n - 4))` of `(subgraphH2 F).adjMatrix ℝ` for every finite
  field `F`, and refutes the paper's `4n - 1`-element spectrum on `F = ZMod 2` (`n = 1`).

## Main declarations

- **Block determinant**: `blockConstDiag`, `blockConstDiag_def`,
  `blockConstDiag_apply`, `det_blockConstDiag`, `det_fromBlocks_blockConstDiag`,
  `det_fromBlocks_mul_pow_eq_schur`, `det_fin_four`.
- **Subgraph `H₁` spectrum and bipartiteness**: `h1DiagBlock`, `h1DiagBlock_apply`, `h1OffBlock`,
  `h1OffBlock_apply`, `isHermitian_adjMatrix_subgraphH1`, `charpoly_adjMatrix_subgraphH1`,
  `roots_charpoly_adjMatrix_subgraphH1`, `charpoly_adjMatrix_subgraphH1_zmod_two`,
  `roots_charpoly_adjMatrix_subgraphH1_zmod_two`,
  `card_roots_charpoly_adjMatrix_subgraphH1_zmod_two_ne`,
  `nonempty_coloring_subgraphH1`, `colorable_subgraphH1`.
- **Subgraph `H₂` spectrum**: `h2A0Block`, `h2A0Block_apply`, `h2LBlock`,
  `h2LBlock_apply`, `h2A0CharmatrixAdj`, `h2A0CharmatrixAdj_apply`, `h2A0Charmatrix_det`,
  `h2A0Charmatrix_det_ne_zero`, `h2A0Charmatrix_mul_adj`, `isHermitian_adjMatrix_subgraphH2`,
  `charpoly_adjMatrix_subgraphH2`, `charpoly_adjMatrix_subgraphH2_zmod_two`,
  `natDegree_charpoly_adjMatrix_subgraphH2_zmod_two`,
  `eval_charpoly_adjMatrix_subgraphH2_zmod_two_neg_one`.

## Source correspondence

Corresponds to `Spectra_paper_cco.tex` (lines 241–328):
- `\label{lem1.5}` (lines 241–246): `blockConstDiag`, `det_blockConstDiag`.
- Lines 268–279 (`H₁` spectrum): `charpoly_adjMatrix_subgraphH1`,
  `roots_charpoly_adjMatrix_subgraphH1`, `charpoly_adjMatrix_subgraphH1_zmod_two`,
  `roots_charpoly_adjMatrix_subgraphH1_zmod_two`,
  `card_roots_charpoly_adjMatrix_subgraphH1_zmod_two_ne`.
- Lines 281–286 (`H₁` bipartite corollary): `nonempty_coloring_subgraphH1`,
  `colorable_subgraphH1`.
- `\label{lem3.9}` (lines 295–328, `H₂` spectrum): `charpoly_adjMatrix_subgraphH2`,
  `charpoly_adjMatrix_subgraphH2_zmod_two`, `natDegree_charpoly_adjMatrix_subgraphH2_zmod_two`,
  `eval_charpoly_adjMatrix_subgraphH2_zmod_two_neg_one`.

## Formalization Notes

1. In the `H₁` spectrum lemma (lines 268–279), the proof writes `det(xI - D + (n - 1)C)` with a
   plus sign instead of `det(xI - (D + (n - 1)C))` and states a multiset of `4n + 4` eigenvalues
   `{(n-1)¹, (n-3)¹, 1^{2n}, (-1)^{2n}, (-n+3)¹, (-n+1)¹}`, whereas `H₁` has `4n` vertices and
   spectrum `{(n+1)¹, (-(n+1))¹, (n-1)¹, (-(n-1))¹, 1^{2n-2}, (-1)^{2n-2}}` (at `n = 1` on `ZMod 2`,
   `4 ≠ 8` and `0` is an eigenvalue of multiplicity `2`).
2. In `\label{lem3.9}` (lines 295–328), the claimed factored characteristic polynomial has degree
   `4n + 2` instead of `4n + 4` and the listed multiset omits one copy of `-n`, leaving `4n - 1`
   eigenvalues; on `ZMod 2` (`n = 1`), `deg charpoly = 8 ≠ 3` and `-n = -1` is not a root
   (`eval (-1) = 8 ≠ 0`).
-/

namespace Papers.arxiv_2312_09934

public section

open scoped Matrix Polynomial

/-! ### 1. Constant-Diagonal Block Determinant (`\label{lem1.5}`, lines 241–246) -/

section BlockConstantDiagonal

/-- The `n × n` block matrix with diagonal blocks `C` and off-diagonal blocks `B`. -/
@[expose] def blockConstDiag {ι R : Type*} (n : ℕ) (C B : Matrix ι ι R) :
    Matrix (Fin n × ι) (Fin n × ι) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then C p.2 q.2 else B p.2 q.2

/-- Definitional unfolding of `blockConstDiag`. -/
theorem blockConstDiag_def {ι R : Type*} (n : ℕ) (C B : Matrix ι ι R) :
    blockConstDiag n C B = Matrix.of fun p q ↦ if p.1 = q.1 then C p.2 q.2 else B p.2 q.2 :=
  rfl

/-- Entrywise evaluation of `blockConstDiag`. -/
@[simp, grind =]
theorem blockConstDiag_apply {ι R : Type*} (n : ℕ) (C B : Matrix ι ι R) (p q : Fin n × ι) :
    blockConstDiag n C B p q = if p.1 = q.1 then C p.2 q.2 else B p.2 q.2 :=
  rfl

private lemma det_blockConstDiag_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (m : ℕ) (CB : Matrix ι ι R) : (blockConstDiag m CB 0).det = CB.det ^ m := by
  have h : blockConstDiag m CB 0 =
      (Matrix.blockDiagonal fun _ : Fin m ↦ CB).reindex (Equiv.prodComm ι (Fin m))
        (Equiv.prodComm ι (Fin m)) := by
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    simp only [blockConstDiag_apply, Matrix.reindex_apply, Equiv.prodComm_symm,
      Matrix.zero_apply]
    by_cases hi : i₁ = i₂
    · subst hi; simp [Matrix.blockDiagonal_apply]
    · simp [Matrix.blockDiagonal_apply, hi]
  rw [h, Matrix.det_reindex_self, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private def borderedBlockEquiv (m : ℕ) (ι₀ ι R : Type*) [Ring R] :
    (ι₀ ⊕ (ι ⊕ (Fin m × ι)) → R) ≃ₗ[R] (ι₀ ⊕ (Fin (m + 1) × ι) → R) where
  toFun v
    | Sum.inl a => v (Sum.inl a)
    | Sum.inr (i, b) => Fin.cases (v (Sum.inr (Sum.inl b)))
        (fun j ↦ v (Sum.inr (Sum.inl b)) + v (Sum.inr (Sum.inr (j, b)))) i
  invFun w
    | Sum.inl a => w (Sum.inl a)
    | Sum.inr (Sum.inl b) => w (Sum.inr (0, b))
    | Sum.inr (Sum.inr (j, b)) => w (Sum.inr (j.succ, b)) - w (Sum.inr (0, b))
  map_add' v₁ v₂ := by
    ext s; rcases s with a | ⟨i, b⟩
    · rfl
    · refine Fin.cases rfl (fun j ↦ ?_) i; simp only [Pi.add_apply, Fin.cases_succ]; abel
  map_smul' c v := by
    ext s; rcases s with a | ⟨i, b⟩
    · rfl
    · refine Fin.cases rfl (fun j ↦ ?_) i
      simp only [Pi.smul_apply, Fin.cases_succ, RingHom.id_apply, smul_add]
  left_inv v := by ext s; rcases s with a | b | ⟨j, b⟩ <;> simp
  right_inv w := by
    ext s; rcases s with a | ⟨i, b⟩
    · rfl
    · refine Fin.cases rfl (fun j ↦ ?_) i; simp

/-- Bordered block-constant-diagonal determinant identity: bordering `blockConstDiag n C B` by
`A₀`, repeated horizontal blocks `L`, and repeated vertical blocks `L'` reduces its determinant to
`(Matrix.fromBlocks A₀ ((n : R) • L) L' (C + (n - 1 : R) • B)).det * (C - B).det ^ (n - 1)`. -/
theorem det_fromBlocks_blockConstDiag {ι₀ ι R : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (A₀ : Matrix ι₀ ι₀ R) (L : Matrix ι₀ ι R) (L' : Matrix ι ι₀ R) (C B : Matrix ι ι R) :
    (Matrix.fromBlocks A₀ (Matrix.of fun (a : ι₀) (q : Fin n × ι) ↦ L a q.2)
        (Matrix.of fun (p : Fin n × ι) (b : ι₀) ↦ L' p.2 b)
        (blockConstDiag n C B)).det =
      (Matrix.fromBlocks A₀ ((n : R) • L) L' (C + (n - 1 : R) • B)).det *
        (C - B).det ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hm_cast : ((m.succ : ℕ) : R) - 1 = (m : R) := by rw [Nat.cast_succ]; ring
  rw [hm_cast, Nat.succ_sub_one]
  let M : Matrix (ι₀ ⊕ (Fin (m + 1) × ι)) (ι₀ ⊕ (Fin (m + 1) × ι)) R :=
    Matrix.fromBlocks A₀ (Matrix.of fun (a : ι₀) (q : Fin (m + 1) × ι) ↦ L a q.2)
      (Matrix.of fun (p : Fin (m + 1) × ι) (b : ι₀) ↦ L' p.2 b) (blockConstDiag (m + 1) C B)
  let Top : Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R :=
    Matrix.fromBlocks A₀ (((m + 1 : ℕ) : R) • L) L' (C + (m : R) • B)
  let Off : Matrix (ι₀ ⊕ ι) (Fin m × ι) R :=
    Matrix.of fun r q ↦ match r with | Sum.inl a => L a q.2 | Sum.inr a => B a q.2
  let Bot : Matrix (Fin m × ι) (Fin m × ι) R := blockConstDiag m (C - B) 0
  let N : Matrix (ι₀ ⊕ (ι ⊕ (Fin m × ι))) (ι₀ ⊕ (ι ⊕ (Fin m × ι))) R :=
    (Matrix.fromBlocks Top Off 0 Bot).reindex (Equiv.sumAssoc ι₀ ι (Fin m × ι))
      (Equiv.sumAssoc ι₀ ι (Fin m × ι))
  let e := borderedBlockEquiv m ι₀ ι R
  have hconj : e.symm.conj M.mulVecLin = N.mulVecLin := by
    apply LinearMap.ext; intro v
    have hsum_tail (b' : ι) :
        ∑ r : Fin (m + 1), e v (Sum.inr (r, b')) =
          ((m : R) + 1) * v (Sum.inr (Sum.inl b')) +
            ∑ j : Fin m, v (Sum.inr (Sum.inr (j, b'))) := by
      rw [Fin.sum_univ_succ]
      simp only [e, borderedBlockEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    have hblock (i : Fin (m + 1)) (b : ι) :
        ∑ q : Fin (m + 1) × ι, blockConstDiag (m + 1) C B (i, b) q * e v (Sum.inr q) =
          ∑ b' : ι, (C b b' - B b b') * e v (Sum.inr (i, b')) +
            ∑ b' : ι, B b b' * ∑ r : Fin (m + 1), e v (Sum.inr (r, b')) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [blockConstDiag_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      conv_lhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      conv_rhs =>
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ← add_assoc]
      simp only [↓reduceIte]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hir : i ≠ r := Ne.symm (Finset.ne_of_mem_erase hr)
        simp [hir]
    have he_symm : ∀ (w : ι₀ ⊕ Fin (m + 1) × ι → R) (x : ι₀ ⊕ ι ⊕ Fin m × ι),
        e.symm w x = match x with
          | Sum.inl a => w (Sum.inl a)
          | Sum.inr (Sum.inl b) => w (Sum.inr (0, b))
          | Sum.inr (Sum.inr (j, b)) => w (Sum.inr (j.succ, b)) - w (Sum.inr (0, b)) := by
      intro w x
      rcases x with a | b | ⟨j, b⟩ <;> simp only [e, borderedBlockEquiv, LinearEquiv.coe_symm_mk]
    ext s; rcases s with a | b | ⟨j, b⟩
    · simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Matrix.mulVecLin_apply, LinearEquiv.symm_symm, he_symm]
      simp only [M, N, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sumAssoc_symm_apply_inl,
        Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumAssoc_symm_apply_inr_inr, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Top, Off, Matrix.smul_apply, smul_eq_mul]
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hsum_tail]
      simp only [e, borderedBlockEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      conv_rhs =>
        arg 2
        rw [Finset.sum_comm]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_; push_cast; ring
    · simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Matrix.mulVecLin_apply, LinearEquiv.symm_symm, he_symm]
      simp only [M, N, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sumAssoc_symm_apply_inl,
        Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumAssoc_symm_apply_inr_inr, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Top, Off,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hblock 0 b]
      simp only [hsum_tail]
      simp only [e, borderedBlockEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.cases_zero, Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      congr 1; rw [← add_assoc, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
    · simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Matrix.mulVecLin_apply, LinearEquiv.symm_symm, he_symm]
      simp only [M, N, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
        Equiv.sumAssoc_symm_apply_inr_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.of_apply, Bot]
      rw [hblock j.succ b, hblock 0 b, ← add_assoc, ← add_assoc, add_sub_add_right_eq_sub]
      simp only [e, borderedBlockEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.cases_zero, Fin.cases_succ, blockConstDiag_apply, Matrix.zero_apply,
        Matrix.sub_apply, Fintype.sum_prod_type]
      have hdiag :
          ∑ r : Fin m, ∑ b' : ι, (if j = r then C b b' - B b b' else 0) *
              v (Sum.inr (Sum.inr (r, b'))) =
            ∑ b' : ι, (C b b' - B b b') * v (Sum.inr (Sum.inr (j, b'))) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ ↦ ?_; simp
      rw [hdiag, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_; ring
  have hdet := congrArg LinearMap.det hconj
  have hdet_M : LinearMap.det M.mulVecLin = M.det := by
    convert LinearMap.det_toLin' M; ext v; rfl
  have hdet_N : LinearMap.det N.mulVecLin = N.det := by
    convert LinearMap.det_toLin' N; ext v; rfl
  simp only [LinearEquiv.conj_apply, LinearMap.comp_assoc] at hdet
  rw [LinearMap.det_conj M.mulVecLin e.symm] at hdet
  have hdet' : M.det = N.det := by
    convert hdet using 1
    · exact hdet_M.symm
    · exact hdet_N.symm
  rw [hdet']
  simp only [N, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Bot, det_blockConstDiag_zero]
  rfl

/-- **Lemma 1.5 (`\label{lem1.5}`, `Spectra_paper_cco.tex` lines 241–246)**: over any commutative
ring `R` and for any `1 ≤ n`, the `n × n` block matrix with diagonal blocks `C` and off-diagonal
blocks `B` has determinant `det(C + (n - 1) B) * det(C - B)^(n - 1)`. -/
theorem det_blockConstDiag {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) (C B : Matrix ι ι R) :
    (blockConstDiag n C B).det =
      (C + (n - 1 : R) • B).det * (C - B).det ^ (n - 1) := by
  have h := det_fromBlocks_blockConstDiag (ι₀ := PEmpty.{1}) hn 0 0 0 C B
  have hlhs :
      Matrix.fromBlocks (0 : Matrix PEmpty.{1} PEmpty.{1} R)
        (Matrix.of fun (a : PEmpty.{1}) (q : Fin n × ι) ↦ (0 : Matrix PEmpty.{1} ι R) a q.2)
        (Matrix.of fun (p : Fin n × ι) (b : PEmpty.{1}) ↦ (0 : Matrix ι PEmpty.{1} R) p.2 b)
        (blockConstDiag n C B) =
        Matrix.fromBlocks (0 : Matrix PEmpty.{1} PEmpty.{1} R) 0 0 (blockConstDiag n C B) := by
    ext i j; rcases i with ⟨⟩ | p <;> rcases j with ⟨⟩ | q <;> simp
  have hrhs :
      Matrix.fromBlocks (0 : Matrix PEmpty.{1} PEmpty.{1} R) ((n : R) • (0 : Matrix PEmpty.{1} ι R))
        (0 : Matrix ι PEmpty.{1} R) (C + (n - 1 : R) • B) =
        Matrix.fromBlocks (0 : Matrix PEmpty.{1} PEmpty.{1} R) 0 0 (C + (n - 1 : R) • B) := by
    ext i j; rcases i with ⟨⟩ | p <;> rcases j with ⟨⟩ | q <;> simp
  rw [hlhs, hrhs, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁] at h
  simpa using h

/-- Polynomial Schur complement identity using an explicit adjugate matrix `adj` with
`A * adj = A.det • 1`. -/
theorem det_fromBlocks_mul_pow_eq_schur {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix m m ℝ[X]) (B : Matrix m n ℝ[X])
    (C : Matrix n m ℝ[X]) (D : Matrix n n ℝ[X]) (adj : Matrix m m ℝ[X])
    (hA : A.det ≠ 0) (hmul : A * adj = A.det • 1) :
    A.det ^ (Fintype.card n - 1) * (Matrix.fromBlocks A B C D).det =
      (A.det • D - C * adj * B).det := by
  let K := RatFunc ℝ
  let φ : ℝ[X] →+* K := algebraMap ℝ[X] K
  have hφ : Function.Injective φ := IsFractionRing.injective ℝ[X] K
  let d : K := φ A.det
  have hd : d ≠ 0 := fun h ↦ hA (hφ (h.trans (map_zero φ).symm))
  let AK : Matrix m m K := A.map φ; let BK : Matrix m n K := B.map φ
  let CK : Matrix n m K := C.map φ; let DK : Matrix n n K := D.map φ
  let adjK : Matrix m m K := adj.map φ
  have hmap_smul_one : (A.det • (1 : Matrix m m ℝ[X])).map φ = d • (1 : Matrix m m K) := by
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, d]
    split_ifs <;> simp
  have hinv_mul1 : AK * (d⁻¹ • adjK) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.map_mul, hmul, hmap_smul_one, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  let : Invertible AK := Invertible.mk (d⁻¹ • adjK) (mul_eq_one_comm.mp hinv_mul1) hinv_mul1
  have hschur : (Matrix.fromBlocks AK BK CK DK).det = AK.det * (DK - CK * (d⁻¹ • adjK) * BK).det :=
    Matrix.det_fromBlocks₁₁ AK BK CK DK
  have hd_eq : AK.det = d := (RingHom.map_det φ A).symm
  have hlhs_map : (Matrix.fromBlocks AK BK CK DK).det = φ (Matrix.fromBlocks A B C D).det := by
    rw [← Matrix.fromBlocks_map]; exact (RingHom.map_det φ (Matrix.fromBlocks A B C D)).symm
  have hrhs_map :
      (d • (DK - CK * (d⁻¹ • adjK) * BK)).det = φ (A.det • D - C * adj * B).det := by
    have hmat : d • (DK - CK * (d⁻¹ • adjK) * BK) = (A.det • D - C * adj * B).map φ := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply,
        smul_eq_mul, map_sub, map_mul, mul_sub, d, DK, CK, adjK, BK]
      congr 1
      calc d * ∑ r : m, (∑ s : m, CK i s * (d⁻¹ * adjK s r)) * BK r j
          = ∑ r : m, d * ((∑ s : m, CK i s * (d⁻¹ * adjK s r)) * BK r j) :=
            Finset.mul_sum Finset.univ _ d
        _ = ∑ r : m, ∑ s : m, d * (CK i s * (d⁻¹ * adjK s r) * BK r j) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            ring
        _ = ∑ r : m, ∑ s : m, CK i s * adjK s r * BK r j := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            have hinv : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
            calc d * (CK i s * (d⁻¹ * adjK s r) * BK r j)
                = (d * d⁻¹) * (CK i s * adjK s r * BK r j) := by ring
              _ = CK i s * adjK s r * BK r j := by rw [hinv, one_mul]
        _ = φ (∑ r : m, (∑ s : m, C i s * adj s r) * B r j) := by
            simp only [map_sum, map_mul, CK, adjK, BK, Matrix.map_apply]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
    rw [hmat]; exact (RingHom.map_det φ (A.det • D - C * adj * B)).symm
  have hK : d ^ Fintype.card n * φ (Matrix.fromBlocks A B C D).det =
      d * φ (A.det • D - C * adj * B).det := by
    calc d ^ Fintype.card n * φ (Matrix.fromBlocks A B C D).det
        = d ^ Fintype.card n * (d * (DK - CK * (d⁻¹ • adjK) * BK).det) := by
            rw [← hlhs_map, hschur, hd_eq]
      _ = d * (d ^ Fintype.card n * (DK - CK * (d⁻¹ • adjK) * BK).det) := by ring
      _ = d * (d • (DK - CK * (d⁻¹ • adjK) * BK)).det := by rw [Matrix.det_smul]
      _ = d * φ (A.det • D - C * adj * B).det := by rw [hrhs_map]
  have hR : A.det ^ Fintype.card n * (Matrix.fromBlocks A B C D).det =
      A.det * (A.det • D - C * adj * B).det := by
    apply hφ; simpa only [map_mul, map_pow] using hK
  have hc : 0 < Fintype.card n := Fintype.card_pos
  have hpow : A.det ^ Fintype.card n = A.det * A.det ^ (Fintype.card n - 1) := by
    conv_lhs => rw [show Fintype.card n = (Fintype.card n - 1) + 1 by omega, pow_succ']
  rw [hpow, mul_assoc] at hR; exact mul_left_cancel₀ hA hR

/-- Explicit `4 × 4` determinant expansion by entries over any commutative ring `R`. -/
theorem det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove_zero,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Fin.succ, Fin.succAbove]; ring

private lemma det_mat4 {R : Type*} [CommRing R]
    (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) :
    (!![a₀₀, a₀₁, a₀₂, a₀₃; a₁₀, a₁₁, a₁₂, a₁₃;
        a₂₀, a₂₁, a₂₂, a₂₃; a₃₀, a₃₁, a₃₂, a₃₃] : Matrix (Fin 4) (Fin 4) R).det =
      a₀₀ * (a₁₁ * (a₂₂ * a₃₃ - a₂₃ * a₃₂) - a₁₂ * (a₂₁ * a₃₃ - a₂₃ * a₃₁) +
             a₁₃ * (a₂₁ * a₃₂ - a₂₂ * a₃₁)) -
      a₀₁ * (a₁₀ * (a₂₂ * a₃₃ - a₂₃ * a₃₂) - a₁₂ * (a₂₀ * a₃₃ - a₂₃ * a₃₀) +
             a₁₃ * (a₂₀ * a₃₂ - a₂₂ * a₃₀)) +
      a₀₂ * (a₁₀ * (a₂₁ * a₃₃ - a₂₃ * a₃₁) - a₁₁ * (a₂₀ * a₃₃ - a₂₃ * a₃₀) +
             a₁₃ * (a₂₀ * a₃₁ - a₂₁ * a₃₀)) -
      a₀₃ * (a₁₀ * (a₂₁ * a₃₂ - a₂₂ * a₃₁) - a₁₁ * (a₂₀ * a₃₂ - a₂₂ * a₃₀) +
             a₁₂ * (a₂₀ * a₃₁ - a₂₁ * a₃₀)) := by
  rw [det_fin_four]; rfl

end BlockConstantDiagonal

/-! ### 2. Spectrum and Bipartiteness of `H₁` (lines 268–286) -/

section SubgraphH1Spectrum

/-- The `4 × 4` intra-fiber adjacency block `D` of `H₁` (`Spectra_paper_cco.tex`, line 236). -/
@[expose] def h1DiagBlock (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 0; 1, 1, 0, 0]

/-- Definitional unfolding of `h1DiagBlock`. -/
theorem h1DiagBlock_def (R : Type*) [Zero R] [One R] :
    h1DiagBlock R = !![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 0; 1, 1, 0, 0] := rfl

/-- Entrywise evaluation of `h1DiagBlock`. -/
@[simp, grind =]
theorem h1DiagBlock_apply (R : Type*) [Zero R] [One R] (i j : Fin 4) :
    h1DiagBlock R i j = (!![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 0; 1, 1, 0, 0] :
      Matrix (Fin 4) (Fin 4) R) i j := rfl

/-- The `4 × 4` inter-fiber adjacency block `C` of `H₁` (`Spectra_paper_cco.tex`, line 236). -/
@[expose] def h1OffBlock (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

/-- Definitional unfolding of `h1OffBlock`. -/
theorem h1OffBlock_def (R : Type*) [Zero R] [One R] :
    h1OffBlock R = !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] := rfl

/-- Entrywise evaluation of `h1OffBlock`. -/
@[simp, grind =]
theorem h1OffBlock_apply (R : Type*) [Zero R] [One R] (i j : Fin 4) :
    h1OffBlock R i j = (!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] :
      Matrix (Fin 4) (Fin 4) R) i j := rfl

/-- The real adjacency matrix of `subgraphH1 F` is Hermitian. -/
theorem isHermitian_adjMatrix_subgraphH1 (F : Type*) [Field F]
    [DecidableRel (subgraphH1 F).Adj] :
    ((subgraphH1 F).adjMatrix ℝ).IsHermitian :=
  SimpleGraph.isHermitian_adjMatrix_real (subgraphH1 F)

private def h1Coord {F : Type*} [Zero F] (b : {a : F // a ≠ 0}) : Fin 4 → Option F × Option F
  | 0 => (none, some b.1) | 1 => (some 0, some b.1)
  | 2 => (some b.1, some 0) | 3 => (some b.1, none)

private lemma h1Coord_mem {F : Type*} [Field F] (b : {a : F // a ≠ 0}) (k : Fin 4) :
    isH1Vertex (h1Coord b k) := by
  rw [isH1Vertex_iff]; fin_cases k
  · exact Or.inl ⟨rfl, b.1, b.2, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, b.1, b.2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, b.1, b.2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, b.1, b.2, rfl⟩))

/-- Bijection between `{a : F // a ≠ 0} × Fin 4` and the vertex subtype of `subgraphH1 F`. -/
noncomputable def h1VertexEquiv (F : Type*) [Field F] :
    ({a : F // a ≠ 0} × Fin 4) ≃ {x : Option F × Option F // isH1Vertex x} :=
  Equiv.ofBijective (fun p ↦ ⟨h1Coord p.1 p.2, h1Coord_mem p.1 p.2⟩)
    ⟨by
      rintro ⟨⟨b₁, hb₁⟩, k₁⟩ ⟨⟨b₂, hb₂⟩, k₂⟩ h
      have hval := congrArg Subtype.val h
      fin_cases k₁ <;> fin_cases k₂ <;> dsimp [h1Coord] at hval <;> cases hval <;>
        first | rfl | exact absurd rfl hb₁,
     by
      rintro ⟨⟨p, q⟩, hx⟩; rw [isH1Vertex_iff] at hx
      rcases hx with ⟨rfl, b, hb, rfl⟩ | ⟨rfl, b, hb, rfl⟩ |
        ⟨rfl, a, ha, rfl⟩ | ⟨rfl, a, ha, rfl⟩
      · exact ⟨(⟨b, hb⟩, 0), rfl⟩
      · exact ⟨(⟨b, hb⟩, 1), rfl⟩
      · exact ⟨(⟨a, ha⟩, 3), rfl⟩
      · exact ⟨(⟨a, ha⟩, 2), rfl⟩⟩

/-- Finite type instance on the vertex subtype of `subgraphH1 F`. -/
noncomputable instance instFintypeH1Vert (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype {x : Option F × Option F // isH1Vertex x} :=
  Fintype.ofEquiv _ (h1VertexEquiv F)

private lemma card_nonzero_eq_fieldOrderPred (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {a : F // a ≠ 0} = fieldOrderPred F := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, fieldOrderPred_def]

private lemma adjMatrix_subgraphH1_reindex {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidableRel (subgraphH1 F).Adj] :
    let eU := Fintype.equivFin {a : F // a ≠ 0}
    let e := (h1VertexEquiv F).symm.trans
      ((eU.trans (finCongr (card_nonzero_eq_fieldOrderPred F))).prodCongr (Equiv.refl _))
    ((subgraphH1 F).adjMatrix ℝ).reindex e e =
      blockConstDiag (fieldOrderPred F) (h1DiagBlock ℝ) (h1OffBlock ℝ) := by
  intro eU e; have hcard := card_nonzero_eq_fieldOrderPred F
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  dsimp only [e, eU]
  simp only [Matrix.reindex_apply, blockConstDiag_apply]
  rcases h1eq : (eU.trans (finCongr hcard)).symm i₁ with ⟨b₁, hb₁⟩
  rcases h2eq : (eU.trans (finCongr hcard)).symm i₂ with ⟨b₂, hb₂⟩
  have hi_eq : (i₁ = i₂) ↔ (b₁ = b₂) :=
    ⟨fun h ↦ by
       have hsub : (⟨b₁, hb₁⟩ : {a : F // a ≠ 0}) = ⟨b₂, hb₂⟩ := by rw [← h1eq, ← h2eq, h]
       exact congrArg Subtype.val hsub,
     fun h ↦ (eU.trans (finCongr hcard)).symm.injective
       (h1eq.trans ((Subtype.ext h).trans h2eq.symm))⟩
  simp only [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_symm, Equiv.refl_apply, subgraphH1_adj, projLineGraph_adj, h1VertexEquiv]
  simp only [Equiv.symm_trans_apply] at h1eq h2eq; rw [h1eq, h2eq]
  by_cases hi : i₁ = i₂
  · have hb : b₁ = b₂ := hi_eq.mp hi; subst hb; simp only [hi, ↓reduceIte]
    fin_cases k₁ <;> fin_cases k₂ <;> simp [h1Coord, h1DiagBlock_apply, hb₁, hb₁.symm]
  · have hb : b₁ ≠ b₂ := fun h ↦ hi (hi_eq.mpr h); simp only [hi, ↓reduceIte]
    fin_cases k₁ <;> fin_cases k₂ <;> simp [h1Coord, h1OffBlock_apply, hb₁, hb₂.symm, hb]

private lemma det_h1_top_block (n : ℝ) :
    ((h1DiagBlock ℝ).charmatrix +
        (Polynomial.C n - 1) • (-(h1OffBlock ℝ).map Polynomial.C)).det =
      (Polynomial.X - Polynomial.C (n + 1)) * (Polynomial.X + Polynomial.C (n + 1)) *
        (Polynomial.X - Polynomial.C (n - 1)) * (Polynomial.X + Polynomial.C (n - 1)) := by
  have hm :
      (h1DiagBlock ℝ).charmatrix +
        (Polynomial.C n - 1) • (-(h1OffBlock ℝ).map Polynomial.C) =
      !![Polynomial.X, 0, -1, -Polynomial.C n;
         0, Polynomial.X, -Polynomial.C n, -1;
         -1, -Polynomial.C n, Polynomial.X, 0;
         -Polynomial.C n, -1, 0, Polynomial.X] := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne] <;> ring
  rw [hm, det_mat4, map_add, map_sub, map_one]; ring

private lemma det_h1_bot_block :
    ((h1DiagBlock ℝ).charmatrix - (-(h1OffBlock ℝ).map Polynomial.C)).det =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 := by
  have hm :
      (h1DiagBlock ℝ).charmatrix - (-(h1OffBlock ℝ).map Polynomial.C) =
      !![Polynomial.X, 0, -1, 0; 0, Polynomial.X, 0, -1;
         -1, 0, Polynomial.X, 0; 0, -1, 0, Polynomial.X] := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
  rw [hm, det_mat4]; ring

/-- **Adjacency characteristic polynomial of `H₁` (`Spectra_paper_cco.tex`, lines 268–279)**:
for any finite field `F` with `n = fieldOrderPred F`, `charpoly A(H₁)` equals
`(X - (n + 1)) * (X + (n + 1)) * (X - (n - 1)) * (X + (n - 1)) *`
`(X - 1)^(2n - 2) * (X + 1)^(2n - 2)`. -/
theorem charpoly_adjMatrix_subgraphH1 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [DecidableRel (subgraphH1 F).Adj] :
    let n := fieldOrderPred F
    ((subgraphH1 F).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((n : ℝ) + 1)) *
        (Polynomial.X + Polynomial.C ((n : ℝ) + 1)) *
        (Polynomial.X - Polynomial.C ((n : ℝ) - 1)) *
        (Polynomial.X + Polynomial.C ((n : ℝ) - 1)) *
        (Polynomial.X - 1) ^ (2 * n - 2) *
        (Polynomial.X + 1) ^ (2 * n - 2) := by
  intro n; have hn : 1 ≤ n := one_le_fieldOrderPred F
  let eU := Fintype.equivFin {a : F // a ≠ 0}
  let e := (h1VertexEquiv F).symm.trans
    ((eU.trans (finCongr (card_nonzero_eq_fieldOrderPred F))).prodCongr (Equiv.refl _))
  rw [← Matrix.charpoly_reindex e ((subgraphH1 F).adjMatrix ℝ), adjMatrix_subgraphH1_reindex]
  have hchar :
      (blockConstDiag n (h1DiagBlock ℝ) (h1OffBlock ℝ)).charmatrix =
        blockConstDiag n (h1DiagBlock ℝ).charmatrix (-(h1OffBlock ℝ).map Polynomial.C) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ : 2
    by_cases hi : i₁ = i₂
    · subst hi; by_cases hk : k₁ = k₂
      · subst hk; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hk]
    · have hne : (⟨i₁, k₁⟩ : Fin n × Fin 4) ≠ ⟨i₂, k₂⟩ := fun h ↦ hi (Prod.mk.inj h).1
      simp [Matrix.charmatrix_apply_ne, hne, hi]
  rw [Matrix.charpoly, hchar, det_blockConstDiag hn, ← Polynomial.C_eq_natCast,
    det_h1_top_block (n : ℝ), det_h1_bot_block, mul_pow, ← pow_mul, ← pow_mul]
  have hexp : 2 * (n - 1) = 2 * n - 2 := by omega
  rw [hexp]; ring

private lemma roots_mul_X_sub_C (p : ℝ[X]) (hp : p ≠ 0) (r : ℝ) :
    (p * (Polynomial.X - Polynomial.C r)).roots = r ::ₘ p.roots := by
  rw [Polynomial.roots_mul (mul_ne_zero hp (Polynomial.X_sub_C_ne_zero r)),
    Polynomial.roots_X_sub_C, add_comm, Multiset.singleton_add]

private lemma roots_mul_X_add_C (p : ℝ[X]) (hp : p ≠ 0) (r : ℝ) :
    (p * (Polynomial.X + Polynomial.C r)).roots = (-r) ::ₘ p.roots := by
  have h : Polynomial.X + Polynomial.C r = Polynomial.X - Polynomial.C (-r) := by
    rw [map_neg, sub_neg_eq_add]
  rw [h, roots_mul_X_sub_C p hp (-r)]

/-- **Real eigenvalue multiset of `H₁` for every finite field `F` (`Spectra_paper_cco.tex`,
lines 268–279)**:
`{(n + 1)^1, (-(n + 1))^1, (n - 1)^1, (-(n - 1))^1, 1^{2n - 2}, (-1)^{2n - 2}}`. -/
theorem roots_charpoly_adjMatrix_subgraphH1 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [DecidableRel (subgraphH1 F).Adj] :
    let n := fieldOrderPred F
    ((subgraphH1 F).adjMatrix ℝ).charpoly.roots =
      {((n : ℝ) + 1), -((n : ℝ) + 1), ((n : ℝ) - 1), -((n : ℝ) - 1)} +
        Multiset.replicate (2 * n - 2) 1 +
        Multiset.replicate (2 * n - 2) (-1) := by
  intro n
  have hcp : ((subgraphH1 F).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((n : ℝ) + 1)) *
        (Polynomial.X + Polynomial.C ((n : ℝ) + 1)) *
        (Polynomial.X - Polynomial.C ((n : ℝ) - 1)) *
        (Polynomial.X + Polynomial.C ((n : ℝ) - 1)) *
        (Polynomial.X - 1) ^ (2 * n - 2) *
        (Polynomial.X + 1) ^ (2 * n - 2) := charpoly_adjMatrix_subgraphH1 F
  have h1 : Polynomial.X - Polynomial.C ((n : ℝ) + 1) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2eq : Polynomial.X + Polynomial.C ((n : ℝ) + 1) =
      Polynomial.X - Polynomial.C (-((n : ℝ) + 1)) := by rw [map_neg, sub_neg_eq_add]
  have h2 : Polynomial.X + Polynomial.C ((n : ℝ) + 1) ≠ 0 :=
    h2eq ▸ Polynomial.X_sub_C_ne_zero _
  have h3 : Polynomial.X - Polynomial.C ((n : ℝ) - 1) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h4eq : Polynomial.X + Polynomial.C ((n : ℝ) - 1) =
      Polynomial.X - Polynomial.C (-((n : ℝ) - 1)) := by rw [map_neg, sub_neg_eq_add]
  have h4 : Polynomial.X + Polynomial.C ((n : ℝ) - 1) ≠ 0 :=
    h4eq ▸ Polynomial.X_sub_C_ne_zero _
  have h5' : (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 := by simp
  have h6' : (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by simp
  have h5 : (Polynomial.X - 1 : ℝ[X]) ^ (2 * n - 2) ≠ 0 :=
    h5' ▸ ((Polynomial.monic_X_sub_C (1 : ℝ)).pow (2 * n - 2)).ne_zero
  have h6 : (Polynomial.X + 1 : ℝ[X]) ^ (2 * n - 2) ≠ 0 :=
    h6' ▸ ((Polynomial.monic_X_sub_C (-1 : ℝ)).pow (2 * n - 2)).ne_zero
  rw [hcp,
    Polynomial.roots_mul
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5) h6),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5),
    roots_mul_X_add_C _ (mul_ne_zero (mul_ne_zero h1 h2) h3) _,
    roots_mul_X_sub_C _ (mul_ne_zero h1 h2) _,
    roots_mul_X_add_C _ h1 _, Polynomial.roots_X_sub_C, h5', h6', Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton, Multiset.nsmul_singleton]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

/-- Specialization of the `H₁` characteristic polynomial to `F = ZMod 2` (`n = 1`):
`charpoly A(H₁) = (X - 2) * (X + 2) * X ^ 2`. -/
theorem charpoly_adjMatrix_subgraphH1_zmod_two :
    ((subgraphH1 (ZMod 2)).adjMatrix ℝ).charpoly =
      (Polynomial.X - 2) * (Polynomial.X + 2) * Polynomial.X ^ 2 := by
  have hcp := charpoly_adjMatrix_subgraphH1 (ZMod 2)
  have hn : fieldOrderPred (ZMod 2) = 1 := by rw [fieldOrderPred_def, ZMod.card]
  rw [hn] at hcp; simp only [Nat.cast_one, sub_self, map_zero, sub_zero, add_zero, mul_one,
    map_add, map_one] at hcp
  rw [hcp]; ring

/-- Real eigenvalue multiset of `H₁` on `F = ZMod 2` (`n = 1`): `{2^1, (-2)^1, 0^2}`. -/
theorem roots_charpoly_adjMatrix_subgraphH1_zmod_two :
    ((subgraphH1 (ZMod 2)).adjMatrix ℝ).charpoly.roots =
      {2, -2} + Multiset.replicate 2 0 := by
  have h1 : (Polynomial.X - 2 : ℝ[X]) = Polynomial.X - Polynomial.C 2 := by simp only [map_ofNat]
  have h2 : (Polynomial.X + 2 : ℝ[X]) = Polynomial.X - Polynomial.C (-2) := by
    simp only [map_neg, map_ofNat, sub_neg_eq_add]
  have h1ne : Polynomial.X - Polynomial.C (2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2ne : Polynomial.X - Polynomial.C (-2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h3ne : (Polynomial.X : ℝ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  rw [charpoly_adjMatrix_subgraphH1_zmod_two, h1, h2,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1ne h2ne) h3ne),
    roots_mul_X_sub_C _ h1ne (-2), Polynomial.roots_X_sub_C, Polynomial.roots_pow,
    Polynomial.roots_X, Multiset.nsmul_singleton]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

/-- Counterexample on `F = ZMod 2` (`n = 1`): `H₁` has `4` eigenvalues (and `0` has multiplicity
`2`), refuting the paper's `4n + 4 = 8`-element multiset (`Spectra_paper_cco.tex`, line 269). -/
theorem card_roots_charpoly_adjMatrix_subgraphH1_zmod_two_ne :
    ((subgraphH1 (ZMod 2)).adjMatrix ℝ).charpoly.roots.card = 4 ∧
      ((subgraphH1 (ZMod 2)).adjMatrix ℝ).charpoly.roots.card ≠
        4 * fieldOrderPred (ZMod 2) + 4 := by
  have hn : fieldOrderPred (ZMod 2) = 1 := by rw [fieldOrderPred_def, ZMod.card]
  rw [roots_charpoly_adjMatrix_subgraphH1_zmod_two, hn]; simp

/-- **Corollary (`Spectra_paper_cco.tex`, lines 281–283)**: for every field `F`, `H₁` admits an
explicit proper `2`-coloring, hence is bipartite. -/
theorem nonempty_coloring_subgraphH1 (F : Type*) [Field F] :
    Nonempty ((subgraphH1 F).Coloring (Fin 2)) := by
  classical
  refine ⟨SimpleGraph.Coloring.mk
    (fun x ↦ if x.1.1 = none ∨ x.1.1 = some 0 then (0 : Fin 2) else 1) ?_⟩
  intro ⟨x, hx⟩ ⟨y, hy⟩ hadj
  rw [subgraphH1_adj, projLineGraph_adj] at hadj
  rcases hadj with ⟨_, hinc⟩; rw [isH1Vertex_iff] at hx hy
  rcases hx with ⟨hx1, b, hb, hx2⟩ | ⟨hx1, b, hb, hx2⟩ | ⟨hx2, a, ha, hx1⟩ | ⟨hx2, a, ha, hx1⟩
  all_goals
    rcases hy with ⟨hy1, d, hd, hy2⟩ | ⟨hy1, d, hd, hy2⟩ | ⟨hy2, c, hc, hy1⟩ | ⟨hy2, c, hc, hy1⟩
    all_goals simp_all

/-- `H₁` is `2`-colorable for every field `F`. -/
theorem colorable_subgraphH1 (F : Type*) [Field F] :
    (subgraphH1 F).Colorable 2 :=
  nonempty_coloring_subgraphH1 F

end SubgraphH1Spectrum

/-! ### 3. Spectrum of `H₂` (`\label{lem3.9}`, lines 295–328) -/

section SubgraphH2Spectrum

/-- The `4 × 4` adjacency block `A₀` of `S₀ = {M, N, E₀, E⁰}` in `H₂` and `H₃` (loopless simple
graph: diagonal entries `0` on `M, N`, matching line 289 off the diagonal). -/
@[expose] def h2A0Block (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0]

/-- Definitional unfolding of `h2A0Block`. -/
theorem h2A0Block_def (R : Type*) [Zero R] [One R] :
    h2A0Block R = !![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0] := rfl

/-- Entrywise evaluation of `h2A0Block`. -/
@[simp, grind =]
theorem h2A0Block_apply (R : Type*) [Zero R] [One R] (i j : Fin 4) :
    h2A0Block R i j = (!![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0] :
      Matrix (Fin 4) (Fin 4) R) i j := rfl

/-- The `4 × 4` inter-block adjacency matrix `B` between `S₀` and each fiber `S_j \ {N_{-a_j}}` in
`H₂` (`Spectra_paper_cco.tex`, line 290). -/
@[expose] def h2LBlock (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 1; 0, 1, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]

/-- Definitional unfolding of `h2LBlock`. -/
theorem h2LBlock_def (R : Type*) [Zero R] [One R] :
    h2LBlock R = !![1, 0, 0, 1; 0, 1, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0] := rfl

/-- Entrywise evaluation of `h2LBlock`. -/
@[simp, grind =]
theorem h2LBlock_apply (R : Type*) [Zero R] [One R] (i j : Fin 4) :
    h2LBlock R i j = (!![1, 0, 0, 1; 0, 1, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0] :
      Matrix (Fin 4) (Fin 4) R) i j := rfl

/-- The real adjacency matrix of `subgraphH2 F` is Hermitian. -/
theorem isHermitian_adjMatrix_subgraphH2 (F : Type*) [Field F]
    [DecidableRel (subgraphH2 F).Adj] :
    ((subgraphH2 F).adjMatrix ℝ).IsHermitian :=
  SimpleGraph.isHermitian_adjMatrix_real (subgraphH2 F)

private def s0Coord {F : Type*} [Zero F] : Fin 4 → Option F × Option F
  | 0 => (none, none) | 1 => (some 0, some 0)
  | 2 => (none, some 0) | 3 => (some 0, none)

private lemma s0Coord_mem {F : Type*} [Zero F] (i : Fin 4) : isS0Vertex (s0Coord (F := F) i) := by
  rw [isS0Vertex_iff]; fin_cases i <;> dsimp [s0Coord] <;>
    simp only [or_true, true_or, and_self]

private lemma not_isS0Vertex_h1Coord {F : Type*} [Field F] (b : {a : F // a ≠ 0}) (k : Fin 4) :
    ¬ isS0Vertex (h1Coord b k) := by
  rw [isS0Vertex_iff]; fin_cases k <;> simp [h1Coord, b.2]

/-- Bijection between `Fin 4 ⊕ ({a : F // a ≠ 0} × Fin 4)` and the vertex subtype of
`subgraphH2 F`. -/
noncomputable def h2VertexEquiv (F : Type*) [Field F] :
    (Fin 4 ⊕ ({a : F // a ≠ 0} × Fin 4)) ≃ {x : Option F × Option F // isH2Vertex x} :=
  Equiv.ofBijective
    (fun s ↦ match s with
      | Sum.inl i => ⟨s0Coord i, (isH2Vertex_iff _).mpr (Or.inl (s0Coord_mem i))⟩
      | Sum.inr p => ⟨h1Coord p.1 p.2, (isH2Vertex_iff _).mpr (Or.inr (h1Coord_mem p.1 p.2))⟩)
    ⟨by
      rintro (i₁ | p₁) (i₂ | p₂) h
      · have hval := congrArg Subtype.val h
        fin_cases i₁ <;> fin_cases i₂ <;> simp only [s0Coord] at hval <;> cases hval <;> rfl
      · exfalso; have hval := congrArg Subtype.val h; dsimp only at hval
        have hs0 := s0Coord_mem (F := F) i₁
        rw [hval] at hs0; exact not_isS0Vertex_h1Coord p₂.1 p₂.2 hs0
      · exfalso; have hval := congrArg Subtype.val h; dsimp only at hval
        have hs0 := s0Coord_mem (F := F) i₂
        rw [← hval] at hs0; exact not_isS0Vertex_h1Coord p₁.1 p₁.2 hs0
      · have hval := congrArg Subtype.val h; dsimp only at hval
        have hp_eq : (h1VertexEquiv F) p₁ = (h1VertexEquiv F) p₂ := Subtype.ext hval
        exact congrArg Sum.inr ((h1VertexEquiv F).injective hp_eq),
     by
      rintro ⟨x, hx⟩; rw [isH2Vertex_iff] at hx
      rcases hx with hs0 | hh1
      · rw [isS0Vertex_iff] at hs0
        rcases hs0 with ⟨h1 | h1, h2 | h2⟩
        · exact ⟨Sum.inl 0, Subtype.ext (Prod.ext h1.symm h2.symm)⟩
        · exact ⟨Sum.inl 2, Subtype.ext (Prod.ext h1.symm h2.symm)⟩
        · exact ⟨Sum.inl 3, Subtype.ext (Prod.ext h1.symm h2.symm)⟩
        · exact ⟨Sum.inl 1, Subtype.ext (Prod.ext h1.symm h2.symm)⟩
      · obtain ⟨p, hp⟩ := (h1VertexEquiv F).surjective ⟨x, hh1⟩
        refine ⟨Sum.inr p, Subtype.ext ?_⟩; dsimp only; exact congrArg Subtype.val hp⟩

/-- Finite type instance on the vertex subtype of `subgraphH2 F`. -/
noncomputable instance instFintypeH2Vert (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype {x : Option F × Option F // isH2Vertex x} :=
  Fintype.ofEquiv _ (h2VertexEquiv F)

private lemma adjMatrix_subgraphH2_reindex {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidableRel (subgraphH2 F).Adj] :
    let n := fieldOrderPred F
    let eU := Fintype.equivFin {a : F // a ≠ 0}
    let e := (h2VertexEquiv F).symm.trans
      ((Equiv.refl (Fin 4)).sumCongr
        ((eU.trans (finCongr (card_nonzero_eq_fieldOrderPred F))).prodCongr (Equiv.refl _)))
    ((subgraphH2 F).adjMatrix ℝ).reindex e e =
      Matrix.fromBlocks (h2A0Block ℝ)
        (Matrix.of fun (a : Fin 4) (q : Fin n × Fin 4) ↦ h2LBlock ℝ a q.2)
        (Matrix.of fun (p : Fin n × Fin 4) (b : Fin 4) ↦ (h2LBlock ℝ)ᵀ p.2 b)
        (blockConstDiag n (h1DiagBlock ℝ) (h1OffBlock ℝ)) := by
  intro n eU e; have hcard := card_nonzero_eq_fieldOrderPred F
  ext s₁ s₂
  rcases s₁ with i₁ | ⟨idx₁, k₁⟩ <;> rcases s₂ with i₂ | ⟨idx₂, k₂⟩
  · dsimp only [e, eU]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.refl_symm, subgraphH2_adj, projLineGraph_adj, Matrix.fromBlocks_apply₁₁,
      Sum.map_inl, h2VertexEquiv]
    fin_cases i₁ <;> fin_cases i₂ <;> simp [s0Coord, h2A0Block_apply]
  · rcases h₂ : (eU.trans (finCongr hcard)).symm idx₂ with ⟨b₂, hb₂⟩
    dsimp only [e, eU] at h₂ ⊢
    simp only [Equiv.symm_trans_apply] at h₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, subgraphH2_adj, projLineGraph_adj, Matrix.fromBlocks_apply₁₂,
      Matrix.of_apply, Sum.map_inl, Sum.map_inr, h2VertexEquiv]
    rw [h₂]
    fin_cases i₁ <;> fin_cases k₂ <;> simp [s0Coord, h1Coord, h2LBlock_apply, hb₂.symm]
  · rcases h₁ : (eU.trans (finCongr hcard)).symm idx₁ with ⟨b₁, hb₁⟩
    dsimp only [e, eU] at h₁ ⊢
    simp only [Equiv.symm_trans_apply] at h₁
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, subgraphH2_adj, projLineGraph_adj, Matrix.fromBlocks_apply₂₁,
      Matrix.of_apply, Matrix.transpose_apply, Sum.map_inl, Sum.map_inr, h2VertexEquiv]
    rw [h₁]
    fin_cases k₁ <;> fin_cases i₂ <;> simp [s0Coord, h1Coord, h2LBlock_apply, hb₁]
  · rcases h₁ : (eU.trans (finCongr hcard)).symm idx₁ with ⟨b₁, hb₁⟩
    rcases h₂ : (eU.trans (finCongr hcard)).symm idx₂ with ⟨b₂, hb₂⟩
    have hi_eq : (idx₁ = idx₂) ↔ (b₁ = b₂) :=
      ⟨fun h ↦ by
         have hsub : (⟨b₁, hb₁⟩ : {a : F // a ≠ 0}) = ⟨b₂, hb₂⟩ := by rw [← h₁, ← h₂, h]
         exact congrArg Subtype.val hsub,
       fun h ↦ (eU.trans (finCongr hcard)).symm.injective
         (h₁.trans ((Subtype.ext h).trans h₂.symm))⟩
    dsimp only [e, eU] at h₁ h₂ ⊢
    simp only [Equiv.symm_trans_apply] at h₁ h₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, subgraphH2_adj,
      projLineGraph_adj, Matrix.fromBlocks_apply₂₂, blockConstDiag_apply, Sum.map_inr,
      h2VertexEquiv]
    rw [h₁, h₂]
    by_cases hi : idx₁ = idx₂
    · have hb : b₁ = b₂ := hi_eq.mp hi; subst hb; simp only [hi, ↓reduceIte]
      fin_cases k₁ <;> fin_cases k₂ <;> simp [h1Coord, h1DiagBlock_apply, hb₁, hb₁.symm]
    · have hb : b₁ ≠ b₂ := fun h ↦ hi (hi_eq.mpr h); simp only [hi, ↓reduceIte]
      fin_cases k₁ <;> fin_cases k₂ <;> simp [h1Coord, h1OffBlock_apply, hb₁, hb₂.symm, hb]

/-- Explicit adjugate of `(h2A0Block ℝ).charmatrix` over `ℝ[X]`. -/
@[expose] noncomputable def h2A0CharmatrixAdj : Matrix (Fin 4) (Fin 4) ℝ[X] :=
  !![Polynomial.X ^ 3 - 3 * Polynomial.X - 2, 2 * Polynomial.X + 2,
     Polynomial.X ^ 2 + Polynomial.X, Polynomial.X ^ 2 + Polynomial.X;
     2 * Polynomial.X + 2, Polynomial.X ^ 3 - 3 * Polynomial.X - 2,
     Polynomial.X ^ 2 + Polynomial.X, Polynomial.X ^ 2 + Polynomial.X;
     Polynomial.X ^ 2 + Polynomial.X, Polynomial.X ^ 2 + Polynomial.X,
     Polynomial.X ^ 3 - 2 * Polynomial.X, Polynomial.X ^ 2 + 2 * Polynomial.X;
     Polynomial.X ^ 2 + Polynomial.X, Polynomial.X ^ 2 + Polynomial.X,
     Polynomial.X ^ 2 + 2 * Polynomial.X, Polynomial.X ^ 3 - 2 * Polynomial.X]

/-- Entrywise evaluation of `h2A0CharmatrixAdj`. -/
@[simp, grind =]
theorem h2A0CharmatrixAdj_apply (i j : Fin 4) :
    h2A0CharmatrixAdj i j =
      (!![Polynomial.X ^ 3 - 3 * Polynomial.X - 2, 2 * Polynomial.X + 2,
          Polynomial.X ^ 2 + Polynomial.X, Polynomial.X ^ 2 + Polynomial.X;
          2 * Polynomial.X + 2, Polynomial.X ^ 3 - 3 * Polynomial.X - 2,
          Polynomial.X ^ 2 + Polynomial.X, Polynomial.X ^ 2 + Polynomial.X;
          Polynomial.X ^ 2 + Polynomial.X, Polynomial.X ^ 2 + Polynomial.X,
          Polynomial.X ^ 3 - 2 * Polynomial.X, Polynomial.X ^ 2 + 2 * Polynomial.X;
          Polynomial.X ^ 2 + Polynomial.X, Polynomial.X ^ 2 + Polynomial.X,
          Polynomial.X ^ 2 + 2 * Polynomial.X, Polynomial.X ^ 3 - 2 * Polynomial.X] :
        Matrix (Fin 4) (Fin 4) ℝ[X]) i j := rfl

/-- Determinant of `(h2A0Block ℝ).charmatrix`. -/
theorem h2A0Charmatrix_det :
    (h2A0Block ℝ).charmatrix.det =
      Polynomial.X * (Polynomial.X + 1) * (Polynomial.X ^ 2 - Polynomial.X - 4) := by
  have hm :
      (h2A0Block ℝ).charmatrix =
        !![Polynomial.X, 0, -1, -1; 0, Polynomial.X, -1, -1;
           -1, -1, Polynomial.X, -1; -1, -1, -1, Polynomial.X] := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
  rw [hm, det_mat4]; ring

/-- Non-vanishing of `((h2A0Block ℝ).charmatrix).det` in `ℝ[X]`. -/
theorem h2A0Charmatrix_det_ne_zero : (h2A0Block ℝ).charmatrix.det ≠ 0 := by
  rw [h2A0Charmatrix_det]; intro h
  have hev := congrArg (Polynomial.eval (1 : ℝ)) h; simp at hev

/-- Adjugate multiplication identity for `(h2A0Block ℝ).charmatrix`. -/
theorem h2A0Charmatrix_mul_adj :
    (h2A0Block ℝ).charmatrix * h2A0CharmatrixAdj = (h2A0Block ℝ).charmatrix.det • 1 := by
  rw [h2A0Charmatrix_det]; refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne, h2A0CharmatrixAdj_apply] <;> ring

private lemma det_h2_top_block (n : ℝ) :
    (Matrix.fromBlocks (h2A0Block ℝ).charmatrix
        ((Polynomial.C n) • (-(h2LBlock ℝ).map Polynomial.C))
        (-(h2LBlock ℝ)ᵀ.map Polynomial.C)
        ((h1DiagBlock ℝ).charmatrix +
          (Polynomial.C n - 1) • (-(h1OffBlock ℝ).map Polynomial.C))).det =
      (Polynomial.X - 1) * (Polynomial.X + Polynomial.C n + 1) ^ 2 *
        (Polynomial.X ^ 2 - (Polynomial.C n - 1) * Polynomial.X - 2 * Polynomial.C n) *
        (Polynomial.X ^ 3 - (Polynomial.C n + 2) * Polynomial.X ^ 2 -
          (3 * Polynomial.C n + 3) * Polynomial.X - (2 * Polynomial.C n - 4)) := by
  apply mul_left_cancel₀ (pow_ne_zero 3 h2A0Charmatrix_det_ne_zero)
  have hschur := det_fromBlocks_mul_pow_eq_schur (h2A0Block ℝ).charmatrix
    ((Polynomial.C n) • (-(h2LBlock ℝ).map Polynomial.C))
    (-(h2LBlock ℝ)ᵀ.map Polynomial.C)
    ((h1DiagBlock ℝ).charmatrix + (Polynomial.C n - 1) • (-(h1OffBlock ℝ).map Polynomial.C))
    h2A0CharmatrixAdj h2A0Charmatrix_det_ne_zero h2A0Charmatrix_mul_adj
  have hcard : Fintype.card (Fin 4) - 1 = 3 := rfl
  rw [hcard] at hschur
  let a : ℝ[X] := Polynomial.X ^ 5 - (2 * Polynomial.C n + 5) * Polynomial.X ^ 3 -
    (2 * Polynomial.C n + 4) * Polynomial.X ^ 2 + 3 * Polynomial.C n * Polynomial.X +
    2 * Polynomial.C n
  let b : ℝ[X] := -3 * Polynomial.C n * Polynomial.X ^ 2 - 6 * Polynomial.C n * Polynomial.X -
    2 * Polynomial.C n
  let c : ℝ[X] := -Polynomial.X ^ 4 - Polynomial.C n * Polynomial.X ^ 3 -
    (2 * Polynomial.C n - 5) * Polynomial.X ^ 2 - (2 * Polynomial.C n - 4) * Polynomial.X -
    2 * Polynomial.C n
  let e : ℝ[X] := -Polynomial.C n * Polynomial.X ^ 4 - Polynomial.C n * Polynomial.X ^ 3 +
    2 * Polynomial.C n * Polynomial.X ^ 2 + 3 * Polynomial.C n * Polynomial.X + 2 * Polynomial.C n
  have hmat :
      (h2A0Block ℝ).charmatrix.det •
          ((h1DiagBlock ℝ).charmatrix +
            (Polynomial.C n - 1) • (-(h1OffBlock ℝ).map Polynomial.C)) -
        (-(h2LBlock ℝ)ᵀ.map Polynomial.C) * h2A0CharmatrixAdj *
          ((Polynomial.C n) • (-(h2LBlock ℝ).map Polynomial.C)) =
        !![a, b, c, e; b, a, e, c; c, e, a, b; e, c, b, a] := by
    rw [h2A0Charmatrix_det]; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [a, b, c, e, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.neg_apply, Matrix.map_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, h2LBlock_apply,
        h2A0CharmatrixAdj_apply] <;> ring
  rw [hschur, hmat, h2A0Charmatrix_det, det_mat4]; dsimp only [a, b, c, e]; ring

/-- **Lemma 3.9 (`\label{lem3.9}`, `Spectra_paper_cco.tex`, lines 295–328)**: for any finite field
`F` with `n = fieldOrderPred F`, `charpoly A(H₂)` equals
`(X - 1)^(2n - 1) * (X + 1)^(2n - 2) * (X + n + 1)^2 * (X^2 - (n - 1) X - 2n) *`
`(X^3 - (n + 2) X^2 - (3n + 3) X - (2n - 4))`. -/
theorem charpoly_adjMatrix_subgraphH2 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [DecidableRel (subgraphH2 F).Adj] :
    let n := fieldOrderPred F
    ((subgraphH2 F).adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) ^ (2 * n - 1) *
        (Polynomial.X + 1) ^ (2 * n - 2) *
        (Polynomial.X + Polynomial.C (n : ℝ) + 1) ^ 2 *
        (Polynomial.X ^ 2 - (Polynomial.C (n : ℝ) - 1) * Polynomial.X - 2 * Polynomial.C (n : ℝ)) *
        (Polynomial.X ^ 3 - (Polynomial.C (n : ℝ) + 2) * Polynomial.X ^ 2 -
          (3 * Polynomial.C (n : ℝ) + 3) * Polynomial.X - (2 * Polynomial.C (n : ℝ) - 4)) := by
  intro n; have hn : 1 ≤ n := one_le_fieldOrderPred F
  let eU := Fintype.equivFin {a : F // a ≠ 0}
  let e := (h2VertexEquiv F).symm.trans
    ((Equiv.refl (Fin 4)).sumCongr
      ((eU.trans (finCongr (card_nonzero_eq_fieldOrderPred F))).prodCongr (Equiv.refl _)))
  rw [← Matrix.charpoly_reindex e ((subgraphH2 F).adjMatrix ℝ), adjMatrix_subgraphH2_reindex]
  have hchar :
      (Matrix.fromBlocks (h2A0Block ℝ)
          (Matrix.of fun (a : Fin 4) (q : Fin n × Fin 4) ↦ h2LBlock ℝ a q.2)
          (Matrix.of fun (p : Fin n × Fin 4) (b : Fin 4) ↦ (h2LBlock ℝ)ᵀ p.2 b)
          (blockConstDiag n (h1DiagBlock ℝ) (h1OffBlock ℝ))).charmatrix =
        Matrix.fromBlocks (h2A0Block ℝ).charmatrix
          (Matrix.of fun (a : Fin 4) (q : Fin n × Fin 4) ↦
            (-(h2LBlock ℝ).map Polynomial.C) a q.2)
          (Matrix.of fun (p : Fin n × Fin 4) (b : Fin 4) ↦
            (-(h2LBlock ℝ)ᵀ.map Polynomial.C) p.2 b)
          (blockConstDiag n (h1DiagBlock ℝ).charmatrix (-(h1OffBlock ℝ).map Polynomial.C)) := by
    ext s₁ s₂ : 2; rcases s₁ with i₁ | ⟨idx₁, k₁⟩ <;> rcases s₂ with i₂ | ⟨idx₂, k₂⟩
    · by_cases hi : i₁ = i₂
      · subst hi; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hi]
    · simp [Matrix.charmatrix_apply_ne]
    · simp [Matrix.charmatrix_apply_ne]
    · by_cases hi : idx₁ = idx₂
      · subst hi; by_cases hk : k₁ = k₂
        · subst hk; simp [Matrix.charmatrix_apply_eq]
        · simp [Matrix.charmatrix_apply_ne, hk]
      · have hne : (Sum.inr (idx₁, k₁) : Fin 4 ⊕ Fin n × Fin 4) ≠ Sum.inr (idx₂, k₂) :=
          fun h ↦ hi (Prod.mk.inj (Sum.inr.inj h)).1
        simp [Matrix.charmatrix_apply_ne, hne, hi]
  rw [Matrix.charpoly, hchar, det_fromBlocks_blockConstDiag hn, ← Polynomial.C_eq_natCast,
    det_h2_top_block (n : ℝ), det_h1_bot_block, mul_pow, ← pow_mul, ← pow_mul]
  have hexp1 : 2 * (n - 1) = 2 * n - 2 := by omega
  have hexp2 : 2 * n - 1 = 1 + (2 * n - 2) := by omega
  rw [hexp1, hexp2, pow_add, pow_one]; ring

/-- Specialization of `charpoly A(H₂)` to `F = ZMod 2` (`n = 1`):
`charpoly A(H₂) = (X - 1) * (X + 2)^2 * (X^2 - 2) * (X^3 - 3 X^2 - 6 X + 2)`. -/
theorem charpoly_adjMatrix_subgraphH2_zmod_two :
    ((subgraphH2 (ZMod 2)).adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 2) ^ 2 * (Polynomial.X ^ 2 - 2) *
        (Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 - 6 * Polynomial.X + 2) := by
  have hcp := charpoly_adjMatrix_subgraphH2 (ZMod 2)
  have hn : fieldOrderPred (ZMod 2) = 1 := by rw [fieldOrderPred_def, ZMod.card]
  rw [hn] at hcp; simp only [Nat.cast_one, map_one] at hcp; rw [hcp]; ring

/-- Counterexample on `F = ZMod 2` (`n = 1`): `charpoly A(H₂)` has degree `8 ≠ 4n - 1 = 3`
(`Spectra_paper_cco.tex`, line 297). -/
theorem natDegree_charpoly_adjMatrix_subgraphH2_zmod_two :
    ((subgraphH2 (ZMod 2)).adjMatrix ℝ).charpoly.natDegree = 8 ∧
      ((subgraphH2 (ZMod 2)).adjMatrix ℝ).charpoly.natDegree ≠
        4 * fieldOrderPred (ZMod 2) - 1 := by
  have hn : fieldOrderPred (ZMod 2) = 1 := by rw [fieldOrderPred_def, ZMod.card]
  have hdeg : ((subgraphH2 (ZMod 2)).adjMatrix ℝ).charpoly.natDegree = 8 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_congr (h2VertexEquiv (ZMod 2)).symm,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      card_nonzero_eq_fieldOrderPred, hn]
  omega

/-- Counterexample on `F = ZMod 2` (`n = 1`): evaluating `charpoly A(H₂)` at `-n = -1` gives
`8 ≠ 0`, refuting `-n` as an eigenvalue (`Spectra_paper_cco.tex`, line 297). -/
theorem eval_charpoly_adjMatrix_subgraphH2_zmod_two_neg_one :
    ((subgraphH2 (ZMod 2)).adjMatrix ℝ).charpoly.eval
        (-((fieldOrderPred (ZMod 2) : ℝ))) = 8 ∧
      ((subgraphH2 (ZMod 2)).adjMatrix ℝ).charpoly.eval
        (-((fieldOrderPred (ZMod 2) : ℝ))) ≠ 0 := by
  have hn : fieldOrderPred (ZMod 2) = 1 := by rw [fieldOrderPred_def, ZMod.card]
  rw [charpoly_adjMatrix_subgraphH2_zmod_two, hn]; norm_num

end SubgraphH2Spectrum

end

end Papers.arxiv_2312_09934
