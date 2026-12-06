module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Aguiar, Pedro Soares, "The
   Bifurcation Coalescence Problem for Feedforward Coalescence Networks", arXiv:2311.13506,
   https://arxiv.org/abs/2311.13506. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13506.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.LinearAlgebra.Eigenspace.Fitting
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Eigenvalue and Eigenvector Structure of Feedforward Coalescence Networks

Spectral decomposition of the out-Laplacian of a two-component feedforward coalescence network
(FFCN) `N₁ ∘ N₂`, proved under standard Lean axioms.

## Main declarations

- `coalesceMatrix_outLaplacian_mulVec_joinVec`, `charpoly_outLaplacian_of_isFFCN`,
  `charpoly_coalesceMatrix_outLaplacian`, `X_mul_charpoly_coalesceMatrix_outLaplacian`:
  block action and characteristic polynomial factorization for `L_{N₁ ∘ N₂}`.
- `charpoly_isRoot_coalesceMatrix_outLaplacian_iff`,
  `rootMultiplicity_zero_coalesceMatrix_outLaplacian`,
  `rootMultiplicity_coalesceMatrix_outLaplacian_of_ne_zero`: eigenvalue union and algebraic
  multiplicity formulas over `ℝ` and `ℂ`.
- `IsSemisimpleEigenvalue`, `isSemisimpleEigenvalue_zero_outLaplacian_of_nonneg`,
  `exists_connected_signed_not_semisimple_zero`, `finrank_ker_coalesceMatrix_outLaplacian`,
  `exists_basis_ker_outLaplacian_first_coord_zero`: zero-eigenvalue semisimplicity for
  nonnegative weights, connected signed-weight counterexample, unconditional geometric
  multiplicity formula, and normalized kernel basis.
- `joinVec_mem_ker_coalesceMatrix_outLaplacian_iff`,
  `exists_joinVec_mem_maxGenEigenspace_coalesceMatrix_outLaplacian_iff`,
  `joinVec_zero_zero_mem_maxGenEigenspace_coalesceMatrix_outLaplacian_iff`,
  `coalesceKernelBasis`: ordinary and generalized eigenvector correspondence and explicit
  kernel basis for `L_{N₁ ∘ N₂}`.
- `coalesceMatrix_eigenvector_iff_of_mem_range`,
  `isSemisimpleEigenvalue_coalesceMatrix_iff_of_mem_range`,
  `exists_generalized_eigenvector_not_semisimple_of_notMem_range`: nonzero-eigenvalue
  lifting and semisimplicity criteria.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 3.1):
- `\label{eq:block_L}` (L751–761): `coalesceMatrix_outLaplacian_mulVec_joinVec`,
  `charpoly_coalesceMatrix_outLaplacian`, `X_mul_charpoly_coalesceMatrix_outLaplacian`.
- `\label{prop:eig_val}` (L765–774): `charpoly_isRoot_coalesceMatrix_outLaplacian_iff`,
  `charpoly_isRoot_coalesceMatrix_outLaplacian_complex_iff`,
  `rootMultiplicity_zero_coalesceMatrix_outLaplacian`,
  `rootMultiplicity_coalesceMatrix_outLaplacian_of_ne_zero`.
- `\label{Rems:eigen_0}` (L777–782): `isSemisimpleEigenvalue_zero_outLaplacian_of_nonneg`,
  `exists_connected_signed_not_semisimple_zero`, `finrank_ker_coalesceMatrix_outLaplacian`,
  `exists_basis_ker_outLaplacian_first_coord_zero`.
- `\label{prop:eig_vec}` (L786–844): `joinVec_mem_ker_coalesceMatrix_outLaplacian_iff`,
  `joinVec_zero_zero_mem_ker_coalesceMatrix_outLaplacian_of_mem_ker`,
  `exists_joinVec_mem_maxGenEigenspace_coalesceMatrix_outLaplacian_iff`,
  `joinVec_zero_zero_mem_maxGenEigenspace_coalesceMatrix_outLaplacian_iff`.
- `\label{Rems:eigenvec_0}` (L852–858): `coalesceKernelBasis`.
- `\label{cor:semisimpleeigen}`, `\label{rmk:geneig}` (L864–895):
  `coalesceMatrix_eigenvector_iff_of_mem_range`,
  `isSemisimpleEigenvalue_coalesceMatrix_iff_of_mem_range`,
  `exists_generalized_eigenvector_not_semisimple_of_notMem_range`.

## Formalization Notes

- `\label{Rems:eigen_0}` (i) (`main.tex:779`) states that the zero eigenvalue of a Laplacian
  matrix is always semisimple, citing Proposition 12 of Chebotarev and Agaev (2002) without
  stating their nonnegative-weight hypothesis (`w_{ij} ≥ 0`), while `main.tex:323` permits
  arbitrary real weights `w_{ij} ∈ ℝ`. Semisimplicity of `0` holds for nonnegative weights
  (`isSemisimpleEigenvalue_zero_outLaplacian_of_nonneg`) and fails for connected signed-weight
  networks (`exists_connected_signed_not_semisimple_zero`), whereas the geometric multiplicity
  formula `m_g(0) = m_g^1(0) + m_g^2(0) - 1` holds unconditionally
  (`finrank_ker_coalesceMatrix_outLaplacian`).
-/

@[expose] public section

namespace Papers.arxiv_2311_13506

open Matrix Finset Polynomial

/-! ### Block action and characteristic polynomial for FFCN out-Laplacians -/

section BlockCharpoly

private def finOneSumEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv | .inl a => by fin_cases a; rfl | .inr _ => rfl
  right_inv i := Fin.cases rfl (fun _ ↦ rfl) i

/-- In an FFCN `W₂`, `(W₂.outLaplacian *ᵥ Fin.cons c w) 0 = 0` because row `0` is zero. -/
theorem outLaplacian_mulVec_cons_zero {m₂ : ℕ} {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (c : ℝ) (w : Fin m₂ → ℝ) :
    (W₂.outLaplacian *ᵥ Fin.cons (α := fun _ ↦ ℝ) c w) 0 = 0 := by
  have hrow := isFFCN_iff_firstRow_outLaplacian_eq_zero.mp hff
  rw [Matrix.mulVec, dotProduct]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hrow j, zero_mul]

/-- Tail entries of `W₂.outLaplacian *ᵥ Fin.cons c w` equal
`c • firstCol W₂.outLaplacian + dropFirstSubmatrix W₂.outLaplacian *ᵥ w`. -/
theorem outLaplacian_mulVec_cons_tail {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (c : ℝ) (w : Fin m₂ → ℝ) :
    (fun i : Fin m₂ ↦ (W₂.outLaplacian *ᵥ Fin.cons (α := fun _ ↦ ℝ) c w) i.succ) =
      c • firstCol W₂.outLaplacian + dropFirstSubmatrix W₂.outLaplacian *ᵥ w := by
  funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, firstCol_apply,
    dropFirstSubmatrix_apply, mul_comm c]

/-- For an FFCN `W₂`,
`W₂.outLaplacian *ᵥ (0, w) = (0, dropFirstSubmatrix W₂.outLaplacian *ᵥ w)`. -/
theorem outLaplacian_mulVec_cons_zero_left {m₂ : ℕ} {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (w : Fin m₂ → ℝ) :
    W₂.outLaplacian *ᵥ Fin.cons (α := fun _ ↦ ℝ) 0 w =
      Fin.cons (α := fun _ ↦ ℝ) 0 (dropFirstSubmatrix W₂.outLaplacian *ᵥ w) := by
  funext i; refine Fin.cases (outLaplacian_mulVec_cons_zero hff 0 w) (fun p ↦ ?_) i
  simpa using congrFun (outLaplacian_mulVec_cons_tail W₂ 0 w) p

/-- Action of `(coalesceMatrix W₁ W₂).outLaplacian` on `joinVec v c w`. -/
theorem coalesceMatrix_outLaplacian_mulVec_joinVec {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (v : Fin m₁ → ℝ) (c : ℝ) (w : Fin m₂ → ℝ) :
    (coalesceMatrix W₁ W₂).outLaplacian *ᵥ joinVec v c w =
      joinVec (Fin.init (W₁.outLaplacian *ᵥ Fin.snoc (α := fun _ ↦ ℝ) v c))
        ((W₁.outLaplacian *ᵥ Fin.snoc (α := fun _ ↦ ℝ) v c) (Fin.last m₁))
        (c • firstCol W₂.outLaplacian + dropFirstSubmatrix W₂.outLaplacian *ᵥ w) := by
  have hb := coalesceMatrix_outLaplacian_eq_fromBlocks W₁ hff
  funext k; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
  · have h11 (a b : Fin (m₁ + 1)) : (coalesceMatrix W₁ W₂).outLaplacian (Fin.castAdd m₂ a)
        (Fin.castAdd m₂ b) = W₁.outLaplacian a b := by simpa using congrFun₂ hb (.inl a) (.inl b)
    have h12 (a : Fin (m₁ + 1)) (b : Fin m₂) : (coalesceMatrix W₁ W₂).outLaplacian
        (Fin.castAdd m₂ a) (Fin.natAdd (m₁ + 1) b) = 0 := by
      simpa using congrFun₂ hb (.inl a) (.inr b)
    rw [Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp_rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, h11, h12, zero_mul,
      Finset.sum_const_zero, add_zero, joinVec_castAdd]
    refine Fin.lastCases ?_ (fun p ↦ ?_) i <;> simp [Matrix.mulVec, dotProduct, Fin.init_def]
  · have h21 (a : Fin m₂) (b : Fin (m₁ + 1)) : (coalesceMatrix W₁ W₂).outLaplacian
        (Fin.natAdd (m₁ + 1) a) (Fin.castAdd m₂ b) =
          if b = Fin.last m₁ then W₂.outLaplacian a.succ 0 else 0 := by
      simpa using congrFun₂ hb (.inr a) (.inl b)
    have h22 (a b : Fin m₂) : (coalesceMatrix W₁ W₂).outLaplacian (Fin.natAdd (m₁ + 1) a)
        (Fin.natAdd (m₁ + 1) b) = dropFirstSubmatrix W₂.outLaplacian a b := by simp
    rw [Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp_rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, h21, h22, joinVec_castAdd,
      joinVec_natAdd]
    simp [Matrix.mulVec, dotProduct, ite_mul, zero_mul, firstCol_apply, dropFirstSubmatrix_apply,
      mul_comm c]

/-- Characteristic polynomial of `W₂.outLaplacian` for an FFCN `W₂`. -/
theorem charpoly_outLaplacian_of_isFFCN {m₂ : ℕ} {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) :
    W₂.outLaplacian.charpoly = X * (dropFirstSubmatrix W₂.outLaplacian).charpoly := by
  have hrow := isFFCN_iff_firstRow_outLaplacian_eq_zero.mp hff
  let e := (finOneSumEquiv m₂).symm
  have hblock : W₂.outLaplacian.reindex e e = Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin m₂) ℝ) (Matrix.of fun i _ ↦ W₂.outLaplacian i.succ 0)
      (dropFirstSubmatrix W₂.outLaplacian) := by
    ext (a | i) (b | j) <;> try fin_cases a
    all_goals try fin_cases b
    · exact hrow 0
    · exact hrow j.succ
    · rfl
    · rfl
  rw [← Matrix.charpoly_reindex e W₂.outLaplacian, hblock, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_zero, Fintype.card_fin, pow_one]

/-- Characteristic polynomial of `(coalesceMatrix W₁ W₂).outLaplacian`. -/
theorem charpoly_coalesceMatrix_outLaplacian {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) : (coalesceMatrix W₁ W₂).outLaplacian.charpoly =
      W₁.outLaplacian.charpoly * (dropFirstSubmatrix W₂.outLaplacian).charpoly := by
  rw [← Matrix.charpoly_reindex finSumFinEquiv.symm (coalesceMatrix W₁ W₂).outLaplacian,
    coalesceMatrix_outLaplacian_eq_fromBlocks W₁ hff, Matrix.charpoly_fromBlocks_zero₁₂]

/-- Product relation `X * χ(L_N) = χ(L_{N₁}) * χ(L_{N₂})` for an FFCN `W₂`. -/
theorem X_mul_charpoly_coalesceMatrix_outLaplacian {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) : X * (coalesceMatrix W₁ W₂).outLaplacian.charpoly =
      W₁.outLaplacian.charpoly * W₂.outLaplacian.charpoly := by
  rw [charpoly_coalesceMatrix_outLaplacian W₁ hff, charpoly_outLaplacian_of_isFFCN hff]; ring

/-- Every nonempty square out-Laplacian has `0` as a root of its charpoly. -/
theorem isRoot_zero_charpoly_outLaplacian {n : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) :
    W.outLaplacian.charpoly.IsRoot 0 := by
  have hv : (fun _ : Fin n ↦ (1 : ℝ)) ∈ Module.End.eigenspace W.outLaplacian.toLin' 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul, Matrix.toLin'_apply,
      Matrix.outLaplacian_mulVec_const]
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, fun h0 ↦ one_ne_zero (congrFun h0 0)⟩

/-- The algebraic multiplicity of `0` in `W.outLaplacian.charpoly` is at least `1`. -/
theorem one_le_rootMultiplicity_zero_outLaplacian {n : ℕ} [NeZero n]
    (W : Matrix (Fin n) (Fin n) ℝ) : 1 ≤ W.outLaplacian.charpoly.rootMultiplicity 0 :=
  (Polynomial.rootMultiplicity_pos W.outLaplacian.charpoly_monic.ne_zero).mpr
    (isRoot_zero_charpoly_outLaplacian W)

/-- Over `ℂ`, every nonempty square out-Laplacian has `0` as a root of its charpoly. -/
theorem isRoot_zero_charpoly_outLaplacian_complex {n : ℕ} [NeZero n]
    (W : Matrix (Fin n) (Fin n) ℝ) :
    (W.outLaplacian.map (algebraMap ℝ ℂ)).charpoly.IsRoot 0 := by
  rw [Matrix.charpoly_map]
  simpa using (isRoot_zero_charpoly_outLaplacian W).map (f := algebraMap ℝ ℂ)

end BlockCharpoly

/-! ### Proposition 3.1: Eigenvalues and algebraic multiplicities -/

section PropEigVal

private lemma isRoot_iff_of_X_pow_mul_eq {K : Type*} [Field K] {r : ℕ} {p q : K[X]}
    (h : X ^ r * p = q) {μ : K} (hμ : μ ≠ 0) : p.IsRoot μ ↔ q.IsRoot μ := by
  have hev := congrArg (Polynomial.eval μ) h
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.IsRoot.def] at hev ⊢
  rw [← hev, mul_eq_zero, or_iff_right (pow_ne_zero r hμ)]

private lemma rootMultiplicity_zero_of_X_pow_mul_eq {K : Type*} [Field K] {r : ℕ} {p q : K[X]}
    (hp : p ≠ 0) (h : X ^ r * p = q) : r + p.rootMultiplicity 0 = q.rootMultiplicity 0 := by
  have hm := congrArg (Polynomial.rootMultiplicity 0) h
  rwa [mul_comm, show (X : K[X]) = X - C 0 by rw [map_zero, sub_zero],
    Polynomial.rootMultiplicity_mul_X_sub_C_pow hp, add_comm] at hm

private lemma rootMultiplicity_ne_zero_of_X_pow_mul_eq {K : Type*} [Field K] {r : ℕ} {p q : K[X]}
    (hp : p ≠ 0) (h : X ^ r * p = q) {μ : K} (hμ : μ ≠ 0) :
    p.rootMultiplicity μ = q.rootMultiplicity μ := by
  have hm := congrArg (Polynomial.rootMultiplicity μ) h
  have hxr : (X ^ r : K[X]).rootMultiplicity μ = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp [hμ])
  rwa [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero r Polynomial.X_ne_zero) hp),
    hxr, zero_add] at hm

private lemma isRoot_of_X_mul_eq_mul {K : Type*} [Field K] {q p₁ p₂ : K[X]}
    (hq0 : q.IsRoot 0) (hp0 : p₁.IsRoot 0) (h : X * q = p₁ * p₂) (μ : K) :
    q.IsRoot μ ↔ p₁.IsRoot μ ∨ p₂.IsRoot μ := by
  by_cases hμ : μ = 0
  · subst hμ; exact ⟨fun _ ↦ .inl hp0, fun _ ↦ hq0⟩
  · rw [isRoot_iff_of_X_pow_mul_eq ((pow_one (X : K[X])).symm ▸ h) hμ,
      Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero]; rfl

private lemma rootMult_zero_of_X_mul {K : Type*} [Field K] {q p₁ p₂ : K[X]} (hq : q ≠ 0)
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (h : X * q = p₁ * p₂) :
    q.rootMultiplicity 0 = p₁.rootMultiplicity 0 + p₂.rootMultiplicity 0 - 1 := by
  have hm := rootMultiplicity_zero_of_X_pow_mul_eq hq ((pow_one (X : K[X])).symm ▸ h)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hp₁ hp₂)] at hm; omega

private lemma rootMult_nz_of_X_mul {K : Type*} [Field K] {q p₁ p₂ : K[X]} (hq : q ≠ 0)
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (h : X * q = p₁ * p₂) {μ : K} (hμ : μ ≠ 0) :
    q.rootMultiplicity μ = p₁.rootMultiplicity μ + p₂.rootMultiplicity μ := by
  have hm := rootMultiplicity_ne_zero_of_X_pow_mul_eq hq ((pow_one (X : K[X])).symm ▸ h) hμ
  rwa [Polynomial.rootMultiplicity_mul (mul_ne_zero hp₁ hp₂)] at hm

private lemma X_mul_charpoly_coalesceMatrix_complex {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) : X * ((coalesceMatrix W₁ W₂).outLaplacian.map (algebraMap ℝ ℂ)).charpoly =
      (W₁.outLaplacian.map (algebraMap ℝ ℂ)).charpoly *
        (W₂.outLaplacian.map (algebraMap ℝ ℂ)).charpoly := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (X_mul_charpoly_coalesceMatrix_outLaplacian W₁ hff)
  simpa only [Polynomial.map_mul, Polynomial.map_X, ← Matrix.charpoly_map] using h

/-- **Proposition 3.1**: over `ℝ`, roots of `χ(L_{N₁ ∘ N₂})` are the
union of roots of `χ(L_{N₁})` and `χ(L_{N₂})`. -/
theorem charpoly_isRoot_coalesceMatrix_outLaplacian_iff {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ) : (coalesceMatrix W₁ W₂).outLaplacian.charpoly.IsRoot μ ↔
      W₁.outLaplacian.charpoly.IsRoot μ ∨ W₂.outLaplacian.charpoly.IsRoot μ := by
  have : NeZero (m₁ + 1 + m₂) := ⟨by omega⟩
  exact isRoot_of_X_mul_eq_mul (isRoot_zero_charpoly_outLaplacian _)
    (isRoot_zero_charpoly_outLaplacian _) (X_mul_charpoly_coalesceMatrix_outLaplacian W₁ hff) μ

/-- **Proposition 3.1** over `ℂ`: complex eigenvalues of `L_{N₁ ∘ N₂}` are the union of those
of `L_{N₁}` and `L_{N₂}`. -/
theorem charpoly_isRoot_coalesceMatrix_outLaplacian_complex_iff {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℂ) :
    ((coalesceMatrix W₁ W₂).outLaplacian.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
      (W₁.outLaplacian.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ∨
        (W₂.outLaplacian.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  have : NeZero (m₁ + 1 + m₂) := ⟨by omega⟩
  exact isRoot_of_X_mul_eq_mul (isRoot_zero_charpoly_outLaplacian_complex _)
    (isRoot_zero_charpoly_outLaplacian_complex _) (X_mul_charpoly_coalesceMatrix_complex W₁ hff) μ

/-- **Proposition 3.1 (i)**: `m_a(0) = m₁_a(0) + m₂_a(0) - 1`. -/
theorem rootMultiplicity_zero_coalesceMatrix_outLaplacian {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) : (coalesceMatrix W₁ W₂).outLaplacian.charpoly.rootMultiplicity 0 =
      W₁.outLaplacian.charpoly.rootMultiplicity 0 +
        W₂.outLaplacian.charpoly.rootMultiplicity 0 - 1 :=
  rootMult_zero_of_X_mul (coalesceMatrix W₁ W₂).outLaplacian.charpoly_monic.ne_zero
    W₁.outLaplacian.charpoly_monic.ne_zero W₂.outLaplacian.charpoly_monic.ne_zero
    (X_mul_charpoly_coalesceMatrix_outLaplacian W₁ hff)

/-- **Proposition 3.1 (i)** over `ℂ`: `m_a(0) = m₁_a(0) + m₂_a(0) - 1`. -/
theorem rootMultiplicity_zero_coalesceMatrix_outLaplacian_complex {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) :
    ((coalesceMatrix W₁ W₂).outLaplacian.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity 0 =
      (W₁.outLaplacian.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity 0 +
        (W₂.outLaplacian.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity 0 - 1 :=
  rootMult_zero_of_X_mul
    ((coalesceMatrix W₁ W₂).outLaplacian.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero
    (W₁.outLaplacian.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero
    (W₂.outLaplacian.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero
    (X_mul_charpoly_coalesceMatrix_complex W₁ hff)

/-- **Proposition 3.1 (ii)**: over `ℝ`, for `μ ≠ 0`,
`m_a(μ) = m₁_a(μ) + m₂_a(μ)`. -/
theorem rootMultiplicity_coalesceMatrix_outLaplacian_of_ne_zero {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) {μ : ℝ} (hμ : μ ≠ 0) :
    (coalesceMatrix W₁ W₂).outLaplacian.charpoly.rootMultiplicity μ =
      W₁.outLaplacian.charpoly.rootMultiplicity μ + W₂.outLaplacian.charpoly.rootMultiplicity μ :=
  rootMult_nz_of_X_mul (coalesceMatrix W₁ W₂).outLaplacian.charpoly_monic.ne_zero
    W₁.outLaplacian.charpoly_monic.ne_zero W₂.outLaplacian.charpoly_monic.ne_zero
    (X_mul_charpoly_coalesceMatrix_outLaplacian W₁ hff) hμ

/-- **Proposition 3.1 (ii)** over `ℂ`: for `μ ≠ 0`, `m_a(μ) = m₁_a(μ) + m₂_a(μ)`. -/
theorem rootMultiplicity_coalesceMatrix_outLaplacian_complex_of_ne_zero {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) {μ : ℂ} (hμ : μ ≠ 0) :
    ((coalesceMatrix W₁ W₂).outLaplacian.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity μ =
      (W₁.outLaplacian.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity μ +
        (W₂.outLaplacian.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity μ :=
  rootMult_nz_of_X_mul
    ((coalesceMatrix W₁ W₂).outLaplacian.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero
    (W₁.outLaplacian.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero
    (W₂.outLaplacian.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero
    (X_mul_charpoly_coalesceMatrix_complex W₁ hff) hμ

end PropEigVal

/-! ### Block projection / injection helpers -/

section BlockHelpers

private lemma fin_cons_zero_succ {m : ℕ} (y : Fin (m + 1) → ℝ) :
    Fin.cons (α := fun _ ↦ ℝ) (y 0) (fun i ↦ y i.succ) = y := by
  funext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma fin_snoc_zero_zero {m : ℕ} : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin m → ℝ) 0 = 0 := by
  funext i; exact Fin.lastCases (Fin.snoc_last _ _) (fun p ↦ Fin.snoc_castSucc _ _ p) i

private lemma map_pow_comm {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] (f : M₁ →ₗ[ℝ] M₂) (T₁ : Module.End ℝ M₁)
    (T₂ : Module.End ℝ M₂) (h : ∀ x, f (T₁ x) = T₂ (f x)) (k : ℕ) (x : M₁) :
    f ((T₁ ^ k) x) = (T₂ ^ k) (f x) := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

/-- Linear projection `(v, c, w) ↦ (v, c)` onto the first `m₁ + 1` coordinates of
`Fin (m₁ + 1 + m₂) → ℝ`. -/
def leftProj {m₁ m₂ : ℕ} : (Fin (m₁ + 1 + m₂) → ℝ) →ₗ[ℝ] (Fin (m₁ + 1) → ℝ) where
  toFun x i := x (Fin.castAdd m₂ i); map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma leftProj_def {m₁ m₂ : ℕ} (x : Fin (m₁ + 1 + m₂) → ℝ) :
    leftProj x = fun i ↦ x (Fin.castAdd m₂ i) := rfl

theorem leftProj_apply {m₁ m₂ : ℕ} (x : Fin (m₁ + 1 + m₂) → ℝ) (i : Fin (m₁ + 1)) :
    leftProj x i = x (Fin.castAdd m₂ i) := rfl

/-- `leftProj` extracts `Fin.snoc v c` from `joinVec v c w`. -/
theorem leftProj_joinVec {m₁ m₂ : ℕ} (v : Fin m₁ → ℝ) (c : ℝ) (w : Fin m₂ → ℝ) :
    leftProj (joinVec v c w) = Fin.snoc (α := fun _ ↦ ℝ) v c := by
  funext _; exact joinVec_castAdd _ _ _ _

private def joinRight {m₁ m₂ : ℕ} : (Fin m₂ → ℝ) →ₗ[ℝ] (Fin (m₁ + 1 + m₂) → ℝ) where
  toFun := joinVec 0 0; map_add' _ _ := by rw [← joinVec_add, zero_add, zero_add]
  map_smul' _ _ := by rw [← joinVec_smul, smul_zero, mul_zero]; rfl

private lemma joinRight_injective {m₁ m₂ : ℕ} :
    Function.Injective (joinRight (m₁ := m₁) (m₂ := m₂)) := fun _ _ h ↦ (joinVec_inj h).2.2

private lemma leftProj_joinRight {m₁ m₂ : ℕ} (w : Fin m₂ → ℝ) :
    leftProj (joinRight (m₁ := m₁) w) = 0 := by
  change leftProj (joinVec (0 : Fin m₁ → ℝ) 0 w) = 0; rw [leftProj_joinVec, fin_snoc_zero_zero]

private lemma eq_joinRight_of_leftProj_eq_zero {m₁ m₂ : ℕ} {x : Fin (m₁ + 1 + m₂) → ℝ}
    (hx : leftProj x = 0) : x = joinRight (fun j ↦ x (Fin.natAdd (m₁ + 1) j)) := by
  conv_lhs => rw [eq_joinVec x]
  have hv : Fin.init (x ∘ Fin.castAdd m₂) = 0 := by
    funext p; simpa [Fin.init_def, leftProj] using congrFun hx p.castSucc
  have hc : x (Fin.castAdd m₂ (Fin.last m₁)) = 0 := congrFun hx (Fin.last m₁)
  rw [hv, hc]; rfl

/-- `leftProj` intertwines `(coalesceMatrix W₁ W₂).outLaplacian - μ • 1` with
`W₁.outLaplacian - μ • 1` for an FFCN `W₂`. -/
theorem leftProj_outLaplacian_sub_smul {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ) (x : Fin (m₁ + 1 + m₂) → ℝ) :
    leftProj (((coalesceMatrix W₁ W₂).outLaplacian.toLin' - μ • 1) x) =
      (W₁.outLaplacian.toLin' - μ • 1) (leftProj x) := by
  rw [eq_joinVec x]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    Matrix.toLin'_apply, map_sub, map_smul, leftProj_joinVec,
    coalesceMatrix_outLaplacian_mulVec_joinVec W₁ hff]
  funext i; refine Fin.lastCases ?_ (fun p ↦ ?_) i <;> simp [Fin.init_def]

private lemma joinRight_outLaplacian_sub_smul {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ) (w : Fin m₂ → ℝ) :
    joinRight (((dropFirstSubmatrix W₂.outLaplacian).toLin' - μ • 1) w) =
      ((coalesceMatrix W₁ W₂).outLaplacian.toLin' - μ • 1) (joinRight w) := by
  simp only [joinRight, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, Matrix.toLin'_apply,
    coalesceMatrix_outLaplacian_mulVec_joinVec W₁ hff]
  funext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · simp only [finSumFinEquiv_apply_left, joinVec_castAdd, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, fin_snoc_zero_zero, Matrix.mulVec_zero, Fin.init_def, Pi.zero_apply]
    apply Eq.symm; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
  · simp [finSumFinEquiv_apply_right]

private def consZero {m₂ : ℕ} : (Fin m₂ → ℝ) →ₗ[ℝ] (Fin (m₂ + 1) → ℝ) where
  toFun := Fin.cons (α := fun _ ↦ ℝ) 0
  map_add' _ _ := by funext i; exact Fin.cases (by simp) (fun _ ↦ by simp) i
  map_smul' _ _ := by funext i; exact Fin.cases (by simp) (fun _ ↦ by simp) i

private lemma consZero_injective {m₂ : ℕ} :
    Function.Injective (consZero (m₂ := m₂)) := fun _ _ h ↦ by
  funext i; simpa [consZero] using congrFun h i.succ

private lemma consZero_outLaplacian_sub_smul {m₂ : ℕ} {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ) (w : Fin m₂ → ℝ) :
    consZero (((dropFirstSubmatrix W₂.outLaplacian).toLin' - μ • 1) w) =
      (W₂.outLaplacian.toLin' - μ • 1) (consZero w) := by
  simp only [consZero, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, Matrix.toLin'_apply, outLaplacian_mulVec_cons_zero_left hff]
  funext i; apply Eq.symm; refine Fin.cases (by simp) (fun _ ↦ by simp) i

/-- Every generalized `μ`-eigenvector (`μ ≠ 0`) of an FFCN component `W` has `0`-th coordinate
equal to `0`. -/
theorem isFFCN_maxGenEigenspace_first_coord_zero {m : ℕ}
    {W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hff : IsFFCN W) {μ : ℝ} (hμ : μ ≠ 0)
    {v : Fin (m + 1) → ℝ} (hv : v ∈ Module.End.maxGenEigenspace W.outLaplacian.toLin' μ) :
    v 0 = 0 := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ μ v).mp hv
  have hcoord : ∀ j : ℕ, ∀ y : Fin (m + 1) → ℝ,
      (((W.outLaplacian.toLin' - μ • 1) ^ j) y) 0 = (-μ) ^ j * y 0 := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      intro y; rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, Matrix.toLin'_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hy0 : (W.outLaplacian *ᵥ y) 0 = 0 := by
        rw [← fin_cons_zero_succ y]; exact outLaplacian_mulVec_cons_zero hff _ _
      rw [hy0, zero_sub, pow_succ]; ring
  have h0 := congrFun hk 0; rw [hcoord k v, Pi.zero_apply, mul_eq_zero] at h0
  exact h0.resolve_left (pow_ne_zero k (neg_ne_zero.mpr hμ))

/-- Every ordinary `μ`-eigenvector (`μ ≠ 0`) of an FFCN component `W` has `0`-th coordinate
equal to `0`. -/
theorem isFFCN_eigenspace_first_coord_zero {m : ℕ} {W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hff : IsFFCN W) {μ : ℝ} (hμ : μ ≠ 0) {v : Fin (m + 1) → ℝ}
    (hv : v ∈ Module.End.eigenspace W.outLaplacian.toLin' μ) : v 0 = 0 :=
  isFFCN_maxGenEigenspace_first_coord_zero hff hμ (Module.End.eigenspace_le_maxGenEigenspace hv)

end BlockHelpers

/-! ### Proposition 3.3: Generalized and ordinary eigenvectors -/

section PropEigVec

/-- **Proposition 3.3 (i)**: for `μ = 0`, `(v, c, w)` lies in
`ker L_N` iff `(v, c) ∈ ker L_{N₁}` and `(c, w) ∈ ker L_{N₂}`. -/
theorem joinVec_mem_ker_coalesceMatrix_outLaplacian_iff {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (v : Fin m₁ → ℝ) (c : ℝ) (w : Fin m₂ → ℝ) :
    joinVec v c w ∈ LinearMap.ker (coalesceMatrix W₁ W₂).outLaplacian.toLin' ↔
      Fin.snoc (α := fun _ ↦ ℝ) v c ∈ LinearMap.ker W₁.outLaplacian.toLin' ∧
        Fin.cons (α := fun _ ↦ ℝ) c w ∈ LinearMap.ker W₂.outLaplacian.toLin' := by
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply,
    coalesceMatrix_outLaplacian_mulVec_joinVec W₁ hff, joinVec_eq_zero_iff]
  refine ⟨fun ⟨h1, hc, h2⟩ ↦ ⟨funext fun i ↦ Fin.lastCases hc (fun p ↦ by
      simpa [Fin.init_def] using congrFun h1 p) i, funext fun i ↦ Fin.cases
      (outLaplacian_mulVec_cons_zero hff c w) (fun p ↦ by
        simpa using (congrFun (outLaplacian_mulVec_cons_tail W₂ c w) p).trans (congrFun h2 p)) i⟩,
    fun ⟨h1, h2⟩ ↦ ⟨funext fun p ↦ by simpa [Fin.init_def] using congrFun h1 p.castSucc,
      congrFun h1 (Fin.last m₁), by
      rw [← outLaplacian_mulVec_cons_tail]; funext p; exact congrFun h2 p.succ⟩⟩

/-- **Proposition 3.3 (ii)**: if `(0, w) ∈ ker L_{N₂}`, then
`(0, 0, w) ∈ ker L_N`. -/
theorem joinVec_zero_zero_mem_ker_coalesceMatrix_outLaplacian_of_mem_ker {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) {w : Fin m₂ → ℝ}
    (hw : Fin.cons (α := fun _ ↦ ℝ) 0 w ∈ LinearMap.ker W₂.outLaplacian.toLin') :
    joinVec (0 : Fin m₁ → ℝ) 0 w ∈ LinearMap.ker (coalesceMatrix W₁ W₂).outLaplacian.toLin' := by
  rw [joinVec_mem_ker_coalesceMatrix_outLaplacian_iff W₁ hff, fin_snoc_zero_zero]
  exact ⟨Submodule.zero_mem _, hw⟩

/-- Equivalence form of **Proposition 3.3 (ii)**. -/
theorem joinVec_zero_zero_mem_ker_coalesceMatrix_outLaplacian_iff {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (w : Fin m₂ → ℝ) :
    joinVec (0 : Fin m₁ → ℝ) 0 w ∈ LinearMap.ker (coalesceMatrix W₁ W₂).outLaplacian.toLin' ↔
      Fin.cons (α := fun _ ↦ ℝ) 0 w ∈ LinearMap.ker W₂.outLaplacian.toLin' := by
  rw [joinVec_mem_ker_coalesceMatrix_outLaplacian_iff W₁ hff, fin_snoc_zero_zero]; simp

/-- Fitting-lifting helper for **Proposition 3.3 (iii)**: every generalized `μ`-eigenvector
`u` of `L_{N₁}` lifts to `(u, w)` in `maxGenEigenspace L_N.toLin' μ` with `w` chosen in the
stable generalized `μ`-eigenrange of `dropFirstSubmatrix W₂.outLaplacian`. -/
theorem exists_joinVec_mem_maxGenEigenspace_and_mem_genEigenrange {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ) (v : Fin m₁ → ℝ) (c : ℝ)
    (hu : Fin.snoc (α := fun _ ↦ ℝ) v c ∈ Module.End.maxGenEigenspace W₁.outLaplacian.toLin' μ) :
    ∃ w ∈ Module.End.genEigenrange (dropFirstSubmatrix W₂.outLaplacian).toLin' μ ⊤, joinVec v c w ∈
      Module.End.maxGenEigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' μ := by
  let F : Module.End ℝ (Fin (m₁ + 1 + m₂) → ℝ) := (coalesceMatrix W₁ W₂).outLaplacian.toLin'
  let F₁ : Module.End ℝ (Fin (m₁ + 1) → ℝ) := W₁.outLaplacian.toLin'
  let FB : Module.End ℝ (Fin m₂ → ℝ) := (dropFirstSubmatrix W₂.outLaplacian).toLin'
  have hcompl := Module.End.isCompl_maxGenEigenspace_genEigenrange_top FB μ
  let T := Module.End.restrictSubSMulGenEigenrangeTopEquiv FB μ
  have hpow : ∀ k : ℕ, ∀ u : Fin (m₁ + 1) → ℝ, ((F₁ - μ • 1) ^ k) u = 0 →
      ∃ w ∈ Module.End.genEigenrange FB μ ⊤, ∃ e ∈ Module.End.maxGenEigenspace FB μ,
        ((F - μ • 1) ^ k) (joinVec (Fin.init u) (u (Fin.last m₁)) w) = joinRight e := by
    intro k; induction k with
    | zero =>
      intro u hu0; simp only [pow_zero, one_apply_eq_self] at hu0; subst hu0
      refine ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, ?_⟩
      ext q; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective q <;> simp [joinRight, Fin.init_def]
      rfl
    | succ k ih =>
      intro u hu0; let u' := (F₁ - μ • 1) u
      obtain ⟨w', hw', e', he', hFk⟩ := ih u' (by rwa [pow_succ, mul_apply_eq_comp] at hu0)
      obtain ⟨e₀, he₀, r₀, hr₀, ha_eq⟩ := Submodule.mem_sup.mp
        (hcompl.sup_eq_top ▸ Submodule.mem_top : u (Fin.last m₁) • firstCol W₂.outLaplacian ∈
          Module.End.maxGenEigenspace FB μ ⊔ Module.End.genEigenrange FB μ ⊤)
      obtain ⟨wr, hwr⟩ := T.surjective (⟨w', hw'⟩ - ⟨r₀, hr₀⟩)
      have hTw : (FB - μ • 1) wr.1 = w' - r₀ := by
        simpa [T, Module.End.restrictSubSMulGenEigenrangeTopEquiv_apply]
          using congrArg Subtype.val hwr
      have hstep : (F - μ • 1) (joinVec (Fin.init u) (u (Fin.last m₁)) wr.1) =
          joinVec (Fin.init u') (u' (Fin.last m₁)) w' + joinRight e₀ := by
        simp only [F, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          Matrix.toLin'_apply, coalesceMatrix_outLaplacian_mulVec_joinVec W₁ hff,
          Fin.snoc_init_self]
        have htail : u (Fin.last m₁) • firstCol W₂.outLaplacian +
            dropFirstSubmatrix W₂.outLaplacian *ᵥ wr.1 - μ • wr.1 = w' + e₀ := by
          rw [add_sub_assoc]
          change u (Fin.last m₁) • firstCol W₂.outLaplacian + (FB - μ • 1) wr.1 = w' + e₀
          rw [hTw, ← ha_eq]; abel
        funext q; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective q
        · simp only [finSumFinEquiv_apply_left, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            joinVec_castAdd, Pi.add_apply, joinRight, LinearMap.coe_mk, AddHom.coe_mk]
          refine Fin.lastCases ?_ (fun p ↦ ?_) i <;> simp [u', F₁, Fin.init_def]
        · simpa [finSumFinEquiv_apply_right, joinRight] using congrFun htail j
      obtain ⟨m₀, hm₀⟩ := (Module.End.mem_maxGenEigenspace FB μ e₀).mp he₀
      refine ⟨wr.1, wr.2, e' + ((FB - μ • 1) ^ k) e₀, Submodule.add_mem _ he'
        ((Module.End.mem_maxGenEigenspace FB μ _).mpr ⟨m₀, by
          rw [← mul_apply_eq_comp, ← pow_add, add_comm, pow_add, mul_apply_eq_comp, hm₀,
            map_zero]⟩), ?_⟩
      rw [pow_succ, mul_apply_eq_comp, hstep, map_add, hFk,
        ← map_pow_comm joinRight _ _ (joinRight_outLaplacian_sub_smul W₁ hff μ) k, ← map_add]
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace F₁ μ _).mp hu
  obtain ⟨w, hw, e, he, hFk⟩ := hpow k (Fin.snoc (α := fun _ ↦ ℝ) v c) hk
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace FB μ e).mp he
  refine ⟨w, hw, (Module.End.mem_maxGenEigenspace F μ _).mpr ⟨m + k, ?_⟩⟩
  rw [show Fin.init (Fin.snoc (α := fun _ ↦ ℝ) v c) = v from funext fun _ ↦ by simp [Fin.init_def],
    Fin.snoc_last] at hFk
  rw [pow_add, mul_apply_eq_comp, hFk,
    ← map_pow_comm joinRight _ _ (joinRight_outLaplacian_sub_smul W₁ hff μ) m, hm, map_zero]

/-- **Proposition 3.3 (iii)**: for `(v, c) ≠ (0, 0)`, there exists
`w` such that `(v, c, w)` is a generalized `μ`-eigenvector of `L_N` iff `(v, c)` lies in
`maxGenEigenspace L_{N₁}.toLin' μ`. -/
theorem exists_joinVec_mem_maxGenEigenspace_coalesceMatrix_outLaplacian_iff {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ) {v : Fin m₁ → ℝ} {c : ℝ}
    (hne : Fin.snoc (α := fun _ ↦ ℝ) v c ≠ 0) :
    (∃ w : Fin m₂ → ℝ, joinVec v c w ∈
        Module.End.maxGenEigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' μ ∧
          joinVec v c w ≠ 0) ↔
      Fin.snoc (α := fun _ ↦ ℝ) v c ∈ Module.End.maxGenEigenspace W₁.outLaplacian.toLin' μ := by
  refine ⟨fun ⟨w, hw, _⟩ ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ μ _).mp hw
    refine (Module.End.mem_maxGenEigenspace _ μ _).mpr ⟨k, ?_⟩
    have hproj := congrArg leftProj hk
    rwa [map_pow_comm leftProj _ _ (leftProj_outLaplacian_sub_smul W₁ hff μ) k,
      leftProj_joinVec, map_zero] at hproj
  · obtain ⟨w, -, hw⟩ := exists_joinVec_mem_maxGenEigenspace_and_mem_genEigenrange W₁ hff μ v c hu
    refine ⟨w, hw, fun h0 ↦ hne ?_⟩; obtain ⟨hv0, hc0, -⟩ := joinVec_eq_zero_iff.mp h0
    funext i; exact Fin.lastCases (by simpa using hc0) (fun p ↦ by simp [hv0]) i

private lemma joinRight_pow_sub_smul_eq_zero_iff {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ) (k : ℕ) (w : Fin m₂ → ℝ) :
    (((coalesceMatrix W₁ W₂).outLaplacian.toLin' - μ • 1) ^ k)
        (joinVec (0 : Fin m₁ → ℝ) 0 w) = 0 ↔
      ((W₂.outLaplacian.toLin' - μ • 1) ^ k) (Fin.cons (α := fun _ ↦ ℝ) 0 w) = 0 := by
  change (((coalesceMatrix W₁ W₂).outLaplacian.toLin' - μ • 1) ^ k) (joinRight w) = 0 ↔
    ((W₂.outLaplacian.toLin' - μ • 1) ^ k) (consZero w) = 0
  rw [← map_pow_comm joinRight _ _ (joinRight_outLaplacian_sub_smul W₁ hff μ) k,
    ← map_pow_comm consZero _ _ (consZero_outLaplacian_sub_smul hff μ) k]
  exact ⟨fun h ↦ by rw [joinRight_injective (h.trans (map_zero joinRight).symm), map_zero],
    fun h ↦ by rw [consZero_injective (h.trans (map_zero consZero).symm), map_zero]⟩

/-- Generalized eigenspace form of **Proposition 3.3 (iv)**. -/
theorem joinVec_zero_zero_mem_maxGenEigenspace_coalesceMatrix_outLaplacian_iff {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ) (w : Fin m₂ → ℝ) :
    joinVec (0 : Fin m₁ → ℝ) 0 w ∈
        Module.End.maxGenEigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' μ ↔
      Fin.cons (α := fun _ ↦ ℝ) 0 w ∈ Module.End.maxGenEigenspace W₂.outLaplacian.toLin' μ := by
  simp only [Module.End.mem_maxGenEigenspace]
  exact exists_congr fun k ↦ joinRight_pow_sub_smul_eq_zero_iff W₁ hff μ k w

/-- Ordinary eigenspace form of **Proposition 3.3 (iv)**. -/
theorem joinVec_zero_zero_mem_eigenspace_coalesceMatrix_outLaplacian_iff {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ) (w : Fin m₂ → ℝ) :
    joinVec (0 : Fin m₁ → ℝ) 0 w ∈
        Module.End.eigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' μ ↔
      Fin.cons (α := fun _ ↦ ℝ) 0 w ∈ Module.End.eigenspace W₂.outLaplacian.toLin' μ := by
  simpa only [Module.End.eigenspace_def, LinearMap.mem_ker, pow_one] using
    joinRight_pow_sub_smul_eq_zero_iff W₁ hff μ 1 w

end PropEigVec

/-! ### Remarks 3.2: Semisimplicity of `0`, geometric multiplicity, and kernel basis -/

section RemarksEigen0

/-- An eigenvalue `μ` of a real square matrix `A` is **semisimple** if its maximal generalized
eigenspace equals its ordinary eigenspace. -/
def IsSemisimpleEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  Module.End.maxGenEigenspace A.toLin' μ = Module.End.eigenspace A.toLin' μ

lemma isSemisimpleEigenvalue_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    IsSemisimpleEigenvalue A μ ↔
      Module.End.maxGenEigenspace A.toLin' μ = Module.End.eigenspace A.toLin' μ := Iff.rfl

@[grind =] theorem isSemisimpleEigenvalue_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} :
    IsSemisimpleEigenvalue A μ ↔
      Module.End.maxGenEigenspace A.toLin' μ = Module.End.eigenspace A.toLin' μ := Iff.rfl

/-- `μ` is a semisimple eigenvalue of `A` iff `genEigenspace μ 2 = eigenspace μ`. -/
theorem isSemisimpleEigenvalue_iff_genEigenspace_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {μ : ℝ} : IsSemisimpleEigenvalue A μ ↔
      Module.End.genEigenspace A.toLin' μ 2 = Module.End.eigenspace A.toLin' μ := by
  refine ⟨fun h ↦ le_antisymm (h ▸ Module.End.genEigenspace_le_maximal A.toLin' μ 2)
      ((Module.End.genEigenspace A.toLin' μ).monotone (by norm_num)), fun h ↦ ?_⟩
  have hsucc : Module.End.genEigenspace A.toLin' μ (1 + 1 : ℕ) =
      Module.End.genEigenspace A.toLin' μ (1 : ℕ) := by simpa using h
  rw [isSemisimpleEigenvalue_def,
    Module.End.maxGenEigenspace_eq_of_genEigenspace_succ_eq hsucc, Nat.cast_one]

/-- `μ` is a semisimple eigenvalue of `A` iff geometric multiplicity equals algebraic multiplicity
`A.charpoly.rootMultiplicity μ`. -/
theorem isSemisimpleEigenvalue_iff_finrank {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} :
    IsSemisimpleEigenvalue A μ ↔
      Module.finrank ℝ (Module.End.eigenspace A.toLin' μ) = A.charpoly.rootMultiplicity μ := by
  rw [isSemisimpleEigenvalue_def, ← Matrix.charpoly_toLin' A,
    ← LinearMap.finrank_maxGenEigenspace_eq A.toLin' μ]
  exact ⟨fun h ↦ by rw [h], fun h ↦
    (Submodule.eq_of_le_of_finrank_eq Module.End.eigenspace_le_maxGenEigenspace h).symm⟩

/-- `0` is a semisimple eigenvalue of `A` iff `ker (A.toLin' ^ 2) = ker A.toLin'`. -/
theorem isSemisimpleEigenvalue_zero_iff_ker_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsSemisimpleEigenvalue A 0 ↔ LinearMap.ker (A.toLin' ^ 2) = LinearMap.ker A.toLin' := by
  rw [isSemisimpleEigenvalue_iff_genEigenspace_two, show (2 : ℕ∞) = (2 : ℕ) from rfl,
    Module.End.genEigenspace_nat, zero_smul, sub_zero, Module.End.eigenspace_zero]

private lemma outLaplacian_mulVec_le_zero_of_sq_eq_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {x : Fin n → ℝ} (hx : W.outLaplacian *ᵥ (W.outLaplacian *ᵥ x) = 0)
    (i : Fin n) : (W.outLaplacian *ᵥ x) i ≤ 0 := by
  let y : Fin n → ℝ := W.outLaplacian *ᵥ x
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ y ⟨i, Finset.mem_univ i⟩
  let S : Finset (Fin n) := Finset.univ.filter fun a ↦ y a = y k
  obtain ⟨i₀, hi₀, hx0⟩ := Finset.exists_min_image S x
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
  have hyi0 : y i₀ = y k := (Finset.mem_filter.mp hi₀).2
  have hy0 : ∑ j, W i₀ j * (y i₀ - y j) = 0 := by
    have hy0' : (W.outLaplacian *ᵥ y) i₀ = 0 := congrFun hx i₀
    rwa [Matrix.outLaplacian_mulVec_apply] at hy0'
  have hzt : ∀ j, W i₀ j * (y i₀ - y j) = 0 := fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg
    fun a _ ↦ mul_nonneg (hW i₀ a) (sub_nonneg.mpr (hyi0 ▸ hk a (Finset.mem_univ a)))).mp
    hy0 j (Finset.mem_univ j)
  have hyi0_le : y i₀ ≤ 0 := by
    change (W.outLaplacian *ᵥ x) i₀ ≤ 0; rw [Matrix.outLaplacian_mulVec_apply]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hjS : j ∈ S
    · exact mul_nonpos_of_nonneg_of_nonpos (hW i₀ j) (sub_nonpos.mpr (hx0 j hjS))
    · have hlt : y j < y i₀ := lt_of_le_of_ne (hyi0 ▸ hk j (Finset.mem_univ j))
        fun heq ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyi0 ▸ heq⟩)
      simp [(mul_eq_zero.mp (hzt j)).resolve_right (sub_pos.mpr hlt).ne']
  exact (hk i (Finset.mem_univ i)).trans (hyi0 ▸ hyi0_le)

/-- **Remark 3.2 (i)**: for any network with nonnegative weights
(`∀ i j, 0 ≤ W i j`), `0` is a semisimple eigenvalue of `W.outLaplacian`. -/
theorem isSemisimpleEigenvalue_zero_outLaplacian_of_nonneg {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    IsSemisimpleEigenvalue W.outLaplacian 0 := by
  rw [isSemisimpleEigenvalue_zero_iff_ker_sq]
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ by
    rw [LinearMap.mem_ker, sq, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]
  rw [LinearMap.mem_ker, pow_apply_eq_iterate, Function.iterate_succ_apply',
    Function.iterate_one, Matrix.toLin'_apply, Matrix.toLin'_apply] at hx
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]; funext i
  have hn := outLaplacian_mulVec_le_zero_of_sq_eq_zero hW (x := -x) (by
    rw [Matrix.mulVec_neg, Matrix.mulVec_neg, hx, neg_zero]) i
  rw [Matrix.mulVec_neg, Pi.neg_apply] at hn
  have hp := outLaplacian_mulVec_le_zero_of_sq_eq_zero hW hx i; rw [Pi.zero_apply]; linarith

/-- Nonnegativity of edge weights is preserved by `coalesceMatrix`. -/
theorem coalesceMatrix_nonneg {m₁ m₂ : ℕ} {W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ}
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (h₁ : ∀ i j, 0 ≤ W₁ i j) (h₂ : ∀ i j, 0 ≤ W₂ i j) : ∀ i j, 0 ≤ coalesceMatrix W₁ W₂ i j := by
  intro a b; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective b <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      coalesceMatrix_castAdd_castAdd, coalesceMatrix_castAdd_natAdd,
      coalesceMatrix_natAdd_castAdd, coalesceMatrix_natAdd_natAdd]
  · split_ifs <;> [exact add_nonneg (h₁ i j) (h₂ 0 0); simpa using h₁ i j]
  · split_ifs <;> [exact h₂ 0 j.succ; exact le_rfl]
  · split_ifs <;> [exact h₂ i.succ 0; exact le_rfl]
  · exact h₂ i.succ j.succ

/-- For nonnegative-weight FFCNs, `0` is a semisimple eigenvalue of
`(coalesceMatrix W₁ W₂).outLaplacian`. -/
theorem isSemisimpleEigenvalue_zero_coalesceMatrix_outLaplacian_of_nonneg {m₁ m₂ : ℕ}
    {W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ} {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (h₁ : ∀ i j, 0 ≤ W₁ i j) (h₂ : ∀ i j, 0 ≤ W₂ i j) :
    IsSemisimpleEigenvalue (coalesceMatrix W₁ W₂).outLaplacian 0 :=
  isSemisimpleEigenvalue_zero_outLaplacian_of_nonneg (coalesceMatrix_nonneg h₁ h₂)

/-- Connected signed-weight counterexample to unguarded `0`-semisimplicity (`\label{Rems:eigen_0}`
(i)): for the connected `2`-cell network `W` with `W 0 1 = 1`, `W 1 0 = -1`, and zero diagonal,
`0` is not a semisimple eigenvalue of `W.outLaplacian`. -/
theorem exists_connected_signed_not_semisimple_zero :
    ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
      IsConnectedNetwork W ∧ ¬ IsSemisimpleEigenvalue W.outLaplacian 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  refine ⟨W, ⟨fun u v ↦ ?_⟩, fun hss ↦ ?_⟩
  · fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable
        ((couplingGraph_adj W 0 1).mpr ⟨by decide, .inl (by simp [W])⟩)
    · exact SimpleGraph.Adj.reachable
        ((couplingGraph_adj W 1 0).mpr ⟨by decide, .inr (by simp [W])⟩)
    · exact SimpleGraph.Reachable.refl _
  · have hmul : W.outLaplacian *ᵥ ![1, 0] = fun _ ↦ 1 := by
      funext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Matrix.outLaplacian_apply, Matrix.outWeight_def,
          Fin.sum_univ_two, W]
    have hx2 : (![1, 0] : Fin 2 → ℝ) ∈ LinearMap.ker (W.outLaplacian.toLin' ^ 2) := by
      rw [LinearMap.mem_ker, sq, mul_apply_eq_comp, Matrix.toLin'_apply, Matrix.toLin'_apply, hmul,
        Matrix.outLaplacian_mulVec_const]
    have hx1 : (![1, 0] : Fin 2 → ℝ) ∈ LinearMap.ker W.outLaplacian.toLin' :=
      isSemisimpleEigenvalue_zero_iff_ker_sq.mp hss ▸ hx2
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, hmul] at hx1
    exact one_ne_zero (congrFun hx1 0)

/-- Every `(m + 1) × (m + 1)` out-Laplacian has `1 ≤ finrank ℝ (ker W.outLaplacian.toLin')`. -/
theorem one_le_finrank_ker_outLaplacian {m : ℕ} (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    1 ≤ Module.finrank ℝ (LinearMap.ker W.outLaplacian.toLin') :=
  Module.finrank_pos_iff.mpr ⟨⟨⟨fun _ ↦ 1, by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.outLaplacian_mulVec_const]⟩, 0,
    fun h ↦ one_ne_zero (congrFun (congrArg Subtype.val h) 0)⟩⟩

private noncomputable def kernelEvalZero {m : ℕ} (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    LinearMap.ker W.outLaplacian.toLin' →ₗ[ℝ] ℝ where
  toFun x := x.1 0; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma finrank_ker_kernelEvalZero {m : ℕ} (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Module.finrank ℝ (LinearMap.ker (kernelEvalZero W)) =
      Module.finrank ℝ (LinearMap.ker W.outLaplacian.toLin') - 1 := by
  have hr := LinearMap.finrank_range_add_finrank_ker (kernelEvalZero W)
  have hs : Function.Surjective (kernelEvalZero W) := fun c ↦ ⟨⟨fun _ ↦ c, by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.outLaplacian_mulVec_const]⟩, rfl⟩
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self] at hr; omega

/-- **Remark 3.2 (ii)**: `ker W₂.outLaplacian.toLin'` admits a basis
consisting of `(1, ..., 1)` together with vectors whose `0`-th coordinate equals `0`. -/
theorem exists_basis_ker_outLaplacian_first_coord_zero {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) :
    ∃ b : Module.Basis
        (Unit ⊕ Fin (Module.finrank ℝ (LinearMap.ker W₂.outLaplacian.toLin') - 1))
        ℝ (LinearMap.ker W₂.outLaplacian.toLin'),
      (b (Sum.inl ())).1 = (fun _ ↦ 1) ∧ ∀ j, (b (Sum.inr j)).1 0 = 0 := by
  let b₀ := (Module.finBasis ℝ (LinearMap.ker (kernelEvalZero W₂))).reindex
    (finCongr (finrank_ker_kernelEvalZero W₂))
  let ones : LinearMap.ker W₂.outLaplacian.toLin' := ⟨fun _ ↦ 1, by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.outLaplacian_mulVec_const]⟩
  let v := Sum.elim (fun _ : Unit ↦ ones) (fun j ↦ (b₀ j).1)
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hval := congrFun (congrArg Subtype.val hc) 0; rw [Submodule.coe_sum] at hval
    have hz : ∀ j, (b₀ j).1.1 0 = 0 := fun j ↦ (b₀ j).2
    simp only [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, v, Sum.elim_inl,
      Sum.elim_inr, hz, mul_zero, Finset.sum_const_zero, add_zero, ZeroMemClass.coe_zero,
      Pi.zero_apply] at hval
    have hc0 : c (Sum.inl ()) = 0 := by simpa [ones] using hval
    have hinr := (Fintype.linearIndependent_iff.mp b₀.linearIndependent)
      (fun j ↦ c (Sum.inr j)) (Subtype.ext (by rw [Submodule.coe_sum]; simpa [v, hc0] using hc))
    rintro (⟨⟩ | j) <;> [exact hc0; exact hinr j]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _; have hy : x - x.1 0 • ones ∈ LinearMap.ker (kernelEvalZero W₂) := by
      change (x - x.1 0 • ones).1 0 = 0; simp [ones]
    have hsum := congrArg Subtype.val (b₀.sum_repr ⟨x - x.1 0 • ones, hy⟩)
    rw [Submodule.coe_sum] at hsum; simp_rw [Submodule.coe_smul] at hsum
    rw [show x = x.1 0 • ones + ∑ j, (b₀.repr ⟨x - x.1 0 • ones, hy⟩ j) • (b₀ j).1 by
      rw [hsum]; abel]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl (), rfl⟩))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr j, rfl⟩))
  refine ⟨Module.Basis.mk hli hsp, ?_, fun j ↦ ?_⟩
  · rw [Module.Basis.coe_mk]; rfl
  · rw [Module.Basis.coe_mk]; exact (b₀ j).2

private lemma finrank_eigenspace_coalesceMatrix_of_lift {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ)
    (hlift : ∀ y : Module.End.eigenspace W₁.outLaplacian.toLin' μ,
      ∃ x : Module.End.eigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' μ, leftProj x.1 = y.1)
    {E₂ : Type*} [AddCommGroup E₂] [Module ℝ E₂]
    (emb : E₂ →ₗ[ℝ] Fin (m₂ + 1) → ℝ) (hemb_inj : Function.Injective emb)
    (hemb_zero : ∀ y : E₂, emb y 0 = 0)
    (hemb_mem : ∀ w : Fin m₂ → ℝ, joinVec (0 : Fin m₁ → ℝ) 0 w ∈
        Module.End.eigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' μ ↔
      ∃ y : E₂, Fin.cons (α := fun _ ↦ ℝ) 0 w = emb y) :
    Module.finrank ℝ (Module.End.eigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' μ) =
      Module.finrank ℝ (Module.End.eigenspace W₁.outLaplacian.toLin' μ) + Module.finrank ℝ E₂ := by
  let π : Module.End.eigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' μ →ₗ[ℝ]
      Module.End.eigenspace W₁.outLaplacian.toLin' μ :=
    { toFun := fun x ↦ ⟨leftProj x.1, by
        have hp := leftProj_outLaplacian_sub_smul W₁ hff μ x.1
        rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          Module.End.mem_eigenspace_iff.mp x.2, sub_self, map_zero] at hp
        exact Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hp.symm)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let j : E₂ →ₗ[ℝ] Module.End.eigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' μ :=
    { toFun := fun y ↦ ⟨joinRight (fun i ↦ emb y i.succ), (hemb_mem _).mpr
        ⟨y, by rw [← hemb_zero y]; exact fin_cons_zero_succ (emb y)⟩⟩
      map_add' := fun a b ↦ Subtype.ext (by
        change joinRight (fun i ↦ emb (a + b) i.succ) = joinRight _ + joinRight _
        rw [show (fun i : Fin m₂ ↦ emb (a + b) i.succ) =
          (fun i ↦ emb a i.succ) + (fun i ↦ emb b i.succ) from funext fun _ ↦ by simp, map_add])
      map_smul' := fun c a ↦ Subtype.ext (by
        change joinRight (fun i ↦ emb (c • a) i.succ) = c • joinRight _
        rw [show (fun i : Fin m₂ ↦ emb (c • a) i.succ) = c • (fun i ↦ emb a i.succ) from
          funext fun _ ↦ by simp, map_smul]) }
  have hj_inj : Function.Injective j := fun y₁ y₂ h ↦ hemb_inj (funext fun i ↦ Fin.cases
    ((hemb_zero y₁).trans (hemb_zero y₂).symm)
    (congrFun (joinRight_injective (congrArg Subtype.val h))) i)
  have hr : LinearMap.range j = LinearMap.ker π := by
    refine le_antisymm (by rintro _ ⟨y, rfl⟩; exact Subtype.ext (leftProj_joinRight _))
      fun x hx ↦ ?_
    have hjoin := eq_joinRight_of_leftProj_eq_zero (congrArg Subtype.val hx)
    obtain ⟨y, hy⟩ := (hemb_mem _).mp (hjoin ▸ x.2 : joinRight _ ∈ _)
    refine ⟨y, Subtype.ext ?_⟩; change joinRight (fun i ↦ emb y i.succ) = x.1
    rw [hjoin]; congr 1; funext p; simpa using (congrFun hy p.succ).symm
  have h1 := LinearMap.finrank_range_add_finrank_ker π
  have hs : Function.Surjective π := fun y ↦ by obtain ⟨x, hx⟩ := hlift y; exact ⟨x, Subtype.ext hx⟩
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, ← hr,
    ← (LinearEquiv.ofInjective j hj_inj).finrank_eq] at h1; linarith

/-- Unconditional geometric multiplicity formula (`\label{Rems:eigen_0}` (i)): for arbitrary
`W₁, W₂` with `IsFFCN W₂`, `m_g(0) = m₁_g(0) + m₂_g(0) - 1`. -/
theorem finrank_ker_coalesceMatrix_outLaplacian {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) :
    Module.finrank ℝ (LinearMap.ker (coalesceMatrix W₁ W₂).outLaplacian.toLin') =
      Module.finrank ℝ (LinearMap.ker W₁.outLaplacian.toLin') +
        Module.finrank ℝ (LinearMap.ker W₂.outLaplacian.toLin') - 1 := by
  have hlift : ∀ y : Module.End.eigenspace W₁.outLaplacian.toLin' 0,
      ∃ x : Module.End.eigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' 0,
        leftProj x.1 = y.1 := fun y ↦ by
    let c := y.1 (Fin.last m₁)
    refine ⟨⟨joinVec (Fin.init y.1) c (fun _ ↦ c), by
      rw [Module.End.eigenspace_zero, joinVec_mem_ker_coalesceMatrix_outLaplacian_iff W₁ hff,
        Fin.snoc_init_self]
      exact ⟨by rw [← Module.End.eigenspace_zero]; exact y.2, by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, show Fin.cons (α := fun _ ↦ ℝ) c
          (fun _ : Fin m₂ ↦ c) = fun _ ↦ c from funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i,
          Matrix.outLaplacian_mulVec_const]⟩⟩, by rw [leftProj_joinVec, Fin.snoc_init_self]⟩
  have h := finrank_eigenspace_coalesceMatrix_of_lift (E₂ := LinearMap.ker (kernelEvalZero W₂))
    W₁ hff 0 hlift ((LinearMap.ker W₂.outLaplacian.toLin').subtype.comp
      (LinearMap.ker (kernelEvalZero W₂)).subtype)
    (Subtype.val_injective.comp Subtype.val_injective) (fun y ↦ y.2) fun w ↦ by
      rw [Module.End.eigenspace_zero,
        joinVec_zero_zero_mem_ker_coalesceMatrix_outLaplacian_iff W₁ hff]
      exact ⟨fun hw ↦ ⟨⟨⟨_, hw⟩, rfl⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.1.2⟩
  rw [Module.End.eigenspace_zero, Module.End.eigenspace_zero, finrank_ker_kernelEvalZero] at h
  have h1 := one_le_finrank_ker_outLaplacian W₂; omega

end RemarksEigen0

/-! ### Corollary 3.4: Explicit basis of `ker L_N` -/

section CorEigenvec0

/-- **Corollary 3.4**: given a basis `(vᵢ, cᵢ)` of `ker L_{N₁}` and
a basis `(1, w₀) + (0, wⱼ)` of `ker L_{N₂}`, setting `ŵᵢ = cᵢ • w₀` produces a basis
`((vᵢ, cᵢ, ŵᵢ), (0, 0, wⱼ))` of `ker L_N`. -/
noncomputable def coalesceKernelBasis {m₁ m₂ g₁ k : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (b₁ : Module.Basis (Fin g₁) ℝ (LinearMap.ker W₁.outLaplacian.toLin'))
    (b₂ : Module.Basis (Unit ⊕ Fin k) ℝ (LinearMap.ker W₂.outLaplacian.toLin'))
    (hb₂_inl : (b₂ (Sum.inl ())).1 0 = 1) (hb₂_inr : ∀ j : Fin k, (b₂ (Sum.inr j)).1 0 = 0) :
    Module.Basis (Fin g₁ ⊕ Fin k) ℝ
      (LinearMap.ker (coalesceMatrix W₁ W₂).outLaplacian.toLin') := by
  let w₀ : Fin m₂ → ℝ := fun p ↦ (b₂ (Sum.inl ())).1 p.succ
  let v₁ : Fin g₁ → Fin m₁ → ℝ := fun i ↦ Fin.init (b₁ i).1
  let c₁ : Fin g₁ → ℝ := fun i ↦ (b₁ i).1 (Fin.last m₁)
  let wⱼ : Fin k → Fin m₂ → ℝ := fun j p ↦ (b₂ (Sum.inr j)).1 p.succ
  have hb₁ : ∀ i, Fin.snoc (α := fun _ ↦ ℝ) (v₁ i) (c₁ i) = (b₁ i).1 := fun i ↦
    Fin.snoc_init_self (b₁ i).1
  have hsn0 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin m₁ → ℝ) 0 = 0 := by
    funext i; exact Fin.lastCases (Fin.snoc_last _ _) (fun p ↦ Fin.snoc_castSucc _ _ p) i
  let vec : Fin g₁ ⊕ Fin k → LinearMap.ker (coalesceMatrix W₁ W₂).outLaplacian.toLin' := Sum.elim
    (fun i ↦ ⟨joinVec (v₁ i) (c₁ i) (c₁ i • w₀), by
      rw [joinVec_mem_ker_coalesceMatrix_outLaplacian_iff W₁ hff, hb₁,
        show Fin.cons (α := fun _ ↦ ℝ) (c₁ i) (c₁ i • w₀) = c₁ i • (b₂ (Sum.inl ())).1 from
          funext fun p ↦ Fin.cases (by simp [hb₂_inl]) (fun _ ↦ by simp [w₀]) p]
      exact ⟨(b₁ i).2, Submodule.smul_mem _ (c₁ i) (b₂ (Sum.inl ())).2⟩⟩)
    (fun j ↦ ⟨joinVec 0 0 (wⱼ j), joinVec_zero_zero_mem_ker_coalesceMatrix_outLaplacian_of_mem_ker
      W₁ hff (by rw [show Fin.cons (α := fun _ ↦ ℝ) 0 (wⱼ j) = (b₂ (Sum.inr j)).1 from
        funext fun p ↦ Fin.cases (hb₂_inr j).symm (fun _ ↦ rfl) p]; exact (b₂ (Sum.inr j)).2)⟩)
  refine Module.Basis.mk (v := vec) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro α hα
    have hα₁ : ∀ i, α (Sum.inl i) = 0 := (Fintype.linearIndependent_iff.mp b₁.linearIndependent)
      _ (Subtype.ext (funext fun p ↦ by
        have hp := congrFun (congrArg Subtype.val hα) (Fin.castAdd m₂ p)
        rw [Submodule.coe_sum] at hp
        simp only [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          Fintype.sum_sum_type, vec, Sum.elim_inl, Sum.elim_inr, joinVec_castAdd, hb₁, hsn0,
          Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, ZeroMemClass.coe_zero] at hp
        rw [Submodule.coe_sum]; simpa [Finset.sum_apply, smul_eq_mul] using hp))
    have hα₂ : ∀ j, α (Sum.inr j) = 0 := (Fintype.linearIndependent_iff.mp
      (b₂.linearIndependent.comp Sum.inr Sum.inr_injective)) _ (Subtype.ext (funext fun p ↦ by
        rw [Submodule.coe_sum]; simp only [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
        refine Fin.cases (by simp [hb₂_inr]) (fun q ↦ ?_) p
        have hq := congrFun (congrArg Subtype.val hα) (Fin.natAdd (m₁ + 1) q)
        rw [Submodule.coe_sum] at hq; simpa [Fintype.sum_sum_type, vec, hα₁] using hq))
    rintro (i | j) <;> [exact hα₁ i; exact hα₂ j]
  · intro x _
    let v := Fin.init (x.1 ∘ Fin.castAdd m₂); let c := x.1 (Fin.castAdd m₂ (Fin.last m₁))
    let w := x.1 ∘ Fin.natAdd (m₁ + 1)
    obtain ⟨hv_ker, hw_ker⟩ := (joinVec_mem_ker_coalesceMatrix_outLaplacian_iff W₁ hff v c w).mp
      ((eq_joinVec x.1).symm ▸ x.2)
    let α₁ : Fin g₁ → ℝ := fun i ↦ b₁.repr ⟨Fin.snoc (α := fun _ ↦ ℝ) v c, hv_ker⟩ i
    have hsum1 := b₁.sum_repr ⟨Fin.snoc (α := fun _ ↦ ℝ) v c, hv_ker⟩
    have hc_eq : ∑ i, α₁ i * c₁ i = c := by
      have h1 := congrFun (congrArg Subtype.val hsum1) (Fin.last m₁)
      rw [Submodule.coe_sum] at h1; simpa [c₁] using h1
    let ydiff : LinearMap.ker W₂.outLaplacian.toLin' := ⟨Fin.cons 0 (w - c • w₀), by
      rw [show Fin.cons (α := fun _ ↦ ℝ) 0 (w - c • w₀) =
          Fin.cons (α := fun _ ↦ ℝ) c w - c • (b₂ (Sum.inl ())).1 from
        funext fun p ↦ Fin.cases (by simp [hb₂_inl]) (fun _ ↦ by simp [w₀]) p]
      exact Submodule.sub_mem _ hw_ker (Submodule.smul_mem _ c (b₂ (Sum.inl ())).2)⟩
    have hsum2 := b₂.sum_repr ydiff
    have ha0 : b₂.repr ydiff (Sum.inl ()) = 0 := by
      have h0 := congrFun (congrArg Subtype.val hsum2) 0; rw [Submodule.coe_sum] at h0
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_apply,
        Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hb₂_inl, mul_one, hb₂_inr, mul_zero,
        Finset.sum_const_zero, add_zero, ydiff, Fin.cons_zero] at h0; simpa [ydiff] using h0
    have h_eq : x = ∑ i : Fin g₁, α₁ i • vec (Sum.inl i) +
        ∑ j : Fin k, b₂.repr ydiff (Sum.inr j) • vec (Sum.inr j) := by
      apply Subtype.ext; funext q; rw [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum]
      obtain ⟨p | s, rfl⟩ := finSumFinEquiv.surjective q
      · rw [finSumFinEquiv_apply_left]
        have hp := congrFun (congrArg Subtype.val hsum1) p; rw [Submodule.coe_sum] at hp
        have hxp : x.1 (Fin.castAdd m₂ p) = Fin.snoc (α := fun _ ↦ ℝ) v c p := by
          simpa [joinVec_castAdd] using congrFun (eq_joinVec x.1) (Fin.castAdd m₂ p)
        simp only [Pi.add_apply, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          vec, Sum.elim_inl, Sum.elim_inr, joinVec_castAdd, hsn0, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero, hb₁]
        simpa [Finset.sum_apply, smul_eq_mul] using hxp.trans hp.symm
      · rw [finSumFinEquiv_apply_right]
        have hs := congrFun (congrArg Subtype.val hsum2) s.succ; rw [Submodule.coe_sum] at hs
        simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_apply,
          Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ha0, zero_mul, zero_add, ydiff,
          Fin.cons_succ, Pi.sub_apply] at hs
        have hc_sum : ∑ i : Fin g₁, α₁ i * (c₁ i * w₀ s) = c * w₀ s := by
          simp_rw [← mul_assoc, ← Finset.sum_mul, hc_eq]
        simp only [Pi.add_apply, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          vec, Sum.elim_inl, Sum.elim_inr, joinVec_natAdd, hc_sum]
        change w s = c * w₀ s + ∑ j : Fin k, b₂.repr ydiff (Sum.inr j) * wⱼ j s
        rw [show ∑ j : Fin k, b₂.repr ydiff (Sum.inr j) * wⱼ j s = w s - c * w₀ s from hs]; ring
    rw [h_eq]; exact Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr j, rfl⟩))

@[simp] theorem coalesceKernelBasis_apply_inl {m₁ m₂ g₁ k : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (b₁ : Module.Basis (Fin g₁) ℝ (LinearMap.ker W₁.outLaplacian.toLin'))
    (b₂ : Module.Basis (Unit ⊕ Fin k) ℝ (LinearMap.ker W₂.outLaplacian.toLin'))
    (hb₂_inl : (b₂ (Sum.inl ())).1 0 = 1) (hb₂_inr : ∀ j : Fin k, (b₂ (Sum.inr j)).1 0 = 0)
    (i : Fin g₁) : (coalesceKernelBasis W₁ hff b₁ b₂ hb₂_inl hb₂_inr (Sum.inl i)).1 =
      joinVec (Fin.init (b₁ i).1) ((b₁ i).1 (Fin.last m₁))
        ((b₁ i).1 (Fin.last m₁) • fun p ↦ (b₂ (Sum.inl ())).1 p.succ) := by
  rw [coalesceKernelBasis, Module.Basis.coe_mk]; rfl

@[simp] theorem coalesceKernelBasis_apply_inr {m₁ m₂ g₁ k : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (b₁ : Module.Basis (Fin g₁) ℝ (LinearMap.ker W₁.outLaplacian.toLin'))
    (b₂ : Module.Basis (Unit ⊕ Fin k) ℝ (LinearMap.ker W₂.outLaplacian.toLin'))
    (hb₂_inl : (b₂ (Sum.inl ())).1 0 = 1) (hb₂_inr : ∀ j : Fin k, (b₂ (Sum.inr j)).1 0 = 0)
    (j : Fin k) : (coalesceKernelBasis W₁ hff b₁ b₂ hb₂_inl hb₂_inr (Sum.inr j)).1 =
      joinVec 0 0 (fun p ↦ (b₂ (Sum.inr j)).1 p.succ) := by
  rw [coalesceKernelBasis, Module.Basis.coe_mk]; rfl

end CorEigenvec0

/-! ### Corollary 3.5 & Remark 3.6: Semisimplicity criterion at `μ ≠ 0` -/

section CorSemisimpleEigen

private lemma sub_smul_one_mulVec_smul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (μ s : ℝ) (u : Fin m → ℝ) : A *ᵥ (s • u) - μ • (s • u) = s • ((A - μ • 1) *ᵥ u) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
    smul_comm μ s u, smul_sub]

private lemma coalesceMatrix_eigenvector_of_tail {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ) {v₁ : Fin m₁ → ℝ} {c : ℝ} {v₂ : Fin m₂ → ℝ}
    (hv₁ : W₁.outLaplacian *ᵥ Fin.snoc (α := fun _ ↦ ℝ) v₁ c =
      μ • Fin.snoc (α := fun _ ↦ ℝ) v₁ c)
    (ht : c • firstCol W₂.outLaplacian + dropFirstSubmatrix W₂.outLaplacian *ᵥ v₂ = μ • v₂) :
    (coalesceMatrix W₁ W₂).outLaplacian *ᵥ joinVec v₁ c v₂ = μ • joinVec v₁ c v₂ := by
  rw [coalesceMatrix_outLaplacian_mulVec_joinVec W₁ hff, hv₁, ht, ← joinVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Fin.snoc_last]; congr 1; funext p; simp [Fin.init_def]

/-- **Corollary 3.5 (i)**: when `firstCol W₂.outLaplacian` lies
in `range (dropFirstSubmatrix W₂.outLaplacian - μ • 1).toLin'`, an eigenvector `(v₁, c)` of
`L_{N₁}` lifts to an eigenvector `(v₁, c, v₂)` of `L_N` such that `(0, v₂)` is not an
eigenvector of `L_{N₂}`. -/
theorem coalesceMatrix_eigenvector_iff_of_mem_range {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ) (hrange : firstCol W₂.outLaplacian ∈
      LinearMap.range (dropFirstSubmatrix W₂.outLaplacian - μ • 1).toLin')
    (v₁ : Fin m₁ → ℝ) (c : ℝ) :
    (∃ v₂ : Fin m₂ → ℝ, (coalesceMatrix W₁ W₂).outLaplacian *ᵥ joinVec v₁ c v₂ =
        μ • joinVec v₁ c v₂ ∧ (Fin.cons (α := fun _ ↦ ℝ) 0 v₂ = 0 ∨
          W₂.outLaplacian *ᵥ Fin.cons (α := fun _ ↦ ℝ) 0 v₂ ≠
            μ • Fin.cons (α := fun _ ↦ ℝ) 0 v₂)) ↔
      W₁.outLaplacian *ᵥ Fin.snoc (α := fun _ ↦ ℝ) v₁ c =
        μ • Fin.snoc (α := fun _ ↦ ℝ) v₁ c := by
  refine ⟨fun ⟨v₂, hv, _⟩ ↦ ?_, fun hv₁ ↦ ?_⟩
  · rw [coalesceMatrix_outLaplacian_mulVec_joinVec W₁ hff, ← joinVec_smul] at hv
    obtain ⟨h1, hc, -⟩ := joinVec_inj hv
    funext i; exact Fin.lastCases (by simpa using hc)
      (fun p ↦ by simpa [Fin.init_def] using congrFun h1 p) i
  · by_cases h0 : c = 0 ∨ firstCol W₂.outLaplacian = 0
    · refine ⟨0, coalesceMatrix_eigenvector_of_tail W₁ hff μ hv₁
        (by rcases h0 with rfl | hfc <;> simp [*]),
        .inl (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)⟩
    · push Not at h0; obtain ⟨hc0, hfc⟩ := h0; obtain ⟨u, hu⟩ := hrange
      have hv2_eq : dropFirstSubmatrix W₂.outLaplacian *ᵥ ((-c) • u) - μ • ((-c) • u) =
          -(c • firstCol W₂.outLaplacian) := by
        rw [sub_smul_one_mulVec_smul, show (dropFirstSubmatrix W₂.outLaplacian - μ • 1) *ᵥ u =
          firstCol W₂.outLaplacian from hu, neg_smul]
      refine ⟨(-c) • u, coalesceMatrix_eigenvector_of_tail W₁ hff μ hv₁
          (by linear_combination hv2_eq), .inr fun heq ↦ ?_⟩
      have hB : dropFirstSubmatrix W₂.outLaplacian *ᵥ ((-c) • u) = μ • ((-c) • u) := by
        funext i
        simpa using (congrFun (outLaplacian_mulVec_cons_tail W₂ 0 ((-c) • u)) i).symm.trans
          (congrFun heq i.succ)
      rw [hB, sub_self] at hv2_eq
      exact hfc ((smul_eq_zero.mp (neg_eq_zero.mp hv2_eq.symm)).resolve_left hc0)

/-- **Corollary 3.5 (ii)**: for `μ ≠ 0` and
`firstCol W₂.outLaplacian ∈ range (dropFirstSubmatrix W₂.outLaplacian - μ • 1).toLin'`, `μ` is
semisimple for `L_N` iff `μ` is semisimple for both `L_{N₁}` and `L_{N₂}`. -/
theorem isSemisimpleEigenvalue_coalesceMatrix_iff_of_mem_range {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) {μ : ℝ} (hμ : μ ≠ 0) (hrange : firstCol W₂.outLaplacian ∈
      LinearMap.range (dropFirstSubmatrix W₂.outLaplacian - μ • 1).toLin') :
    IsSemisimpleEigenvalue (coalesceMatrix W₁ W₂).outLaplacian μ ↔
      IsSemisimpleEigenvalue W₁.outLaplacian μ ∧ IsSemisimpleEigenvalue W₂.outLaplacian μ := by
  have hlift : ∀ y : Module.End.eigenspace W₁.outLaplacian.toLin' μ,
      ∃ x : Module.End.eigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' μ,
        leftProj x.1 = y.1 := fun y ↦ by
    obtain ⟨w₀, hw₀⟩ := hrange; let v := Fin.init y.1; let c := y.1 (Fin.last m₁)
    have hy1 : W₁.outLaplacian *ᵥ Fin.snoc (α := fun _ ↦ ℝ) v c =
        μ • Fin.snoc (α := fun _ ↦ ℝ) v c := by
      simpa [v, c, Fin.snoc_init_self] using Module.End.mem_eigenspace_iff.mp y.2
    have hw_eq : c • firstCol W₂.outLaplacian +
        dropFirstSubmatrix W₂.outLaplacian *ᵥ ((-c) • w₀) = μ • ((-c) • w₀) := by
      have hw' : dropFirstSubmatrix W₂.outLaplacian *ᵥ ((-c) • w₀) - μ • ((-c) • w₀) =
          -(c • firstCol W₂.outLaplacian) := by
        rw [sub_smul_one_mulVec_smul, show (dropFirstSubmatrix W₂.outLaplacian - μ • 1) *ᵥ w₀ =
          firstCol W₂.outLaplacian from hw₀, neg_smul]
      linear_combination hw'
    exact ⟨⟨joinVec v c ((-c) • w₀), Module.End.mem_eigenspace_iff.mpr
      (coalesceMatrix_eigenvector_of_tail W₁ hff μ hy1 hw_eq)⟩,
      by rw [leftProj_joinVec, Fin.snoc_init_self]⟩
  have hmg := finrank_eigenspace_coalesceMatrix_of_lift W₁ hff μ hlift
    (Module.End.eigenspace W₂.outLaplacian.toLin' μ).subtype Subtype.val_injective
    (fun y ↦ isFFCN_eigenspace_first_coord_zero hff hμ y.2) fun w ↦ by
      rw [joinVec_zero_zero_mem_eigenspace_coalesceMatrix_outLaplacian_iff W₁ hff]
      exact ⟨fun hw ↦ ⟨⟨_, hw⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  have hma := rootMultiplicity_coalesceMatrix_outLaplacian_of_ne_zero W₁ hff hμ
  have hle1 : Module.finrank ℝ (Module.End.eigenspace W₁.outLaplacian.toLin' μ) ≤
      W₁.outLaplacian.charpoly.rootMultiplicity μ := by
    rw [← Matrix.charpoly_toLin']; exact LinearMap.finrank_eigenspace_le W₁.outLaplacian.toLin' μ
  have hle2 : Module.finrank ℝ (Module.End.eigenspace W₂.outLaplacian.toLin' μ) ≤
      W₂.outLaplacian.charpoly.rootMultiplicity μ := by
    rw [← Matrix.charpoly_toLin']; exact LinearMap.finrank_eigenspace_le W₂.outLaplacian.toLin' μ
  simp only [isSemisimpleEigenvalue_iff_finrank]; omega

/-- **Remark 3.6**: when `firstCol W₂.outLaplacian ∉ range (B - μ • 1)`
and `(v₁, c)` is a `μ`-eigenvector of `L_{N₁}` with `c ≠ 0`, `(v₁, c, v₂)` is a generalized
`μ`-eigenvector of `L_N` with `v₂` not an eigenvector of `dropFirstSubmatrix W₂.outLaplacian`,
and `μ` is not semisimple for `L_N`. -/
theorem exists_generalized_eigenvector_not_semisimple_of_notMem_range {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ) {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ}
    (hff : IsFFCN W₂) (μ : ℝ) (hnot : firstCol W₂.outLaplacian ∉
      LinearMap.range (dropFirstSubmatrix W₂.outLaplacian - μ • 1).toLin')
    {v₁ : Fin m₁ → ℝ} {c : ℝ} (hc : c ≠ 0) (hv₁ : W₁.outLaplacian *ᵥ
      Fin.snoc (α := fun _ ↦ ℝ) v₁ c = μ • Fin.snoc (α := fun _ ↦ ℝ) v₁ c) :
    (∃ v₂ : Fin m₂ → ℝ, joinVec v₁ c v₂ ∈
        Module.End.maxGenEigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' μ ∧
          joinVec v₁ c v₂ ≠ 0 ∧ (v₂ = 0 ∨ dropFirstSubmatrix W₂.outLaplacian *ᵥ v₂ ≠ μ • v₂)) ∧
      ¬ IsSemisimpleEigenvalue (coalesceMatrix W₁ W₂).outLaplacian μ := by
  obtain ⟨v₂, hv2_range, hv2_gen⟩ := exists_joinVec_mem_maxGenEigenspace_and_mem_genEigenrange W₁
    hff μ v₁ c (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hv₁))
  have hv2_ne : v₂ = 0 ∨ dropFirstSubmatrix W₂.outLaplacian *ᵥ v₂ ≠ μ • v₂ := by
    by_contra hcon; push Not at hcon
    exact hcon.1 ((Module.End.isCompl_maxGenEigenspace_genEigenrange_top
      (dropFirstSubmatrix W₂.outLaplacian).toLin' μ).disjoint.le_bot
      ⟨Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hcon.2),
        hv2_range⟩)
  refine ⟨⟨v₂, hv2_gen, fun h0 ↦ hc (joinVec_eq_zero_iff.mp h0).2.1, hv2_ne⟩, fun hss ↦ hnot ?_⟩
  have heig : joinVec v₁ c v₂ ∈
      Module.End.eigenspace (coalesceMatrix W₁ W₂).outLaplacian.toLin' μ := hss ▸ hv2_gen
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
    coalesceMatrix_outLaplacian_mulVec_joinVec W₁ hff, ← joinVec_smul] at heig
  obtain ⟨-, -, htail⟩ := joinVec_inj heig; refine ⟨(-c⁻¹) • v₂, ?_⟩
  have hB : dropFirstSubmatrix W₂.outLaplacian *ᵥ v₂ - μ • v₂ =
      -(c • firstCol W₂.outLaplacian) := by linear_combination htail
  change (dropFirstSubmatrix W₂.outLaplacian - μ • 1) *ᵥ ((-c⁻¹) • v₂) = firstCol W₂.outLaplacian
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
    smul_comm μ (-c⁻¹) v₂, ← smul_sub, hB, smul_neg, smul_smul, neg_mul, neg_smul, neg_neg,
    inv_mul_cancel₀ hc, one_smul]

end CorSemisimpleEigen

end Papers.arxiv_2311_13506
