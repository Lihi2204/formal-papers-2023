module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mandal, "A short note on cospectral
   and integral chain graphs for Seidel matrix", arXiv:2308.00340 (v1),
   https://arxiv.org/abs/2308.00340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00340.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Chain Quotient Matrices, Equitable Reductions, and `k = 2` Characteristic Polynomials

Formalizes Subsection 1.3 (`main.tex:84-109`) of `arXiv:2308.00340v1`: the `2k × 2k` Seidel
equitable quotient matrix `Q_π` (`chainQuotient s t`) of a binary-string chain graph
`chainGraph s t`, the shifted-block-equitable characteristic polynomial factorization, real
splitting and algebraic/geometric multiplicity equality via the symmetrized equitable quotient, and
the universal `k = 2` (`4 × 4` quotient) characteristic polynomial formulas.

## Main declarations

* `Papers.arxiv_2308_00340.chainBlockSize`, `Papers.arxiv_2308_00340.chainInterBlock`,
  `Papers.arxiv_2308_00340.chainQuotient`, `Papers.arxiv_2308_00340.chainBlockEquiv`.
* `Papers.arxiv_2308_00340.reindex_seidelMatrix_chainGraph`,
  `Papers.arxiv_2308_00340.charpoly_seidelMatrix_chainGraph`,
  `Papers.arxiv_2308_00340.splits_charpoly_chainQuotient`.
* `Papers.arxiv_2308_00340.count_roots_charpoly_symm_eq_finrank_ker`,
  `Papers.arxiv_2308_00340.count_roots_charpoly_shiftedBlockEquitableQuotient_eq_finrank_ker`,
  `Papers.arxiv_2308_00340.count_roots_charpoly_chainQuotient_eq_finrank_ker`.
* `Papers.arxiv_2308_00340.charpoly_chainQuotient_two`,
  `Papers.arxiv_2308_00340.charpoly_seidelMatrix_chainGraph_two`,
  `Papers.arxiv_2308_00340.charpoly_seidelMatrix_one_a_a_b`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.00340v1`):
* Subsection 1.3 (`main.tex:84-109`): block Seidel matrix `S` (`reindex_seidelMatrix_chainGraph`),
  equitable quotient `Q_π` (`chainQuotient`, `chainQuotient_apply_of_pos`), characteristic
  polynomial factorization (`charpoly_seidelMatrix_chainGraph`), and `k = 2` quotient evaluation
  used throughout Sections 2 and 3 (`charpoly_chainQuotient_two`,
  `charpoly_seidelMatrix_chainGraph_two`, `charpoly_seidelMatrix_one_a_a_b`).

## Formalization Notes

None in this module. See `README.md#formalization-notes`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2308_00340

/-! ### 1. Chain Quotient Matrix and Shifted-Block-Equitable Reduction -/

section ChainQuotientReduction

/-- Block sizes indexed by `Fin k × Bool`: `(i, false)` gives `s i` (`V_{s_i}`) and
`(i, true)` gives `t i` (`V_{t_i}`). -/
@[expose] def chainBlockSize {k : ℕ} (s t : Fin k → ℕ) : Fin k × Bool → ℕ
  | (i, false) => s i
  | (i, true) => t i

/-- Definitional unfolding of `chainBlockSize`. -/
lemma chainBlockSize_def {k : ℕ} (s t : Fin k → ℕ) :
    chainBlockSize s t = fun
      | (i, false) => s i
      | (i, true) => t i := by
  rfl

@[simp, grind =]
theorem chainBlockSize_false {k : ℕ} (s t : Fin k → ℕ) (i : Fin k) :
    chainBlockSize s t (i, false) = s i := by
  rfl

@[simp, grind =]
theorem chainBlockSize_true {k : ℕ} (s t : Fin k → ℕ) (i : Fin k) :
    chainBlockSize s t (i, true) = t i := by
  rfl

/-- Inter-block Seidel entry matrix between cells `(i, b₁)` and `(j, b₂)` of `chainGraph s t`:
`-1` when `b₁ = false, b₂ = true, i ≤ j` (or symmetric), and `+1` otherwise. -/
def chainInterBlock (k : ℕ) : Matrix (Fin k × Bool) (Fin k × Bool) ℝ :=
  Matrix.of fun p q ↦ match p.2, q.2 with
    | false, false => 1
    | true, true => 1
    | false, true => if p.1 ≤ q.1 then -1 else 1
    | true, false => if q.1 ≤ p.1 then -1 else 1

/-- Definitional unfolding of `chainInterBlock`. -/
lemma chainInterBlock_def (k : ℕ) :
    chainInterBlock k = Matrix.of fun p q ↦ match p.2, q.2 with
      | false, false => 1
      | true, true => 1
      | false, true => if p.1 ≤ q.1 then -1 else 1
      | true, false => if q.1 ≤ p.1 then -1 else 1 := by
  rfl

@[simp, grind =]
theorem chainInterBlock_apply {k : ℕ} (p q : Fin k × Bool) :
    chainInterBlock k p q = match p.2, q.2 with
      | false, false => 1
      | true, true => 1
      | false, true => if p.1 ≤ q.1 then -1 else 1
      | true, false => if q.1 ≤ p.1 then -1 else 1 := by
  rfl

/-- Symmetry of the inter-block Seidel entry matrix `chainInterBlock k`. -/
theorem isSymm_chainInterBlock (k : ℕ) : (chainInterBlock k).IsSymm := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> simp

/-- The `2k × 2k` Seidel equitable quotient matrix `Q_π` of `chainGraph s t`. -/
def chainQuotient {k : ℕ} (s t : Fin k → ℕ) : Matrix (Fin k × Bool) (Fin k × Bool) ℝ :=
  Matrix.shiftedBlockEquitableQuotient (chainBlockSize s t) (fun _ ↦ 0) (fun _ ↦ 1)
    (chainInterBlock k)

/-- Definitional unfolding of `chainQuotient`. -/
lemma chainQuotient_def {k : ℕ} (s t : Fin k → ℕ) :
    chainQuotient s t = Matrix.shiftedBlockEquitableQuotient (chainBlockSize s t)
      (fun _ ↦ 0) (fun _ ↦ 1) (chainInterBlock k) := by
  rfl

@[simp, grind =]
theorem chainQuotient_apply {k : ℕ} (s t : Fin k → ℕ) (p q : Fin k × Bool) :
    chainQuotient s t p q =
      if p = q then ((chainBlockSize s t p - 1 : ℕ) : ℝ)
      else (chainBlockSize s t q : ℝ) * chainInterBlock k p q := by
  rw [chainQuotient_def, Matrix.shiftedBlockEquitableQuotient_apply]
  by_cases hpq : p = q <;> simp [hpq]

/-- Explicit entrywise formula for `chainQuotient s t` when all blocks are nonempty (`1 ≤ s i`,
`1 ≤ t j`), matching the `2k × 2k` Seidel equitable quotient matrix `Q_π`. -/
theorem chainQuotient_apply_of_pos {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (p q : Fin k × Bool) :
    chainQuotient s t p q =
      if p = q then (chainBlockSize s t p : ℝ) - 1
      else (chainBlockSize s t q : ℝ) * chainInterBlock k p q := by
  rw [chainQuotient_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    rcases p with ⟨i, false | true⟩
    · simp only [chainBlockSize_false]; rw [Nat.cast_sub (hs i), Nat.cast_one]
    · simp only [chainBlockSize_true]; rw [Nat.cast_sub (ht i), Nat.cast_one]
  · simp [hpq]

/-- Canonical vertex bijection identifying `(Σ p : Fin k × Bool, Fin (chainBlockSize s t p))` with
`SimpleGraph.DoubleNestedVert s t`. -/
def chainBlockEquiv {k : ℕ} (s t : Fin k → ℕ) :
    (Σ p : Fin k × Bool, Fin (chainBlockSize s t p)) ≃ SimpleGraph.DoubleNestedVert s t where
  toFun
    | ⟨(i, false), a⟩ => .inl ⟨i, a⟩
    | ⟨(j, true), b⟩ => .inr ⟨j, b⟩
  invFun
    | .inl ⟨i, a⟩ => ⟨(i, false), a⟩
    | .inr ⟨j, b⟩ => ⟨(j, true), b⟩
  left_inv := fun ⟨(i, b), a⟩ ↦ by cases b <;> rfl
  right_inv := fun | .inl ⟨_, _⟩ | .inr ⟨_, _⟩ => rfl

@[simp]
theorem chainBlockEquiv_apply_false {k : ℕ} (s t : Fin k → ℕ) (i : Fin k)
    (a : Fin (chainBlockSize s t (i, false))) :
    chainBlockEquiv s t ⟨(i, false), a⟩ = .inl ⟨i, a⟩ := by
  rfl

@[simp]
theorem chainBlockEquiv_apply_true {k : ℕ} (s t : Fin k → ℕ) (j : Fin k)
    (b : Fin (chainBlockSize s t (j, true))) :
    chainBlockEquiv s t ⟨(j, true), b⟩ = .inr ⟨j, b⟩ := by
  rfl

@[simp]
theorem chainBlockEquiv_symm_inl {k : ℕ} (s t : Fin k → ℕ) (i : Fin k) (a : Fin (s i)) :
    (chainBlockEquiv s t).symm (.inl ⟨i, a⟩) = ⟨(i, false), a⟩ := by
  rfl

@[simp]
theorem chainBlockEquiv_symm_inr {k : ℕ} (s t : Fin k → ℕ) (j : Fin k) (b : Fin (t j)) :
    (chainBlockEquiv s t).symm (.inr ⟨j, b⟩) = ⟨(j, true), b⟩ := by
  rfl

/-- Reindexing `(chainGraph s t).seidelMatrix ℝ` along `(chainBlockEquiv s t).symm` produces the
shifted block-equitable matrix with `d = 0`, `c = 1`, and inter-block matrix `chainInterBlock k`. -/
theorem reindex_seidelMatrix_chainGraph {k : ℕ} (s t : Fin k → ℕ) :
    ((chainGraph s t).seidelMatrix ℝ).reindex (chainBlockEquiv s t).symm
        (chainBlockEquiv s t).symm =
      Matrix.shiftedBlockEquitableMatrix (chainBlockSize s t) (fun _ ↦ 0) (fun _ ↦ 1)
        (chainInterBlock k) := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.shiftedBlockEquitableMatrix_apply]
  by_cases huv : u = v
  · simp [huv, SimpleGraph.seidelMatrix_apply]
  · have huv' : chainBlockEquiv s t u ≠ chainBlockEquiv s t v :=
      (chainBlockEquiv s t).injective.ne huv
    rw [SimpleGraph.seidelMatrix_apply]
    simp only [huv, huv', ↓reduceIte]
    rcases u with ⟨⟨i₁, false | true⟩, x₁⟩ <;> rcases v with ⟨⟨i₂, false | true⟩, x₂⟩ <;> simp

/-- **Characteristic polynomial of `chainGraph s t`**: when `∀ i, 1 ≤ s i` and `∀ j, 1 ≤ t j`,
`χ(S(chainGraph s t)) = χ(chainQuotient s t) * (X + 1) ^ ((∑ i, s i + ∑ j, t j) - 2 * k)`. -/
theorem charpoly_seidelMatrix_chainGraph {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) :
    ((chainGraph s t).seidelMatrix ℝ).charpoly =
      (chainQuotient s t).charpoly *
        (Polynomial.X + 1) ^ ((∑ i : Fin k, s i + ∑ j : Fin k, t j) - 2 * k) := by
  have hp : ∀ p : Fin k × Bool, 1 ≤ chainBlockSize s t p := fun
    | (i, false) => hs i
    | (j, true) => ht j
  rw [← Matrix.charpoly_reindex (chainBlockEquiv s t).symm ((chainGraph s t).seidelMatrix ℝ),
    reindex_seidelMatrix_chainGraph, Matrix.charpoly_shiftedBlockEquitableMatrix _ hp,
    ← chainQuotient_def]
  congr 1
  simp only [zero_sub, map_neg, map_one, sub_neg_eq_add]
  rw [Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ p : Fin k × Bool, (chainBlockSize s t p - 1) =
      (∑ i : Fin k, s i + ∑ j : Fin k, t j) - 2 * k := by
    have hsum_all : ∑ p : Fin k × Bool, chainBlockSize s t p =
        ∑ i : Fin k, s i + ∑ j : Fin k, t j := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool, chainBlockSize_true, chainBlockSize_false, Finset.sum_add_distrib]
      ring
    have hadd : ∑ p : Fin k × Bool, (chainBlockSize s t p - 1 + 1) =
        ∑ p : Fin k × Bool, chainBlockSize s t p :=
      Finset.sum_congr rfl fun p _ ↦ Nat.sub_add_cancel (hp p)
    rw [Finset.sum_add_distrib] at hadd
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul, mul_one] at hadd
    omega
  rw [hsum]

/-- `(chainQuotient s t).charpoly` splits completely over `ℝ` when all block sizes are positive. -/
theorem splits_charpoly_chainQuotient {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) :
    (chainQuotient s t).charpoly.Splits := by
  rw [chainQuotient_def]
  exact Matrix.splits_charpoly_shiftedBlockEquitableQuotient (chainBlockSize s t)
    (fun | (i, false) => hs i | (j, true) => ht j)
    (fun _ ↦ 0) (fun _ ↦ 1) (isSymm_chainInterBlock k)

/-- For any real symmetric matrix `B : Matrix ι ι ℝ`, algebraic multiplicity of `μ` in
`B.charpoly.roots` equals the geometric multiplicity `finrank ℝ (ker (B.mulVecLin - μ • 1))`. -/
theorem count_roots_charpoly_symm_eq_finrank_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (μ : ℝ) :
    B.charpoly.roots.count μ =
      Module.finrank ℝ (LinearMap.ker (B.mulVecLin - μ • LinearMap.id)) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hB
  let T := Matrix.toEuclideanLin B
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := ι)) μ
  let e : Module.End.eigenspace T μ ≃ₗ[ℝ] LinearMap.ker (B.mulVecLin - μ • LinearMap.id) :=
    { toFun := fun v ↦ ⟨v.1.ofLp, by
        have hv := congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp v.2)
        simpa [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearMap.mem_ker, sub_eq_zero]
          using hv⟩
      invFun := fun w ↦ ⟨WithLp.toLp 2 w.1, by
        rw [Module.End.mem_eigenspace_iff]
        have hw : B *ᵥ w.1 = μ • w.1 :=
          sub_eq_zero.mp (LinearMap.mem_ker.mp w.2)
        exact WithLp.ofLp_injective 2 (by simpa [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          using hw)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hcount : B.charpoly.roots.count μ =
      (Finset.univ.filter fun i : Fin (Fintype.card ι) ↦ hH.eigenvalues₀ i = μ).card := by
    rw [hH.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
    simpa [Finset.card_def, Finset.filter_val] using
      congrArg Multiset.card (Multiset.filter_congr (p := fun i ↦ μ = hH.eigenvalues₀ i)
        (q := fun i ↦ hH.eigenvalues₀ i = μ) fun _ _ ↦ eq_comm)
  rw [hcount, ← e.finrank_eq, ← hcard]
  congr 1

/-- For any shifted block-equitable matrix with positive block sizes `1 ≤ p i` and symmetric
inter-block matrix `b`, algebraic multiplicity of `μ` in the quotient matrix
`(shiftedBlockEquitableQuotient p d c b).charpoly.roots` equals the geometric multiplicity
`finrank ℝ (ker (Q.mulVecLin - μ • 1))`. -/
theorem count_roots_charpoly_shiftedBlockEquitableQuotient_eq_finrank_ker
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (d c : ι → ℝ) {b : Matrix ι ι ℝ} (hb : b.IsSymm) (μ : ℝ) :
    (Matrix.shiftedBlockEquitableQuotient p d c b).charpoly.roots.count μ =
      Module.finrank ℝ (LinearMap.ker
        ((Matrix.shiftedBlockEquitableQuotient p d c b).mulVecLin - μ • LinearMap.id)) := by
  let Q := Matrix.shiftedBlockEquitableQuotient p d c b
  let S_Q := Matrix.symmetrizedEquitableQuotient (Sigma.fst : (Σ i, Fin (p i)) → ι) Q
  have hsurj : Function.Surjective (Sigma.fst : (Σ i, Fin (p i)) → ι) :=
    fun i ↦ ⟨⟨i, ⟨0, hp i⟩⟩, rfl⟩
  have heq := Matrix.isEquitablePartition_shiftedBlockEquitableMatrix p d c b
  have hA := Matrix.isHermitian_shiftedBlockEquitableMatrix p d c hb
  have hS_Q : S_Q.IsSymm := heq.isSymm_symmetrizedEquitableQuotient hA
  have hcp : Q.charpoly = S_Q.charpoly :=
    (Matrix.charpoly_symmetrizedEquitableQuotient hsurj Q).symm
  let w : ι → ℝ := fun a ↦ Real.sqrt
    ((Finset.univ.filter (fun j : Σ i : ι, Fin (p i) ↦ j.1 = a)).card : ℝ)
  have hw_pos : ∀ a : ι, 0 < w a := fun a ↦
    Real.sqrt_pos.mpr <| Nat.cast_pos.mpr <|
      Finset.card_pos.mpr ⟨⟨a, ⟨0, hp a⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hsim : S_Q = Matrix.diagonal w * Q * Matrix.diagonal (fun a ↦ (w a)⁻¹) := by
    ext a b
    simp [S_Q, Matrix.symmetrizedEquitableQuotient_apply, w, div_eq_mul_inv]
  let D : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v ↦ Matrix.diagonal w *ᵥ v
      invFun := fun v ↦ Matrix.diagonal (fun a ↦ (w a)⁻¹) *ᵥ v
      map_add' := fun u v ↦ Matrix.mulVec_add _ _ _
      map_smul' := fun r v ↦ Matrix.mulVec_smul _ _ _
      left_inv := fun v ↦ by
        ext a; simp only [Matrix.mulVec_diagonal]
        exact inv_mul_cancel_left₀ (hw_pos a).ne' (v a)
      right_inv := fun v ↦ by
        ext a; simp only [Matrix.mulVec_diagonal]
        exact mul_inv_cancel_left₀ (hw_pos a).ne' (v a) }
  have hconj : D.conj (Q.mulVecLin - μ • LinearMap.id) = S_Q.mulVecLin - μ • LinearMap.id := by
    apply LinearMap.ext; intro v; ext a
    change (Matrix.diagonal w *ᵥ
      (Q *ᵥ (Matrix.diagonal (fun b ↦ (w b)⁻¹) *ᵥ v) -
        μ • (Matrix.diagonal (fun b ↦ (w b)⁻¹) *ᵥ v))) a = (S_Q *ᵥ v - μ • v) a
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, hsim, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, mul_inv_cancel_left₀ (hw_pos a).ne']
  have hker : LinearMap.ker (Q.mulVecLin - μ • LinearMap.id) ≃ₗ[ℝ]
      LinearMap.ker (S_Q.mulVecLin - μ • LinearMap.id) :=
    { toFun := fun v ↦ ⟨D v.1, by
        rw [LinearMap.mem_ker, ← hconj, LinearEquiv.conj_apply]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, D.symm_apply_apply]
        rw [LinearMap.mem_ker.mp v.2, map_zero]⟩
      invFun := fun u ↦ ⟨D.symm u.1, by
        rw [LinearMap.mem_ker]
        apply D.injective
        rw [map_zero]
        have h1 := LinearMap.congr_fun hconj u.1
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
        rw [h1]
        exact LinearMap.mem_ker.mp u.2⟩
      map_add' := fun u v ↦ Subtype.ext (D.map_add u.1 v.1)
      map_smul' := fun r v ↦ Subtype.ext (D.map_smul r v.1)
      left_inv := fun v ↦ Subtype.ext (D.symm_apply_apply v.1)
      right_inv := fun u ↦ Subtype.ext (D.apply_symm_apply u.1) }
  rw [hcp, count_roots_charpoly_symm_eq_finrank_ker hS_Q μ, hker.finrank_eq]

/-- Algebraic multiplicity of `μ` in `(chainQuotient s t).charpoly.roots` equals the geometric
multiplicity `finrank ℝ (ker ((chainQuotient s t).mulVecLin - μ • 1))`. -/
theorem count_roots_charpoly_chainQuotient_eq_finrank_ker {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (μ : ℝ) :
    (chainQuotient s t).charpoly.roots.count μ =
      Module.finrank ℝ (LinearMap.ker ((chainQuotient s t).mulVecLin - μ • LinearMap.id)) := by
  rw [chainQuotient_def]
  exact count_roots_charpoly_shiftedBlockEquitableQuotient_eq_finrank_ker (chainBlockSize s t)
    (fun | (i, false) => hs i | (j, true) => ht j) (fun _ ↦ 0) (fun _ ↦ 1)
    (isSymm_chainInterBlock k) μ

end ChainQuotientReduction

/-! ### 2. Universal `k = 2` Quotient Characteristic Polynomial Identities -/

section TwoBlockQuotient

private def twoBlockOrderEquiv : Fin 2 × Bool ≃ Fin 4 where
  toFun
    | (0, false) => 0
    | (0, true) => 1
    | (1, false) => 2
    | (1, true) => 3
  invFun
    | 0 => (0, false)
    | 1 => (0, true)
    | 2 => (1, false)
    | 3 => (1, true)
  left_inv := by rintro ⟨i, b⟩; fin_cases i <;> cases b <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

/-- Universal `4 × 4` characteristic polynomial identity for `chainQuotient ![s₀, s₁] ![t₀, t₁]`
when `1 ≤ s₀, s₁, t₀, t₁`:
`χ(Q) = (X + 1) * ((X + 1)^3 - (s₀ + t₀ + s₁ + t₁)(X + 1)^2 + 4 t₀ s₁ (s₀ + t₁))`. -/
theorem charpoly_chainQuotient_two {s₀ s₁ t₀ t₁ : ℕ}
    (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) (ht₀ : 1 ≤ t₀) (ht₁ : 1 ≤ t₁) :
    (chainQuotient ![s₀, s₁] ![t₀, t₁]).charpoly =
      (Polynomial.X + 1) *
        ((Polynomial.X + 1) ^ 3 -
          Polynomial.C ((s₀ + t₀ + s₁ + t₁ : ℕ) : ℝ) * (Polynomial.X + 1) ^ 2 +
          Polynomial.C ((4 * t₀ * s₁ * (s₀ + t₁) : ℕ) : ℝ)) := by
  let Q := chainQuotient ![s₀, s₁] ![t₀, t₁]
  have hreindex : Q.charpoly = (Q.reindex twoBlockOrderEquiv twoBlockOrderEquiv).charpoly :=
    (Matrix.charpoly_reindex twoBlockOrderEquiv Q).symm
  rw [hreindex, Matrix.charpoly]
  let A : Matrix (Fin 4) (Fin 4) ℝ[X] :=
    (Q.reindex twoBlockOrderEquiv twoBlockOrderEquiv).charmatrix
  change A.det = _
  have hA : ∀ i j : Fin 4, A i j = match i, j with
      | 0, 0 => Polynomial.X - Polynomial.C ((s₀ : ℝ) - 1)
      | 0, 1 => Polynomial.C (t₀ : ℝ)
      | 0, 2 => -Polynomial.C (s₁ : ℝ)
      | 0, 3 => Polynomial.C (t₁ : ℝ)
      | 1, 0 => Polynomial.C (s₀ : ℝ)
      | 1, 1 => Polynomial.X - Polynomial.C ((t₀ : ℝ) - 1)
      | 1, 2 => -Polynomial.C (s₁ : ℝ)
      | 1, 3 => -Polynomial.C (t₁ : ℝ)
      | 2, 0 => -Polynomial.C (s₀ : ℝ)
      | 2, 1 => -Polynomial.C (t₀ : ℝ)
      | 2, 2 => Polynomial.X - Polynomial.C ((s₁ : ℝ) - 1)
      | 2, 3 => Polynomial.C (t₁ : ℝ)
      | 3, 0 => Polynomial.C (s₀ : ℝ)
      | 3, 1 => -Polynomial.C (t₀ : ℝ)
      | 3, 2 => Polynomial.C (s₁ : ℝ)
      | 3, 3 => Polynomial.X - Polynomial.C ((t₁ : ℝ) - 1) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Q, twoBlockOrderEquiv,
        Nat.cast_sub hs₀, Nat.cast_sub ht₀, Nat.cast_sub hs₁, Nat.cast_sub ht₁]
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = 3 from rfl,
    Fin.succAbove_zero, show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl,
    show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (2 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
    show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (3 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (3 : Fin 4) 1 = 1 from rfl,
    show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl,
    Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
    show (3 : Fin 4).val = 3 from rfl, pow_zero, pow_one, neg_sq,
    show (-1 : ℝ[X]) ^ 3 = -1 by ring]
  simp only [hA, Fin.isValue]
  push_cast
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
  ring

/-- Universal Seidel characteristic polynomial formula for every `2`-block binary-string chain
graph `0^{s₀} 1^{t₀} 0^{s₁} 1^{t₁}` with positive block sizes. -/
theorem charpoly_seidelMatrix_chainGraph_two {s₀ s₁ t₀ t₁ : ℕ}
    (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) (ht₀ : 1 ≤ t₀) (ht₁ : 1 ≤ t₁) :
    ((chainGraph ![s₀, s₁] ![t₀, t₁]).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ ((s₀ + s₁ + t₀ + t₁) - 3) *
        ((Polynomial.X + 1) ^ 3 -
          Polynomial.C ((s₀ + t₀ + s₁ + t₁ : ℕ) : ℝ) * (Polynomial.X + 1) ^ 2 +
          Polynomial.C ((4 * t₀ * s₁ * (s₀ + t₁) : ℕ) : ℝ)) := by
  have hs : ∀ i : Fin 2, 1 ≤ (![s₀, s₁] : Fin 2 → ℕ) i := by
    intro i; fin_cases i <;> assumption
  have ht : ∀ j : Fin 2, 1 ≤ (![t₀, t₁] : Fin 2 → ℕ) j := by
    intro j; fin_cases j <;> assumption
  rw [charpoly_seidelMatrix_chainGraph hs ht, charpoly_chainQuotient_two hs₀ hs₁ ht₀ ht₁,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hge : 4 ≤ s₀ + s₁ + (t₀ + t₁) := by omega
  have hexp : s₀ + s₁ + (t₀ + t₁) - 2 * 2 + 1 = s₀ + s₁ + t₀ + t₁ - 3 := by omega
  rw [← hexp, pow_succ]
  ring

/-- Factored Seidel characteristic polynomial for every chain graph of the form `0 1^a 0^a 1^b`
(`chainGraph ![1, a] ![a, b]` with `1 ≤ a, b`), exhibiting the linear factor `X - (2a - 1)` and
the quadratic factor `(X + 1)^2 - (b + 1)(X + 1) - 2a(b + 1)`. -/
theorem charpoly_seidelMatrix_one_a_a_b {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((chainGraph ![1, a] ![a, b]).seidelMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ (2 * a + b - 2) *
        (Polynomial.X - Polynomial.C (2 * (a : ℝ) - 1)) *
        ((Polynomial.X + 1) ^ 2 - Polynomial.C ((b : ℝ) + 1) * (Polynomial.X + 1) -
          Polynomial.C (2 * (a : ℝ) * ((b : ℝ) + 1))) := by
  rw [charpoly_seidelMatrix_chainGraph_two (Nat.le_refl 1) ha ha hb]
  have hexp : 1 + a + a + b - 3 = 2 * a + b - 2 := by omega
  rw [hexp]
  push_cast
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
  ring

end TwoBlockQuotient

end Papers.arxiv_2308_00340
