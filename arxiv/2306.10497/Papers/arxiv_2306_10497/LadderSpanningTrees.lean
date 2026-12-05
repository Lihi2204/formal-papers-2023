module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, Mohammad Farrokhi Derakhshandeh
   Ghouchan, "Explicit formulas for matrices associated to ladder, circular ladder, and Mobius
   ladder graphs", arXiv:2306.10497, https://arxiv.org/abs/2306.10497v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10497.Sequences
public import Papers.arxiv_2306_10497.Graphs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Matrix-Tree Helpers, Tridiagonal Determinants, and Spanning Trees of Ladder Graphs

This module proves the multigraph Matrix-Tree rank-one shift, the Boolean sum-difference
congruence transform, explicit tridiagonal determinant recurrences (`4`, `3/4`, `2`, `1/2`, and
`L(P_n) + 2 I_n`), and the exact spanning-tree formulas for the ladder graph `L_n` and its spoke
contractions `L_n / f_i` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Matrix-Tree & Boolean helpers: `det_add_inv_card_allOnes_eq_card_mul_reduced`,
  `toMultigraph_det_laplacian_add_inv_card`, `det_mul_mul_transpose_of_equiv`,
  `det_boolSumDiff_congr`, `boolSumDiffMatrix`, `boolSumDiffMatrix_mul_transpose`,
  `det_boolSumDiff_conj`, `boolSumDiff_conj_allOnesMatrix`,
  `boolSumDiff_conj_prodBool_lapMatrix`, `prodBool_spanningTreeCount_eq_mul_det`.
* Tridiagonal determinants: `tridiagMatrix`, `det_tridiagMatrix_add_two`, `det_tridiagFour`,
  `det_tridiagThreeFour`, `det_tridiagTwo`, `det_tridiagOneTwo`, `pathGraph_degree_real`,
  `det_lapMatrix_pathGraph_add_two_one`.
* Ladder spanning trees (`main.tex:197`, `main.tex:318`, `main.tex:332`):
  `ladder_spanningTreeCount_real`, `ladder_spanningTreeCount`, `ladderSimple_spanningTreeCount`,
  `boxProd_pathGraph_two_spanningTreeCount`, `ladder_contract_spoke_spanningTreeCount_real`,
  `ladder_contract_spoke_spanningTreeCount`.

## Formalization Notes

None for the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2306_10497

open ElectricalNetwork Matrix SimpleGraph
open scoped BigOperators Graph

/-! ### 1. General Matrix-Tree Shift and Boolean Sum-Difference Congruence -/

section MatrixTreeHelpers

private def unitSumSubtypeEquiv {V : Type*} [DecidableEq V] (v₀ : V) :
    Unit ⊕ {v : V // v ≠ v₀} ≃ V where
  toFun
    | .inl () => v₀
    | .inr v => v.1
  invFun v := if h : v = v₀ then .inl () else .inr ⟨v, h⟩
  left_inv x := by
    rcases x with ⟨⟩ | ⟨v, hv⟩
    · simp
    · simp [hv]
  right_inv v := by by_cases h : v = v₀ <;> simp [h]

/-- General rank-one Matrix-Tree shift identity: for any matrix `L : Matrix V V ℝ` whose column
and row sums all vanish, `(L + |V|⁻¹ • J).det = |V| * (L_{v₀, v₀}).det`. -/
theorem det_add_inv_card_allOnes_eq_card_mul_reduced
    {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) (L : Matrix V V ℝ)
    (hcol : ∀ j, ∑ i : V, L i j = 0) (hrow : ∀ i, ∑ j : V, L i j = 0) :
    (L + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V).det =
      (Fintype.card V : ℝ) *
        (L.submatrix (Subtype.val : {v : V // v ≠ v₀} → V) Subtype.val).det := by
  let V' := {v : V // v ≠ v₀}
  let e := unitSumSubtypeEquiv v₀
  have : Nonempty V := ⟨v₀⟩
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : (1 : ℝ) + ∑ _j : V', (1 : ℝ) = n := by
    have hc : Fintype.card (Unit ⊕ V') = Fintype.card V := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_unique] at hc
    have hcr : ((1 + Fintype.card V' : ℕ) : ℝ) = n := congrArg Nat.cast hc
    simpa [Finset.sum_const, nsmul_eq_mul, add_comm] using hcr
  have hsum_eq : ∀ f : V → ℝ, f v₀ + ∑ x : V', f x.1 = ∑ x : V, f x := fun f ↦ by
    rw [← Equiv.sum_comp e f, Fintype.sum_sum_type, Finset.univ_unique (α := Unit),
      Finset.sum_singleton]
    rfl
  let M : Matrix V V ℝ := L + n⁻¹ • allOnesMatrix V
  let M₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ M v₀ v₀
  let M₁₂ : Matrix Unit V' ℝ := Matrix.of fun _ j ↦ M v₀ j.1
  let M₂₁ : Matrix V' Unit ℝ := Matrix.of fun i _ ↦ M i.1 v₀
  let M₂₂ : Matrix V' V' ℝ := Matrix.of fun i j ↦ M i.1 j.1
  let L₂₁ : Matrix V' Unit ℝ := Matrix.of fun i _ ↦ L i.1 v₀
  let L' : Matrix V' V' ℝ := L.submatrix Subtype.val Subtype.val
  let J₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 1
  let J₁₂ : Matrix Unit V' ℝ := Matrix.of fun _ _ ↦ 1
  let D₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ n
  have hM_blocks : M.submatrix e e = Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ := by
    ext x y; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> rfl
  let P₁ : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ := Matrix.fromBlocks 1 J₁₂ 0 1
  let P₂ : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ -n⁻¹) 1
  let Q : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ (1 : ℝ)) 1
  have hcol_M : ∀ c : V, M v₀ c + ∑ i : V', M i.1 c = 1 := fun c ↦ by
    rw [hsum_eq fun i ↦ M i c]
    simp only [M, Matrix.add_apply, Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcol c, zero_add]
    exact mul_inv_cancel₀ hn_ne
  have hstep1 : P₁ * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ =
      Matrix.fromBlocks J₁₁ J₁₂ M₂₁ M₂₂ := by
    rw [Matrix.fromBlocks_multiply]; congr 1
    · ext ⟨⟩ ⟨⟩; rw [Matrix.add_apply, Matrix.one_mul, Matrix.mul_apply]
      simpa [M₁₁, M₂₁, J₁₁, J₁₂] using hcol_M v₀
    · ext ⟨⟩ j; rw [Matrix.add_apply, Matrix.one_mul, Matrix.mul_apply]
      simpa [M₁₂, M₂₂, J₁₂] using hcol_M j.1
    · simp
    · simp
  have hstep2 : P₂ * Matrix.fromBlocks J₁₁ J₁₂ M₂₁ M₂₂ = Matrix.fromBlocks J₁₁ J₁₂ L₂₁ L' := by
    rw [Matrix.fromBlocks_multiply]; congr 1 <;> [simp; simp;
      (ext i ⟨⟩; simp [Matrix.mul_apply, J₁₁, M₂₁, L₂₁, M, allOnesMatrix_apply]);
      (ext i j; simp [Matrix.mul_apply, J₁₂, M₂₂, L', M, allOnesMatrix_apply])]
  have hstep3 : Matrix.fromBlocks J₁₁ J₁₂ L₂₁ L' * Q = Matrix.fromBlocks D₁₁ J₁₂ 0 L' := by
    rw [Matrix.fromBlocks_multiply]; congr 1
    · ext ⟨⟩ ⟨⟩; simpa [Matrix.mul_apply, J₁₁, J₁₂, D₁₁] using hcard
    · simp
    · ext i ⟨⟩
      simpa [Matrix.mul_apply, L₂₁, L'] using (hsum_eq fun j ↦ L i.1 j).trans (hrow i.1)
    · simp
  have hdet_lhs : (P₂ * (P₁ * (M.submatrix e e)) * Q).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, show P₁.det = 1 by simp [P₁],
      show P₂.det = 1 by simp [P₂], show Q.det = 1 by simp [Q], one_mul, one_mul, mul_one,
      Matrix.det_submatrix_equiv_self e M]
  rw [← hdet_lhs, hM_blocks, hstep1, hstep2, hstep3, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_unique D₁₁]; rfl

/-- Multigraph Matrix-Tree rank-one shift identity: for any directed multigraph on a finite
nonempty vertex set, `(Q * Qᵀ + |V|⁻¹ • J).det = |V| * s(toMultigraph tgt src)`. -/
theorem toMultigraph_det_laplacian_add_inv_card
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [Nonempty V] (tgt src : E → V) :
    let Q := directedIncidenceMatrix tgt src
    (Q * Qᵀ + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V).det =
      (Fintype.card V : ℝ) * ((toMultigraph tgt src).spanningTreeCount : ℝ) := by
  intro Q; obtain ⟨v₀⟩ := ‹Nonempty V›
  let L : Matrix V V ℝ := Q * Qᵀ
  have hcol : ∀ j, ∑ i : V, L i j = 0 := fun j ↦ by
    simp only [L, Matrix.mul_apply, Matrix.transpose_apply]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun e _ ↦ by
      rw [← Finset.sum_mul, sum_directedIncidenceMatrix_col, zero_mul]
  have hrow : ∀ i, ∑ j : V, L i j = 0 := fun i ↦ by
    simp only [L, Matrix.mul_apply, Matrix.transpose_apply]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun e _ ↦ by
      rw [← Finset.mul_sum, sum_directedIncidenceMatrix_col, mul_zero]
  rw [det_add_inv_card_allOnes_eq_card_mul_reduced v₀ L hcol hrow]
  congr 1; let G := toMultigraph tgt src; have : Fintype V(G) := Fintype.ofFinite _
  let v₀' : V(G) := ⟨v₀, Set.mem_univ v₀⟩
  let eSub : {v : V // v ≠ v₀} ≃ {x : V(G) // x ≠ v₀'} :=
    ⟨fun x ↦ ⟨⟨x.1, Set.mem_univ x.1⟩, fun h ↦ x.2 (congrArg Subtype.val h)⟩,
     fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmat : L.submatrix Subtype.val Subtype.val =
      (G.reducedLaplacian (fun _ ↦ (1 : ℝ)) v₀').submatrix eSub eSub := by
    ext x y; exact (toMultigraph_weightedLaplacian_eq_incidence_mul_transpose tgt src x.1 y.1).symm
  rw [hmat, Matrix.det_submatrix_equiv_self eSub, Graph.det_reducedLaplacian_one]

/-- Determinant congruence under an index equivalence `e : α ≃ β`:
`(S * M * Sᵀ).det = (S * Sᵀ).det * M.det`. -/
theorem det_mul_mul_transpose_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (S : Matrix α β ℝ) (M : Matrix β β ℝ) :
    (S * M * Sᵀ).det = (S * Sᵀ).det * M.det := by
  let S₀ : Matrix α α ℝ := S.submatrix id e
  let M₀ : Matrix α α ℝ := M.submatrix e e
  have h1 : S * M * Sᵀ = S₀ * M₀ * S₀ᵀ := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      S₀, M₀]
    rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    exact (Equiv.sum_comp e fun l ↦ S i l * M l (e k)).symm
  have h2 : S * Sᵀ = S₀ * S₀ᵀ := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, S₀]
    exact (Equiv.sum_comp e fun k ↦ S i k * S j k).symm
  rw [h1, h2, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_submatrix_equiv_self e M]; ring

private def sumBoolEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n × Bool where
  toFun | .inl i => (i, true) | .inr i => (i, false)
  invFun p := if p.2 then .inl p.1 else .inr p.1
  left_inv x := by rcases x with i | i <;> rfl
  right_inv p := by rcases p with ⟨i, b⟩; cases b <;> rfl

/-- General Boolean sum-difference determinant congruence for any matrix
`S : Matrix (Fin n ⊕ Fin n) (Fin n × Bool) ℝ`. -/
theorem det_boolSumDiff_congr (n : ℕ) (M : Matrix (Fin n × Bool) (Fin n × Bool) ℝ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n × Bool) ℝ) :
    (S * M * Sᵀ).det = (S * Sᵀ).det * M.det :=
  det_mul_mul_transpose_of_equiv (sumBoolEquiv n) S M

/-- Explicit `±1` Boolean sum-difference transform `S` sending row `inl i` to
`+(i, true) + (i, false)` and row `inr i` to `+(i, true) - (i, false)`. -/
def boolSumDiffMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n × Bool) ℝ :=
  Matrix.of fun r c ↦ match r with
    | .inl i => if c.1 = i then (1 : ℝ) else 0
    | .inr i => if c.1 = i then (if c.2 then (1 : ℝ) else -1) else 0

/-- Definitional formula for `boolSumDiffMatrix`. -/
theorem boolSumDiffMatrix_def (n : ℕ) :
    boolSumDiffMatrix n = Matrix.of fun r c ↦ match r with
      | .inl i => if c.1 = i then (1 : ℝ) else 0
      | .inr i => if c.1 = i then (if c.2 then (1 : ℝ) else -1) else 0 := by rfl

@[simp]
theorem boolSumDiffMatrix_apply_inl (n : ℕ) (i : Fin n) (c : Fin n × Bool) :
    boolSumDiffMatrix n (.inl i) c = if c.1 = i then (1 : ℝ) else 0 := by rfl

@[simp]
theorem boolSumDiffMatrix_apply_inr (n : ℕ) (i : Fin n) (c : Fin n × Bool) :
    boolSumDiffMatrix n (.inr i) c =
      if c.1 = i then (if c.2 then (1 : ℝ) else -1) else 0 := by rfl

/-- Orthogonality relation `boolSumDiffMatrix n * (boolSumDiffMatrix n)ᵀ = 2 • 1`. -/
theorem boolSumDiffMatrix_mul_transpose (n : ℕ) :
    boolSumDiffMatrix n * (boolSumDiffMatrix n)ᵀ = (2 : ℝ) • 1 := by
  ext r₁ r₂; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rcases r₁ with i | i <;> rcases r₂ with j | j <;>
    simp only [Matrix.transpose_apply, Fintype.sum_bool, boolSumDiffMatrix_apply_inl,
      boolSumDiffMatrix_apply_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  · by_cases hij : i = j
    · subst hij; rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]; simp; norm_num
    · rw [Finset.sum_eq_zero fun k _ ↦ by by_cases hki : k = i <;> simp [hki, hij]]; simp [hij]
  · simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Bool.false_eq_true, mul_neg,
      reduceCtorEq]
    exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> ring
  · simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Bool.false_eq_true, reduceCtorEq]
    exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> ring
  · by_cases hij : i = j
    · subst hij; rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]; simp; norm_num
    · rw [Finset.sum_eq_zero fun k _ ↦ by by_cases hki : k = i <;> simp [hki, hij]]; simp [hij]

/-- Determinant scaling under `boolSumDiffMatrix` congruence:
`(S * M * Sᵀ).det = 2 ^ (2 * n) * M.det`. -/
theorem det_boolSumDiff_conj (n : ℕ) (M : Matrix (Fin n × Bool) (Fin n × Bool) ℝ) :
    (boolSumDiffMatrix n * M * (boolSumDiffMatrix n)ᵀ).det = (2 : ℝ) ^ (2 * n) * M.det := by
  rw [det_boolSumDiff_congr, boolSumDiffMatrix_mul_transpose, Matrix.det_smul, Matrix.det_one,
    mul_one]
  simp [Fintype.card_sum, two_mul]

private lemma sum_fin_prod_bool_ite {n : ℕ} (i : Fin n) (f : Fin n × Bool → ℝ) :
    (∑ c : Fin n × Bool, (if c.1 = i then (1 : ℝ) else 0) * f c) =
      f (i, true) + f (i, false) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]; simp

private lemma sum_fin_prod_bool_sgn {n : ℕ} (i : Fin n) (f : Fin n × Bool → ℝ) :
    (∑ c : Fin n × Bool, (if c.1 = i then (if c.2 then (1 : ℝ) else -1) else 0) * f c) =
      f (i, true) - f (i, false) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp [sub_eq_add_neg]

private lemma sum_fin_prod_bool_ite_r {n : ℕ} (j : Fin n) (f : Fin n × Bool → ℝ) :
    (∑ c : Fin n × Bool, f c * (if c.1 = j then (1 : ℝ) else 0)) =
      f (j, true) + f (j, false) := by
  simp_rw [mul_comm (f _) _]; exact sum_fin_prod_bool_ite j f

private lemma sum_fin_prod_bool_sgn_r {n : ℕ} (j : Fin n) (f : Fin n × Bool → ℝ) :
    (∑ c : Fin n × Bool, f c * (if c.1 = j then (if c.2 then (1 : ℝ) else -1) else 0)) =
      f (j, true) - f (j, false) := by
  simp_rw [mul_comm (f _) _]; exact sum_fin_prod_bool_sgn j f

/-- Entrywise expansion of `boolSumDiffMatrix n * M * (boolSumDiffMatrix n)ᵀ` on `(inl i, inl j)`.
-/
theorem boolSumDiff_conj_apply_inl_inl (n : ℕ) (M : Matrix (Fin n × Bool) (Fin n × Bool) ℝ)
    (i j : Fin n) :
    (boolSumDiffMatrix n * M * (boolSumDiffMatrix n)ᵀ) (.inl i) (.inl j) =
      M (i, true) (j, true) + M (i, true) (j, false) +
        M (i, false) (j, true) + M (i, false) (j, false) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, boolSumDiffMatrix_apply_inl]
  simp_rw [Finset.sum_mul, mul_assoc, sum_fin_prod_bool_ite, Finset.sum_add_distrib,
    sum_fin_prod_bool_ite_r]; ring

/-- Entrywise expansion of `boolSumDiffMatrix n * M * (boolSumDiffMatrix n)ᵀ` on `(inl i, inr j)`.
-/
theorem boolSumDiff_conj_apply_inl_inr (n : ℕ) (M : Matrix (Fin n × Bool) (Fin n × Bool) ℝ)
    (i j : Fin n) :
    (boolSumDiffMatrix n * M * (boolSumDiffMatrix n)ᵀ) (.inl i) (.inr j) =
      M (i, true) (j, true) - M (i, true) (j, false) +
        M (i, false) (j, true) - M (i, false) (j, false) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, boolSumDiffMatrix_apply_inl,
    boolSumDiffMatrix_apply_inr]
  simp_rw [Finset.sum_mul, mul_assoc, sum_fin_prod_bool_ite, Finset.sum_add_distrib,
    sum_fin_prod_bool_sgn_r]; ring

/-- Entrywise expansion of `boolSumDiffMatrix n * M * (boolSumDiffMatrix n)ᵀ` on `(inr i, inl j)`.
-/
theorem boolSumDiff_conj_apply_inr_inl (n : ℕ) (M : Matrix (Fin n × Bool) (Fin n × Bool) ℝ)
    (i j : Fin n) :
    (boolSumDiffMatrix n * M * (boolSumDiffMatrix n)ᵀ) (.inr i) (.inl j) =
      M (i, true) (j, true) + M (i, true) (j, false) -
        M (i, false) (j, true) - M (i, false) (j, false) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, boolSumDiffMatrix_apply_inl,
    boolSumDiffMatrix_apply_inr]
  simp_rw [Finset.sum_mul, mul_assoc, sum_fin_prod_bool_sgn, Finset.sum_sub_distrib,
    sum_fin_prod_bool_ite_r]; ring

/-- Entrywise expansion of `boolSumDiffMatrix n * M * (boolSumDiffMatrix n)ᵀ` on `(inr i, inr j)`.
-/
theorem boolSumDiff_conj_apply_inr_inr (n : ℕ) (M : Matrix (Fin n × Bool) (Fin n × Bool) ℝ)
    (i j : Fin n) :
    (boolSumDiffMatrix n * M * (boolSumDiffMatrix n)ᵀ) (.inr i) (.inr j) =
      M (i, true) (j, true) - M (i, true) (j, false) -
        M (i, false) (j, true) + M (i, false) (j, false) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, boolSumDiffMatrix_apply_inr]
  simp_rw [Finset.sum_mul, mul_assoc, sum_fin_prod_bool_sgn, Finset.sum_sub_distrib,
    sum_fin_prod_bool_sgn_r]; ring

/-- Effect of `boolSumDiffMatrix` congruence on `allOnesMatrix (Fin n × Bool)`. -/
theorem boolSumDiff_conj_allOnesMatrix (n : ℕ) :
    boolSumDiffMatrix n * allOnesMatrix (Fin n × Bool) * (boolSumDiffMatrix n)ᵀ =
      Matrix.fromBlocks ((4 : ℝ) • allOnesMatrix (Fin n)) 0 0 0 := by
  ext r₁ r₂; rcases r₁ with i | i <;> rcases r₂ with j | j
  · simp [boolSumDiff_conj_apply_inl_inl, allOnesMatrix_apply]; norm_num
  · simp [boolSumDiff_conj_apply_inl_inr, allOnesMatrix_apply]
  · simp [boolSumDiff_conj_apply_inr_inl, allOnesMatrix_apply]
  · simp [boolSumDiff_conj_apply_inr_inr, allOnesMatrix_apply]

private lemma lapMatrix_apply_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.lapMatrix ℝ u v = if u = v then (G.degree u : ℝ) else if G.Adj u v then -1 else 0 := by
  by_cases huv : u = v
  · subst huv; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  · simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      Matrix.sub_apply, Matrix.diagonal_apply_ne _ huv, zero_sub, huv, ↓reduceIte]
    by_cases hadj : G.Adj u v <;> simp [hadj]

private lemma prodBool_degree_real {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin n × Bool)) [DecidableRel H.Adj]
    (hH : ∀ u v, H.Adj u v ↔ (G.Adj u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2))
    (i : Fin n) (b : Bool) : (H.degree (i, b) : ℝ) = (G.degree i : ℝ) + 1 := by
  rw [SimpleGraph.degree_eq_sum_if_adj, SimpleGraph.degree_eq_sum_if_adj, Fintype.sum_prod_type]
  have hsplit : ∀ k : Fin n,
      (∑ b' : Bool, if H.Adj (i, b) (k, b') then (1 : ℝ) else 0) =
        (if G.Adj i k then (1 : ℝ) else 0) + (if k = i then (1 : ℝ) else 0) := fun k ↦ by
    rw [Fintype.sum_bool]
    by_cases hki : k = i
    · subst hki; cases b <;> simp [hH]
    · by_cases hik : G.Adj i k <;> cases b <;> simp [hH, hki, Ne.symm hki, hik]
  simp_rw [hsplit, Finset.sum_add_distrib]; simp

private lemma prodBool_lapMatrix_entries {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin n × Bool)) [DecidableRel H.Adj]
    (hH : ∀ u v, H.Adj u v ↔ (G.Adj u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2))
    (i j : Fin n) :
    (H.lapMatrix ℝ (i, true) (j, true) =
        if i = j then (G.degree i : ℝ) + 1 else if G.Adj i j then -1 else 0) ∧
      (H.lapMatrix ℝ (i, false) (j, false) =
        if i = j then (G.degree i : ℝ) + 1 else if G.Adj i j then -1 else 0) ∧
      (H.lapMatrix ℝ (i, true) (j, false) = if i = j then -1 else 0) ∧
      (H.lapMatrix ℝ (i, false) (j, true) = if i = j then -1 else 0) := by
  by_cases hij : i = j
  · subst hij
    have htf : H.Adj (i, true) (i, false) := (hH _ _).mpr (.inr ⟨rfl, by simp⟩)
    have hft : H.Adj (i, false) (i, true) := (hH _ _).mpr (.inr ⟨rfl, by simp⟩)
    simp [lapMatrix_apply_real, prodBool_degree_real G H hH, htf, hft]
  · have hn1 : ¬ H.Adj (i, true) (j, false) := by rw [hH]; simp [hij]
    have hn2 : ¬ H.Adj (i, false) (j, true) := by rw [hH]; simp [hij]
    have ht : H.Adj (i, true) (j, true) ↔ G.Adj i j := by rw [hH]; simp [hij]
    have hf : H.Adj (i, false) (j, false) ↔ G.Adj i j := by rw [hH]; simp [hij]
    simp [lapMatrix_apply_real, hij, hn1, hn2, ht, hf]

/-- Block-diagonalization of the Laplacian of any `G □ P_2`-type graph `H` on `Fin n × Bool`
via `boolSumDiffMatrix n`. -/
theorem boolSumDiff_conj_prodBool_lapMatrix (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin n × Bool)) [DecidableRel H.Adj]
    (hH : ∀ u v, H.Adj u v ↔ (G.Adj u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)) :
    boolSumDiffMatrix n * H.lapMatrix ℝ * (boolSumDiffMatrix n)ᵀ =
      Matrix.fromBlocks ((2 : ℝ) • G.lapMatrix ℝ) 0 0
        ((2 : ℝ) • (G.lapMatrix ℝ + (2 : ℝ) • 1)) := by
  ext r₁ r₂
  rcases r₁ with i | i <;> rcases r₂ with j | j <;>
    obtain ⟨htt, hff, htf, hft⟩ := prodBool_lapMatrix_entries G H hH i j
  · rw [boolSumDiff_conj_apply_inl_inl, htt, hff, htf, hft, Matrix.fromBlocks_apply₁₁,
      Matrix.smul_apply, smul_eq_mul, lapMatrix_apply_real]
    by_cases hij : i = j
    · simp [hij]; ring
    · by_cases hadj : G.Adj i j
      · simp [hij, hadj]; ring
      · simp [hij, hadj]
  · rw [boolSumDiff_conj_apply_inl_inr, htt, hff, htf, hft, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply]
    by_cases hij : i = j <;> simp [hij]
  · rw [boolSumDiff_conj_apply_inr_inl, htt, hff, htf, hft, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply]
    by_cases hij : i = j <;> simp [hij]
  · rw [boolSumDiff_conj_apply_inr_inr, htt, hff, htf, hft, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      smul_eq_mul, lapMatrix_apply_real]
    by_cases hij : i = j
    · simp [hij]; ring
    · by_cases hadj : G.Adj i j
      · simp [hij, hadj]; ring
      · simp [hij, hadj]

/-- General spanning-tree count reduction for `G □ P_2`-type graphs on `Fin n × Bool` (`n ≥ 1`):
`2 * H.spanningTreeCount = G.spanningTreeCount * (G.lapMatrix ℝ + 2 • 1).det`. -/
theorem prodBool_spanningTreeCount_eq_mul_det {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin n × Bool))
    (hH : ∀ u v, H.Adj u v ↔ (G.Adj u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)) :
    (2 : ℝ) * (H.spanningTreeCount : ℝ) =
      (G.spanningTreeCount : ℝ) * (G.lapMatrix ℝ + (2 : ℝ) • 1).det := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS : boolSumDiffMatrix n *
      (H.lapMatrix ℝ + (2 * n : ℝ)⁻¹ • allOnesMatrix (Fin n × Bool)) *
      (boolSumDiffMatrix n)ᵀ =
      Matrix.fromBlocks ((2 : ℝ) • (G.lapMatrix ℝ + Matrix.of fun _ _ ↦ (n : ℝ)⁻¹)) 0 0
        ((2 : ℝ) • (G.lapMatrix ℝ + (2 : ℝ) • 1)) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      boolSumDiff_conj_prodBool_lapMatrix n G H hH, boolSumDiff_conj_allOnesMatrix n,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    congr 1
    · ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
        allOnesMatrix_apply, smul_eq_mul]; field_simp [hn_ne]; ring
    · simp
    · simp
    · simp
  have hdet_eq := congrArg Matrix.det hS
  have hJ_H : ((2 * n : ℝ)⁻¹ • allOnesMatrix (Fin n × Bool)) =
      Matrix.of fun _ _ ↦ (Fintype.card (Fin n × Bool) : ℝ)⁻¹ := by
    ext u v; simp [allOnesMatrix_apply, Fintype.card_prod]; ring
  have hJ_G : (Matrix.of fun _ _ : Fin n ↦ (n : ℝ)⁻¹) =
      Matrix.of fun _ _ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ := by simp
  rw [det_boolSumDiff_conj, hJ_H, SimpleGraph.det_lapMatrix_add_const_inv_card H,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin,
    hJ_G, SimpleGraph.det_lapMatrix_add_const_inv_card G, Fintype.card_fin] at hdet_eq
  have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
  have hlin : (2 : ℝ) ^ (2 * n) * (n : ℝ) * ((2 : ℝ) * (H.spanningTreeCount : ℝ)) =
      (2 : ℝ) ^ (2 * n) * (n : ℝ) *
        ((G.spanningTreeCount : ℝ) * (G.lapMatrix ℝ + (2 : ℝ) • 1).det) := by
    linear_combination hdet_eq + ((G.spanningTreeCount : ℝ) *
      (G.lapMatrix ℝ + (2 : ℝ) • 1).det * (n : ℝ)) * hpow
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num)) hn_ne) hlin

end MatrixTreeHelpers

/-! ### 2. Tridiagonal Determinants and Shifted Path Laplacian -/

section Tridiagonal

/-- Symmetric `m × m` tridiagonal matrix with `(0, 0)` entry `d₀`, remaining diagonal entries `d`,
and sub/superdiagonal entries `-1`. -/
def tridiagMatrix (m : ℕ) (d₀ d : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i.1 = 0 then d₀ else d)
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

/-- Definitional formula for `tridiagMatrix`. -/
theorem tridiagMatrix_def (m : ℕ) (d₀ d : ℝ) :
    tridiagMatrix m d₀ d = Matrix.of fun i j ↦
      if i = j then (if i.1 = 0 then d₀ else d)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by rfl

@[simp]
theorem tridiagMatrix_apply (m : ℕ) (d₀ d : ℝ) (i j : Fin m) :
    tridiagMatrix m d₀ d i j =
      if i = j then (if i.1 = 0 then d₀ else d)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by rfl

private lemma succAbove_one_succ {m : ℕ} (j : Fin m) :
    Fin.succAbove (1 : Fin (m + 2)) (Fin.succ j) = j.succ.succ := by
  refine Fin.ext ?_; rw [Fin.succAbove]; split_ifs with h
  · exfalso; have hlt : ((Fin.succ j).castSucc : ℕ) < (1 : Fin (m + 2)).1 := h; simp at hlt
  · rfl

private lemma succAbove_one_zero {m : ℕ} :
    Fin.succAbove (1 : Fin (m + 2)) (0 : Fin (m + 1)) = 0 := by
  refine Fin.ext ?_; rw [Fin.succAbove]; split_ifs with h
  · rfl
  · exfalso; apply h; exact (by decide : (0 : ℕ) < 1)

private lemma det_succ_two_band {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hrow : ∀ j : Fin (m + 2), 2 ≤ j.1 → A 0 j = 0)
    (hcol : ∀ i : Fin (m + 2), 2 ≤ i.1 → A i 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      A 0 1 * A 1 0 * (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_row_zero A, Fin.sum_univ_succ]
  have hsum : (∑ j : Fin (m + 1), (-1 : ℝ) ^ ((j.succ : Fin (m + 2)) : ℕ) * A 0 j.succ *
      (A.submatrix Fin.succ j.succ.succAbove).det) =
      (-1 : ℝ) * A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det := by
    rw [Fin.sum_univ_succ]
    have htail : (∑ j : Fin m, (-1 : ℝ) ^ ((j.succ.succ : Fin (m + 2)) : ℕ) *
        A 0 j.succ.succ * (A.submatrix Fin.succ j.succ.succ.succAbove).det) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hrow j.succ.succ (by simp)]; simp
    rw [htail, add_zero]; simp [Fin.succ_zero_eq_one]
  have hminor : (A.submatrix Fin.succ (Fin.succAbove 1)).det =
      A 1 0 * (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have htail : (∑ i : Fin m, (-1 : ℝ) ^ ((i.succ : Fin (m + 1)) : ℕ) *
        (A.submatrix Fin.succ (Fin.succAbove 1)) i.succ 0 *
        ((A.submatrix Fin.succ (Fin.succAbove 1)).submatrix
          i.succ.succAbove Fin.succ).det) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp only [Matrix.submatrix_apply, succAbove_one_zero]
        rw [hcol i.succ.succ (by simp)]; simp
    rw [htail, add_zero]
    have hsub : Fin.succAbove (1 : Fin (m + 2)) ∘ Fin.succ = Fin.succ ∘ Fin.succ :=
      funext succAbove_one_succ
    have hsa0 : Fin.succAbove (0 : Fin (m + 1)) = Fin.succ := by ext i; simp
    simp only [Matrix.submatrix_submatrix, hsa0, hsub, Matrix.submatrix_apply,
      succAbove_one_zero, Fin.val_zero, pow_zero, one_mul, Fin.succ_zero_eq_one]
  rw [hsum, hminor]
  have hsa0 : Fin.succAbove (0 : Fin (m + 2)) = Fin.succ := by ext j; simp
  rw [hsa0]; simp only [Fin.val_zero, pow_zero, one_mul]; ring

private lemma tridiagMatrix_submatrix_succ (m : ℕ) (d₀ d : ℝ) :
    (tridiagMatrix (m + 2) d₀ d).submatrix Fin.succ Fin.succ = tridiagMatrix (m + 1) d d := by
  ext i j; simp [Fin.succ_inj]

private lemma tridiagMatrix_submatrix_succ_succ (m : ℕ) (d₀ d : ℝ) :
    (tridiagMatrix (m + 2) d₀ d).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
      tridiagMatrix m d d := by
  ext i j; simp [Fin.succ_inj]

/-- Two-step expansion for `tridiagMatrix`: `det (tridiagMatrix (m + 2) d₀ d)` equals
`d₀ * det (tridiagMatrix (m + 1) d d) - det (tridiagMatrix m d d)`. -/
theorem det_tridiagMatrix_add_two (m : ℕ) (d₀ d : ℝ) :
    (tridiagMatrix (m + 2) d₀ d).det =
      d₀ * (tridiagMatrix (m + 1) d d).det - (tridiagMatrix m d d).det := by
  rw [det_succ_two_band (tridiagMatrix (m + 2) d₀ d)
    (fun j hj ↦ by
      have h0j : (0 : Fin (m + 2)) ≠ j := Fin.ne_of_lt (show (0 : ℕ) < j.1 from by omega)
      simp only [tridiagMatrix_apply, h0j, ↓reduceIte, Fin.val_zero, zero_add]
      exact ite_eq_right_iff.mpr fun h ↦ by omega)
    (fun i hi ↦ by
      have hi0 : i ≠ (0 : Fin (m + 2)) := Fin.ne_of_gt (show (0 : ℕ) < i.1 from by omega)
      simp only [tridiagMatrix_apply, hi0, ↓reduceIte, Fin.val_zero, zero_add]
      exact ite_eq_right_iff.mpr fun h ↦ by omega),
    tridiagMatrix_submatrix_succ, tridiagMatrix_submatrix_succ_succ]
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.ne_of_lt Nat.zero_lt_one
  simp [h01, h01.symm]

/-- Determinant of the `m × m` constant-`4` tridiagonal matrix: `det = s_{m + 1}`. -/
theorem det_tridiagFour (m : ℕ) : (tridiagMatrix m 4 4).det = (seqS (m + 1) : ℝ) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [Matrix.det_isEmpty, zero_add, seqS_one, Int.cast_one]
  | one => rw [Matrix.det_unique (tridiagMatrix 1 4 4)]; simp [seqS_two]
  | more m ih0 ih1 =>
    rw [det_tridiagMatrix_add_two, ih0, ih1]
    have hrec : (seqS (m + 2 + 1) : ℝ) = 4 * (seqS (m + 1 + 1) : ℝ) - (seqS (m + 1) : ℝ) := by
      exact_mod_cast seqS_add_two (m + 1)
    linarith

/-- Determinant of the `m × m` tridiagonal matrix with top-left entry `3` and remaining diagonal
entries `4` (`m ≥ 1`): `det = a_{m + 1}`. -/
theorem det_tridiagThreeFour {m : ℕ} (hm : 1 ≤ m) :
    (tridiagMatrix m 3 4).det = (seqA (m + 1) : ℝ) := by
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero => rw [Matrix.det_unique (tridiagMatrix 1 3 4)]; simp [seqA_two]
    | succ r =>
      rw [det_tridiagMatrix_add_two, det_tridiagFour (r + 1), det_tridiagFour r]
      have hsub := two_mul_seqS_eq_sub (r + 2)
      have hsucc := seqS_succ (r + 1)
      exact_mod_cast (by linarith : 3 * seqS (r + 2) - seqS (r + 1) = seqA (r + 3))

/-- Determinant of the `m × m` constant-`2` tridiagonal matrix: `det = m + 1`. -/
theorem det_tridiagTwo (m : ℕ) : (tridiagMatrix m 2 2).det = (m + 1 : ℝ) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [Matrix.det_isEmpty, Nat.cast_zero, zero_add]
  | one => rw [Matrix.det_unique (tridiagMatrix 1 2 2)]; simp; norm_num
  | more m ih0 ih1 => rw [det_tridiagMatrix_add_two, ih0, ih1]; push_cast; ring

/-- Determinant of the `m × m` tridiagonal matrix with top-left entry `1` and remaining diagonal
entries `2` (`m ≥ 1`): `det = 1`. -/
theorem det_tridiagOneTwo {m : ℕ} (hm : 1 ≤ m) : (tridiagMatrix m 1 2).det = 1 := by
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero => rw [Matrix.det_unique (tridiagMatrix 1 1 2)]; simp
    | succ r =>
      rw [det_tridiagMatrix_add_two, det_tridiagTwo (r + 1), det_tridiagTwo r]; push_cast; ring

/-- Degree of vertex `i : Fin n` in `pathGraph n` over `ℝ`. -/
theorem pathGraph_degree_real (n : ℕ) (i : Fin n) :
    ((pathGraph n).degree i : ℝ) =
      (if i.1 + 1 < n then (1 : ℝ) else 0) + (if 0 < i.1 then (1 : ℝ) else 0) := by
  rw [SimpleGraph.degree_eq_sum_if_adj]
  have hdisj : ∀ j : Fin n, (if (pathGraph n).Adj i j then (1 : ℝ) else 0) =
      (if i.1 + 1 = j.1 then (1 : ℝ) else 0) + (if j.1 + 1 = i.1 then (1 : ℝ) else 0) :=
    fun j ↦ by
      by_cases h1 : i.1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1 <;>
        [omega; simp [SimpleGraph.pathGraph_adj, h1, h2];
         simp [SimpleGraph.pathGraph_adj, h1, h2]; simp [SimpleGraph.pathGraph_adj, h1, h2]]
  simp_rw [hdisj, Finset.sum_add_distrib]
  congr 1
  · by_cases h : i.1 + 1 < n
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        Finset.sum_eq_single ⟨i.1 + 1, h⟩
          (fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq.symm) hj)
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp
    · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ j.isLt) h
  · by_cases h : 0 < i.1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        Finset.sum_eq_single ⟨i.1 - 1, by omega⟩
          (fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext (by dsimp; omega)) hj)
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [show i.1 - 1 + 1 = i.1 by omega]
    · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) h

private lemma pathGraph_lapMatrix_add_two_submatrix_rev (m k : ℕ) (hk : k ≤ m + 1) :
    ((pathGraph (m + 2)).lapMatrix ℝ + (2 : ℝ) • 1).submatrix
        (fun i : Fin k ↦ (⟨m + 1 - i.1, by omega⟩ : Fin (m + 2)))
        (fun i : Fin k ↦ (⟨m + 1 - i.1, by omega⟩ : Fin (m + 2))) =
      tridiagMatrix k 3 4 := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, lapMatrix_apply_real, tridiagMatrix_apply]
  have hi : i.1 < k := i.isLt; have hj : j.1 < k := j.isLt
  have heq : (⟨m + 1 - i.1, by omega⟩ : Fin (m + 2)) = ⟨m + 1 - j.1, by omega⟩ ↔ i = j := by
    simp only [Fin.ext_iff]; omega
  by_cases hij : i = j
  · subst hij; have hgt : 0 < m + 1 - i.1 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), pathGraph_degree_real]
    simp only [hgt, ↓reduceIte]
    by_cases hi0 : i.1 = 0
    · simp [hi0]; norm_num
    · have hlt : m + 1 - i.1 + 1 < m + 2 := by omega
      simp [hi0, hlt]; norm_num
  · simp only [hij, ↓reduceIte, heq, mul_zero, add_zero, SimpleGraph.pathGraph_adj]
    have hadj : (m + 1 - i.1 + 1 = m + 1 - j.1 ∨ m + 1 - j.1 + 1 = m + 1 - i.1) ↔
        (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
    simp [hadj]

/-- Determinant of `L(P_n) + 2 I_n` for `n ≥ 1`: `det (L(P_n) + 2 I_n) = 2 * s_n`. -/
theorem det_lapMatrix_pathGraph_add_two_one {n : ℕ} (hn : 1 ≤ n) :
    ((pathGraph n).lapMatrix ℝ + (2 : ℝ) • 1).det = 2 * (seqS n : ℝ) := by
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · rw [Matrix.det_unique ((pathGraph 1).lapMatrix ℝ + (2 : ℝ) • 1)]; simp [lapMatrix_apply_real]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    let A : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ := (pathGraph (r + 2)).lapMatrix ℝ + (2 : ℝ) • 1
    have hzero : ∀ i j : Fin (r + 2), 2 ≤ i.1 + j.1 → i = 0 ∨ j = 0 → A i j = 0 := by
      intro i j hij h0
      have hne : i ≠ j := by rintro rfl; rcases h0 with rfl | rfl <;> simp at hij
      have hnadj : ¬ (pathGraph (r + 2)).Adj i j := by
        rw [SimpleGraph.pathGraph_adj]; rcases h0 with rfl | rfl <;> simp at hij ⊢ <;> omega
      simp [A, lapMatrix_apply_real, hne, hnadj]
    have hdet := det_succ_two_band A
      (fun j hj ↦ hzero 0 j (by simpa using hj) (.inl rfl))
      (fun i hi ↦ hzero i 0 (by simpa using hi) (.inr rfl))
    have hA00 : A 0 0 = 3 := by
      simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        smul_eq_mul, mul_one, lapMatrix_apply_real, pathGraph_degree_real]; norm_num
    have h01 : (0 : Fin (r + 2)) ≠ 1 := Fin.ne_of_lt Nat.zero_lt_one
    have hA01 : A 0 1 = -1 := by simp [A, lapMatrix_apply_real, SimpleGraph.pathGraph_adj, h01]
    have hA10 : A 1 0 = -1 := by
      simp [A, lapMatrix_apply_real, SimpleGraph.pathGraph_adj, h01.symm]
    have hm1 : (A.submatrix Fin.succ Fin.succ).submatrix Fin.revPerm Fin.revPerm =
        tridiagMatrix (r + 1) 3 4 := by
      rw [Matrix.submatrix_submatrix, show Fin.succ ∘ (Fin.revPerm : Fin (r + 1) ≃ _) =
        (fun i ↦ ⟨r + 1 - i.1, by omega⟩) from funext fun i ↦ Fin.ext (by
          have := i.isLt; simp [Fin.rev]; omega)]
      exact pathGraph_lapMatrix_add_two_submatrix_rev r (r + 1) le_rfl
    have hd1 : (A.submatrix Fin.succ Fin.succ).det = (seqA (r + 2) : ℝ) := by
      rw [← Matrix.det_submatrix_equiv_self Fin.revPerm, hm1, det_tridiagThreeFour (by omega)]
    have hd2 : (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det =
        (seqA (r + 1) : ℝ) := by
      cases r with
      | zero => rw [Matrix.det_isEmpty, seqA_one, Int.cast_one]
      | succ r' =>
        have hm2 : (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).submatrix
            Fin.revPerm Fin.revPerm = tridiagMatrix (r' + 1) 3 4 := by
          rw [Matrix.submatrix_submatrix, show (Fin.succ ∘ Fin.succ) ∘
            (Fin.revPerm : Fin (r' + 1) ≃ _) = (fun i ↦ ⟨r' + 2 - i.1, by omega⟩) from
            funext fun i ↦ Fin.ext (by have := i.isLt; simp [Fin.rev]; omega)]
          exact pathGraph_lapMatrix_add_two_submatrix_rev (r' + 1) (r' + 1) (Nat.le_succ _)
        rw [← Matrix.det_submatrix_equiv_self Fin.revPerm, hm2, det_tridiagThreeFour (by omega)]
    rw [hdet, hA00, hA01, hA10, hd1, hd2]
    have hrec := seqA_add_two (r + 1); have h2s := two_mul_seqS_eq_sub (r + 2)
    exact_mod_cast (by linarith :
      3 * seqA (r + 2) - (-1) * (-1) * seqA (r + 1) = 2 * seqS (r + 2))

end Tridiagonal

/-! ### 3. Spanning Trees of `L_n` and `L_n / f_i` -/

section LadderSpanningTrees

/-- Real spanning-tree count of `ladderMultigraph n`: `s(L_n) = s_n` for all `n : ℕ`. -/
theorem ladder_spanningTreeCount_real (n : ℕ) :
    ((ladderMultigraph n).spanningTreeCount : ℝ) = (seqS n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnc : ¬ (ladderMultigraph 0).Connected := fun h ↦ by
      obtain ⟨v, _⟩ := h.nonempty; exact Fin.elim0 v.1
    rw [ladderMultigraph_def] at hnc ⊢
    rw [Graph.spanningTreeCount_def, Graph.spanningTreeSets_eq_empty_of_not_connected hnc,
      Set.ncard_empty, Nat.cast_zero, seqS_zero, Int.cast_zero]
  · rw [ladderSpanningTreeCount_eq_simple]
    have hmul := prodBool_spanningTreeCount_eq_mul_det hn (pathGraph n) (ladderSimpleGraph n)
      (fun u v ↦ ladderSimpleGraph_adj n u v)
    rw [SimpleGraph.spanningTreeCount_pathGraph hn, Nat.cast_one, one_mul,
      det_lapMatrix_pathGraph_add_two_one hn] at hmul
    linarith

/-- Spanning-tree count of `ladderMultigraph n`: `s(L_n) = s_n.toNat` for all `n : ℕ`. -/
theorem ladder_spanningTreeCount (n : ℕ) :
    (ladderMultigraph n).spanningTreeCount = (seqS n).toNat := by
  have hr : ((ladderMultigraph n).spanningTreeCount : ℤ) = seqS n := by
    exact_mod_cast ladder_spanningTreeCount_real n
  have hnn : 0 ≤ seqS n := seqS_nonneg n
  omega

/-- Spanning-tree count of `ladderSimpleGraph n`: `s(ladderSimpleGraph n) = s_n.toNat`. -/
theorem ladderSimple_spanningTreeCount (n : ℕ) :
    (ladderSimpleGraph n).spanningTreeCount = (seqS n).toNat := by
  rw [← ladderSpanningTreeCount_eq_simple, ladder_spanningTreeCount]

/-- Spanning-tree count of the box product `P_n □ P_2`: `s(P_n □ P_2) = s_n.toNat`. -/
theorem boxProd_pathGraph_two_spanningTreeCount (n : ℕ) :
    ((pathGraph n).boxProd (pathGraph 2)).spanningTreeCount = (seqS n).toNat := by
  rw [← (ladderSimpleIsoBoxProd n).spanningTreeCount_eq, ladderSimple_spanningTreeCount]

private def ladderContractBlock (m : ℕ) : Matrix (Fin m × Bool) (Fin m × Bool) ℝ :=
  (ladderSimpleGraph m).lapMatrix ℝ +
    Matrix.of fun p q : Fin m × Bool ↦ if p = q ∧ p.1.1 + 1 = m then 1 else 0

private lemma det_ladderContractBlock (m : ℕ) :
    (ladderContractBlock m).det = (seqA (m + 1) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Matrix.det_isEmpty, zero_add, seqA_one, Int.cast_one]
  · let E₀ : Matrix (Fin m × Bool) (Fin m × Bool) ℝ :=
      Matrix.of fun p q ↦ if p = q ∧ p.1.1 + 1 = m then 1 else 0
    let E₁ : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j ↦ if i = j ∧ i.1 + 1 = m then 1 else 0
    have hE : boolSumDiffMatrix m * E₀ * (boolSumDiffMatrix m)ᵀ =
        Matrix.fromBlocks ((2 : ℝ) • E₁) 0 0 ((2 : ℝ) • E₁) := by
      ext r₁ r₂; rcases r₁ with i | i <;> rcases r₂ with j | j <;> by_cases hij : i = j <;>
        simp [boolSumDiff_conj_apply_inl_inl, boolSumDiff_conj_apply_inl_inr,
          boolSumDiff_conj_apply_inr_inl, boolSumDiff_conj_apply_inr_inr, E₀, E₁, hij]
      · split_ifs <;> ring
      · split_ifs <;> ring
    have hconj : boolSumDiffMatrix m * ladderContractBlock m * (boolSumDiffMatrix m)ᵀ =
        Matrix.fromBlocks ((2 : ℝ) • ((pathGraph m).lapMatrix ℝ + E₁)) 0 0
          ((2 : ℝ) • ((pathGraph m).lapMatrix ℝ + (2 : ℝ) • 1 + E₁)) := by
      change boolSumDiffMatrix m * ((ladderSimpleGraph m).lapMatrix ℝ + E₀) *
          (boolSumDiffMatrix m)ᵀ = _
      rw [Matrix.mul_add, Matrix.add_mul,
        boolSumDiff_conj_prodBool_lapMatrix m (pathGraph m) (ladderSimpleGraph m)
          (fun u v ↦ ladderSimpleGraph_adj m u v), hE, Matrix.fromBlocks_add]
      congr 1 <;> [simp [smul_add]; simp; simp; simp [smul_add, add_assoc]]
    have hdiag : ∀ i : Fin m,
        ((pathGraph m).degree i : ℝ) + (if i.1 + 1 = m then (1 : ℝ) else 0) =
          1 + if 0 < i.1 then (1 : ℝ) else 0 := fun i ↦ by
      rw [pathGraph_degree_real]; have := i.isLt
      by_cases h1 : i.1 + 1 < m <;> simp [h1, show i.1 + 1 = m ↔ ¬ i.1 + 1 < m by omega]; ring
    have hm1 : (pathGraph m).lapMatrix ℝ + E₁ = tridiagMatrix m 1 2 := by
      ext i j; simp only [Matrix.add_apply, lapMatrix_apply_real, E₁, Matrix.of_apply,
        tridiagMatrix_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, true_and]; rw [hdiag i]
        by_cases hi0 : i.1 = 0
        · simp [hi0]
        · simp [hi0, Nat.pos_of_ne_zero hi0]; norm_num
      · simp [hij, SimpleGraph.pathGraph_adj]
    have hm2 : (pathGraph m).lapMatrix ℝ + (2 : ℝ) • 1 + E₁ = tridiagMatrix m 3 4 := by
      rw [add_right_comm, hm1]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        tridiagMatrix_apply]
      by_cases hij : i = j <;> simp [hij]
      split_ifs <;> norm_num
    have hdet := congrArg Matrix.det hconj
    rw [det_boolSumDiff_conj, hm1, hm2, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
      Matrix.det_smul, Fintype.card_fin, det_tridiagOneTwo hm, det_tridiagThreeFour hm,
      mul_one] at hdet
    have hpow : (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (seqA (m + 1) : ℝ)) =
        (2 : ℝ) ^ (2 * m) * (seqA (m + 1) : ℝ) := by rw [← mul_assoc, ← pow_add, two_mul]
    rw [hpow] at hdet
    exact mul_left_cancel₀ (pow_ne_zero (2 * m) (by norm_num)) hdet

private lemma ladder_contractProj_eq_iff {n : ℕ} (i : Fin n) (x y : LadderVertex n) :
    (ladderMultigraph n).contractProj {Sum.inl i} x =
        (ladderMultigraph n).contractProj {Sum.inl i} y ↔ x = y ∨ (x.1 = i ∧ y.1 = i) := by
  let G := ladderMultigraph n
  have hG_eq : G = toMultigraph ladderTgt ladderSrc := ladderMultigraph_def n
  have hxV : x ∈ V(G) := by rw [hG_eq, toMultigraph_vertexSet]; exact Set.mem_univ x
  rw [G.contractProj_eq_iff_reachable_restrict hxV]
  constructor
  · intro hr; clear hxV; obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
    induction p with
    | nil => exact .inl rfl
    | @cons a b _ e he _ ih =>
      obtain ⟨he_mem, hlink⟩ := he; rw [Set.mem_singleton_iff] at he_mem; subst he_mem
      rw [hG_eq, toMultigraph_isLink] at hlink
      have hab : a.1 = i ∧ b.1 = i := by
        rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [ladderTgt_inl] at h1; rw [ladderSrc_inl] at h2
          exact ⟨congrArg Prod.fst h1.symm, congrArg Prod.fst h2.symm⟩
        · rw [ladderTgt_inl] at h1; rw [ladderSrc_inl] at h2
          exact ⟨congrArg Prod.fst h2.symm, congrArg Prod.fst h1.symm⟩
      rcases ih with rfl | ⟨_, hc⟩
      · exact .inr hab
      · exact .inr ⟨hab.1, hc⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · exact Graph.Reachable.refl hxV
    · rcases x with ⟨xi, xb⟩; rcases y with ⟨yi, yb⟩; dsimp only at hx hy
      have hlink_tf : (G.restrict {Sum.inl i}).IsLink (.inl i) (i, true) (i, false) :=
        ⟨Set.mem_singleton _, by
          rw [hG_eq, toMultigraph_isLink]; exact .inr ⟨ladderTgt_inl _, ladderSrc_inl _⟩⟩
      rw [hx, hy]; cases xb <;> cases yb
      · exact Graph.Reachable.refl hlink_tf.right_mem
      · exact Graph.IsLink.reachable hlink_tf.symm
      · exact Graph.IsLink.reachable hlink_tf
      · exact Graph.Reachable.refl hlink_tf.left_mem

private lemma ladder_contract_weightedLaplacian_eq {n : ℕ} (i : Fin n)
    {x y : LadderVertex n} (hx : x.1 ≠ i) (hy : y.1 ≠ i) :
    let G := ladderMultigraph n
    let Gc := G.contractEdges {Sum.inl i}
    Gc.weightedLaplacian (fun _ ↦ (1 : ℝ))
        ⟨G.contractProj {Sum.inl i} x, Graph.contractProj_mem_vertexSet (by
          rw [show G = toMultigraph (ladderTgt (n := n)) (ladderSrc (n := n)) from
            ladderMultigraph_def n, toMultigraph_vertexSet]; exact Set.mem_univ x)⟩
        ⟨G.contractProj {Sum.inl i} y, Graph.contractProj_mem_vertexSet (by
          rw [show G = toMultigraph (ladderTgt (n := n)) (ladderSrc (n := n)) from
            ladderMultigraph_def n, toMultigraph_vertexSet]; exact Set.mem_univ y)⟩ =
      (ladderSimpleGraph n).lapMatrix ℝ x y := by
  classical
  intro G Gc
  have hG_eq : G = toMultigraph (ladderTgt (n := n)) (ladderSrc (n := n)) := ladderMultigraph_def n
  have hxV : x ∈ V(G) := by rw [hG_eq, toMultigraph_vertexSet]; exact Set.mem_univ x
  have hyV : y ∈ V(G) := by rw [hG_eq, toMultigraph_vertexSet]; exact Set.mem_univ y
  have hproj : ∀ {a : LadderVertex n}, a.1 ≠ i →
      ∀ b, G.contractProj {Sum.inl i} b = G.contractProj {Sum.inl i} a ↔ b = a := fun ha b ↦ by
    rw [ladder_contractProj_eq_iff]; exact ⟨fun h ↦ h.elim id fun ⟨_, h2⟩ ↦ (ha h2).elim, Or.inl⟩
  have hne_i : ∀ e (b : LadderVertex n), G.IsLink e x b → e ≠ Sum.inl i := fun e b hlink he ↦ by
    subst he; rw [hG_eq, toMultigraph_isLink] at hlink
    rcases hlink with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [ladderTgt_inl] at h1; exact hx (congrArg Prod.fst h1.symm)
    · rw [ladderSrc_inl] at h2; exact hx (congrArg Prod.fst h2.symm)
  have hisLink : ∀ (e : LadderEdge n) {a b : LadderVertex n}, a.1 ≠ i → b.1 ≠ i →
      (Gc.IsLink e (G.contractProj {Sum.inl i} a) (G.contractProj {Sum.inl i} b) ↔
        e ≠ Sum.inl i ∧ G.IsLink e a b) := fun e {a b} ha hb ↦
    ⟨fun hlink ↦ by
      obtain ⟨a', b', hab, he, ha', hb'⟩ := (G.contractEdges_isLink {Sum.inl i} e _ _).mp hlink
      rw [hproj ha] at ha'; rw [hproj hb] at hb'; subst ha' hb'; exact ⟨he, hab⟩,
     fun ⟨he, hab⟩ ↦ (G.contractEdges_isLink {Sum.inl i} e _ _).mpr ⟨a, b, hab, he, rfl, rfl⟩⟩
  rw [← ladderQ_mul_transpose_eq_lapMatrix n, ladderQ_def,
    ← toMultigraph_weightedLaplacian_eq_incidence_mul_transpose
      (ladderTgt (n := n)) (ladderSrc (n := n)) x y]
  by_cases hxy : x = y
  · subst hxy
    rw [Graph.weightedLaplacian_apply_self, Graph.weightedLaplacian_apply_self]
    dsimp only
    rw [show E(Gc) = Set.univ \ {Sum.inl i} from by
        change E(G.contractEdges {Sum.inl i}) = _
        rw [Graph.edgeSet_contractEdges, hG_eq, toMultigraph_edgeSet],
      toMultigraph_edgeSet]
    refine finsum_congr fun e ↦ ?_
    by_cases he : e = Sum.inl i
    · subst he
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, not_true_eq_false,
        and_false, finsum_false, finsum_true]
      symm
      exact ite_eq_right_iff.mpr fun ⟨b, _, hlink⟩ ↦
        (hne_i (.inl i) b (by rw [hG_eq]; exact hlink) rfl).elim
    · simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, he, not_false_eq_true,
        and_true, finsum_true]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨q, hqx, hlink⟩
        obtain ⟨a, b, hab, _, ha, hb⟩ := (G.contractEdges_isLink {Sum.inl i} e _ _).mp hlink
        rw [hproj hx] at ha; subst ha
        exact ⟨b, fun hbx ↦ hqx (hb.symm.trans (by rw [hbx])), by rw [← hG_eq]; exact hab⟩
      · rintro ⟨b, hbx, hab⟩
        exact ⟨G.contractProj {Sum.inl i} b, fun hq ↦ hbx ((hproj hx b).mp hq),
          (G.contractEdges_isLink {Sum.inl i} e _ _).mpr
            ⟨x, b, by rw [hG_eq]; exact hab, he, rfl, rfl⟩⟩
  · have huv : (⟨G.contractProj {Sum.inl i} x, Graph.contractProj_mem_vertexSet hxV⟩ :
          V(Gc)) ≠ ⟨G.contractProj {Sum.inl i} y, Graph.contractProj_mem_vertexSet hyV⟩ :=
      fun h ↦ hxy ((hproj hy x).mp (Subtype.mk.inj h))
    have hxy' : (⟨x, Set.mem_univ x⟩ :
          V(toMultigraph (ladderTgt (n := n)) (ladderSrc (n := n)))) ≠ ⟨y, Set.mem_univ y⟩ :=
      fun h ↦ hxy (Subtype.mk.inj h)
    rw [Graph.weightedLaplacian_apply_of_ne Gc _ huv, Graph.weightedLaplacian_apply_of_ne
        (toMultigraph (ladderTgt (n := n)) (ladderSrc (n := n))) _ hxy']
    dsimp only
    rw [show E(Gc) = Set.univ \ {Sum.inl i} from by
        change E(G.contractEdges {Sum.inl i}) = _
        rw [Graph.edgeSet_contractEdges, hG_eq, toMultigraph_edgeSet],
      toMultigraph_edgeSet]
    congr 1; refine finsum_congr fun e ↦ ?_
    by_cases he : e = Sum.inl i
    · subst he
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, not_true_eq_false,
        and_false, finsum_false, finsum_true]
      symm
      exact ite_eq_right_iff.mpr fun hlink ↦
        (hne_i (.inl i) y (by rw [hG_eq]; exact hlink) rfl).elim
    · simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, he, not_false_eq_true,
        and_true, finsum_true]
      exact if_congr (by rw [hisLink e hx hy, hG_eq]; simp [he]) rfl rfl

private lemma lapMatrix_submatrix_eq_ladderContractBlock {n m : ℕ} (g : Fin m → Fin n)
    (hginj : Function.Injective g)
    (hgadj : ∀ a b, (pathGraph n).Adj (g a) (g b) ↔ (pathGraph m).Adj a b)
    (hgdeg : ∀ j : Fin m, ((pathGraph n).degree (g j) : ℝ) =
      ((pathGraph m).degree j : ℝ) + if j.1 + 1 = m then (1 : ℝ) else 0)
    (p q : Fin m × Bool) :
    (ladderSimpleGraph n).lapMatrix ℝ (g p.1, p.2) (g q.1, q.2) = ladderContractBlock m p q := by
  rcases p with ⟨j₁, b₁⟩; rcases q with ⟨j₂, b₂⟩
  simp only [ladderContractBlock, Matrix.add_apply, Matrix.of_apply, lapMatrix_apply_real,
    prodBool_degree_real (pathGraph n) (ladderSimpleGraph n) (ladderSimpleGraph_adj n),
    prodBool_degree_real (pathGraph m) (ladderSimpleGraph m) (ladderSimpleGraph_adj m)]
  by_cases h12 : (j₁, b₁) = (j₂, b₂)
  · rcases h12 with ⟨rfl, rfl⟩; simp only [↓reduceIte, true_and, hgdeg]; ring
  · have hne : (g j₁, b₁) ≠ (g j₂, b₂) := fun h ↦
      h12 (Prod.ext (hginj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    have hadj : (ladderSimpleGraph n).Adj (g j₁, b₁) (g j₂, b₂) ↔
        (ladderSimpleGraph m).Adj (j₁, b₁) (j₂, b₂) := by
      simp [ladderSimpleGraph_adj, hgadj, hginj.eq_iff]
    simp only [h12, hne, ↓reduceIte, hadj, false_and, add_zero]

/-- Real spanning-tree count of `L_n` after contracting spoke `f_i`:
`s(L_n / f_i) = a_{i + 1} * a_{n - i}` (for `0 ≤ i < n`). -/
theorem ladder_contract_spoke_spanningTreeCount_real {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (((ladderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℝ) =
      (seqA (i.1 + 1) : ℝ) * (seqA (n - i.1) : ℝ) := by
  classical
  let G := ladderMultigraph n
  let Gc := G.contractEdges {Sum.inl i}
  have hG_eq : G = toMultigraph (ladderTgt (n := n)) (ladderSrc (n := n)) := ladderMultigraph_def n
  have hV_mem : ∀ x : LadderVertex n, x ∈ V(G) := fun x ↦ by
    rw [hG_eq, toMultigraph_vertexSet]; exact Set.mem_univ x
  have : Finite V(Gc) := by
    rw [Graph.vertexSet_contractEdges]; exact ((Set.toFinite V(G)).image _).to_subtype
  have : Finite E(Gc) := by
    rw [Graph.edgeSet_contractEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype
  let _ : Fintype V(Gc) := Fintype.ofFinite _
  let w : V(Gc) := ⟨G.contractProj {Sum.inl i} (i, true),
    Graph.contractProj_mem_vertexSet (hV_mem (i, true))⟩
  have hw_iff : ∀ x : LadderVertex n, G.contractProj {Sum.inl i} x = w.1 ↔ x.1 = i := fun x ↦ by
    rw [ladder_contractProj_eq_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ congrArg Prod.fst h1) And.left, fun hx ↦ .inr ⟨hx, rfl⟩⟩
  let g₁ : Fin i.1 → Fin n := fun j ↦ ⟨j.1, by omega⟩
  let g₂ : Fin (n - 1 - i.1) → Fin n := fun j ↦ ⟨n - 1 - j.1, by omega⟩
  let fVert : (Fin i.1 × Bool) ⊕ (Fin (n - 1 - i.1) × Bool) → LadderVertex n
    | .inl (j, b) => (g₁ j, b)
    | .inr (j, b) => (g₂ j, b)
  have hfVert_ne : ∀ p, (fVert p).1 ≠ i := fun p ↦ by
    rcases p with ⟨j, b⟩ | ⟨j, b⟩ <;> simp [fVert, g₁, g₂, Fin.ext_iff] <;> omega
  have hfVert_inj : Function.Injective fVert := fun p q h ↦ by
    rcases p with ⟨j₁, b₁⟩ | ⟨j₁, b₁⟩ <;> rcases q with ⟨j₂, b₂⟩ | ⟨j₂, b₂⟩ <;>
      simp only [fVert, g₁, g₂, Prod.mk.injEq, Fin.ext_iff] at h
    · exact congrArg Sum.inl (Prod.ext (Fin.ext h.1) h.2)
    · have := j₁.isLt; have := j₂.isLt; have := i.isLt; omega
    · have := j₁.isLt; have := j₂.isLt; have := i.isLt; omega
    · have := j₁.isLt; have := j₂.isLt; have := i.isLt
      exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp at h ⊢; omega)) h.2)
  let eVert : (Fin i.1 × Bool) ⊕ (Fin (n - 1 - i.1) × Bool) ≃ {z : V(Gc) // z ≠ w} :=
    Equiv.ofBijective
      (fun p ↦ ⟨⟨G.contractProj {Sum.inl i} (fVert p),
        Graph.contractProj_mem_vertexSet (hV_mem (fVert p))⟩,
        fun h ↦ hfVert_ne p ((hw_iff _).mp (congrArg Subtype.val h))⟩)
      ⟨fun p q h ↦ by
        have h' := (ladder_contractProj_eq_iff i (fVert p) (fVert q)).mp
          (congrArg (fun z : {z : V(Gc) // z ≠ w} ↦ z.1.1) h)
        exact hfVert_inj (h'.elim id fun ⟨hx, _⟩ ↦ (hfVert_ne p hx).elim),
       fun z ↦ by
        obtain ⟨x, _, hx⟩ := (by simpa [Gc] using z.1.2 :
          ∃ x ∈ V(G), G.contractProj {Sum.inl i} x = z.1.1)
        have hxi : x.1 ≠ i := fun h ↦ z.2 (Subtype.ext (hx.symm.trans ((hw_iff x).mpr h)))
        rcases lt_trichotomy x.1.1 i.1 with hlt | heq | hgt
        · refine ⟨.inl (⟨x.1.1, hlt⟩, x.2), Subtype.ext (Subtype.ext ?_)⟩
          simpa [fVert, g₁] using hx
        · exact (hxi (Fin.ext heq)).elim
        · refine ⟨.inr (⟨n - 1 - x.1.1, by omega⟩, x.2), Subtype.ext (Subtype.ext ?_)⟩
          have hfx : fVert (.inr (⟨n - 1 - x.1.1, by omega⟩, x.2)) = x := by
            ext <;> simp [fVert, g₂]; omega
          dsimp only; rw [hfx, hx]⟩
  have hzero_off : ∀ {a b : LadderVertex n}, a.1 ≠ b.1 → ¬ (pathGraph n).Adj a.1 b.1 →
      (ladderSimpleGraph n).lapMatrix ℝ a b = 0 := fun {a b} hab hnadj ↦ by
    have hne : a ≠ b := fun h ↦ hab (congrArg Prod.fst h)
    simp [lapMatrix_apply_real, hne, hab, hnadj, ladderSimpleGraph_adj]
  have hmat : (Gc.reducedLaplacian (fun _ ↦ (1 : ℝ)) w).submatrix eVert eVert =
      Matrix.fromBlocks (ladderContractBlock i.1) 0 0 (ladderContractBlock (n - 1 - i.1)) := by
    ext p q; simp only [Matrix.submatrix_apply, Graph.reducedLaplacian_apply]
    change Gc.weightedLaplacian (fun _ ↦ (1 : ℝ))
      ⟨G.contractProj {Sum.inl i} (fVert p), Graph.contractProj_mem_vertexSet (hV_mem _)⟩
      ⟨G.contractProj {Sum.inl i} (fVert q), Graph.contractProj_mem_vertexSet (hV_mem _)⟩ = _
    rw [ladder_contract_weightedLaplacian_eq i (hfVert_ne p) (hfVert_ne q)]
    rcases p with p | p <;> rcases q with q | q
    · exact lapMatrix_submatrix_eq_ladderContractBlock g₁
        (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun _ _ ↦ by simp [g₁, SimpleGraph.pathGraph_adj])
        (fun j ↦ by
          simp only [pathGraph_degree_real, g₁]; have := j.isLt; have := i.isLt
          by_cases h1 : j.1 + 1 < i.1 <;> simp [h1, show j.1 + 1 < n by omega,
            show j.1 + 1 = i.1 ↔ ¬ j.1 + 1 < i.1 by omega, add_comm]) p q
    · apply hzero_off <;> have := p.1.isLt <;> have := q.1.isLt <;> have := i.isLt <;>
        simp [fVert, g₁, g₂, Fin.ext_iff, SimpleGraph.pathGraph_adj] <;> omega
    · apply hzero_off <;> have := p.1.isLt <;> have := q.1.isLt <;> have := i.isLt <;>
        simp [fVert, g₁, g₂, Fin.ext_iff, SimpleGraph.pathGraph_adj] <;> omega
    · exact lapMatrix_submatrix_eq_ladderContractBlock g₂
        (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
        (fun _ _ ↦ by simp [g₂, SimpleGraph.pathGraph_adj]; omega)
        (fun j ↦ by
          simp only [pathGraph_degree_real, g₂]; have := j.isLt; have := i.isLt
          have hpos : 0 < n - 1 - j.1 := by omega
          have hlt : n - 1 - j.1 + 1 < n ↔ 0 < j.1 := by omega
          by_cases h1 : j.1 + 1 < n - 1 - i.1 <;> simp [hpos, hlt, h1,
            show j.1 + 1 = n - 1 - i.1 ↔ ¬ j.1 + 1 < n - 1 - i.1 by omega]; ring) p q
  rw [← Graph.det_reducedLaplacian_one (R := ℝ) Gc w,
    ← Matrix.det_submatrix_equiv_self eVert (Gc.reducedLaplacian (fun _ ↦ (1 : ℝ)) w),
    hmat, Matrix.det_fromBlocks_zero₁₂, det_ladderContractBlock, det_ladderContractBlock,
    show n - 1 - i.1 + 1 = n - i.1 by omega]

/-- Spoke-contraction spanning-tree count of `L_n`:
`s(L_n / f_i) = (a_{i + 1} * a_{n - i}).toNat` for `n ≥ 1` and `i : Fin n`. -/
theorem ladder_contract_spoke_spanningTreeCount {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ((ladderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount =
      (seqA (i.1 + 1) * seqA (n - i.1)).toNat := by
  have hr : (((ladderMultigraph n).contractEdges {Sum.inl i}).spanningTreeCount : ℤ) =
      seqA (i.1 + 1) * seqA (n - i.1) := by
    exact_mod_cast ladder_contract_spoke_spanningTreeCount_real hn i
  have hnn : 0 ≤ seqA (i.1 + 1) * seqA (n - i.1) :=
    mul_nonneg (seqA_pos _).le (seqA_pos _).le
  omega

end LadderSpanningTrees

end Papers.arxiv_2306_10497
