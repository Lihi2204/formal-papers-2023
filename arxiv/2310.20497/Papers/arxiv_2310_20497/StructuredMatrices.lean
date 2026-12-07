module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocco Mora, "On the matrix code of
   quadratic relationships for a Goppa code", arXiv:2310.20497 (v2),
   https://arxiv.org/abs/2310.20497. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20497.CanonicalBasis

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 4 Structured Matrices (Types 1–4) in the Code of Quadratic Relationships

This module formalizes the block-rank machinery and the first four families of sparse low-rank
structured relationship matrices (Types 1, 2, 3, and 4) in $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$
with respect to the canonical monomial-Frobenius family $\mathcal{A}$ (`canonicalBasisWord`) from
`arXiv:2310.20497v2`, together with their exact block shapes, matrix ranks, minimum degree bounds,
and linear dependency relations under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20497.rank_eq_rank_matrixBlock_of_single`,
  `Papers.arxiv_2310_20497.rank_eq_add_rank_matrixBlock_of_offDiag_pair`,
  `Papers.arxiv_2310_20497.rank_eq_two_mul_rank_matrixBlock_of_offDiag_pair`: block-support rank
  reductions for single-block matrices and symmetric off-diagonal block pairs.
* `Papers.arxiv_2310_20497.relMatrix_mem_quadraticRelMatrixCode_of_sum_eq_sq`: characteristic-$2$
  criterion placing `relMatrix E c` in $\mathscr{C}_{\mathrm{mat}}(\mathcal{V})$ when $c$ has zero
  diagonal and evaluates to a codeword square.
* `Papers.arxiv_2310_20497.type1RelVec`, `Papers.arxiv_2310_20497.type1Matrix`,
  `Papers.arxiv_2310_20497.type1Matrix_mem_quadraticRelMatrixCode`,
  `Papers.arxiv_2310_20497.type1Matrix_rank_char_two`,
  `Papers.arxiv_2310_20497.type1Matrix_rank_char_ne_two`: Type 1 matrices from $a + b = 2c$
  ($a < c < b$), membership in $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$, and rank $2$ in
  characteristic $2$ vs. rank $3$ in characteristic $\ne 2$.
* `Papers.arxiv_2310_20497.type2RelVec`, `Papers.arxiv_2310_20497.type2Matrix`,
  `Papers.arxiv_2310_20497.type2Matrix_mem_quadraticRelMatrixCode`,
  `Papers.arxiv_2310_20497.type2Matrix_rank`,
  `Papers.arxiv_2310_20497.type2Matrix_eq_sub_type1Matrix`,
  `Papers.arxiv_2310_20497.type2Matrix_linear_dependency`: Type 2 matrices from $a + b = c + d$
  ($a < c < d < b$), rank $4$, decomposition into two Type 1 matrices when $a + b$ is even, and
  pairwise Type 2 linear dependencies.
* `Papers.arxiv_2310_20497.type3RelVec`, `Papers.arxiv_2310_20497.type3Matrix`,
  `Papers.arxiv_2310_20497.type3Matrix_rank`,
  `Papers.arxiv_2310_20497.type3Matrix_mem_quadraticRelMatrixCode`,
  `Papers.arxiv_2310_20497.type1Matrix_eq_type3Matrix_of_charP_two`,
  `Papers.arxiv_2310_20497.type2Matrix_eq_sub_type3Matrix`: Type 3 rank-$2$ matrices for binary
  square-free Goppa codes and reductions of Type 1 and Type 2 matrices in characteristic $2$.
* `Papers.arxiv_2310_20497.type4RelVec`, `Papers.arxiv_2310_20497.type4Matrix`,
  `Papers.arxiv_2310_20497.type4Matrix_rank`,
  `Papers.arxiv_2310_20497.type4Matrix_mem_quadraticRelMatrixCode`,
  `Papers.arxiv_2310_20497.type4Matrix_mem_quadraticRelMatrixCode_of_mod`,
  `Papers.arxiv_2310_20497.type4Matrix_linear_dependency`: Type 4 off-diagonal rank-$4$ matrices
  under literal and modular Frobenius-exponent identities, minimum degree $r \ge 3$, and linear
  dependencies.

## Source correspondence

* `main.tex` (`arXiv:2310.20497v2`, Section 4, L609–748):
  block shape (L609–620), Type 1 (L621–642), Type 2 (L644–663), Remark 4.2 (L664–676),
  Type 3 (L678–698), Remark 4.3 (L699–705), Type 4 (L707–740, L747), and Remark 4.4
  (`\label{remark: lindep4}`, L741–746).

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2310_20497

open TauCeti InformationTheory

/-! ### Polar-form pair primitives and block-support rank reductions -/

section BlockRankAndPairs

/-- Canonical representative `(min x y, max x y)` in `UpperTriIndex k` of an unordered index pair
`{x, y}` in `Fin k`. -/
def upperTriPair {k : ℕ} (x y : Fin k) : UpperTriIndex k :=
  ⟨(min x y, max x y), min_le_max⟩

/-- Symmetry of `upperTriPair` in its two arguments. -/
theorem upperTriPair_comm {k : ℕ} (x y : Fin k) :
    upperTriPair x y = upperTriPair y x := by
  ext <;> simp [upperTriPair, min_comm, max_comm]

/-- Off-diagonal unordered pairs never coincide with a diagonal pair `(i, i)`. -/
theorem upperTriPair_ne_diag_of_ne {k : ℕ} {x y : Fin k} (hxy : x ≠ y) (i : Fin k) :
    (⟨(i, i), le_rfl⟩ : UpperTriIndex k) ≠ upperTriPair x y := by
  intro h
  have h1 : i = min x y := congrArg (fun p : UpperTriIndex k ↦ p.1.1) h
  have h2 : i = max x y := congrArg (fun p : UpperTriIndex k ↦ p.1.2) h
  have hmin_max : min x y = max x y := h1.symm.trans h2
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hmin_max
    exact hxy hmin_max
  · rw [min_eq_right hle, max_eq_left hle] at hmin_max
    exact hxy hmin_max.symm

/-- Subtraction linearity of `relMatrix`. -/
theorem relMatrix_sub (E : Type*) [CommRing E] {k : ℕ} (c₁ c₂ : UpperTriIndex k → E) :
    relMatrix E (c₁ - c₂) = relMatrix E c₁ - relMatrix E c₂ := by
  simpa only [relMatrixLinearMap_apply] using (relMatrixLinearMap E k).map_sub c₁ c₂

/-- Finite-sum linearity of `relMatrix`. -/
theorem relMatrix_sum (E : Type*) [CommRing E] {k : ℕ} {α : Type*} (s : Finset α)
    (f : α → UpperTriIndex k → E) :
    relMatrix E (∑ a ∈ s, f a) = ∑ a ∈ s, relMatrix E (f a) := by
  simpa only [relMatrixLinearMap_apply] using map_sum (relMatrixLinearMap E k) f s

/-- Evaluating `quadraticRelEvalMap` on a single pair `Pi.single (upperTriPair x y) α` yields
`α • (v x * v y)`. -/
theorem quadraticRelEvalMap_single_upperTriPair (E : Type*) [CommRing E] {ι : Type*} {k : ℕ}
    (v : Fin k → ι → E) (x y : Fin k) (α : E) :
    quadraticRelEvalMap E v (Pi.single (upperTriPair x y) α) = α • (v x * v y) := by
  rw [quadraticRelEvalMap_apply, Finset.sum_eq_single (upperTriPair x y)]
  · simp only [Pi.single_eq_same, upperTriPair]
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
    · rw [min_eq_right hyx, max_eq_left hyx, mul_comm]
  · intro p _ hp
    simp [Pi.single_eq_of_ne hp]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Entry formula for the polar-form matrix of an off-diagonal pair `x ≠ y`. -/
theorem relMatrix_single_upperTriPair_apply_of_ne (E : Type*) [CommRing E] {k : ℕ}
    {x y : Fin k} (hxy : x ≠ y) (α : E) (r c : Fin k) :
    relMatrix E (Pi.single (upperTriPair x y) α) r c =
      if (r = x ∧ c = y) ∨ (r = y ∧ c = x) then α else 0 := by
  have pair_eq : ∀ {a b : Fin k} (hab : a < b),
      (⟨(a, b), hab.le⟩ : UpperTriIndex k) = upperTriPair x y ↔
        (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    intro a b hab
    simp only [Subtype.ext_iff, Prod.ext_iff, upperTriPair]
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      refine ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2⟩, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd (lt_trans hab hlt) (lt_irrefl _)
    · exact absurd rfl hxy
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2⟩, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (lt_trans hab hgt) (lt_irrefl _)
      · exact ⟨rfl, rfl⟩
  rcases lt_trichotomy r c with hrc | rfl | hcr
  · rw [relMatrix_apply_of_lt E _ hrc]
    by_cases h : (r = x ∧ c = y) ∨ (r = y ∧ c = x)
    · simp only [h, ↓reduceIte, (pair_eq hrc).2 h, Pi.single_eq_same]
    · simp only [h, ↓reduceIte, Pi.single_eq_of_ne (mt (pair_eq hrc).1 h)]
  · rw [relMatrix_apply_diag]
    have hdiag_ne := upperTriPair_ne_diag_of_ne hxy r
    have hfalse : ¬ ((r = x ∧ r = y) ∨ (r = y ∧ r = x)) := by
      rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
      · exact hxy hy
      · exact hxy hx.symm
    simp only [Pi.single_eq_of_ne hdiag_ne, mul_zero, hfalse, ↓reduceIte]
  · rw [relMatrix_apply_of_gt E _ hcr]
    have hiff : ((c = x ∧ r = y) ∨ (c = y ∧ r = x)) ↔
        ((r = x ∧ c = y) ∨ (r = y ∧ c = x)) := by tauto
    by_cases h : (r = x ∧ c = y) ∨ (r = y ∧ c = x)
    · simp only [h, ↓reduceIte, (pair_eq hcr).2 (hiff.2 h), Pi.single_eq_same]
    · simp only [h, ↓reduceIte, Pi.single_eq_of_ne (mt (fun hp ↦ hiff.1 ((pair_eq hcr).1 hp)) h)]

/-- Entry formula for the polar-form matrix of a diagonal pair `(x, x)`. -/
theorem relMatrix_single_upperTriPair_diag_apply (E : Type*) [CommRing E] {k : ℕ}
    (x : Fin k) (α : E) (r c : Fin k) :
    relMatrix E (Pi.single (upperTriPair x x) α) r c =
      if r = x ∧ c = x then 2 * α else 0 := by
  have hxx : upperTriPair x x = ⟨(x, x), le_rfl⟩ := by simp [upperTriPair]
  rw [hxx]
  rcases lt_trichotomy r c with hrc | rfl | hcr
  · have hne : (⟨(r, c), hrc.le⟩ : UpperTriIndex k) ≠ ⟨(x, x), le_rfl⟩ := by
      intro h
      have h1 : r = x := congrArg (fun p : UpperTriIndex k ↦ p.1.1) h
      have h2 : c = x := congrArg (fun p : UpperTriIndex k ↦ p.1.2) h
      exact hrc.ne (h1.trans h2.symm)
    have hfalse : ¬ (r = x ∧ c = x) := fun ⟨hr, hc⟩ ↦ hrc.ne (hr.trans hc.symm)
    simp only [relMatrix_apply_of_lt E _ hrc, Pi.single_eq_of_ne hne, hfalse, ↓reduceIte]
  · rw [relMatrix_apply_diag]
    by_cases hrx : r = x
    · subst hrx; simp
    · have hne : (⟨(r, r), le_rfl⟩ : UpperTriIndex k) ≠ ⟨(x, x), le_rfl⟩ :=
        fun h ↦ hrx (congrArg (fun p : UpperTriIndex k ↦ p.1.1) h)
      rw [Pi.single_eq_of_ne hne, mul_zero]
      simp [hrx]
  · have hne : (⟨(c, r), hcr.le⟩ : UpperTriIndex k) ≠ ⟨(x, x), le_rfl⟩ := by
      intro h
      have h1 : c = x := congrArg (fun p : UpperTriIndex k ↦ p.1.1) h
      have h2 : r = x := congrArg (fun p : UpperTriIndex k ↦ p.1.2) h
      exact hcr.ne (h1.trans h2.symm)
    have hfalse : ¬ (r = x ∧ c = x) := fun ⟨hr, hc⟩ ↦ hcr.ne (hc.trans hr.symm)
    simp only [relMatrix_apply_of_gt E _ hcr, Pi.single_eq_of_ne hne, hfalse, ↓reduceIte]

/-- In characteristic `2`, if `c : UpperTriIndex k → E` vanishes on the diagonal and evaluates via
`quadraticRelEvalMap` to `w * w` for some `w` in the span of `v`, then `relMatrix E c` belongs to
`quadraticRelMatrixCode E v`. -/
theorem relMatrix_mem_quadraticRelMatrixCode_of_sum_eq_sq (E : Type*) [Field E] [CharP E 2]
    {ι : Type*} {k : ℕ} (v : Fin k → ι → E) (c : UpperTriIndex k → E)
    (hdiag : ∀ i : Fin k, c ⟨(i, i), le_rfl⟩ = 0)
    {w : ι → E} (hw : w ∈ Submodule.span E (Set.range v))
    (hsum : quadraticRelEvalMap E v c = w * w) :
    relMatrix E c ∈ quadraticRelMatrixCode E v := by
  have halt : (relMatrix E c).IsAlternating := by
    rw [Matrix.isAlternating_iff]
    refine ⟨?_, relMatrix_diag_eq_zero_of_charP_two E c⟩
    ext i j
    rw [Matrix.neg_apply, CharTwo.neg_eq]
    exact congrFun (congrFun (relMatrix_isSymm E c) i) j
  rw [← ofStrictUpper_coordsOfSkew halt]
  refine ofStrictUpper_mem_quadraticRelMatrixCode_of_sum_eq_sq E v
    (coordsOfSkew (relMatrix E c)) hw ?_
  rw [← hsum, quadraticRelEvalMap_apply]
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun q : UpperTriIndex k ↦ q.1.1 < q.1.2)
    (fun q ↦ c q • (v q.1.1 * v q.1.2))).symm
  have hdiag_sum :
      (∑ q ∈ Finset.univ.filter (fun q : UpperTriIndex k ↦ ¬ q.1.1 < q.1.2),
        c q • (v q.1.1 * v q.1.2)) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have heq : q.1.1 = q.1.2 := le_antisymm q.2 (not_lt.1 (Finset.mem_filter.1 hq).2)
    have hq_eq : q = ⟨(q.1.1, q.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl heq.symm)
    rw [hq_eq, hdiag, zero_smul]
  rw [hsplit, hdiag_sum, add_zero]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2.le⟩)
    (fun p _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun q : UpperTriIndex k ↦ q.1) h))
    (fun q hq ↦ ⟨⟨q.1, (Finset.mem_filter.1 hq).2⟩, Finset.mem_univ _, rfl⟩) ?_
  intro p _
  rw [coordsOfSkew_apply, relMatrix_apply_of_lt E c p.2]

/-- Restricting a matrix over a field to injective row and column index maps containing all nonzero
entries preserves its rank. -/
private theorem rank_eq_rank_submatrix_of_support {E α β ι κ : Type*} [Field E]
    [Fintype β] [Fintype κ] {M : Matrix α β E} {f : ι → α} (hf : Function.Injective f)
    {g : κ → β} (hg : Function.Injective g)
    (hzero : ∀ i j, M i j ≠ 0 → i ∈ Set.range f ∧ j ∈ Set.range g) :
    M.rank = (M.submatrix f g).rank := by
  classical
  let eRow : ι ⊕ {i : α // i ∉ Set.range f} ≃ α :=
    ((Equiv.ofInjective f hf).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range f))
  let eCol : κ ⊕ {j : β // j ∉ Set.range g} ≃ β :=
    ((Equiv.ofInjective g hg).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range g))
  have hsub : M.submatrix eRow eCol =
      Matrix.fromBlocks (M.submatrix f g) 0 0 0 := by
    ext r c
    rcases r with r | ⟨r, hr⟩ <;> rcases c with c | ⟨c, hc⟩
    · simp [eRow, eCol]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, eRow, eCol,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        Equiv.sumCompl_apply_inr]
      by_contra hne
      exact hc (hzero _ _ hne).2
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, eRow, eCol,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        Equiv.sumCompl_apply_inr]
      by_contra hne
      exact hr (hzero _ _ hne).1
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, eRow, eCol,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        Equiv.sumCompl_apply_inr]
      by_contra hne
      exact hr (hzero _ _ hne).1
  rw [← Matrix.rank_submatrix M eRow eCol, hsub, Matrix.rank_fromBlocks_zero, Matrix.rank_zero,
    add_zero]

/-- Exact rank of a matrix whose nonzero entries lie at `k` pairwise row-disjoint and
column-disjoint positions `(f t, g t)`. -/
private theorem rank_eq_of_diag_entries {E : Type*} [Field E] {r k : ℕ}
    {M : Matrix (Fin r) (Fin r) E} {f g : Fin k → Fin r}
    (hf : Function.Injective f) (hg : Function.Injective g) (d : Fin k → E)
    (hd : ∀ t, d t ≠ 0)
    (hsupp : ∀ i j, M i j ≠ 0 → ∃ t : Fin k, i = f t ∧ j = g t)
    (hdiag : ∀ t : Fin k, M (f t) (g t) = d t) :
    M.rank = k := by
  have hrange : ∀ i j, M i j ≠ 0 → i ∈ Set.range f ∧ j ∈ Set.range g := by
    intro i j hne
    obtain ⟨t, rfl, rfl⟩ := hsupp i j hne
    exact ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩
  rw [rank_eq_rank_submatrix_of_support hf hg hrange]
  have hsub : M.submatrix f g = Matrix.diagonal d := by
    ext t₁ t₂
    by_cases ht : t₁ = t₂
    · subst ht
      simp [hdiag t₁]
    · simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ ht]
      by_contra hne
      obtain ⟨t, hft, hgt⟩ := hsupp (f t₁) (g t₂) hne
      exact ht ((hf hft).trans (hg hgt).symm)
  have hdet : (M.submatrix f g).det ≠ 0 := by
    rw [hsub, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun t _ ↦ hd t
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]

/-- If every `r × r` block of `A` outside `(u, l)` vanishes, then `A` has the same rank as
`matrixBlock A u l`. -/
theorem rank_eq_rank_matrixBlock_of_single {E : Type*} [Field E] {m r : ℕ}
    {A : Matrix (Fin (m * r)) (Fin (m * r)) E} (u l : Fin m)
    (hzero : ∀ i j : Fin m, (i, j) ≠ (u, l) → matrixBlock A i j = 0) :
    A.rank = (matrixBlock A u l).rank := by
  have hf : Function.Injective (blockRowIndex u : Fin r → Fin (m * r)) :=
    fun _ _ h ↦ (blockRowIndex_injective h).2
  have hg : Function.Injective (blockRowIndex l : Fin r → Fin (m * r)) :=
    fun _ _ h ↦ (blockRowIndex_injective h).2
  have hsupp : ∀ i j, A i j ≠ 0 →
      i ∈ Set.range (blockRowIndex u) ∧ j ∈ Set.range (blockRowIndex l) := by
    intro i j hne
    obtain ⟨⟨u', b⟩, rfl⟩ := (blockIndexEquiv m r).surjective i
    obtain ⟨⟨l', a⟩, rfl⟩ := (blockIndexEquiv m r).surjective j
    rw [blockIndexEquiv_apply, blockIndexEquiv_apply] at hne ⊢
    by_cases hul : (u', l') = (u, l)
    · injection hul with hu hl
      subst hu hl
      exact ⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩
    · exfalso
      have h0 := congrFun (congrFun (hzero u' l' hul) b) a
      simp only [matrixBlock_apply, Matrix.zero_apply] at h0
      exact hne h0
  have hfg : A.submatrix (blockRowIndex u) (blockRowIndex l) = matrixBlock A u l := by
    ext b a
    simp
  rw [rank_eq_rank_submatrix_of_support hf hg hsupp, hfg]

private def offDiagPairBlockEquiv {m r : ℕ} {u l : Fin m} (hul : u ≠ l) :
    (Fin r ⊕ Fin r) ⊕ ({i : Fin m // i ≠ u ∧ i ≠ l} × Fin r) ≃ Fin (m * r) :=
  { toFun := fun x ↦
      match x with
      | Sum.inl (Sum.inl b) => blockRowIndex u b
      | Sum.inl (Sum.inr b) => blockRowIndex l b
      | Sum.inr (i, b) => blockRowIndex i.1 b
    invFun := fun k ↦
      let p := (blockIndexEquiv m r).symm k
      if hu : p.1 = u then Sum.inl (Sum.inl p.2)
      else if hl : p.1 = l then Sum.inl (Sum.inr p.2)
      else Sum.inr (⟨p.1, hu, hl⟩, p.2)
    left_inv := by
      rintro ((b | b) | ⟨⟨i, hiu, hil⟩, b⟩)
      · simp
      · simp [hul.symm]
      · simp [hiu, hil]
    right_inv := by
      intro k
      obtain ⟨⟨i, b⟩, rfl⟩ := (blockIndexEquiv m r).surjective k
      by_cases hu : i = u
      · subst hu; simp
      · by_cases hl : i = l
        · subst hl; simp [hu]
        · simp [hu, hl] }

/-- If every `r × r` block of `A` outside the off-diagonal pair `{(u, l), (l, u)}` (`u ≠ l`)
vanishes, then `A.rank = (matrixBlock A u l).rank + (matrixBlock A l u).rank`. -/
theorem rank_eq_add_rank_matrixBlock_of_offDiag_pair {E : Type*} [Field E] {m r : ℕ}
    {A : Matrix (Fin (m * r)) (Fin (m * r)) E} {u l : Fin m} (hul : u ≠ l)
    (hzero : ∀ i j : Fin m, (i, j) ≠ (u, l) → (i, j) ≠ (l, u) → matrixBlock A i j = 0) :
    A.rank = (matrixBlock A u l).rank + (matrixBlock A l u).rank := by
  let eRow := offDiagPairBlockEquiv (r := r) hul
  let eCol :=
    ((Equiv.sumComm (Fin r) (Fin r)).sumCongr (Equiv.refl _)).trans
      (offDiagPairBlockEquiv (r := r) hul)
  have hsub : A.submatrix eRow eCol =
      Matrix.fromBlocks (Matrix.fromBlocks (matrixBlock A u l) 0 0 (matrixBlock A l u)) 0 0 0 := by
    ext rIdx cIdx
    rcases rIdx with (b | b) | ⟨⟨i, hiu, hil⟩, b⟩ <;>
      rcases cIdx with (a | a) | ⟨⟨j, hju, hjl⟩, a⟩
    · simp [eRow, eCol, offDiagPairBlockEquiv]
    · have h0 := congrFun (congrFun (hzero u u
        (fun h ↦ hul (Prod.mk.inj h).2) (fun h ↦ hul (Prod.mk.inj h).1)) b) a
      simpa [eRow, eCol, offDiagPairBlockEquiv] using h0
    · have h0 := congrFun (congrFun (hzero u j
        (fun h ↦ hjl (Prod.mk.inj h).2) (fun h ↦ hul (Prod.mk.inj h).1)) b) a
      simpa [eRow, eCol, offDiagPairBlockEquiv] using h0
    · have h0 := congrFun (congrFun (hzero l l
        (fun h ↦ hul (Prod.mk.inj h).1.symm) (fun h ↦ hul (Prod.mk.inj h).2.symm)) b) a
      simpa [eRow, eCol, offDiagPairBlockEquiv] using h0
    · simp [eRow, eCol, offDiagPairBlockEquiv]
    · have h0 := congrFun (congrFun (hzero l j
        (fun h ↦ hul (Prod.mk.inj h).1.symm) (fun h ↦ hju (Prod.mk.inj h).2)) b) a
      simpa [eRow, eCol, offDiagPairBlockEquiv] using h0
    · have h0 := congrFun (congrFun (hzero i l
        (fun h ↦ hiu (Prod.mk.inj h).1) (fun h ↦ hil (Prod.mk.inj h).1)) b) a
      simpa [eRow, eCol, offDiagPairBlockEquiv] using h0
    · have h0 := congrFun (congrFun (hzero i u
        (fun h ↦ hiu (Prod.mk.inj h).1) (fun h ↦ hil (Prod.mk.inj h).1)) b) a
      simpa [eRow, eCol, offDiagPairBlockEquiv] using h0
    · have h0 := congrFun (congrFun (hzero i j
        (fun h ↦ hiu (Prod.mk.inj h).1) (fun h ↦ hil (Prod.mk.inj h).1)) b) a
      simpa [eRow, eCol, offDiagPairBlockEquiv] using h0
  rw [← Matrix.rank_submatrix A eRow eCol, hsub, Matrix.rank_fromBlocks_zero,
    Matrix.rank_fromBlocks_zero, Matrix.rank_zero, add_zero]

/-- For a symmetric `mr × mr` matrix `A` over a field supported in the off-diagonal block pair
`{(u, l), (l, u)}` with `u ≠ l`, `A.rank = 2 * (matrixBlock A u l).rank`. -/
theorem rank_eq_two_mul_rank_matrixBlock_of_offDiag_pair {E : Type*} [Field E] {m r : ℕ}
    {A : Matrix (Fin (m * r)) (Fin (m * r)) E} (hA : A.IsSymm) {u l : Fin m} (hul : u ≠ l)
    (hzero : ∀ i j : Fin m, (i, j) ≠ (u, l) → (i, j) ≠ (l, u) → matrixBlock A i j = 0) :
    A.rank = 2 * (matrixBlock A u l).rank := by
  rw [rank_eq_add_rank_matrixBlock_of_offDiag_pair hul hzero,
    matrixBlock_symm_transpose hA u l, Matrix.rank_transpose, two_mul]

end BlockRankAndPairs

/-! ### Type 1 structured matrices -/

section Type1

/-- Quadratic relationship vector for a **Type 1** identity
$(\mathbf{x}^a \mathbf{y})^{q^l} \star (\mathbf{x}^b \mathbf{y})^{q^l} -
(\mathbf{x}^c \mathbf{y})^{q^l} \star (\mathbf{x}^c \mathbf{y})^{q^l} = 0$. -/
def type1RelVec (E : Type*) [Ring E] {m r : ℕ} (l : Fin m) (a c b : Fin r) :
    UpperTriIndex (m * r) → E :=
  Pi.single (upperTriPair (blockRowIndex l a) (blockRowIndex l b)) 1 -
    Pi.single (upperTriPair (blockRowIndex l c) (blockRowIndex l c)) 1

/-- Defining equation for `type1RelVec`. -/
theorem type1RelVec_def (E : Type*) [Ring E] {m r : ℕ} (l : Fin m) (a c b : Fin r) :
    type1RelVec E l a c b =
      Pi.single (upperTriPair (blockRowIndex l a) (blockRowIndex l b)) 1 -
        Pi.single (upperTriPair (blockRowIndex l c) (blockRowIndex l c)) 1 := (rfl)

/-- Polar-form matrix `type1Matrix E l a c b` associated with `type1RelVec E l a c b`. -/
def type1Matrix (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m) (a c b : Fin r) :
    Matrix (Fin (m * r)) (Fin (m * r)) E :=
  relMatrix E (type1RelVec E l a c b)

/-- Defining equation for `type1Matrix`. -/
theorem type1Matrix_def (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m) (a c b : Fin r) :
    type1Matrix E l a c b = relMatrix E (type1RelVec E l a c b) := (rfl)

/-- Every `type1Matrix` is symmetric. -/
theorem type1Matrix_isSymm (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m) (a c b : Fin r) :
    (type1Matrix E l a c b).IsSymm :=
  relMatrix_isSymm E _

/-- Existence of indices `a < c < b` in `Fin r` requires `3 ≤ r`. -/
theorem three_le_of_type1 {r : ℕ} {a c b : Fin r} (hac : a < c) (hcb : c < b) :
    3 ≤ r := by
  have : a.1 < c.1 := hac
  have : c.1 < b.1 := hcb
  have : b.1 < r := b.2
  omega

/-- Diagonal `(l, l)` block formula for `type1Matrix E l a c b` when `a < c < b`: entry `1` at
`(a, b)` and `(b, a)`, `-2` at `(c, c)`, and `0` elsewhere. -/
theorem matrixBlock_type1Matrix_diag (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m)
    {a c b : Fin r} (hac : a < c) (hcb : c < b) (i j : Fin r) :
    matrixBlock (type1Matrix E l a c b) l l i j =
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1
      else if i = c ∧ j = c then -2
      else 0 := by
  have hab : a ≠ b := (lt_trans hac hcb).ne
  have hab_idx : blockRowIndex l a ≠ blockRowIndex l b :=
    fun h ↦ hab (blockRowIndex_injective h).2
  rw [matrixBlock_apply, type1Matrix_def, type1RelVec_def, relMatrix_sub, Matrix.sub_apply,
    relMatrix_single_upperTriPair_apply_of_ne E hab_idx,
    relMatrix_single_upperTriPair_diag_apply E]
  have hinj : ∀ x y : Fin r, blockRowIndex l x = blockRowIndex l y ↔ x = y :=
    fun x y ↦ ⟨fun h ↦ (blockRowIndex_injective h).2, fun h ↦ h ▸ rfl⟩
  simp only [hinj, mul_one]
  by_cases h1 : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
  · have hnotc : ¬ (i = c ∧ j = c) := by
      rintro ⟨rfl, rfl⟩
      rcases h1 with ⟨hca, _⟩ | ⟨hcb', _⟩
      · exact hac.ne hca.symm
      · exact hcb.ne hcb'
    simp [h1, hnotc]
  · simp only [h1, ↓reduceIte, zero_sub]
    split_ifs <;> simp

/-- All `r × r` blocks of `type1Matrix E l a c b` outside `(l, l)` vanish. -/
theorem matrixBlock_type1Matrix_of_ne (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m)
    {a c b : Fin r} (hab : a ≠ b) {u v : Fin m} (huv : (u, v) ≠ (l, l)) :
    matrixBlock (type1Matrix E l a c b) u v = 0 := by
  have hab_idx : blockRowIndex l a ≠ blockRowIndex l b :=
    fun h ↦ hab (blockRowIndex_injective h).2
  ext i j
  rw [matrixBlock_apply, type1Matrix_def, type1RelVec_def, relMatrix_sub, Matrix.sub_apply,
    relMatrix_single_upperTriPair_apply_of_ne E hab_idx,
    relMatrix_single_upperTriPair_diag_apply E]
  have h1 : ¬ ((blockRowIndex u i = blockRowIndex l a ∧ blockRowIndex v j = blockRowIndex l b) ∨
      (blockRowIndex u i = blockRowIndex l b ∧ blockRowIndex v j = blockRowIndex l a)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      exact huv (Prod.ext (blockRowIndex_injective h1).1 (blockRowIndex_injective h2).1)
  have h2 : ¬ (blockRowIndex u i = blockRowIndex l c ∧ blockRowIndex v j = blockRowIndex l c) := by
    rintro ⟨h1, h2⟩
    exact huv (Prod.ext (blockRowIndex_injective h1).1 (blockRowIndex_injective h2).1)
  simp [h1, h2]

/-- Whenever `a.1 + b.1 = 2 * c.1`, `type1Matrix E l a c b` belongs to the matrix code of quadratic
relationships $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$. -/
theorem type1Matrix_mem_quadraticRelMatrixCode (F : Type*) [Fintype F] {E ι : Type*} [Field E]
    (m r : ℕ) (x : ι → E) (y : ι → Eˣ) (l : Fin m) {a c b : Fin r}
    (habc : a.1 + b.1 = 2 * c.1) :
    type1Matrix E l a c b ∈ quadraticRelMatrixCode E (canonicalBasisWord F m r x y) := by
  rw [mem_quadraticRelMatrixCode_iff]
  refine ⟨type1RelVec E l a c b, ?_, rfl⟩
  rw [mem_quadraticRelCode_iff, ← quadraticRelEvalMap_apply, type1RelVec_def, map_sub,
    quadraticRelEvalMap_single_upperTriPair, quadraticRelEvalMap_single_upperTriPair,
    one_smul, one_smul, sub_eq_zero]
  exact canonicalBasisWord_quadratic_identity F m r x y l (by omega)

/-- Over a field with `(2 : E) ≠ 0`, `type1Matrix E l a c b` has rank `3` whenever `a < c < b`. -/
theorem type1Matrix_rank_of_two_ne_zero (E : Type*) [Field E] (h2 : (2 : E) ≠ 0) {m r : ℕ}
    (l : Fin m) {a c b : Fin r} (hac : a < c) (hcb : c < b) :
    (type1Matrix E l a c b).rank = 3 := by
  have hab : a ≠ b := (lt_trans hac hcb).ne
  rw [rank_eq_rank_matrixBlock_of_single l l
    (fun u v huv ↦ matrixBlock_type1Matrix_of_ne E l hab huv)]
  let f : Fin 3 → Fin r := ![a, c, b]
  let g : Fin 3 → Fin r := ![b, c, a]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hac.ne, hac.ne.symm, hcb.ne, hcb.ne.symm, hab.symm]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [g, hac.ne, hac.ne.symm, hcb.ne, hcb.ne.symm, hab.symm]
  refine rank_eq_of_diag_entries hf hg ![1, -2, 1] ?_ ?_ ?_
  · intro t
    fin_cases t <;> simp [h2]
  · intro i j hne
    rw [matrixBlock_type1Matrix_diag E l hac hcb i j] at hne
    by_cases h1 : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩
    · by_cases h2c : i = c ∧ j = c
      · rcases h2c with ⟨rfl, rfl⟩
        exact ⟨1, rfl, rfl⟩
      · simp [h1, h2c] at hne
  · intro t
    fin_cases t
    · rw [matrixBlock_type1Matrix_diag E l hac hcb]; simp [f, g]
    · rw [matrixBlock_type1Matrix_diag E l hac hcb]; simp [f, g, hac.ne.symm, hcb.ne]
    · rw [matrixBlock_type1Matrix_diag E l hac hcb]; simp [f, g]

/-- Over a field of characteristic `ringChar E ≠ 2`, `type1Matrix E l a c b` has rank `3` whenever
`a < c < b`. -/
theorem type1Matrix_rank_char_ne_two (E : Type*) [Field E] (hchar : ringChar E ≠ 2) {m r : ℕ}
    (l : Fin m) {a c b : Fin r} (hac : a < c) (hcb : c < b) :
    (type1Matrix E l a c b).rank = 3 :=
  type1Matrix_rank_of_two_ne_zero E (Ring.two_ne_zero hchar) l hac hcb

end Type1

/-! ### Type 2 structured matrices and linear dependencies -/

section Type2

/-- Quadratic relationship vector for a **Type 2** identity
$(\mathbf{x}^a \mathbf{y})^{q^l} \star (\mathbf{x}^b \mathbf{y})^{q^l} -
(\mathbf{x}^c \mathbf{y})^{q^l} \star (\mathbf{x}^d \mathbf{y})^{q^l} = 0$. -/
def type2RelVec (E : Type*) [Ring E] {m r : ℕ} (l : Fin m) (a c d b : Fin r) :
    UpperTriIndex (m * r) → E :=
  Pi.single (upperTriPair (blockRowIndex l a) (blockRowIndex l b)) 1 -
    Pi.single (upperTriPair (blockRowIndex l c) (blockRowIndex l d)) 1

/-- Defining equation for `type2RelVec`. -/
theorem type2RelVec_def (E : Type*) [Ring E] {m r : ℕ} (l : Fin m) (a c d b : Fin r) :
    type2RelVec E l a c d b =
      Pi.single (upperTriPair (blockRowIndex l a) (blockRowIndex l b)) 1 -
        Pi.single (upperTriPair (blockRowIndex l c) (blockRowIndex l d)) 1 := (rfl)

/-- Polar-form matrix `type2Matrix E l a c d b` associated with `type2RelVec E l a c d b`. -/
def type2Matrix (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m) (a c d b : Fin r) :
    Matrix (Fin (m * r)) (Fin (m * r)) E :=
  relMatrix E (type2RelVec E l a c d b)

/-- Defining equation for `type2Matrix`. -/
theorem type2Matrix_def (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m) (a c d b : Fin r) :
    type2Matrix E l a c d b = relMatrix E (type2RelVec E l a c d b) := (rfl)

/-- Every `type2Matrix` is symmetric. -/
theorem type2Matrix_isSymm (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m) (a c d b : Fin r) :
    (type2Matrix E l a c d b).IsSymm :=
  relMatrix_isSymm E _

/-- Existence of indices `a < c < d < b` in `Fin r` requires `4 ≤ r`. -/
theorem four_le_of_type2 {r : ℕ} {a c d b : Fin r} (hac : a < c) (hcd : c < d) (hdb : d < b) :
    4 ≤ r := by
  have : a.1 < c.1 := hac
  have : c.1 < d.1 := hcd
  have : d.1 < b.1 := hdb
  have : b.1 < r := b.2
  omega

/-- Diagonal `(l, l)` block formula for `type2Matrix E l a c d b` when `a < c < d < b`: entry `1`
at `(a, b)` and `(b, a)`, `-1` at `(c, d)` and `(d, c)`, and `0` elsewhere. -/
theorem matrixBlock_type2Matrix_diag (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m)
    {a c d b : Fin r} (hac : a < c) (hcd : c < d) (hdb : d < b) (i j : Fin r) :
    matrixBlock (type2Matrix E l a c d b) l l i j =
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1
      else if (i = c ∧ j = d) ∨ (i = d ∧ j = c) then -1
      else 0 := by
  have hab : a ≠ b := (lt_trans hac (lt_trans hcd hdb)).ne
  have hcd_ne : c ≠ d := hcd.ne
  have hab_idx : blockRowIndex l a ≠ blockRowIndex l b :=
    fun h ↦ hab (blockRowIndex_injective h).2
  have hcd_idx : blockRowIndex l c ≠ blockRowIndex l d :=
    fun h ↦ hcd_ne (blockRowIndex_injective h).2
  rw [matrixBlock_apply, type2Matrix_def, type2RelVec_def, relMatrix_sub, Matrix.sub_apply,
    relMatrix_single_upperTriPair_apply_of_ne E hab_idx,
    relMatrix_single_upperTriPair_apply_of_ne E hcd_idx]
  have hinj : ∀ x y : Fin r, blockRowIndex l x = blockRowIndex l y ↔ x = y :=
    fun x y ↦ ⟨fun h ↦ (blockRowIndex_injective h).2, fun h ↦ h ▸ rfl⟩
  simp only [hinj]
  by_cases h1 : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
  · have hnot2 : ¬ ((i = c ∧ j = d) ∨ (i = d ∧ j = c)) := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rintro (⟨hac', _⟩ | ⟨had, _⟩)
        · exact hac.ne hac'
        · exact (lt_trans hac hcd).ne had
      · rintro (⟨hbc, _⟩ | ⟨hbd, _⟩)
        · exact (lt_trans hcd hdb).ne hbc.symm
        · exact hdb.ne hbd.symm
    simp [h1, hnot2]
  · simp only [h1, ↓reduceIte, zero_sub]
    split_ifs <;> simp

/-- All `r × r` blocks of `type2Matrix E l a c d b` outside `(l, l)` vanish. -/
theorem matrixBlock_type2Matrix_of_ne (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m)
    {a c d b : Fin r} (hab : a ≠ b) (hcd : c ≠ d) {u v : Fin m} (huv : (u, v) ≠ (l, l)) :
    matrixBlock (type2Matrix E l a c d b) u v = 0 := by
  have hab_idx : blockRowIndex l a ≠ blockRowIndex l b :=
    fun h ↦ hab (blockRowIndex_injective h).2
  have hcd_idx : blockRowIndex l c ≠ blockRowIndex l d :=
    fun h ↦ hcd (blockRowIndex_injective h).2
  ext i j
  rw [matrixBlock_apply, type2Matrix_def, type2RelVec_def, relMatrix_sub, Matrix.sub_apply,
    relMatrix_single_upperTriPair_apply_of_ne E hab_idx,
    relMatrix_single_upperTriPair_apply_of_ne E hcd_idx]
  have h1 : ¬ ((blockRowIndex u i = blockRowIndex l a ∧ blockRowIndex v j = blockRowIndex l b) ∨
      (blockRowIndex u i = blockRowIndex l b ∧ blockRowIndex v j = blockRowIndex l a)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      exact huv (Prod.ext (blockRowIndex_injective h1).1 (blockRowIndex_injective h2).1)
  have h2 : ¬ ((blockRowIndex u i = blockRowIndex l c ∧ blockRowIndex v j = blockRowIndex l d) ∨
      (blockRowIndex u i = blockRowIndex l d ∧ blockRowIndex v j = blockRowIndex l c)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      exact huv (Prod.ext (blockRowIndex_injective h1).1 (blockRowIndex_injective h2).1)
  simp [h1, h2]

/-- Whenever `a.1 + b.1 = c.1 + d.1`, `type2Matrix E l a c d b` belongs to
$\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$. -/
theorem type2Matrix_mem_quadraticRelMatrixCode (F : Type*) [Fintype F] {E ι : Type*} [Field E]
    (m r : ℕ) (x : ι → E) (y : ι → Eˣ) (l : Fin m) {a c d b : Fin r}
    (habcd : a.1 + b.1 = c.1 + d.1) :
    type2Matrix E l a c d b ∈ quadraticRelMatrixCode E (canonicalBasisWord F m r x y) := by
  rw [mem_quadraticRelMatrixCode_iff]
  refine ⟨type2RelVec E l a c d b, ?_, rfl⟩
  rw [mem_quadraticRelCode_iff, ← quadraticRelEvalMap_apply, type2RelVec_def, map_sub,
    quadraticRelEvalMap_single_upperTriPair, quadraticRelEvalMap_single_upperTriPair,
    one_smul, one_smul, sub_eq_zero]
  exact canonicalBasisWord_quadratic_identity F m r x y l habcd

/-- Over any field, `type2Matrix E l a c d b` has rank `4` whenever `a < c < d < b`. -/
theorem type2Matrix_rank (E : Type*) [Field E] {m r : ℕ} (l : Fin m)
    {a c d b : Fin r} (hac : a < c) (hcd : c < d) (hdb : d < b) :
    (type2Matrix E l a c d b).rank = 4 := by
  have had : a < d := lt_trans hac hcd
  have hab : a < b := lt_trans had hdb
  have hcb : c < b := lt_trans hcd hdb
  rw [rank_eq_rank_matrixBlock_of_single l l
    (fun u v huv ↦ matrixBlock_type2Matrix_of_ne E l hab.ne hcd.ne huv)]
  let f : Fin 4 → Fin r := ![a, b, c, d]
  let g : Fin 4 → Fin r := ![b, a, d, c]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hac.ne, hac.ne.symm, hcd.ne, hcd.ne.symm, hdb.ne, hdb.ne.symm,
        had.ne, had.ne.symm, hab.ne, hab.ne.symm, hcb.ne, hcb.ne.symm]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [g, hac.ne, hac.ne.symm, hcd.ne, hcd.ne.symm, hdb.ne, hdb.ne.symm,
        had.ne, had.ne.symm, hab.ne, hab.ne.symm, hcb.ne, hcb.ne.symm]
  refine rank_eq_of_diag_entries hf hg ![1, 1, -1, -1] ?_ ?_ ?_
  · intro t
    fin_cases t <;> simp
  · intro i j hne
    rw [matrixBlock_type2Matrix_diag E l hac hcd hdb i j] at hne
    by_cases h1 : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
    · by_cases h2 : (i = c ∧ j = d) ∨ (i = d ∧ j = c)
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
      · simp [h1, h2] at hne
  · intro t
    fin_cases t
    · rw [matrixBlock_type2Matrix_diag E l hac hcd hdb]; simp [f, g]
    · rw [matrixBlock_type2Matrix_diag E l hac hcd hdb]; simp [f, g]
    · rw [matrixBlock_type2Matrix_diag E l hac hcd hdb]; simp [f, g, hac.ne.symm, hcb.ne]
    · rw [matrixBlock_type2Matrix_diag E l hac hcd hdb]; simp [f, g, had.ne.symm, hdb.ne]

/-- When `a < c < d < b`, `a.1 + b.1 = c.1 + d.1`, and `Even (a.1 + b.1)`, the midpoint
`mid = (a + b) / 2` satisfies both Type 1 ordering/midpoint hypotheses and decomposes
`type2Matrix E l a c d b` as the difference of two Type 1 matrices. -/
theorem type2Matrix_eq_sub_type1Matrix (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m)
    {a c d b : Fin r} (hac : a < c) (hcd : c < d) (hdb : d < b)
    (habcd : a.1 + b.1 = c.1 + d.1) (heven : Even (a.1 + b.1)) :
    let mid : Fin r := ⟨(a.1 + b.1) / 2, by have := b.2; omega⟩
    a < mid ∧ mid < b ∧ c < mid ∧ mid < d ∧
      a.1 + b.1 = 2 * mid.1 ∧ c.1 + d.1 = 2 * mid.1 ∧
      type2Matrix E l a c d b = type1Matrix E l a mid b - type1Matrix E l c mid d := by
  dsimp only
  obtain ⟨t, ht⟩ := heven
  have hac_val : a.1 < c.1 := hac
  have hcd_val : c.1 < d.1 := hcd
  have hdb_val : d.1 < b.1 := hdb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a.1 < (a.1 + b.1) / 2; omega
  · change (a.1 + b.1) / 2 < b.1; omega
  · change c.1 < (a.1 + b.1) / 2; omega
  · change (a.1 + b.1) / 2 < d.1; omega
  · omega
  · omega
  · rw [type2Matrix_def, type1Matrix_def, type1Matrix_def, ← relMatrix_sub]
    congr 1
    rw [type2RelVec_def, type1RelVec_def, type1RelVec_def, sub_sub_sub_cancel_right]

/-- Linear dependency among Type 2 matrices sharing the same outer pair `(a, b)`, `(c, d)`, and
common auxiliary pair `(e, f)`. -/
theorem type2Matrix_linear_dependency (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m)
    (a c d b e f : Fin r) :
    type2Matrix E l a c d b = type2Matrix E l a e f b - type2Matrix E l c e f d := by
  rw [type2Matrix_def, type2Matrix_def, type2Matrix_def, ← relMatrix_sub]
  congr 1
  rw [type2RelVec_def, type2RelVec_def, type2RelVec_def, sub_sub_sub_cancel_right]

end Type2

/-! ### Type 3 structured matrices and characteristic-2 reductions -/

section Type3

/-- Single-pair vector `Pi.single (upperTriPair (blockRowIndex l a) (blockRowIndex l b)) 1`
underlying a **Type 3** structured matrix. -/
def type3RelVec (E : Type*) [Ring E] {m r : ℕ} (l : Fin m) (a b : Fin r) :
    UpperTriIndex (m * r) → E :=
  Pi.single (upperTriPair (blockRowIndex l a) (blockRowIndex l b)) 1

/-- Defining equation for `type3RelVec`. -/
theorem type3RelVec_def (E : Type*) [Ring E] {m r : ℕ} (l : Fin m) (a b : Fin r) :
    type3RelVec E l a b =
      Pi.single (upperTriPair (blockRowIndex l a) (blockRowIndex l b)) 1 := (rfl)

/-- Structured matrix `type3Matrix E l a b` with `1` at `(a, b)` and `(b, a)` in diagonal block
`(l, l)` (for `a ≠ b`) and `0` elsewhere. -/
def type3Matrix (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m) (a b : Fin r) :
    Matrix (Fin (m * r)) (Fin (m * r)) E :=
  relMatrix E (type3RelVec E l a b)

/-- Defining equation for `type3Matrix`. -/
theorem type3Matrix_def (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m) (a b : Fin r) :
    type3Matrix E l a b = relMatrix E (type3RelVec E l a b) := (rfl)

/-- Every `type3Matrix` is symmetric. -/
theorem type3Matrix_isSymm (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m) (a b : Fin r) :
    (type3Matrix E l a b).IsSymm :=
  relMatrix_isSymm E _

/-- Existence of indices `a < b` in `Fin r` requires `2 ≤ r`. -/
theorem two_le_of_type3 {r : ℕ} {a b : Fin r} (hab : a < b) : 2 ≤ r := by
  have : a.1 < b.1 := hab
  have : b.1 < r := b.2
  omega

/-- Diagonal `(l, l)` block formula for `type3Matrix E l a b` when `a ≠ b`. -/
theorem matrixBlock_type3Matrix_diag (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m)
    {a b : Fin r} (hab : a ≠ b) (i j : Fin r) :
    matrixBlock (type3Matrix E l a b) l l i j =
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0 := by
  have hab_idx : blockRowIndex l a ≠ blockRowIndex l b :=
    fun h ↦ hab (blockRowIndex_injective h).2
  rw [matrixBlock_apply, type3Matrix_def, type3RelVec_def,
    relMatrix_single_upperTriPair_apply_of_ne E hab_idx]
  have hinj : ∀ x y : Fin r, blockRowIndex l x = blockRowIndex l y ↔ x = y :=
    fun x y ↦ ⟨fun h ↦ (blockRowIndex_injective h).2, fun h ↦ h ▸ rfl⟩
  simp only [hinj]

/-- All `r × r` blocks of `type3Matrix E l a b` outside `(l, l)` vanish when `a ≠ b`. -/
theorem matrixBlock_type3Matrix_of_ne (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m)
    {a b : Fin r} (hab : a ≠ b) {u v : Fin m} (huv : (u, v) ≠ (l, l)) :
    matrixBlock (type3Matrix E l a b) u v = 0 := by
  have hab_idx : blockRowIndex l a ≠ blockRowIndex l b :=
    fun h ↦ hab (blockRowIndex_injective h).2
  ext i j
  rw [matrixBlock_apply, type3Matrix_def, type3RelVec_def,
    relMatrix_single_upperTriPair_apply_of_ne E hab_idx]
  have h1 : ¬ ((blockRowIndex u i = blockRowIndex l a ∧ blockRowIndex v j = blockRowIndex l b) ∨
      (blockRowIndex u i = blockRowIndex l b ∧ blockRowIndex v j = blockRowIndex l a)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      exact huv (Prod.ext (blockRowIndex_injective h1).1 (blockRowIndex_injective h2).1)
  simp [h1]

/-- Over any field, `type3Matrix E l a b` has rank `2` whenever `a ≠ b`. -/
theorem type3Matrix_rank (E : Type*) [Field E] {m r : ℕ} (l : Fin m)
    {a b : Fin r} (hab : a ≠ b) :
    (type3Matrix E l a b).rank = 2 := by
  rw [rank_eq_rank_matrixBlock_of_single l l
    (fun u v huv ↦ matrixBlock_type3Matrix_of_ne E l hab huv)]
  let f : Fin 2 → Fin r := ![a, b]
  let g : Fin 2 → Fin r := ![b, a]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, hab.symm]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g, hab.symm]
  refine rank_eq_of_diag_entries hf hg ![1, 1] (by intro t; fin_cases t <;> simp) ?_ ?_
  · intro i j hne
    rw [matrixBlock_type3Matrix_diag E l hab i j] at hne
    by_cases h1 : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨1, rfl, rfl⟩
    · simp [h1] at hne
  · intro t
    fin_cases t <;>
      · rw [matrixBlock_type3Matrix_diag E l hab]
        simp [f, g]

/-- Over any ring of characteristic `2`, every Type 1 matrix coincides with the corresponding
Type 3 matrix since the diagonal entry `-2` vanishes. -/
theorem type1Matrix_eq_type3Matrix_of_charP_two (E : Type*) [CommRing E] [CharP E 2] {m r : ℕ}
    (l : Fin m) (a c b : Fin r) :
    type1Matrix E l a c b = type3Matrix E l a b := by
  have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have hlin : type1Matrix E l a c b = type3Matrix E l a b -
      relMatrix E (Pi.single (upperTriPair (blockRowIndex l c) (blockRowIndex l c)) 1) := by
    rw [type1Matrix_def, type3Matrix_def, type1RelVec_def, type3RelVec_def, relMatrix_sub]
  have hdiag0 :
      relMatrix E (Pi.single (upperTriPair (blockRowIndex l c) (blockRowIndex l c)) 1) = 0 := by
    ext i j
    rw [relMatrix_single_upperTriPair_diag_apply, h2, zero_mul, ite_self, Matrix.zero_apply]
  rw [hlin, hdiag0, sub_zero]

/-- Over a field of characteristic `2`, `type1Matrix E l a c b` has rank `2` whenever
`a < c < b`. -/
theorem type1Matrix_rank_char_two (E : Type*) [Field E] [CharP E 2] {m r : ℕ} (l : Fin m)
    {a c b : Fin r} (hac : a < c) (hcb : c < b) :
    (type1Matrix E l a c b).rank = 2 := by
  rw [type1Matrix_eq_type3Matrix_of_charP_two, type3Matrix_rank E l (lt_trans hac hcb).ne]

private theorem charP_two_of_card_two (F E : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) [Field E] [Algebra F E] : CharP E 2 := by
  classical
  have hcardU : Fintype.card Fˣ = 1 := by rw [Fintype.card_units, hF]
  have hsub : Subsingleton Fˣ := Fintype.card_le_one_iff_subsingleton.1 (by omega)
  have hneg1 : (-1 : F) = 1 := congrArg Units.val (Subsingleton.elim (-1 : Fˣ) 1)
  have h2F : (2 : F) = 0 := by
    calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by rw [hneg1]
      _ = 0 := add_neg_cancel 1
  have h2E : (2 : E) = 0 := by
    rw [← map_ofNat (algebraMap F E) 2, h2F, map_zero]
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2E

/-- For a binary square-free Goppa code of degree `r` over an extension `E / F` of degree `m`,
every `type3Matrix E l a b` with `a < b` belongs to $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$. -/
theorem type3Matrix_mem_quadraticRelMatrixCode (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Finite ι]
    {m : ℕ} (hm : m = Module.finrank F E) {r : ℕ} (x : ι → E) {Γ : E[X]}
    (hsq : Squarefree Γ) (hr : Γ.natDegree = r) (hΓ : ∀ i, Γ.eval (x i) ≠ 0)
    (l : Fin m) {a b : Fin r} (hab : a < b) :
    type3Matrix E l a b ∈
      quadraticRelMatrixCode E (canonicalBasisWord F m r x (goppaUnit x Γ hΓ)) := by
  let _ : CharP E 2 := charP_two_of_card_two F E hF
  let _ : Fintype E := Fintype.ofFinite E
  have hab_idx : blockRowIndex l a ≠ blockRowIndex l b :=
    fun h ↦ hab.ne (blockRowIndex_injective h).2
  let y := goppaUnit x Γ hΓ
  let v := canonicalBasisWord F m r x y
  let e := l.1 + m - 1
  let w : ι → E := fun i ↦ (x i ^ (a.1 + b.1) * (y i : E) ^ 2) ^ (2 ^ e)
  have hw_lt : a.1 + b.1 < 2 * r := by
    have : a.1 < b.1 := hab
    have : b.1 < r := b.2
    omega
  have hw : w ∈ Submodule.span E (Set.range v) :=
    goppaDual_pow_mem_span_canonicalBasisWord F hF hm x hsq hr hΓ hw_lt e
  rw [type3Matrix_def]
  refine relMatrix_mem_quadraticRelMatrixCode_of_sum_eq_sq E v (type3RelVec E l a b) ?_ hw ?_
  · intro i
    rw [type3RelVec_def, Pi.single_eq_of_ne (upperTriPair_ne_diag_of_ne hab_idx i)]
  · rw [type3RelVec_def, quadraticRelEvalMap_single_upperTriPair, one_smul]
    have hcardE : Fintype.card E = 2 ^ m := by
      rw [hm]
      simpa only [Nat.card_eq_fintype_card, hF] using Module.card_eq_pow_finrank (K := F) (V := E)
    have he1 : e + 1 = m + l.1 := by
      have : l.1 < m := l.2
      omega
    ext i
    simp only [v, w, Pi.mul_apply, canonicalBasisWord_blockRowIndex_apply, hF]
    have hbase : x i ^ a.1 * (y i : E) * (x i ^ b.1 * (y i : E)) =
        x i ^ (a.1 + b.1) * (y i : E) ^ 2 := by
      rw [pow_add, sq]; ring
    calc (x i ^ a.1 * (y i : E)) ^ 2 ^ l.1 * (x i ^ b.1 * (y i : E)) ^ 2 ^ l.1
        = (x i ^ a.1 * (y i : E) * (x i ^ b.1 * (y i : E))) ^ 2 ^ l.1 := (mul_pow _ _ _).symm
      _ = (x i ^ (a.1 + b.1) * (y i : E) ^ 2) ^ 2 ^ l.1 := by rw [hbase]
      _ = ((x i ^ (a.1 + b.1) * (y i : E) ^ 2) ^ 2 ^ m) ^ 2 ^ l.1 := by
          rw [← hcardE, FiniteField.pow_card]
      _ = (x i ^ (a.1 + b.1) * (y i : E) ^ 2) ^ 2 ^ (e + 1) := by
          rw [← pow_mul, ← pow_add, ← he1]
      _ = (x i ^ (a.1 + b.1) * (y i : E) ^ 2) ^ 2 ^ e *
            (x i ^ (a.1 + b.1) * (y i : E) ^ 2) ^ 2 ^ e := by
          rw [pow_succ 2 e, pow_mul, sq]

/-- Every Type 2 matrix equals the difference of two Type 3 matrices. -/
theorem type2Matrix_eq_sub_type3Matrix (E : Type*) [CommRing E] {m r : ℕ} (l : Fin m)
    (a c d b : Fin r) :
    type2Matrix E l a c d b = type3Matrix E l a b - type3Matrix E l c d := by
  rw [type2Matrix_def, type3Matrix_def, type3Matrix_def, type2RelVec_def,
    type3RelVec_def, type3RelVec_def, relMatrix_sub]

/-- For a binary square-free Goppa code, whenever `a < c < d < b`, both `type3Matrix E l a b` and
`type3Matrix E l c d` lie in $\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$ and their difference is
`type2Matrix E l a c d b`. -/
theorem type2Matrix_eq_sub_type3Matrix_of_binary_squarefree (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Finite ι]
    {m : ℕ} (hm : m = Module.finrank F E) {r : ℕ} (x : ι → E) {Γ : E[X]}
    (hsq : Squarefree Γ) (hr : Γ.natDegree = r) (hΓ : ∀ i, Γ.eval (x i) ≠ 0)
    (l : Fin m) {a c d b : Fin r} (hac : a < c) (hcd : c < d) (hdb : d < b) :
    type3Matrix E l a b ∈
        quadraticRelMatrixCode E (canonicalBasisWord F m r x (goppaUnit x Γ hΓ)) ∧
      type3Matrix E l c d ∈
        quadraticRelMatrixCode E (canonicalBasisWord F m r x (goppaUnit x Γ hΓ)) ∧
      type2Matrix E l a c d b = type3Matrix E l a b - type3Matrix E l c d :=
  ⟨type3Matrix_mem_quadraticRelMatrixCode F hF hm x hsq hr hΓ l (lt_trans hac (lt_trans hcd hdb)),
    type3Matrix_mem_quadraticRelMatrixCode F hF hm x hsq hr hΓ l hcd,
    type2Matrix_eq_sub_type3Matrix E l a c d b⟩

end Type3

/-! ### Type 4 off-diagonal structured matrices and linear dependencies -/

section Type4

/-- Quadratic relationship vector for a **Type 4** identity
$(\mathbf{x}^a \mathbf{y})^{q^l} \star (\mathbf{x}^b \mathbf{y})^{q^u} -
(\mathbf{x}^c \mathbf{y})^{q^l} \star (\mathbf{x}^d \mathbf{y})^{q^u} = 0$. -/
def type4RelVec (E : Type*) [Ring E] {m r : ℕ} (u l : Fin m) (a c d b : Fin r) :
    UpperTriIndex (m * r) → E :=
  Pi.single (upperTriPair (blockRowIndex l a) (blockRowIndex u b)) 1 -
    Pi.single (upperTriPair (blockRowIndex l c) (blockRowIndex u d)) 1

/-- Defining equation for `type4RelVec`. -/
theorem type4RelVec_def (E : Type*) [Ring E] {m r : ℕ} (u l : Fin m) (a c d b : Fin r) :
    type4RelVec E u l a c d b =
      Pi.single (upperTriPair (blockRowIndex l a) (blockRowIndex u b)) 1 -
        Pi.single (upperTriPair (blockRowIndex l c) (blockRowIndex u d)) 1 := (rfl)

/-- Polar-form matrix `type4Matrix E u l a c d b` associated with `type4RelVec E u l a c d b`. -/
def type4Matrix (E : Type*) [CommRing E] {m r : ℕ} (u l : Fin m) (a c d b : Fin r) :
    Matrix (Fin (m * r)) (Fin (m * r)) E :=
  relMatrix E (type4RelVec E u l a c d b)

/-- Defining equation for `type4Matrix`. -/
theorem type4Matrix_def (E : Type*) [CommRing E] {m r : ℕ} (u l : Fin m) (a c d b : Fin r) :
    type4Matrix E u l a c d b = relMatrix E (type4RelVec E u l a c d b) := (rfl)

/-- Every `type4Matrix` is symmetric. -/
theorem type4Matrix_isSymm (E : Type*) [CommRing E] {m r : ℕ} (u l : Fin m) (a c d b : Fin r) :
    (type4Matrix E u l a c d b).IsSymm :=
  relMatrix_isSymm E _

/-- Formula for the `(u, l)` block of `type4Matrix E u l a c d b` when `u ≠ l` and
`(b, a) ≠ (d, c)`: entry `1` at `(b, a)`, `-1` at `(d, c)`, and `0` elsewhere. -/
theorem matrixBlock_type4Matrix_ul (E : Type*) [CommRing E] {m r : ℕ} {u l : Fin m}
    (hul : u ≠ l) {a c d b : Fin r} (hpair : (b, a) ≠ (d, c)) (i j : Fin r) :
    matrixBlock (type4Matrix E u l a c d b) u l i j =
      if i = b ∧ j = a then 1
      else if i = d ∧ j = c then -1
      else 0 := by
  have hab_idx : blockRowIndex l a ≠ blockRowIndex u b :=
    fun h ↦ hul.symm (blockRowIndex_injective h).1
  have hcd_idx : blockRowIndex l c ≠ blockRowIndex u d :=
    fun h ↦ hul.symm (blockRowIndex_injective h).1
  rw [matrixBlock_apply, type4Matrix_def, type4RelVec_def, relMatrix_sub, Matrix.sub_apply,
    relMatrix_single_upperTriPair_apply_of_ne E hab_idx,
    relMatrix_single_upperTriPair_apply_of_ne E hcd_idx]
  have hfalse1 : ∀ x y : Fin r,
      ¬ (blockRowIndex u i = blockRowIndex l x ∧ blockRowIndex l j = blockRowIndex u y) := by
    rintro x y ⟨h1, _⟩
    exact hul (blockRowIndex_injective h1).1
  have htrue : ∀ x y : Fin r,
      (blockRowIndex u i = blockRowIndex u y ∧ blockRowIndex l j = blockRowIndex l x) ↔
        (i = y ∧ j = x) :=
    fun x y ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨(blockRowIndex_injective h1).2, (blockRowIndex_injective h2).2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ rfl, h2 ▸ rfl⟩⟩
  simp only [hfalse1, false_or, htrue]
  by_cases h1 : i = b ∧ j = a
  · rcases h1 with ⟨rfl, rfl⟩
    have hnot2 : ¬ (i = d ∧ j = c) := fun ⟨hbd, hac⟩ ↦ hpair (Prod.ext hbd hac)
    simp only [and_self, ↓reduceIte, hnot2, sub_zero]
  · simp only [h1, ↓reduceIte, zero_sub]
    split_ifs <;> simp

/-- The `(l, u)` block of `type4Matrix E u l a c d b` is the transpose of its `(u, l)` block. -/
theorem matrixBlock_type4Matrix_lu (E : Type*) [CommRing E] {m r : ℕ}
    (u l : Fin m) (a c d b : Fin r) :
    matrixBlock (type4Matrix E u l a c d b) l u =
      (matrixBlock (type4Matrix E u l a c d b) u l)ᵀ :=
  matrixBlock_symm_transpose (type4Matrix_isSymm E u l a c d b) u l

/-- All `r × r` blocks of `type4Matrix E u l a c d b` outside `{(u, l), (l, u)}` vanish when
`u ≠ l`. -/
theorem matrixBlock_type4Matrix_of_ne (E : Type*) [CommRing E] {m r : ℕ} {u l : Fin m}
    (hul : u ≠ l) (a c d b : Fin r) {u' l' : Fin m}
    (h1 : (u', l') ≠ (u, l)) (h2 : (u', l') ≠ (l, u)) :
    matrixBlock (type4Matrix E u l a c d b) u' l' = 0 := by
  have hab_idx : blockRowIndex l a ≠ blockRowIndex u b :=
    fun h ↦ hul.symm (blockRowIndex_injective h).1
  have hcd_idx : blockRowIndex l c ≠ blockRowIndex u d :=
    fun h ↦ hul.symm (blockRowIndex_injective h).1
  ext i j
  rw [matrixBlock_apply, type4Matrix_def, type4RelVec_def, relMatrix_sub, Matrix.sub_apply,
    relMatrix_single_upperTriPair_apply_of_ne E hab_idx,
    relMatrix_single_upperTriPair_apply_of_ne E hcd_idx]
  have hnot : ∀ x y : Fin r,
      ¬ ((blockRowIndex u' i = blockRowIndex l x ∧ blockRowIndex l' j = blockRowIndex u y) ∨
        (blockRowIndex u' i = blockRowIndex u y ∧ blockRowIndex l' j = blockRowIndex l x)) := by
    rintro x y (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact h2 (Prod.ext (blockRowIndex_injective ha).1 (blockRowIndex_injective hb).1)
    · exact h1 (Prod.ext (blockRowIndex_injective ha).1 (blockRowIndex_injective hb).1)
  simp [hnot]

/-- Over any field, `type4Matrix E u l a c d b` has rank `4` whenever `u ≠ l`, `a ≠ c`, and
`d ≠ b`. -/
theorem type4Matrix_rank (E : Type*) [Field E] {m r : ℕ} {u l : Fin m} (hul : u ≠ l)
    {a c d b : Fin r} (hac : a ≠ c) (hdb : d ≠ b) :
    (type4Matrix E u l a c d b).rank = 4 := by
  rw [rank_eq_two_mul_rank_matrixBlock_of_offDiag_pair (type4Matrix_isSymm E u l a c d b) hul
    (fun i j h1 h2 ↦ matrixBlock_type4Matrix_of_ne E hul a c d b h1 h2)]
  have hpair : (b, a) ≠ (d, c) := fun h ↦ hac (Prod.mk.inj h).2
  let f : Fin 2 → Fin r := ![b, d]
  let g : Fin 2 → Fin r := ![a, c]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, hdb.symm]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g, hac.symm]
  have hblk : (matrixBlock (type4Matrix E u l a c d b) u l).rank = 2 := by
    refine rank_eq_of_diag_entries hf hg ![1, -1] (by intro t; fin_cases t <;> simp) ?_ ?_
    · intro i j hne
      rw [matrixBlock_type4Matrix_ul E hul hpair i j] at hne
      by_cases h1 : i = b ∧ j = a
      · rcases h1 with ⟨rfl, rfl⟩
        exact ⟨0, rfl, rfl⟩
      · by_cases h2 : i = d ∧ j = c
        · rcases h2 with ⟨rfl, rfl⟩
          exact ⟨1, rfl, rfl⟩
        · simp [h1, h2] at hne
    · intro t
      fin_cases t
      · rw [matrixBlock_type4Matrix_ul E hul hpair]; simp [f, g]
      · rw [matrixBlock_type4Matrix_ul E hul hpair]; simp [f, g, hdb]
  rw [hblk]

/-- Any Type 4 exponent identity `a.1 + b.1 * q ^ k = c.1 + d.1 * q ^ k` with `2 ≤ q`, `1 ≤ k`,
`a < c`, and `d < b` in `Fin r` forces `3 ≤ r`. -/
theorem three_le_of_type4_mod {r q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    {a c d b : Fin r} (hac : a < c) (hdb : d < b)
    (heq : a.1 + b.1 * q ^ k = c.1 + d.1 * q ^ k) :
    3 ≤ r := by
  have h2qk : 2 ≤ q ^ k :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      _ ≤ q ^ k := Nat.pow_le_pow_left hq k
  have hdb_val : d.1 + 1 ≤ b.1 := hdb
  have hdiff : 2 ≤ (b.1 - d.1) * q ^ k :=
    calc 2 = 1 * 2 := (one_mul 2).symm
      _ ≤ (b.1 - d.1) * q ^ k := Nat.mul_le_mul (by omega) h2qk
  have hc_lt : c.1 < r := c.2
  have hca : c.1 - a.1 = (b.1 - d.1) * q ^ k := by
    have hmul : (b.1 - d.1) * q ^ k + d.1 * q ^ k = b.1 * q ^ k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  omega

/-- Any literal Type 4 exponent identity `a * q ^ l + b * q ^ u = c * q ^ l + d * q ^ u` with
`2 ≤ q`, `u ≠ l`, `a < c`, and `d < b` in `Fin r` forces `3 ≤ r`. -/
theorem three_le_of_type4_eq {m r q : ℕ} (hq : 2 ≤ q) {u l : Fin m} (hul : u ≠ l)
    {a c d b : Fin r} (hac : a < c) (hdb : d < b)
    (heq : a.1 * q ^ l.1 + b.1 * q ^ u.1 = c.1 * q ^ l.1 + d.1 * q ^ u.1) :
    3 ≤ r := by
  have hq_pos : 0 < q := by omega
  rcases lt_trichotomy l.1 u.1 with hlu | heq_ul | hul_lt
  · have hpow : q ^ u.1 = q ^ (u.1 - l.1) * q ^ l.1 := by
      rw [← pow_add, Nat.sub_add_cancel hlu.le]
    rw [hpow] at heq
    have hmul : (a.1 + b.1 * q ^ (u.1 - l.1)) * q ^ l.1 =
        (c.1 + d.1 * q ^ (u.1 - l.1)) * q ^ l.1 := by linear_combination heq
    have hcancel := Nat.eq_of_mul_eq_mul_right (pow_pos hq_pos l.1) hmul
    exact three_le_of_type4_mod hq (by omega) hac hdb hcancel
  · exact absurd (Fin.ext heq_ul.symm) hul
  · have hpow : q ^ l.1 = q ^ (l.1 - u.1) * q ^ u.1 := by
      rw [← pow_add, Nat.sub_add_cancel hul_lt.le]
    rw [hpow] at heq
    have hmul : (d.1 + c.1 * q ^ (l.1 - u.1)) * q ^ u.1 =
        (b.1 + a.1 * q ^ (l.1 - u.1)) * q ^ u.1 := by linear_combination heq.symm
    have hcancel := Nat.eq_of_mul_eq_mul_right (pow_pos hq_pos u.1) hmul
    exact three_le_of_type4_mod hq (by omega) hdb hac hcancel

/-- Over any field `E`, whenever `a.1 * q ^ l.1 + b.1 * q ^ u.1 = c.1 * q ^ l.1 + d.1 * q ^ u.1`
(`q = Fintype.card F`), `type4Matrix E u l a c d b` belongs to
$\mathscr{C}_{\mathrm{mat}}(\mathcal{A})$. -/
theorem type4Matrix_mem_quadraticRelMatrixCode (F : Type*) [Fintype F] {E ι : Type*} [Field E]
    (m r : ℕ) (x : ι → E) (y : ι → Eˣ) (u l : Fin m) {a c d b : Fin r}
    (heq : a.1 * Fintype.card F ^ l.1 + b.1 * Fintype.card F ^ u.1 =
      c.1 * Fintype.card F ^ l.1 + d.1 * Fintype.card F ^ u.1) :
    type4Matrix E u l a c d b ∈ quadraticRelMatrixCode E (canonicalBasisWord F m r x y) := by
  rw [mem_quadraticRelMatrixCode_iff]
  refine ⟨type4RelVec E u l a c d b, ?_, rfl⟩
  rw [mem_quadraticRelCode_iff, ← quadraticRelEvalMap_apply, type4RelVec_def, map_sub,
    quadraticRelEvalMap_single_upperTriPair, quadraticRelEvalMap_single_upperTriPair,
    one_smul, one_smul, sub_eq_zero]
  ext i
  simp only [Pi.mul_apply, canonicalBasisWord_blockRowIndex_apply, mul_pow, ← pow_mul]
  calc x i ^ (a.1 * Fintype.card F ^ l.1) * (y i : E) ^ Fintype.card F ^ l.1 *
        (x i ^ (b.1 * Fintype.card F ^ u.1) * (y i : E) ^ Fintype.card F ^ u.1)
      = x i ^ (a.1 * Fintype.card F ^ l.1 + b.1 * Fintype.card F ^ u.1) *
          ((y i : E) ^ Fintype.card F ^ l.1 * (y i : E) ^ Fintype.card F ^ u.1) := by
        rw [pow_add]; ring
    _ = x i ^ (c.1 * Fintype.card F ^ l.1 + d.1 * Fintype.card F ^ u.1) *
          ((y i : E) ^ Fintype.card F ^ l.1 * (y i : E) ^ Fintype.card F ^ u.1) := by
        rw [heq]
    _ = x i ^ (c.1 * Fintype.card F ^ l.1) * (y i : E) ^ Fintype.card F ^ l.1 *
          (x i ^ (d.1 * Fintype.card F ^ u.1) * (y i : E) ^ Fintype.card F ^ u.1) := by
        rw [pow_add]; ring

/-- Over a finite field extension `E / F` of degree `m = Module.finrank F E`, the modular Type 4
exponent identity `a.1 + b.1 * q ^ ((u.1 + m - l.1) % m) = c.1 + d.1 * q ^ ((u.1 + m - l.1) % m)`
(covering both `u > l` and `l > u` via Frobenius wrap-around $z^{q^m} = z$) implies
`type4Matrix E u l a c d b ∈ quadraticRelMatrixCode E (canonicalBasisWord F m r x y)`. -/
theorem type4Matrix_mem_quadraticRelMatrixCode_of_mod (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] {m : ℕ} (hm : m = Module.finrank F E)
    (r : ℕ) (x : ι → E) (y : ι → Eˣ) (u l : Fin m) {a c d b : Fin r}
    (hmod : a.1 + b.1 * Fintype.card F ^ ((u.1 + m - l.1) % m) =
      c.1 + d.1 * Fintype.card F ^ ((u.1 + m - l.1) % m)) :
    type4Matrix E u l a c d b ∈ quadraticRelMatrixCode E (canonicalBasisWord F m r x y) := by
  let _ : Fintype E := Fintype.ofFinite E
  let q := Fintype.card F
  let k := (u.1 + m - l.1) % m
  have hcardE : Fintype.card E = q ^ m := by
    rw [hm]
    simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := E)
  have hpow_iter : ∀ (z : E) (t : ℕ), z ^ ((q ^ m) ^ t) = z := by
    intro z t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_mul, ih, ← hcardE, FiniteField.pow_card]
  have hmod_lk : (l.1 + k) % m = u.1 := by
    have hl_lt : l.1 < m := l.2
    have hu_lt : u.1 < m := u.2
    have hadd : l.1 + (u.1 + m - l.1) = u.1 + m := by omega
    calc (l.1 + k) % m = (l.1 + (u.1 + m - l.1)) % m := by simp [k, Nat.add_mod]
      _ = (u.1 + m) % m := by rw [hadd]
      _ = u.1 % m := Nat.add_mod_right u.1 m
      _ = u.1 := Nat.mod_eq_of_lt hu_lt
  have hpow_u : ∀ z : E, z ^ (q ^ u.1) = (z ^ (q ^ k)) ^ (q ^ l.1) := by
    intro z
    have hdiv : (q ^ m) ^ ((l.1 + k) / m) * q ^ u.1 = q ^ (k + l.1) := by
      rw [← pow_mul, ← pow_add, ← hmod_lk, Nat.div_add_mod, add_comm l.1 k]
    calc z ^ (q ^ u.1)
        = (z ^ ((q ^ m) ^ ((l.1 + k) / m))) ^ (q ^ u.1) := by rw [hpow_iter]
      _ = z ^ (((q ^ m) ^ ((l.1 + k) / m)) * q ^ u.1) := (pow_mul ..).symm
      _ = z ^ (q ^ (k + l.1)) := by rw [hdiv]
      _ = (z ^ (q ^ k)) ^ (q ^ l.1) := by rw [pow_add, pow_mul]
  rw [mem_quadraticRelMatrixCode_iff]
  refine ⟨type4RelVec E u l a c d b, ?_, rfl⟩
  rw [mem_quadraticRelCode_iff, ← quadraticRelEvalMap_apply, type4RelVec_def, map_sub,
    quadraticRelEvalMap_single_upperTriPair, quadraticRelEvalMap_single_upperTriPair,
    one_smul, one_smul, sub_eq_zero]
  ext i
  simp only [Pi.mul_apply, canonicalBasisWord_blockRowIndex_apply]
  change (x i ^ a.1 * (y i : E)) ^ (q ^ l.1) * (x i ^ b.1 * (y i : E)) ^ (q ^ u.1) =
    (x i ^ c.1 * (y i : E)) ^ (q ^ l.1) * (x i ^ d.1 * (y i : E)) ^ (q ^ u.1)
  rw [hpow_u (x i ^ b.1 * (y i : E)), hpow_u (x i ^ d.1 * (y i : E)),
    ← mul_pow, ← mul_pow]
  congr 1
  calc x i ^ a.1 * (y i : E) * (x i ^ b.1 * (y i : E)) ^ q ^ k
      = x i ^ (a.1 + b.1 * q ^ k) * ((y i : E) * (y i : E) ^ q ^ k) := by
        rw [mul_pow, ← pow_mul, pow_add]; ring
    _ = x i ^ (c.1 + d.1 * q ^ k) * ((y i : E) * (y i : E) ^ q ^ k) := by rw [hmod]
    _ = x i ^ c.1 * (y i : E) * (x i ^ d.1 * (y i : E)) ^ q ^ k := by
        rw [mul_pow, ← pow_mul, pow_add]; ring

/-- Linear dependency among Type 4 matrices sharing the same block pair `(u, l)` and common
auxiliary index pair `(e, f)`. -/
theorem type4Matrix_linear_dependency (E : Type*) [CommRing E] {m r : ℕ} (u l : Fin m)
    (a c d b e f : Fin r) :
    type4Matrix E u l a c d b = type4Matrix E u l a e f b - type4Matrix E u l c e f d := by
  rw [type4Matrix_def, type4Matrix_def, type4Matrix_def, ← relMatrix_sub]
  congr 1
  rw [type4RelVec_def, type4RelVec_def, type4RelVec_def, sub_sub_sub_cancel_right]

end Type4

end Papers.arxiv_2310_20497
