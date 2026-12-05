module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Dolžan, "The unitary Cayley graph of
   a semiring", arXiv:2311.08018v1, https://arxiv.org/abs/2311.08018v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.AntiringMatrix
public import Papers.arxiv_2311_08018.AdjoinZero

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Independence Number of Unitary Cayley Graphs of Matrix Semirings

This module formalizes the lower and upper bounds on the independence number of the unitary Cayley
graph of a matrix semiring, their counterexample disproofs and sharp repairs, and the exact `2 × 2`
Boolean semifield evaluation from Section 3 (lines 398–496) of David Dolžan, *The unitary Cayley
graph of a semiring* (`arXiv:2311.08018v1`):

1. **Zero-row/column matrices (`W₀`) and unconditional inclusion–exclusion bound**:
   `Matrix.HasZeroRowOrCol`, `Matrix.zeroRowOrColFinset`, `Matrix.card_zeroRowOrColFinset`, and
   `SimpleGraph.indepNum_unitaryCayley_matrix_ge_zeroRowOrCol_sum` over any finite entire antiring.
2. **Disproofs and sharp repair of the full lower bound**: even-binomial identity
   `SimpleGraph.even_choose_pow_sum_eq`; disproofs on `ZMod 1`
   (`SimpleGraph.not_printed_lower_bound_unitaryCayley_matrix_zmod_one`), `𝔹[ℤ/2ℤ]`
   (`SimpleGraph.not_printed_exp_bound_monoidAlgebra_boolSemifield_zmod_two`), and
   `AdjoinZero (ZMod 5)`
   (`SimpleGraph.not_repaired_exp_bound_without_unit_sum_adjoinZero_zmod_five`); finite-unit
   absorption (`Units.eq_of_val_add_eq_right`, `Units.eq_of_val_add_eq_left`); and sharp
   repaired bounds (`SimpleGraph.indepNum_unitaryCayley_matrix_ge_of_not_exists_units_add_int`,
   `SimpleGraph.indepNum_unitaryCayley_matrix_ge_of_not_exists_units_add`,
   `SimpleGraph.indepNum_unitaryCayley_matrix_ge_of_subsingleton_units`,
   `SimpleGraph.sixty_five_le_indepNum_monoidAlgebra_boolSemifield_zmod_two`).
3. **Disproof and sharp repair of the cancellative upper bound**: finite cancellative collapse
   (`SimpleGraph.not_indepNum_le_of_finite_isCancelAdd`,
   `SimpleGraph.not_upper_bound_unitaryCayley_matrix_zmod_one`), infinite `ℕ∞`-degree bounds
   (`SimpleGraph.enatCard_neighborSet_zero_unitaryCayley_matrix`,
   `SimpleGraph.le_enatCard_neighborSet_unitaryCayley_matrix`), finite unit-shift upper bound
   (`SimpleGraph.minDegree_unitaryCayley_matrix_eq_of_add_unit_cancel`,
   `SimpleGraph.indepNum_unitaryCayley_matrix_le_of_add_unit_cancel`), and joint witness on
   `AdjoinZero (ZMod 2)` (`SimpleGraph.repaired_bounds_unitaryCayley_matrix_adjoinZero_zmod_two`).
4. **Exact independence number of `Γ(M_2(𝔹))` via Kwok's bound**:
   `SimpleGraph.indepNum_mul_maxDegree_add_card_edgeFinset_le`, `SimpleGraph.boolFinTwoIndepFinset`,
   `SimpleGraph.card_edgeFinset_and_maxDegree_induce_ne_boolAllOnes`, and
   `SimpleGraph.indepNum_unitaryCayley_matrix_fin_two_boolSemifield` (`= 10`).

## Main declarations

* `Matrix.HasZeroRowOrCol`, `Matrix.zeroRowOrColFinset`, `Matrix.card_zeroRowOrColFinset`,
  `Matrix.boolAllOnes`, `MonoidAlgebra.instIsZeroSumFree`,
  `MonoidAlgebra.instNoZeroDivisorsOfIsZeroSumFree`, `MonoidAlgebra.instFintype`,
  `Units.eq_of_val_add_eq_right`, `Units.eq_of_val_add_eq_left`
* `SimpleGraph.isIndepSet_zeroRowOrColFinset`,
  `SimpleGraph.indepNum_unitaryCayley_matrix_ge_zeroRowOrCol_sum`,
  `SimpleGraph.even_choose_pow_sum_eq`,
  `SimpleGraph.not_printed_lower_bound_unitaryCayley_matrix_zmod_one`,
  `SimpleGraph.not_printed_exp_bound_monoidAlgebra_boolSemifield_zmod_two`,
  `SimpleGraph.indepNum_unitaryCayley_matrix_fin_two_adjoinZero_zmod_five_le`,
  `SimpleGraph.not_repaired_exp_bound_without_unit_sum_adjoinZero_zmod_five`,
  `SimpleGraph.indepNum_unitaryCayley_matrix_ge_of_not_exists_units_add_int`,
  `SimpleGraph.indepNum_unitaryCayley_matrix_ge_of_not_exists_units_add`,
  `SimpleGraph.indepNum_unitaryCayley_matrix_ge_of_subsingleton_units`,
  `SimpleGraph.sixty_five_le_indepNum_monoidAlgebra_boolSemifield_zmod_two`
* `SimpleGraph.not_indepNum_le_of_finite_isCancelAdd`,
  `SimpleGraph.enatCard_neighborSet_zero_unitaryCayley_matrix`,
  `SimpleGraph.le_enatCard_neighborSet_unitaryCayley_matrix`,
  `SimpleGraph.minDegree_unitaryCayley_matrix_eq_of_add_unit_cancel`,
  `SimpleGraph.indepNum_unitaryCayley_matrix_le_of_add_unit_cancel`,
  `SimpleGraph.repaired_bounds_unitaryCayley_matrix_adjoinZero_zmod_two`
* `SimpleGraph.indepNum_mul_maxDegree_add_card_edgeFinset_le`,
  `SimpleGraph.boolFinTwoIndepFinset`, `SimpleGraph.isNIndepSet_boolFinTwoIndepFinset`,
  `SimpleGraph.card_edgeFinset_and_maxDegree_induce_ne_boolAllOnes`,
  `SimpleGraph.indepNum_unitaryCayley_matrix_fin_two_boolSemifield`,
  `SimpleGraph.eindepNum_unitaryCayley_matrix_fin_two_boolSemifield`

## Source correspondence

* `arXiv:2311.08018v1`:
  * Theorem 3.13 (lines 402–416): `Matrix.HasZeroRowOrCol`,
    `Matrix.hasZeroRowOrCol_def`, `Matrix.not_hasZeroRowOrCol_iff`, `Matrix.zeroRowOrColFinset`,
    `Matrix.zeroRowOrColFinset_def`, `Matrix.card_zeroRowOrColFinset`,
    `Units.eq_of_val_add_eq_right`, `Units.eq_of_val_add_eq_left`,
    `SimpleGraph.isIndepSet_zeroRowOrColFinset`,
    `SimpleGraph.card_zeroRowOrColFinset_le_indepNum_unitaryCayley_matrix`,
    `SimpleGraph.indepNum_unitaryCayley_matrix_ge_zeroRowOrCol_sum`,
    `SimpleGraph.even_choose_pow_sum_eq`, `SimpleGraph.indepNum_unitaryCayley_matrix_zmod_one`,
    `SimpleGraph.not_printed_lower_bound_unitaryCayley_matrix_zmod_one`,
    `SimpleGraph.card_monoidAlgebra_boolSemifield_zmod_two`,
    `SimpleGraph.card_units_monoidAlgebra_boolSemifield_zmod_two`,
    `SimpleGraph.not_exists_units_add_monoidAlgebra_boolSemifield_zmod_two`,
    `SimpleGraph.not_printed_exp_bound_monoidAlgebra_boolSemifield_zmod_two`,
    `SimpleGraph.indepNum_unitaryCayley_matrix_fin_two_adjoinZero_zmod_five_le`,
    `SimpleGraph.not_repaired_exp_bound_without_unit_sum_adjoinZero_zmod_five`,
    `SimpleGraph.indepNum_unitaryCayley_matrix_ge_of_not_exists_units_add_int`,
    `SimpleGraph.indepNum_unitaryCayley_matrix_ge_of_not_exists_units_add`,
    `SimpleGraph.indepNum_unitaryCayley_matrix_ge_of_subsingleton_units`,
    `SimpleGraph.sixty_five_le_indepNum_monoidAlgebra_boolSemifield_zmod_two`,
    `SimpleGraph.not_indepNum_le_of_finite_isCancelAdd`,
    `SimpleGraph.not_upper_bound_unitaryCayley_matrix_zmod_one`,
    `SimpleGraph.enatCard_neighborSet_zero_unitaryCayley_matrix`,
    `SimpleGraph.le_enatCard_neighborSet_of_add_unit_cancel`,
    `SimpleGraph.le_enatCard_neighborSet_unitaryCayley_matrix`,
    `SimpleGraph.minDegree_unitaryCayley_matrix_eq_of_add_unit_cancel`,
    `SimpleGraph.indepNum_unitaryCayley_matrix_le_of_add_unit_cancel`,
    `SimpleGraph.repaired_bounds_unitaryCayley_matrix_adjoinZero_zmod_two`.
  * Example 3.14 (lines 420–496): `Matrix.boolAllOnes`, `Matrix.boolAllOnes_def`,
    `Matrix.boolAllOnes_apply`, `Matrix.not_hasZeroRowOrCol_boolAllOnes`,
    `SimpleGraph.indepNum_mul_maxDegree_add_card_edgeFinset_le`,
    `SimpleGraph.boolFinTwoIndepFinset`, `SimpleGraph.boolFinTwoIndepFinset_def`,
    `SimpleGraph.isNIndepSet_boolFinTwoIndepFinset`,
    `SimpleGraph.adj_boolAllOnes_of_notMem_boolFinTwoIndepFinset`,
    `SimpleGraph.card_edgeFinset_and_maxDegree_induce_ne_boolAllOnes`,
    `SimpleGraph.indepNum_unitaryCayley_matrix_fin_two_boolSemifield`,
    `SimpleGraph.eindepNum_unitaryCayley_matrix_fin_two_boolSemifield`.

## Formalization notes

* **Note #4 — Three refinements in the lower bound of Theorem 3.13 (lines 404, 411–413)**:
  (4a) on `ZMod 1` at `k = 2`, `W₀ = W₁ = {0}`, so `indepNum = 1 < 2`
  (`SimpleGraph.not_printed_lower_bound_unitaryCayley_matrix_zmod_one`); (4b) line 413 substitutes
  `x = |S^*|^{2k}` instead of `x = |S^*|^k`, giving `305 > 256 = |M_2(S)|` on `S = 𝔹[ℤ/2ℤ]`
  (`|S| = 4, |S^*| = 2`) at `k = 2` despite `S` satisfying the unit-sum condition
  (`SimpleGraph.not_printed_exp_bound_monoidAlgebra_boolSemifield_zmod_two`); (4c) lines 411–412
  omit `¬ ∃ u, v ∈ S^*, u + v ∈ S^* \ {u, v}`, failing on `AdjoinZero (ZMod 5)` at `k = 2` where
  `indepNum ≤ 356 < 377 = |W₀| + |S^*|^4`
  (`SimpleGraph.not_repaired_exp_bound_without_unit_sum_adjoinZero_zmod_five`). Adding
  `[Nontrivial S]`, replacing `|S^*|^{2k}` by `|S^*|^k`, and imposing the unit-sum condition
  repairs the bound (`SimpleGraph.indepNum_unitaryCayley_matrix_ge_of_not_exists_units_add`).
* **Note #5 — Collapse of finite cancellative antirings in Theorem 3.13 (lines 405, 415)**:
  every finite additively cancellative antiring has `|S| = 1` and `indepNum = 1`, whereas
  `|S|^{k^2} - k! |S^*|^k = 1 - k! ≤ -1` in `ℤ` (`0` in `ℕ`) for `k ≥ 2`
  (`SimpleGraph.not_indepNum_le_of_finite_isCancelAdd`). The degree bound holds on infinite
  cancellative antirings (`SimpleGraph.le_enatCard_neighborSet_unitaryCayley_matrix`) and on finite
  nontrivial entire antirings under `x + u ≠ x` and `x + u = x + v → u = v`
  (`SimpleGraph.indepNum_unitaryCayley_matrix_le_of_add_unit_cancel`), witnessed jointly on
  `AdjoinZero (ZMod 2)` (`SimpleGraph.repaired_bounds_unitaryCayley_matrix_adjoinZero_zmod_two`).
-/

@[expose] public section

namespace Papers.arxiv_2311_08018

/-! ### 1. Zero-Row/Column Matrices and Inclusion–Exclusion Cardinality -/

namespace Matrix

open scoped _root_.Matrix

/-- A matrix `A : Matrix m n α` has a zero row or a zero column if every entry in some row `i` is
`0` or every entry in some column `j` is `0`. -/
def HasZeroRowOrCol {m n α : Type*} [Zero α] (A : Matrix m n α) : Prop :=
  (∃ i : m, ∀ j : n, A i j = 0) ∨ (∃ j : n, ∀ i : m, A i j = 0)

/-- Definitional expansion of `Matrix.HasZeroRowOrCol`. -/
theorem hasZeroRowOrCol_def {m n α : Type*} [Zero α] (A : Matrix m n α) :
    HasZeroRowOrCol A = ((∃ i : m, ∀ j : n, A i j = 0) ∨ (∃ j : n, ∀ i : m, A i j = 0)) := rfl

/-- Negation of `Matrix.HasZeroRowOrCol`: every row and every column contains a nonzero entry. -/
theorem not_hasZeroRowOrCol_iff {m n α : Type*} [Zero α] {A : Matrix m n α} :
    ¬ HasZeroRowOrCol A ↔ (∀ i : m, ∃ j : n, A i j ≠ 0) ∧ (∀ j : n, ∃ i : m, A i j ≠ 0) := by
  rw [hasZeroRowOrCol_def]; push Not; rfl

@[simp]
theorem hasZeroRowOrCol_zero {m n α : Type*} [Zero α] [Nonempty m] :
    HasZeroRowOrCol (0 : Matrix m n α) :=
  Or.inl ⟨Classical.arbitrary m, fun _ ↦ rfl⟩

@[simp, grind =]
theorem hasZeroRowOrCol_transpose {m n α : Type*} [Zero α] (A : Matrix m n α) :
    HasZeroRowOrCol Aᵀ ↔ HasZeroRowOrCol A := by simp [hasZeroRowOrCol_def, or_comm]

/-- The `Finset` of `k × k` matrices over a finite type `α` with `0` that have at least one zero
row or zero column. -/
noncomputable def zeroRowOrColFinset (k : ℕ) (α : Type*) [Zero α] [Fintype α] :
    Finset (Matrix (Fin k) (Fin k) α) :=
  @Finset.filter (Matrix (Fin k) (Fin k) α) HasZeroRowOrCol (Classical.decPred _) Finset.univ

/-- Definitional expansion of `Matrix.zeroRowOrColFinset`. -/
theorem zeroRowOrColFinset_def (k : ℕ) (α : Type*) [Zero α] [Fintype α] :
    zeroRowOrColFinset k α =
      @Finset.filter (Matrix (Fin k) (Fin k) α) HasZeroRowOrCol
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_zeroRowOrColFinset {k : ℕ} {α : Type*} [Zero α] [Fintype α]
    {A : Matrix (Fin k) (Fin k) α} :
    A ∈ zeroRowOrColFinset k α ↔ HasZeroRowOrCol A := by
  rw [zeroRowOrColFinset_def, @Finset.mem_filter]; exact and_iff_right (Finset.mem_univ A)

private lemma card_matrix_fin (k : ℕ) (α : Type*) [Fintype α] :
    Fintype.card (Matrix (Fin k) (Fin k) α) = Fintype.card α ^ (k ^ 2) := by
  change Fintype.card (Fin k → Fin k → α) = Fintype.card α ^ (k ^ 2)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, sq]

private lemma card_nonzero_fun {ι α : Type*} [Zero α] [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] :
    (Fintype.card {f : ι → α // f ≠ 0} : ℤ) = (Fintype.card α : ℤ) ^ Fintype.card ι - 1 := by
  have hcompl : Fintype.card {f : ι → α // f ≠ 0} =
      Fintype.card (ι → α) - Fintype.card {f : ι → α // f = 0} :=
    Fintype.card_subtype_compl (fun f : ι → α ↦ f = 0)
  have h0 : Fintype.card {f : ι → α // f = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun x ↦ Subtype.ext x.2⟩
  have hpos : 1 ≤ Fintype.card (ι → α) := Fintype.card_pos_iff.mpr ⟨0⟩
  rw [h0, Fintype.card_fun] at hcompl; rw [Fintype.card_fun] at hpos; rw [← Nat.cast_pow]; omega

/-- Inclusion–exclusion cardinality of `Matrix.zeroRowOrColFinset k α` in `ℤ`: for every `k : ℕ`
and finite type `α` with `0`, the number of `k × k` matrices over `α` having at least one zero row
or zero column equals `|α|^{k^2} - ∑_{i=0}^k \binom{k}{i} (-1)^i (|α|^{k-i} - 1)^k`. -/
theorem card_zeroRowOrColFinset (k : ℕ) (α : Type*) [Zero α] [Fintype α] :
    ((zeroRowOrColFinset k α).card : ℤ) =
      (Fintype.card α : ℤ) ^ (k ^ 2) -
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℤ) * (-1) ^ i * ((Fintype.card α : ℤ) ^ (k - i) - 1) ^ k := by
  classical
  let NR := {A : Matrix (Fin k) (Fin k) α // ∀ i : Fin k, ∃ j : Fin k, A i j ≠ 0}
  let S : Fin k → Finset NR := fun j ↦ Finset.univ.filter (fun A : NR ↦ ∀ i : Fin k, A.1 i j = 0)
  let W₀' := Finset.univ.filter (fun A : Matrix (Fin k) (Fin k) α ↦ ¬ HasZeroRowOrCol A)
  have hpart : (zeroRowOrColFinset k α).card + W₀'.card = Fintype.card α ^ (k ^ 2) := by
    have h1 : zeroRowOrColFinset k α = Finset.univ.filter HasZeroRowOrCol := by ext A; simp
    rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_univ, card_matrix_fin]
  have hbij : W₀'.card = ((Finset.univ : Finset (Fin k)).inf fun j ↦ (S j)ᶜ).card :=
    Finset.card_bij (fun A hA ↦ ⟨A, (not_hasZeroRowOrCol_iff.mp (Finset.mem_filter.mp hA).2).1⟩)
      (fun A hA ↦ Finset.mem_inf.mpr fun j _ ↦ Finset.mem_compl.mpr fun hm ↦
        let ⟨i, hi⟩ := (not_hasZeroRowOrCol_iff.mp (Finset.mem_filter.mp hA).2).2 j
        hi ((Finset.mem_filter.mp hm).2 i))
      (fun _ _ _ _ hEq ↦ congrArg Subtype.val hEq) fun B hB ↦
        ⟨B.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_hasZeroRowOrCol_iff.mpr ⟨B.2, fun j ↦ by
          have hj := Finset.mem_compl.mp (Finset.mem_inf.mp hB j (Finset.mem_univ j))
          rw [Finset.mem_filter, and_iff_right (Finset.mem_univ B)] at hj
          push Not at hj; exact hj⟩⟩, rfl⟩
  have hinf : ∀ t : Finset (Fin k),
      ((t.inf S).card : ℤ) = ((Fintype.card α : ℤ) ^ (k - t.card) - 1) ^ k := fun t ↦ by
    let e : (Fin k → {r : {j : Fin k // j ∉ t} → α // r ≠ 0}) ≃ {A : NR // A ∈ t.inf S} :=
      { toFun := fun f ↦ ⟨⟨fun i j ↦ if h : j ∉ t then (f i).1 ⟨j, h⟩ else 0, fun i ↦ by
            have ⟨⟨j, hj⟩, hfj⟩ : ∃ x, (f i).1 x ≠ 0 := by
              by_contra! hall; exact (f i).2 (funext hall)
            exact ⟨j, by simpa [hj] using hfj⟩⟩,
          Finset.mem_inf.mpr fun j hjt ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun i ↦ by simp [hjt]⟩⟩
        invFun := fun A i ↦ ⟨fun j ↦ A.1.1 i j.1, fun h0 ↦ by
          obtain ⟨j, hj_ne⟩ := A.1.2 i
          by_cases hjt : j ∈ t
          · exact hj_ne ((Finset.mem_filter.mp (Finset.mem_inf.mp A.2 j hjt)).2 i)
          · exact hj_ne (congrFun h0 ⟨j, hjt⟩)⟩
        left_inv := fun f ↦ funext fun i ↦ Subtype.ext <| funext fun ⟨j, hj⟩ ↦ by simp [hj]
        right_inv := fun A ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
          by_cases hjt : j ∈ t
          · simp [hjt, (Finset.mem_filter.mp (Finset.mem_inf.mp A.2 j hjt)).2 i]
          · simp [hjt] }
    rw [← Fintype.card_coe (t.inf S), Fintype.card_congr e.symm, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, card_nonzero_fun, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_coe]
  have hie : (W₀'.card : ℤ) = ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℤ) * (-1) ^ i * ((Fintype.card α : ℤ) ^ (k - i) - 1) ^ k := by
    rw [hbij, Finset.inclusion_exclusion_card_inf_compl, Finset.powerset_card_biUnion,
      Finset.card_fin,
      Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_powersetCard_of_ne hne _ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl (fun t ht ↦ by rw [hinf t, (Finset.mem_powersetCard.mp ht).2]),
      Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul, mul_assoc]
  have hcast : ((zeroRowOrColFinset k α).card : ℤ) + (W₀'.card : ℤ) =
      (Fintype.card α : ℤ) ^ (k ^ 2) := by exact_mod_cast hpart
  linarith

end Matrix

/-! ### 2. Zero-Sum-Free Monoid Algebras and Finite-Unit Absorption -/

namespace MonoidAlgebra

/-- When `R` is zero-sum-free, `MonoidAlgebra R M` is zero-sum-free. -/
scoped instance instIsZeroSumFree {R M : Type*} [Semiring R] [IsZeroSumFree R] :
    IsZeroSumFree (_root_.MonoidAlgebra R M) :=
  _root_.MonoidAlgebra.coeffAddEquiv.symm.isZeroSumFree

/-- Over a zero-sum-free entire semiring `R` and any magma `M`, `MonoidAlgebra R M` has no zero
divisors. -/
scoped instance instNoZeroDivisorsOfIsZeroSumFree {R M : Type*} [Semiring R] [NoZeroDivisors R]
    [IsZeroSumFree R] [Mul M] : NoZeroDivisors (_root_.MonoidAlgebra R M) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    classical
    by_contra! hne
    obtain ⟨m₁, hm₁⟩ := Finsupp.support_nonempty_iff.mpr (by simpa using hne.1 : x.coeff ≠ 0)
    obtain ⟨m₂, hm₂⟩ := Finsupp.support_nonempty_iff.mpr (by simpa using hne.2 : y.coeff ≠ 0)
    have hcoeff : (x * y).coeff (m₁ * m₂) = 0 := by simp [hxy]
    rw [_root_.MonoidAlgebra.coeff_mul, Finsupp.sum,
      Finset.sum_eq_zero_iff_of_isZeroSumFree] at hcoeff
    have h1 := hcoeff m₁ hm₁
    rw [Finsupp.sum, Finset.sum_eq_zero_iff_of_isZeroSumFree] at h1
    have h2 := h1 m₂ hm₂; simp only [↓reduceIte] at h2
    exact (mul_eq_zero.mp h2).elim (Finsupp.mem_support_iff.mp hm₁)
      (Finsupp.mem_support_iff.mp hm₂)

/-- When both `R` and `M` are finite, `MonoidAlgebra R M` is a `Fintype` via `M → R`. -/
noncomputable scoped instance instFintype {R M : Type*} [Semiring R] [Fintype R] [Fintype M]
    [DecidableEq M] : Fintype (_root_.MonoidAlgebra R M) :=
  Fintype.ofEquiv (M → R) (_root_.MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite).symm

end MonoidAlgebra

open scoped Papers.arxiv_2311_08018.MonoidAlgebra

/-- In any semiring `S` whose unit group `Sˣ` is finite, `(u : S) + v = v` forces `u = v`. -/
theorem Units.eq_of_val_add_eq_right {S : Type*} [Semiring S] [Finite Sˣ] {u v : Sˣ}
    (h : (u : S) + v = v) : u = v := by
  let w : Sˣ := u * v⁻¹
  have hw1 : (w : S) + 1 = 1 := by simpa [w, add_mul] using congrArg (· * ((v⁻¹ : Sˣ) : S)) h
  have h1w : 1 + (w : S) = 1 := (add_comm _ _).trans hw1
  have hpow : ∀ n : ℕ, 1 + ((w ^ (n + 1) : Sˣ) : S) = 1 := fun n ↦ by
    induction n with
    | zero => simpa using h1w
    | succ n ih =>
      have hmul : (w : S) + ((w ^ (n + 2) : Sˣ) : S) = (w : S) := by
        calc
          (w : S) + ((w ^ (n + 2) : Sˣ) : S) = (w : S) * (1 + ((w ^ (n + 1) : Sˣ) : S)) := by
            rw [mul_add, mul_one, ← Units.val_mul, ← pow_succ']
          _ = (w : S) := by rw [ih, mul_one]
      rw [← h1w, add_assoc, hmul]
  have hpos : 0 < orderOf w := (isOfFinOrder_of_finite w).orderOf_pos
  have hw_eq : w = 1 := by
    rcases eq_or_ne (orderOf w) 1 with h1 | hgt
    · rw [← pow_one w, ← h1, pow_orderOf_eq_one w]
    · have hinv_pow : w ^ (orderOf w - 2 + 1) = w⁻¹ := (inv_eq_of_mul_eq_one_left <| by
        rw [← pow_succ w, show orderOf w - 2 + 1 + 1 = orderOf w by omega,
          pow_orderOf_eq_one w]).symm
      have h1_inv : 1 + ((w⁻¹ : Sˣ) : S) = 1 := by simpa [hinv_pow] using hpow (orderOf w - 2)
      have hinv_eq : 1 + ((w⁻¹ : Sˣ) : S) = (w⁻¹ : Sˣ) := by
        simpa [mul_add] using congrArg (((w⁻¹ : Sˣ) : S) * ·) hw1
      exact inv_eq_one.mp (Units.ext (hinv_eq.symm.trans h1_inv))
  calc
    u = w * v := by simp [w]
    _ = v := by rw [hw_eq, one_mul]

/-- In any semiring `S` whose unit group `Sˣ` is finite, `(u : S) + v = u` forces `u = v`. -/
theorem Units.eq_of_val_add_eq_left {S : Type*} [Semiring S] [Finite Sˣ] {u v : Sˣ}
    (h : (u : S) + v = u) : u = v :=
  (Units.eq_of_val_add_eq_right ((add_comm (v : S) u).trans h)).symm

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 3. Unconditional `W₀` Independence Bound and Note #4 Disproofs -/

section UnconditionalZeroRowOrCol

private lemma not_hasZeroRowOrCol_add_monomial {k : ℕ} {S : Type*} [Semiring S] [Nontrivial S]
    [IsZeroSumFree S] (A : Matrix (Fin k) (Fin k) S) (d : Fin k → Sˣ) (σ : Equiv.Perm (Fin k)) :
    ¬ Matrix.HasZeroRowOrCol (A + Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S) := by
  rw [Matrix.not_hasZeroRowOrCol_iff]
  refine ⟨fun i ↦ ⟨σ i, fun h0 ↦ ?_⟩, fun j ↦ ⟨σ⁻¹ j, fun h0 ↦ ?_⟩⟩
  · simp only [Matrix.add_apply, Matrix.diagonal_mul_permMatrix_apply, ↓reduceIte] at h0
    exact Units.ne_zero (d i) (IsZeroSumFree.eq_zero_of_add_eq_zero_right h0)
  · have hσj : σ (σ⁻¹ j) = j := σ.apply_symm_apply j
    simp only [Matrix.add_apply, Matrix.diagonal_mul_permMatrix_apply, hσj, ↓reduceIte] at h0
    exact Units.ne_zero (d (σ⁻¹ j)) (IsZeroSumFree.eq_zero_of_add_eq_zero_right h0)

/-- Over any finite entire zero-sum-free semiring `S`, `Matrix.zeroRowOrColFinset k S` is an
independent set in `SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)` for every `k : ℕ`. -/
theorem isIndepSet_zeroRowOrColFinset {S : Type*} [Semiring S] [Fintype S] [NoZeroDivisors S]
    [IsZeroSumFree S] (k : ℕ) :
    (unitaryCayley (Matrix (Fin k) (Fin k) S)).IsIndepSet (Matrix.zeroRowOrColFinset k S) := by
  intro A hA B hB hAB hadj
  rw [Finset.mem_coe, Matrix.mem_zeroRowOrColFinset] at hA hB
  rcases subsingleton_or_nontrivial S with _ | _
  · exact hAB (Matrix.ext fun _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨_, U, hU, hAU | hBU⟩ := unitaryCayley_adj.mp hadj <;>
    obtain ⟨d, σ, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix U).mp hU
  · exact not_hasZeroRowOrCol_add_monomial A d σ (hAU ▸ hB)
  · exact not_hasZeroRowOrCol_add_monomial B d σ (hBU ▸ hA)

/-- Over any finite entire zero-sum-free semiring `S`, `(Matrix.zeroRowOrColFinset k S).card` is at
most `(unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum`. -/
theorem card_zeroRowOrColFinset_le_indepNum_unitaryCayley_matrix {S : Type*} [Semiring S]
    [Fintype S] [NoZeroDivisors S] [IsZeroSumFree S] (k : ℕ) :
    (Matrix.zeroRowOrColFinset k S).card ≤
      (unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum :=
  (isIndepSet_zeroRowOrColFinset k).card_le_indepNum

/-- Unconditional zero-row/column lower bound: for every finite entire zero-sum-free semiring `S`
and `k : ℕ` (with no nontriviality or unit-sum assumption),
`|S|^{k^2} - ∑_{i=0}^k \binom{k}{i} (-1)^i (|S|^{k-i} - 1)^k ≤ indepNum`. -/
theorem indepNum_unitaryCayley_matrix_ge_zeroRowOrCol_sum {S : Type*} [Semiring S] [Fintype S]
    [NoZeroDivisors S] [IsZeroSumFree S] (k : ℕ) :
    (Fintype.card S : ℤ) ^ (k ^ 2) -
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℤ) * (-1) ^ i * ((Fintype.card S : ℤ) ^ (k - i) - 1) ^ k ≤
      ((unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum : ℤ) := by
  rw [← Matrix.card_zeroRowOrColFinset k S]
  exact_mod_cast card_zeroRowOrColFinset_le_indepNum_unitaryCayley_matrix k

end UnconditionalZeroRowOrCol

section BinomialParityAndDisproofs

/-- Binomial parity identity in `ℚ`: for every `k : ℕ` and `x : ℚ`,
`∑_{j=1}^{⌊k/2⌋} \binom{k}{2j} x^{2j} = ((1 + x)^k + (1 - x)^k) / 2 - 1`. -/
theorem even_choose_pow_sum_eq (k : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.Icc 1 (k / 2), (k.choose (2 * j) : ℚ) * x ^ (2 * j) =
      ((1 + x) ^ k + (1 - x) ^ k) / 2 - 1 := by
  have hsum : (1 + x) ^ k + (1 - x) ^ k =
      ∑ m ∈ Finset.range (k + 1), (k.choose m : ℚ) * (x ^ m + (-x) ^ m) := by
    rw [show 1 + x = x + 1 from add_comm 1 x, show 1 - x = -x + 1 by ring, add_pow, add_pow,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℚ) * (x ^ m + (-x) ^ m) =
      ∑ m ∈ (Finset.range (k + 1)).filter Even, 2 * ((k.choose m : ℚ) * x ^ m) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) Even]
    have hodd : ∑ m ∈ (Finset.range (k + 1)).filter (fun m ↦ ¬ Even m),
        (k.choose m : ℚ) * (x ^ m + (-x) ^ m) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [(Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hm).2).neg_pow]; ring
    rw [hodd, add_zero]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2.neg_pow]; ring
  have hbij : ∑ j ∈ Finset.range (k / 2 + 1), 2 * ((k.choose (2 * j) : ℚ) * x ^ (2 * j)) =
      ∑ m ∈ (Finset.range (k + 1)).filter Even, 2 * ((k.choose m : ℚ) * x ^ m) :=
    Finset.sum_bij (fun j _ ↦ 2 * j)
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega), even_two_mul j⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ let ⟨hm_lt, j, _⟩ := Finset.mem_filter.mp hm
        ⟨j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hm_lt; omega), by omega⟩)
      (fun _ _ ↦ rfl)
  have hrange : Finset.range (k / 2 + 1) = insert 0 (Finset.Icc 1 (k / 2)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsum, hsplit, ← hbij, hrange, Finset.sum_insert (by simp)]
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, ← Finset.mul_sum]
  ring

private lemma indepNum_bot_of_subsingleton {α : Type*} [Finite α] [Nonempty α] [Subsingleton α] :
    (⊥ : SimpleGraph α).indepNum = 1 := by
  have := Fintype.ofFinite α
  have h1 : Fintype.card α = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary α, fun x ↦ Subsingleton.elim x _⟩
  rw [← toNat_eindepNum, eindepNum_bot, ENat.card_eq_coe_fintype_card, h1]; rfl

/-- Over the trivial semiring `ZMod 1`, `unitaryCayley (Matrix (Fin k) (Fin k) (ZMod 1))` has
independence number `1` for every `k : ℕ`. -/
theorem indepNum_unitaryCayley_matrix_zmod_one (k : ℕ) :
    (unitaryCayley (Matrix (Fin k) (Fin k) (ZMod 1))).indepNum = 1 := by
  have : Subsingleton (Matrix (Fin k) (Fin k) (ZMod 1)) :=
    ⟨fun _ _ ↦ Matrix.ext fun _ _ ↦ Subsingleton.elim _ _⟩
  rw [unitaryCayley_of_subsingleton, indepNum_bot_of_subsingleton]

/-- Subsingleton counterexample on `ZMod 1` at `k = 2`: `ZMod 1` is a finite commutative entire
zero-sum-free semiring satisfying the unit-sum condition, yet
`(unitaryCayley (M_2(ZMod 1))).indepNum` is `1` whereas the lower-bound formula evaluates to `2`. -/
theorem not_printed_lower_bound_unitaryCayley_matrix_zmod_one :
    NoZeroDivisors (ZMod 1) ∧ IsZeroSumFree (ZMod 1) ∧
      (¬ ∃ u v : (ZMod 1)ˣ,
        IsUnit ((u : ZMod 1) + v) ∧ (u : ZMod 1) + v ≠ u ∧ (u : ZMod 1) + v ≠ v) ∧
      ¬ ((Fintype.card (ZMod 1) : ℚ) ^ (2 ^ 2) -
          ∑ i ∈ Finset.range (2 + 1),
            ((2 : ℕ).choose i : ℚ) * (-1) ^ i *
              ((Fintype.card (ZMod 1) : ℚ) ^ (2 - i) - 1) ^ 2 +
          ((1 + (Fintype.card (ZMod 1)ˣ : ℚ) ^ (2 * 2)) ^ 2 +
            (1 - (Fintype.card (ZMod 1)ˣ : ℚ) ^ (2 * 2)) ^ 2) / 2 - 1 ≤
        ((unitaryCayley (Matrix (Fin 2) (Fin 2) (ZMod 1))).indepNum : ℚ)) := by
  have hzsf : IsZeroSumFree (ZMod 1) :=
    (isZeroSumFree_iff (ZMod 1)).mpr fun _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hcard_u : Fintype.card (ZMod 1)ˣ = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨1, fun u ↦ Units.ext (Subsingleton.elim _ _)⟩
  refine ⟨inferInstance, hzsf, fun ⟨_, _, _, hne, _⟩ ↦ hne (Subsingleton.elim _ _), ?_⟩
  rw [ZMod.card 1, hcard_u, indepNum_unitaryCayley_matrix_zmod_one]
  norm_num [Finset.sum_range_succ]

/-- `MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))` has `4` elements. -/
theorem card_monoidAlgebra_boolSemifield_zmod_two :
    Fintype.card (MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))) = 4 := by
  rw [Fintype.card_congr (MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite),
    Fintype.card_fun, BoolSemifield.card_eq_two, Fintype.card_multiplicative, ZMod.card 2]; decide

private noncomputable def boolZMod2PairEquiv :
    MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2)) ≃ (BoolSemifield × BoolSemifield) where
  toFun x := (x.coeff 1, x.coeff (Multiplicative.ofAdd (1 : ZMod 2)))
  invFun p := MonoidAlgebra.single 1 p.1 +
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) p.2
  left_inv x := MonoidAlgebra.coeff_inj.mp <| Finsupp.ext fun m ↦ by
    rcases Fin.exists_fin_two.mp ⟨Multiplicative.toAdd m, rfl⟩ with h0 | h1
    · obtain rfl : m = 1 := (Multiplicative.toAdd (α := ZMod 2)).injective h0
      simp [MonoidAlgebra.coeff_single]
    · obtain rfl : m = Multiplicative.ofAdd (1 : ZMod 2) :=
        (Multiplicative.toAdd (α := ZMod 2)).injective h1
      simp [MonoidAlgebra.coeff_single]
  right_inv _ := by ext <;> simp [MonoidAlgebra.coeff_single]

private lemma isUnit_monoidAlgebra_boolSemifield_zmod_two_iff
    (x : MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))) :
    IsUnit x ↔ boolZMod2PairEquiv x = (1, 0) ∨ boolZMod2PairEquiv x = (0, 1) := by
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg_ne : (1 : Multiplicative (ZMod 2)) ≠ g₁ := by decide
  have hg₁_sq : g₁ * g₁ = 1 := by decide
  have hmul : ∀ a b : MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2)),
      boolZMod2PairEquiv (a * b) =
        ((boolZMod2PairEquiv a).1 * (boolZMod2PairEquiv b).1 +
            (boolZMod2PairEquiv a).2 * (boolZMod2PairEquiv b).2,
          (boolZMod2PairEquiv a).1 * (boolZMod2PairEquiv b).2 +
            (boolZMod2PairEquiv a).2 * (boolZMod2PairEquiv b).1) := fun a b ↦ by
    have hpair : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, g₁} := by decide
    have hg₁_inv : g₁⁻¹ = g₁ := inv_eq_of_mul_eq_one_right hg₁_sq
    have hcoeff : ∀ m : Multiplicative (ZMod 2),
        (a * b).coeff m = a.coeff 1 * b.coeff m + a.coeff g₁ * b.coeff (g₁ * m) := fun m ↦ by
      rw [MonoidAlgebra.coeff_mul_apply_left,
        Finsupp.sum_fintype _ _ (fun h ↦ zero_mul (b.coeff (h⁻¹ * m))),
        hpair, Finset.sum_pair hg_ne, inv_one, one_mul, hg₁_inv]
    exact Prod.ext (hcoeff 1) (by simpa [boolZMod2PairEquiv, g₁, hg₁_sq] using hcoeff g₁)
  have hconv : ∀ p : BoolSemifield × BoolSemifield,
      (∃ q : BoolSemifield × BoolSemifield,
        (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1) = ((1, 0) : BoolSemifield × BoolSemifield)) ↔
        p = (1, 0) ∨ p = (0, 1) := by decide
  have hone : boolZMod2PairEquiv 1 = (1, 0) := by
    simp [boolZMod2PairEquiv, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  rw [isUnit_iff_exists_inv, ← hconv (boolZMod2PairEquiv x)]
  exact ⟨fun ⟨y, hxy⟩ ↦ ⟨boolZMod2PairEquiv y, by rw [← hmul, hxy, hone]⟩,
    fun ⟨q, hq⟩ ↦ ⟨boolZMod2PairEquiv.symm q, boolZMod2PairEquiv.injective
      (by rw [hmul, Equiv.apply_symm_apply, hone, hq])⟩⟩

/-- The unit group of `MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))` has `2` elements. -/
theorem card_units_monoidAlgebra_boolSemifield_zmod_two :
    Fintype.card (MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2)))ˣ = 2 := by
  let S := MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))
  let f : Sˣ → {p : BoolSemifield × BoolSemifield // p = (1, 0) ∨ p = (0, 1)} := fun u ↦
    ⟨boolZMod2PairEquiv u.val, (isUnit_monoidAlgebra_boolSemifield_zmod_two_iff _).mp u.isUnit⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ Units.ext (boolZMod2PairEquiv.injective (congrArg Subtype.val h)), fun ⟨p, hp⟩ ↦
      ⟨((isUnit_monoidAlgebra_boolSemifield_zmod_two_iff (boolZMod2PairEquiv.symm p)).mpr
        (by simpa using hp)).unit, Subtype.ext (by simp [f])⟩⟩
  rw [Fintype.card_of_bijective hbij]; decide

/-- `MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))` has no units `u, v` whose sum `u + v`
is a unit distinct from both `u` and `v`. -/
theorem not_exists_units_add_monoidAlgebra_boolSemifield_zmod_two :
    ¬ ∃ u v : (MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2)))ˣ,
      IsUnit ((u : MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))) + v) ∧
        (u : MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))) + v ≠ u ∧
        (u : MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))) + v ≠ v := by
  let S := MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))
  rintro ⟨u, v, huv, hne_u, _⟩
  have hadd : boolZMod2PairEquiv ((u : S) + (v : S)) =
      boolZMod2PairEquiv u + boolZMod2PairEquiv v := rfl
  have hu := (isUnit_monoidAlgebra_boolSemifield_zmod_two_iff _).mp u.isUnit
  have hv := (isUnit_monoidAlgebra_boolSemifield_zmod_two_iff _).mp v.isUnit
  have hw := hadd ▸ (isUnit_monoidAlgebra_boolSemifield_zmod_two_iff _).mp huv
  have hdec : ∀ p q : BoolSemifield × BoolSemifield,
      (p = (1, 0) ∨ p = (0, 1)) → (q = (1, 0) ∨ q = (0, 1)) →
      (p + q = (1, 0) ∨ p + q = (0, 1)) → p + q = p := by decide
  exact hne_u (boolZMod2PairEquiv.injective (hadd.trans (hdec _ _ hu hv hw)))

/-- Disproof of the printed `|Sˣ|^{2k}` exponent on
`S = MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))` at `k = 2`: `S` is a finite nontrivial
commutative entire zero-sum-free semiring satisfying the unit-sum condition (`|S| = 4`,
`|Sˣ| = 2`), yet the printed formula evaluates to `305` while `M_2(S)` has only `256` matrices in
total (`indepNum ≤ 256 < 305`). -/
theorem not_printed_exp_bound_monoidAlgebra_boolSemifield_zmod_two :
    let S := MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))
    Nontrivial S ∧ NoZeroDivisors S ∧ IsZeroSumFree S ∧
      (¬ ∃ u v : Sˣ, IsUnit ((u : S) + v) ∧ (u : S) + v ≠ u ∧ (u : S) + v ≠ v) ∧
      (unitaryCayley (Matrix (Fin 2) (Fin 2) S)).indepNum ≤ 256 ∧
      ¬ ((Fintype.card S : ℚ) ^ (2 ^ 2) -
          ∑ i ∈ Finset.range (2 + 1),
            ((2 : ℕ).choose i : ℚ) * (-1) ^ i * ((Fintype.card S : ℚ) ^ (2 - i) - 1) ^ 2 +
          ((1 + (Fintype.card Sˣ : ℚ) ^ (2 * 2)) ^ 2 +
            (1 - (Fintype.card Sˣ : ℚ) ^ (2 * 2)) ^ 2) / 2 - 1 ≤
        ((unitaryCayley (Matrix (Fin 2) (Fin 2) S)).indepNum : ℚ)) := by
  intro S
  obtain ⟨Z, hZ⟩ := (unitaryCayley (Matrix (Fin 2) (Fin 2) S)).exists_isNIndepSet_indepNum
  have hind_le : (unitaryCayley (Matrix (Fin 2) (Fin 2) S)).indepNum ≤ 256 := by
    have hle : Z.card ≤ Fintype.card (Matrix (Fin 2) (Fin 2) S) := Z.card_le_univ
    rw [hZ.card_eq, Matrix.card_matrix_fin, card_monoidAlgebra_boolSemifield_zmod_two] at hle
    exact le_trans hle (by decide)
  refine ⟨inferInstance, inferInstance, inferInstance,
    not_exists_units_add_monoidAlgebra_boolSemifield_zmod_two, hind_le, ?_⟩
  rw [card_monoidAlgebra_boolSemifield_zmod_two, card_units_monoidAlgebra_boolSemifield_zmod_two]
  intro hbad; norm_num [Finset.sum_range_succ] at hbad; omega

private def adjoinZeroUnzero {R : Type*} [Zero R] : AdjoinZero R → R
  | .zero => 0
  | .of a => a

private lemma of_adjoinZeroUnzero {R : Type*} [Zero R] {x : AdjoinZero R} (hx : x ≠ 0) :
    AdjoinZero.of (adjoinZeroUnzero x) = x := by
  cases x with | zero => exact absurd rfl hx | of _ => rfl

private lemma offDiag_ne_zero_of_not_hasZeroRowOrCol {α : Type*} [Zero α]
    {A : Matrix (Fin 2) (Fin 2) α} (hA : ¬ Matrix.HasZeroRowOrCol A)
    (hdiag : A 0 0 = 0 ∨ A 1 1 = 0) : A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 := by
  obtain ⟨hrow, hcol⟩ := Matrix.not_hasZeroRowOrCol_iff.mp hA
  rcases hdiag with h00 | h11
  · obtain ⟨j, hj⟩ := hrow 0; obtain ⟨i, hi⟩ := hcol 0
    exact ⟨by fin_cases j; exacts [absurd h00 hj, hj], by fin_cases i; exacts [absurd h00 hi, hi]⟩
  · obtain ⟨i, hi⟩ := hcol 1; obtain ⟨j, hj⟩ := hrow 1
    exact ⟨by fin_cases i; exacts [hi, absurd h11 hi], by fin_cases j; exacts [hj, absurd h11 hj]⟩

private lemma adj_adjoinZero_zmod_five_of_perm
    {A B : Matrix (Fin 2) (Fin 2) (AdjoinZero (ZMod 5))} (σ : Equiv.Perm (Fin 2))
    (hAB : A ≠ B) (hoff : ∀ i j : Fin 2, σ i ≠ j → A i j = B i j)
    (hA_nz : ∀ i : Fin 2, A i (σ i) ≠ 0) (hB_nz : ∀ i : Fin 2, B i (σ i) ≠ 0)
    (hdiff : adjoinZeroUnzero (A 1 (σ 1)) - adjoinZeroUnzero (A 0 (σ 0)) =
      adjoinZeroUnzero (B 1 (σ 1)) - adjoinZeroUnzero (B 0 (σ 0))) :
    (unitaryCayley (Matrix (Fin 2) (Fin 2) (AdjoinZero (ZMod 5)))).Adj A B := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let u : ZMod 5 := adjoinZeroUnzero (B 0 (σ 0)) - adjoinZeroUnzero (A 0 (σ 0))
  have hu_add : ∀ i : Fin 2, adjoinZeroUnzero (A i (σ i)) + u = adjoinZeroUnzero (B i (σ i)) := by
    intro i; fin_cases i
    · exact add_sub_cancel _ _
    · change adjoinZeroUnzero (A 1 (σ 1)) + u = adjoinZeroUnzero (B 1 (σ 1))
      dsimp only [u]; linear_combination hdiff
  have hu_ne : u ≠ 0 := fun hu0 ↦ hAB <| Matrix.ext fun i j ↦ by
    by_cases hσ : σ i = j
    · subst hσ
      rw [← of_adjoinZeroUnzero (hA_nz i), ← of_adjoinZeroUnzero (hB_nz i), ← hu_add i, hu0,
        add_zero]
    · exact hoff i j hσ
  let uS : (AdjoinZero (ZMod 5))ˣ := AdjoinZero.unitsMulEquiv (ZMod 5) (Units.mk0 u hu_ne)
  let U := Matrix.diagonal (fun _ : Fin 2 ↦ (uS : AdjoinZero (ZMod 5))) * σ.permMatrix _
  refine unitaryCayley_adj.mpr ⟨hAB, U, Matrix.isUnit_diagonal_mul_permMatrix _ _, Or.inl ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  simp only [U, Matrix.add_apply, Matrix.diagonal_mul_permMatrix_apply]
  split_ifs with hσ
  · subst hσ
    rw [← of_adjoinZeroUnzero (hA_nz i), ← of_adjoinZeroUnzero (hB_nz i),
      AdjoinZero.val_unitsMulEquiv, Units.val_mk0, AdjoinZero.of_add, hu_add i]
  · rw [add_zero, hoff i j hσ]

/-- Upper bound `indepNum ≤ 356` on `unitaryCayley (Matrix (Fin 2) (Fin 2) (AdjoinZero (ZMod 5)))`,
obtained by partitioning the `1175` matrices outside `Matrix.zeroRowOrColFinset 2` into `235`
cliques of size `5` along unit scalar and transposition shifts. -/
theorem indepNum_unitaryCayley_matrix_fin_two_adjoinZero_zmod_five_le :
    (unitaryCayley (Matrix (Fin 2) (Fin 2) (AdjoinZero (ZMod 5)))).indepNum ≤ 356 := by
  classical
  obtain ⟨Z, hZ⟩ :=
    (unitaryCayley (Matrix (Fin 2) (Fin 2) (AdjoinZero (ZMod 5)))).exists_isNIndepSet_indepNum
  let W₀ := Matrix.zeroRowOrColFinset 2 (AdjoinZero (ZMod 5))
  have hW₀_card : W₀.card = 121 := by
    have h := Matrix.card_zeroRowOrColFinset 2 (AdjoinZero (ZMod 5))
    rw [AdjoinZero.card, ZMod.card 5] at h; norm_num [Finset.sum_range_succ] at h; exact_mod_cast h
  let DiagZero := {p : AdjoinZero (ZMod 5) × AdjoinZero (ZMod 5) // p.1 = 0 ∨ p.2 = 0}
  have hDiag_card : Fintype.card DiagZero = 11 := by decide
  let Key := (AdjoinZero (ZMod 5) × AdjoinZero (ZMod 5) × ZMod 5) ⊕ (DiagZero × ZMod 5)
  have hKey_card : Fintype.card Key = 235 := by
    simp only [Key, Fintype.card_sum, Fintype.card_prod, AdjoinZero.card, ZMod.card 5, hDiag_card]
  let orbitKey : Matrix (Fin 2) (Fin 2) (AdjoinZero (ZMod 5)) → Key := fun A ↦
    if h : A 0 0 ≠ 0 ∧ A 1 1 ≠ 0 then
      Sum.inl (A 0 1, A 1 0, adjoinZeroUnzero (A 1 1) - adjoinZeroUnzero (A 0 0))
    else
      Sum.inr (⟨(A 0 0, A 1 1), by tauto⟩, adjoinZeroUnzero (A 1 0) - adjoinZeroUnzero (A 0 1))
  have hinj : Set.InjOn orbitKey ((Z \ W₀ : Finset _) : Set _) := by
    intro A hA B hB hEq
    rw [Finset.mem_coe, Finset.mem_sdiff, Matrix.mem_zeroRowOrColFinset] at hA hB
    by_contra hAB; apply hZ.isIndepSet hA.1 hB.1 hAB; dsimp only [orbitKey] at hEq
    by_cases hA_diag : A 0 0 ≠ 0 ∧ A 1 1 ≠ 0
    · have hB_diag : B 0 0 ≠ 0 ∧ B 1 1 ≠ 0 := by
        by_contra hB_not
        rw [dite_eq_left_of_eq_true (eq_true hA_diag),
          dite_eq_right_of_eq_false (eq_false hB_not)] at hEq
        exact nomatch hEq
      rw [dite_eq_left_of_eq_true (eq_true hA_diag),
        dite_eq_left_of_eq_true (eq_true hB_diag)] at hEq
      have hinl := Sum.inl.inj hEq
      have h01 : A 0 1 = B 0 1 := congrArg Prod.fst hinl
      have h10 : A 1 0 = B 1 0 := congrArg (fun p ↦ p.2.1) hinl
      refine adj_adjoinZero_zmod_five_of_perm 1 hAB
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact h01 | exact h10)
        (fun i ↦ by fin_cases i; exacts [hA_diag.1, hA_diag.2])
        (fun i ↦ by fin_cases i; exacts [hB_diag.1, hB_diag.2]) (congrArg (fun p ↦ p.2.2) hinl)
    · have hB_diag : ¬ (B 0 0 ≠ 0 ∧ B 1 1 ≠ 0) := fun hB_yes ↦ by
        rw [dite_eq_right_of_eq_false (eq_false hA_diag),
          dite_eq_left_of_eq_true (eq_true hB_yes)] at hEq
        exact nomatch hEq
      rw [dite_eq_right_of_eq_false (eq_false hA_diag),
        dite_eq_right_of_eq_false (eq_false hB_diag)] at hEq
      have hinr := Sum.inr.inj hEq
      have hpair : (A 0 0, A 1 1) = (B 0 0, B 1 1) := congrArg (Subtype.val ∘ Prod.fst) hinr
      have h00 : A 0 0 = B 0 0 := congrArg Prod.fst hpair
      have h11 : A 1 1 = B 1 1 := congrArg Prod.snd hpair
      have hA_off := offDiag_ne_zero_of_not_hasZeroRowOrCol hA.2
        ((not_and_or.mp hA_diag).imp not_not.mp not_not.mp)
      have hB_off := offDiag_ne_zero_of_not_hasZeroRowOrCol hB.2
        ((not_and_or.mp hB_diag).imp not_not.mp not_not.mp)
      refine adj_adjoinZero_zmod_five_of_perm (Equiv.swap 0 1) hAB
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact h00 | exact h11)
        (fun i ↦ by fin_cases i; exacts [hA_off.1, hA_off.2])
        (fun i ↦ by fin_cases i; exacts [hB_off.1, hB_off.2]) (congrArg Prod.snd hinr)
  have hZ'_card : (Z \ W₀).card ≤ 235 := by
    have hle := Finset.card_le_card_of_injOn orbitKey (fun _ _ ↦ Finset.mem_univ _) hinj
    rwa [Finset.card_univ, hKey_card] at hle
  have hZ_inter : (Z ∩ W₀).card ≤ 121 := hW₀_card ▸ Finset.card_le_card Finset.inter_subset_right
  have hsplit := Finset.card_inter_add_card_sdiff Z W₀
  rw [hZ.card_eq] at hsplit; omega

/-- Disproof of the lower bound without the unit-sum hypothesis (even after correcting the unit
exponent from `|Sˣ|^{2k}` to `|Sˣ|^k`) on `S = AdjoinZero (ZMod 5)` at `k = 2`: `S` is a finite
nontrivial commutative entire zero-sum-free semiring (`|S| = 6`, `|Sˣ| = 4`), yet the
exponent-repaired lower bound evaluates to `377` whereas `indepNum ≤ 356`. -/
theorem not_repaired_exp_bound_without_unit_sum_adjoinZero_zmod_five :
    let S := AdjoinZero (ZMod 5)
    Nontrivial S ∧ NoZeroDivisors S ∧ IsZeroSumFree S ∧
      ¬ ((Fintype.card S : ℚ) ^ (2 ^ 2) -
          ∑ i ∈ Finset.range (2 + 1),
            ((2 : ℕ).choose i : ℚ) * (-1) ^ i * ((Fintype.card S : ℚ) ^ (2 - i) - 1) ^ 2 +
          ((1 + (Fintype.card Sˣ : ℚ) ^ 2) ^ 2 +
            (1 - (Fintype.card Sˣ : ℚ) ^ 2) ^ 2) / 2 - 1 ≤
        ((unitaryCayley (Matrix (Fin 2) (Fin 2) S)).indepNum : ℚ)) := by
  intro S
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard_u : Fintype.card Sˣ = 4 := by
    rw [AdjoinZero.card_units, Fintype.card_units, ZMod.card 5]
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  have hind_le := indepNum_unitaryCayley_matrix_fin_two_adjoinZero_zmod_five_le
  rw [AdjoinZero.card, ZMod.card 5, hcard_u]
  intro hbad; norm_num [Finset.sum_range_succ] at hbad; dsimp only [S] at hbad; omega

end BinomialParityAndDisproofs

/-! ### 4. Sharp Repaired Lower Bound and Multi-Unit Benchmark -/

section RepairedLowerBound

private lemma units_eq_of_add_eq_unit {S : Type*} [Semiring S] [Finite Sˣ]
    (hunit : ¬ ∃ u v : Sˣ, IsUnit ((u : S) + v) ∧ (u : S) + v ≠ u ∧ (u : S) + v ≠ v)
    {u v z : Sˣ} (hsum : (u : S) + v = z) : u = z ∧ v = z := by
  have hor : (u : S) + v = u ∨ (u : S) + v = v := by
    by_contra! hne; exact hunit ⟨u, v, hsum.symm ▸ z.isUnit, hne.1, hne.2⟩
  rcases hor with hu | hv
  · exact ⟨Units.ext (hu.symm.trans hsum),
      (Units.eq_of_val_add_eq_left hu).symm.trans (Units.ext (hu.symm.trans hsum))⟩
  · exact ⟨(Units.eq_of_val_add_eq_right hv).trans (Units.ext (hv.symm.trans hsum)),
      Units.ext (hv.symm.trans hsum)⟩

private def cycUnitMatrix {k : ℕ} {S : Type*} [Semiring S]
    (T : Finset (Fin k)) (D : ↥T → Fin k → Sˣ) : Matrix (Fin k) (Fin k) S :=
  fun i j ↦ if h : j - i ∈ T then (D ⟨j - i, h⟩ i : S) else 0

private lemma cycUnitMatrix_ne_zero_iff {k : ℕ} {S : Type*} [Semiring S]
    [Nontrivial S] (T : Finset (Fin k)) (D : ↥T → Fin k → Sˣ) (i j : Fin k) :
    cycUnitMatrix T D i j ≠ 0 ↔ j - i ∈ T := by
  dsimp [cycUnitMatrix]; split_ifs with h; exacts [iff_of_true (Units.ne_zero _) h, by simp [h]]

private lemma row_support_card_cycUnitMatrix {k : ℕ} [NeZero k] {S : Type*} [Semiring S]
    [Nontrivial S] [DecidableEq S] (T : Finset (Fin k)) (D : ↥T → Fin k → Sˣ) (i : Fin k) :
    (Finset.univ.filter (fun j : Fin k ↦ cycUnitMatrix T D i j ≠ 0)).card = T.card :=
  Finset.card_bij (fun j _ ↦ j - i)
    (fun j hj ↦ (cycUnitMatrix_ne_zero_iff T D i j).mp (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ hEq ↦ sub_left_inj.mp hEq) fun r hr ↦
      ⟨i + r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cycUnitMatrix_ne_zero_iff T D i (i + r)).mpr ((add_sub_cancel_left i r).symm ▸ hr)⟩,
        add_sub_cancel_left i r⟩

private lemma not_hasZeroRowOrCol_cycUnitMatrix {k : ℕ} [NeZero k] {S : Type*} [Semiring S]
    [Nontrivial S] {T : Finset (Fin k)} (hT : T.Nonempty) (D : ↥T → Fin k → Sˣ) :
    ¬ Matrix.HasZeroRowOrCol (cycUnitMatrix T D) := by
  obtain ⟨r₀, hr₀⟩ := hT; rw [Matrix.not_hasZeroRowOrCol_iff]
  exact ⟨fun i ↦ ⟨i + r₀, by rw [cycUnitMatrix_ne_zero_iff, add_sub_cancel_left]; exact hr₀⟩,
    fun j ↦ ⟨j - r₀, by rw [cycUnitMatrix_ne_zero_iff, sub_sub_cancel]; exact hr₀⟩⟩

private lemma cycUnitMatrix_sigma_injective {k : ℕ} [NeZero k] {S : Type*} [Semiring S]
    [Nontrivial S] :
    Function.Injective
      (fun p : Σ T : {T : Finset (Fin k) // Even T.card ∧ T.Nonempty}, (↥T.1 → Fin k → Sˣ) ↦
        cycUnitMatrix p.1.1 p.2) := by
  rintro ⟨⟨T₁, hT₁⟩, D₁⟩ ⟨⟨T₂, hT₂⟩, D₂⟩ hEq; dsimp only at hEq
  have hT_eq : T₁ = T₂ := Finset.ext fun r ↦ by
    have hiff : cycUnitMatrix T₁ D₁ 0 r ≠ 0 ↔ cycUnitMatrix T₂ D₂ 0 r ≠ 0 := by
      rw [congr_fun₂ hEq 0 r]
    simpa [cycUnitMatrix_ne_zero_iff] using hiff
  subst hT_eq
  refine Sigma.ext rfl (heq_of_eq <| funext fun ⟨r, hr⟩ ↦ funext fun i ↦ Units.ext ?_)
  simpa [cycUnitMatrix, add_sub_cancel_left, hr] using congr_fun₂ hEq i (i + r)

private lemma row_support_card_add_monomial_of_eq_zero {k : ℕ} {S : Type*} [Semiring S]
    [Nontrivial S] [DecidableEq S] {X : Matrix (Fin k) (Fin k) S} (d : Fin k → Sˣ)
    (σ : Equiv.Perm (Fin k)) {i₀ : Fin k} (h0 : X i₀ (σ i₀) = 0) :
    (Finset.univ.filter (fun j : Fin k ↦
        (X + Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S) i₀ j ≠ 0)).card =
      (Finset.univ.filter (fun j : Fin k ↦ X i₀ j ≠ 0)).card + 1 := by
  have hsupp : Finset.univ.filter
      (fun j : Fin k ↦ (X + Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S) i₀ j ≠ 0) =
    insert (σ i₀) (Finset.univ.filter (fun j : Fin k ↦ X i₀ j ≠ 0)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Matrix.add_apply, Matrix.diagonal_mul_permMatrix_apply]
    by_cases hσ : j = σ i₀
    · subst hσ; simp [h0, Units.ne_zero (d i₀)]
    · simp [hσ, Ne.symm hσ]
  rw [hsupp, Finset.card_insert_of_notMem (by simp [h0])]

/-- Sharp repaired `ℤ`-valued lower bound on `(unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum`:
for every finite nontrivial entire zero-sum-free semiring `S` and `2 ≤ k` without units `u, v : Sˣ`
whose sum `u + v` is a unit distinct from `u` and `v`,
`|W₀| + ∑_{j=1}^{⌊k/2⌋} \binom{k}{2j} |Sˣ|^{2jk} ≤ indepNum`. -/
theorem indepNum_unitaryCayley_matrix_ge_of_not_exists_units_add_int {S : Type*} [Semiring S]
    [Fintype S] [Fintype Sˣ] [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S] {k : ℕ}
    (hk : 2 ≤ k)
    (hunit : ¬ ∃ u v : Sˣ, IsUnit ((u : S) + v) ∧ (u : S) + v ≠ u ∧ (u : S) + v ≠ v) :
    (Fintype.card S : ℤ) ^ (k ^ 2) -
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℤ) * (-1) ^ i * ((Fintype.card S : ℤ) ^ (k - i) - 1) ^ k +
        ∑ j ∈ Finset.Icc 1 (k / 2),
          (k.choose (2 * j) : ℤ) * (Fintype.card Sˣ : ℤ) ^ (2 * j * k) ≤
      ((unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum : ℤ) := by
  classical
  have : NeZero k := ⟨by omega⟩
  let Param := Σ T : {T : Finset (Fin k) // Even T.card ∧ T.Nonempty}, (↥T.1 → Fin k → Sˣ)
  let W₀ := Matrix.zeroRowOrColFinset k S
  let W_pos := (Finset.univ : Finset Param).image (fun p ↦ cycUnitMatrix p.1.1 p.2)
  have hdisj : Disjoint W₀ W_pos := Finset.disjoint_left.mpr fun A hA₀ hAp ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hAp
    exact not_hasZeroRowOrCol_cycUnitMatrix p.1.2.2 p.2 (Matrix.mem_zeroRowOrColFinset.mp hA₀)
  have hstep_false : ∀ {X Y : Matrix (Fin k) (Fin k) S} (d : Fin k → Sˣ) (σ : Equiv.Perm (Fin k)),
      X ∈ W₀ ∪ W_pos → Y ∈ W₀ ∪ W_pos → X ≠ Y →
      X + Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S = Y → False := by
    intro X Y d σ hX hY hXY hsum
    rcases Finset.mem_union.mp hY with hY₀ | hYp
    · exact not_hasZeroRowOrCol_add_monomial X d σ (hsum ▸ Matrix.mem_zeroRowOrColFinset.mp hY₀)
    obtain ⟨⟨⟨T₂, ⟨m₂, hm₂⟩, hT₂_ne⟩, D₂⟩, _, rfl⟩ := Finset.mem_image.mp hYp
    rcases Finset.mem_union.mp hX with hX₀ | hXp
    · rcases Matrix.mem_zeroRowOrColFinset.mp hX₀ with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
      · have hc := row_support_card_add_monomial_of_eq_zero d σ (hi₀ (σ i₀))
        simp_rw [hsum] at hc
        rw [row_support_card_cycUnitMatrix, Finset.filter_false_of_mem fun j _ ↦
          not_not.mpr (hi₀ j), Finset.card_empty] at hc; omega
      · have hpos := Finset.card_pos.mpr hT₂_ne
        obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < T₂.card)
        have h_at : ∀ r ∈ T₂, σ (j₀ - r) = j₀ := fun r hr ↦ by
          have hentry := congr_fun₂ hsum (j₀ - r) j₀
          simp only [Matrix.add_apply, hj₀ (j₀ - r), zero_add,
            Matrix.diagonal_mul_permMatrix_apply] at hentry
          by_contra hne; simp only [hne, ↓reduceIte] at hentry
          exact ((cycUnitMatrix_ne_zero_iff T₂ D₂ (j₀ - r) j₀).mpr
            ((sub_sub_cancel j₀ r).symm ▸ hr)) hentry.symm
        exact hr12 (sub_right_inj.mp (σ.injective ((h_at r₁ hr₁).trans (h_at r₂ hr₂).symm)))
    · obtain ⟨⟨⟨T₁, ⟨m₁, hm₁⟩, _⟩, D₁⟩, _, rfl⟩ := Finset.mem_image.mp hXp
      by_cases hex0 : ∃ i₀ : Fin k, cycUnitMatrix T₁ D₁ i₀ (σ i₀) = 0
      · obtain ⟨i₀, hi₀⟩ := hex0
        have hc := row_support_card_add_monomial_of_eq_zero d σ hi₀
        simp_rw [hsum] at hc
        rw [row_support_card_cycUnitMatrix, row_support_card_cycUnitMatrix] at hc; omega
      · push Not at hex0; refine hXY (Matrix.ext fun i j ↦ ?_)
        by_cases hσ : σ i = j
        · subst hσ
          have hr₁ := (cycUnitMatrix_ne_zero_iff T₁ D₁ i (σ i)).mp (hex0 i)
          have hentry := congr_fun₂ hsum i (σ i)
          simp only [Matrix.add_apply, Matrix.diagonal_mul_permMatrix_apply, ↓reduceIte] at hentry
          have hy_ne : cycUnitMatrix T₂ D₂ i (σ i) ≠ 0 := fun hy0 ↦
            Units.ne_zero (d i) (IsZeroSumFree.eq_zero_of_add_eq_zero_right (hy0 ▸ hentry))
          have hr₂ := (cycUnitMatrix_ne_zero_iff T₂ D₂ i (σ i)).mp hy_ne
          simp only [cycUnitMatrix, hr₁, hr₂, ↓reduceDIte] at hentry ⊢
          exact congrArg Units.val (units_eq_of_add_eq_unit hunit hentry).1
        · simpa [Matrix.diagonal_mul_permMatrix_apply, hσ] using congr_fun₂ hsum i j
  have hind : (unitaryCayley (Matrix (Fin k) (Fin k) S)).IsIndepSet
      ((W₀ ∪ W_pos : Finset _) : Set _) := fun X hX Y hY hXY hadj ↦ by
    obtain ⟨_, U, hU, hXU | hYU⟩ := unitaryCayley_adj.mp hadj <;>
      obtain ⟨d, σ, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix U).mp hU
    · exact hstep_false d σ (Finset.mem_coe.mp hX) (Finset.mem_coe.mp hY) hXY hXU
    · exact hstep_false d σ (Finset.mem_coe.mp hY) (Finset.mem_coe.mp hX) hXY.symm hYU
  have hW_pos_card : (W_pos.card : ℤ) = ∑ j ∈ Finset.Icc 1 (k / 2),
      (k.choose (2 * j) : ℤ) * (Fintype.card Sˣ : ℤ) ^ (2 * j * k) := by
    rw [Finset.card_image_of_injective _ cycUnitMatrix_sigma_injective, Finset.card_univ,
      Fintype.card_sigma]
    have hsub_sum : (∑ T : {T : Finset (Fin k) // Even T.card ∧ T.Nonempty},
          Fintype.card (↥T.1 → Fin k → Sˣ)) =
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun T ↦ Even T.card ∧ T.Nonempty),
          Fintype.card Sˣ ^ (T.card * k) :=
      Finset.sum_bij (fun T _ ↦ T.1) (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun T hT ↦ ⟨⟨T, (Finset.mem_filter.mp hT).2⟩, Finset.mem_univ _, rfl⟩) fun T _ ↦ by
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul,
            mul_comm]
    have hdisj_Icc :
        (Finset.univ : Finset (Finset (Fin k))).filter (fun T ↦ Even T.card ∧ T.Nonempty) =
          (Finset.Icc 1 (k / 2)).biUnion
            (fun j ↦ (Finset.univ : Finset (Fin k)).powersetCard (2 * j)) := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_powersetCard]
      refine ⟨fun ⟨⟨j, hj⟩, hne⟩ ↦ ?_, fun ⟨j, ⟨hj1, _⟩, _, hcard⟩ ↦ ⟨⟨j, by omega⟩,
        Finset.card_pos.mp (by omega)⟩⟩
      have := Finset.card_pos.mpr hne; have hle : T.card ≤ k := by simpa using T.card_le_univ
      exact ⟨j, ⟨by omega, by omega⟩, Finset.subset_univ T, by omega⟩
    rw [hsub_sum, hdisj_Icc, Finset.sum_biUnion
      (fun _ _ _ _ hne ↦ Finset.disjoint_powersetCard_of_ne (by omega) _ _)]
    push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl (fun T hT ↦ by
        rw [(Finset.mem_powersetCard.mp hT).2] : ∀ T ∈ _, (Fintype.card Sˣ : ℤ) ^ _ = _),
      Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
  have hle_indep : ((W₀.card : ℤ) + (W_pos.card : ℤ)) ≤
      ((unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum : ℤ) := by
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint hdisj]; exact_mod_cast hind.card_le_indepNum
  rwa [Matrix.card_zeroRowOrColFinset k S, hW_pos_card] at hle_indep

/-- Sharp repaired `ℚ`-valued closed-form lower bound on
`(unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum`: for every finite nontrivial entire
zero-sum-free semiring `S` and `2 ≤ k` without units `u, v : Sˣ` whose sum `u + v` is a unit
distinct from `u` and `v`,
`|W₀| + ((1 + |Sˣ|^k)^k + (1 - |Sˣ|^k)^k) / 2 - 1 ≤ indepNum`. -/
theorem indepNum_unitaryCayley_matrix_ge_of_not_exists_units_add {S : Type*} [Semiring S]
    [Fintype S] [Fintype Sˣ] [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S] {k : ℕ}
    (hk : 2 ≤ k)
    (hunit : ¬ ∃ u v : Sˣ, IsUnit ((u : S) + v) ∧ (u : S) + v ≠ u ∧ (u : S) + v ≠ v) :
    (Fintype.card S : ℚ) ^ (k ^ 2) -
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℚ) * (-1) ^ i * ((Fintype.card S : ℚ) ^ (k - i) - 1) ^ k +
        ((1 + (Fintype.card Sˣ : ℚ) ^ k) ^ k + (1 - (Fintype.card Sˣ : ℚ) ^ k) ^ k) / 2 - 1 ≤
      ((unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum : ℚ) := by
  have hint : ((Fintype.card S : ℤ) ^ (k ^ 2) -
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℤ) * (-1) ^ i * ((Fintype.card S : ℤ) ^ (k - i) - 1) ^ k +
        ∑ j ∈ Finset.Icc 1 (k / 2),
          (k.choose (2 * j) : ℤ) * (Fintype.card Sˣ : ℤ) ^ (2 * j * k) : ℚ) ≤
      ((unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum : ℚ) := by
    exact_mod_cast indepNum_unitaryCayley_matrix_ge_of_not_exists_units_add_int hk hunit
  have hpar := even_choose_pow_sum_eq k ((Fintype.card Sˣ : ℚ) ^ k)
  have hpow_eq : ∑ j ∈ Finset.Icc 1 (k / 2),
      (k.choose (2 * j) : ℚ) * ((Fintype.card Sˣ : ℚ) ^ k) ^ (2 * j) =
    ∑ j ∈ Finset.Icc 1 (k / 2),
      (k.choose (2 * j) : ℚ) * (Fintype.card Sˣ : ℚ) ^ (2 * j * k) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm k (2 * j)]
  rw [hpow_eq] at hpar; push_cast at hint; linarith

/-- When `Sˣ` is subsingleton (`|Sˣ| = 1`, so `|Sˣ|^{2k} = |Sˣ|^k = 1` and the unit-sum condition
holds automatically), the literal printed lower-bound formula holds for every finite nontrivial
entire zero-sum-free semiring `S` and `2 ≤ k`. -/
theorem indepNum_unitaryCayley_matrix_ge_of_subsingleton_units {S : Type*} [Semiring S]
    [Fintype S] [Fintype Sˣ] [Subsingleton Sˣ] [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S]
    {k : ℕ} (hk : 2 ≤ k) :
    (Fintype.card S : ℚ) ^ (k ^ 2) -
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℚ) * (-1) ^ i * ((Fintype.card S : ℚ) ^ (k - i) - 1) ^ k +
        ((1 + (Fintype.card Sˣ : ℚ) ^ (2 * k)) ^ k +
          (1 - (Fintype.card Sˣ : ℚ) ^ (2 * k)) ^ k) / 2 - 1 ≤
      ((unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum : ℚ) := by
  have hcard1 : Fintype.card Sˣ = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨1, fun u ↦ Subsingleton.elim u 1⟩
  have hunit : ¬ ∃ u v : Sˣ, IsUnit ((u : S) + v) ∧ (u : S) + v ≠ u ∧ (u : S) + v ≠ v :=
    fun ⟨u, _, hu, hne, _⟩ ↦ hne (congrArg Units.val (Subsingleton.elim hu.unit u))
  simpa [hcard1] using indepNum_unitaryCayley_matrix_ge_of_not_exists_units_add hk hunit

/-- Multi-unit (`|Sˣ| = 2 > 1`) positive benchmark for the repaired lower bound: on
`S = MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))` at `k = 2`, the repaired lower bound
yields `65 ≤ (unitaryCayley (Matrix (Fin 2) (Fin 2) S)).indepNum`. -/
theorem sixty_five_le_indepNum_monoidAlgebra_boolSemifield_zmod_two :
    65 ≤ (unitaryCayley (Matrix (Fin 2) (Fin 2)
      (MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))))).indepNum := by
  have h := indepNum_unitaryCayley_matrix_ge_of_not_exists_units_add (S :=
    MonoidAlgebra BoolSemifield (Multiplicative (ZMod 2))) (k := 2) (by omega)
    not_exists_units_add_monoidAlgebra_boolSemifield_zmod_two
  rw [card_monoidAlgebra_boolSemifield_zmod_two, card_units_monoidAlgebra_boolSemifield_zmod_two]
    at h
  norm_num [Finset.sum_range_succ] at h; exact_mod_cast h

end RepairedLowerBound

/-! ### 5. Note #5 Disproof, Cancellative Degrees, and Sharp Repaired Upper Bound -/

section UpperBoundAndErratumFive

/-- Collapse and disproof of the literal finite cancellative upper bound: every finite additively
cancellative zero-sum-free semiring `S` is subsingleton (`Fintype.card S = 1`, `indepNum = 1`),
and for every `2 ≤ k` the inequality `indepNum ≤ |S|^{k^2} - k! |Sˣ|^k` is false both in `ℤ` and
in `ℕ`. -/
theorem not_indepNum_le_of_finite_isCancelAdd {S : Type*} [Semiring S] [Fintype S] [Fintype Sˣ]
    [IsCancelAdd S] [IsZeroSumFree S] {k : ℕ} (hk : 2 ≤ k) :
    Subsingleton S ∧ Fintype.card S = 1 ∧
      (unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum = 1 ∧
      ¬ (((unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum : ℤ) ≤
          (Fintype.card S : ℤ) ^ (k ^ 2) - (k.factorial : ℤ) * (Fintype.card Sˣ : ℤ) ^ k) ∧
      ¬ ((unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum ≤
          Fintype.card S ^ (k ^ 2) - k.factorial * Fintype.card Sˣ ^ k) := by
  have hsub : Subsingleton S := subsingleton_of_finite_of_isLeftCancelAdd_of_isZeroSumFree S
  have : Subsingleton (Matrix (Fin k) (Fin k) S) :=
    ⟨fun _ _ ↦ Matrix.ext fun _ _ ↦ hsub.elim _ _⟩
  have hcardS : Fintype.card S = 1 := Fintype.card_eq_one_iff.mpr ⟨0, fun x ↦ hsub.elim x 0⟩
  have hcardU : Fintype.card Sˣ = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨1, fun u ↦ Units.ext (hsub.elim _ _)⟩
  have hind : (unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum = 1 := by
    rw [unitaryCayley_of_subsingleton, indepNum_bot_of_subsingleton]
  have hfac : 2 ≤ k.factorial := Nat.factorial_le hk
  refine ⟨hsub, hcardS, hind, ?_, ?_⟩
  · rw [hind, hcardS, hcardU]; simp only [Nat.cast_one, one_pow, mul_one]
    have : (2 : ℤ) ≤ k.factorial := by exact_mod_cast hfac
    linarith
  · rw [hind, hcardS, hcardU, one_pow, one_pow, mul_one]; omega

/-- Concrete instantiation of the finite cancellative upper-bound disproof on `ZMod 1` for every
`2 ≤ k`. -/
theorem not_upper_bound_unitaryCayley_matrix_zmod_one {k : ℕ} (hk : 2 ≤ k) :
    NoZeroDivisors (ZMod 1) ∧ IsCancelAdd (ZMod 1) ∧ IsZeroSumFree (ZMod 1) ∧
      ¬ (((unitaryCayley (Matrix (Fin k) (Fin k) (ZMod 1))).indepNum : ℤ) ≤
          (Fintype.card (ZMod 1) : ℤ) ^ (k ^ 2) -
            (k.factorial : ℤ) * (Fintype.card (ZMod 1)ˣ : ℤ) ^ k) := by
  have : IsZeroSumFree (ZMod 1) :=
    (isZeroSumFree_iff (ZMod 1)).mpr fun _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact ⟨inferInstance, inferInstance, inferInstance,
    (not_indepNum_le_of_finite_isCancelAdd hk).2.2.2.1⟩

private lemma monomial_shift_ne_and_inj {k : ℕ} (hk : 1 ≤ k) {S : Type*} [Semiring S]
    (hne : ∀ (x : S) (u : Sˣ), x + (u : S) ≠ x)
    (hinj : ∀ (x : S) {u v : Sˣ}, x + (u : S) = x + (v : S) → u = v)
    (A : Matrix (Fin k) (Fin k) S) :
    (∀ p : (Fin k → Sˣ) × Equiv.Perm (Fin k),
      (unitaryCayley (Matrix (Fin k) (Fin k) S)).Adj A
        (A + (Matrix.monomialUnit p.1 p.2 : Matrix (Fin k) (Fin k) S))) ∧
    Function.Injective (fun p : (Fin k → Sˣ) × Equiv.Perm (Fin k) ↦
      A + (Matrix.monomialUnit p.1 p.2 : Matrix (Fin k) (Fin k) S)) := by
  let i₀ : Fin k := ⟨0, hk⟩
  refine ⟨fun ⟨d, σ⟩ ↦ unitaryCayley_adj.mpr ⟨fun hEq ↦ ?_, _, (Matrix.monomialUnit d σ).isUnit,
      Or.inl rfl⟩, ?_⟩
  · have hentry := congr_fun₂ hEq i₀ (σ i₀)
    simp only [Matrix.add_apply, Matrix.val_monomialUnit,
      Matrix.diagonal_mul_permMatrix_apply, ↓reduceIte] at hentry
    exact hne (A i₀ (σ i₀)) (d i₀) hentry.symm
  · rintro ⟨d₁, σ₁⟩ ⟨d₂, σ₂⟩ hEq
    have hσ : σ₁ = σ₂ := Equiv.ext fun i ↦ by
      have hentry := congr_fun₂ hEq i (σ₁ i)
      simp only [Matrix.add_apply, Matrix.val_monomialUnit,
        Matrix.diagonal_mul_permMatrix_apply, ↓reduceIte] at hentry
      by_contra hne_σ; simp only [Ne.symm hne_σ, ↓reduceIte, add_zero] at hentry
      exact hne (A i (σ₁ i)) (d₁ i) hentry
    subst hσ; refine Prod.ext (funext fun i ↦ hinj (A i (σ₁ i)) ?_) rfl
    simpa [Matrix.val_monomialUnit, Matrix.diagonal_mul_permMatrix_apply] using
      congr_fun₂ hEq i (σ₁ i)

private lemma enatCard_monomial_param {k : ℕ} (hk : 1 ≤ k) (S : Type*) [Semiring S] :
    ENat.card ((Fin k → Sˣ) × Equiv.Perm (Fin k)) = (k.factorial : ℕ∞) * ENat.card Sˣ ^ k := by
  cases finite_or_infinite Sˣ with
  | inl _ =>
    have := Fintype.ofFinite Sˣ
    rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin, mul_comm]
    push_cast; rfl
  | inr _ =>
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have : Infinite ((Fin k → Sˣ) × Equiv.Perm (Fin k)) := inferInstance
    rw [ENat.card_eq_top_of_infinite, ENat.card_eq_top_of_infinite, ENat.top_pow (by omega),
      ENat.mul_top (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- Over any nontrivial entire zero-sum-free semiring `S` and `1 ≤ k`, the `ℕ∞`-degree of `0` in
`unitaryCayley (Matrix (Fin k) (Fin k) S)` equals `k! * ENat.card Sˣ ^ k`. -/
theorem enatCard_neighborSet_zero_unitaryCayley_matrix {S : Type*} [Semiring S] [Nontrivial S]
    [NoZeroDivisors S] [IsZeroSumFree S] {k : ℕ} (hk : 1 ≤ k) :
    ENat.card ((unitaryCayley (Matrix (Fin k) (Fin k) S)).neighborSet 0) =
      (k.factorial : ℕ∞) * ENat.card Sˣ ^ k := by
  let i₀ : Fin k := ⟨0, hk⟩
  have : Nontrivial (Matrix (Fin k) (Fin k) S) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := S) (by simpa using congr_fun₂ h i₀ i₀)⟩⟩
  let e : ((Fin k → Sˣ) × Equiv.Perm (Fin k)) ≃
      (unitaryCayley (Matrix (Fin k) (Fin k) S)).neighborSet 0 :=
    { toFun := fun p ↦ ⟨(Matrix.monomialUnitsEquiv (Fin k) S p : Matrix (Fin k) (Fin k) S),
          unitaryCayley_adj.mpr ⟨(Units.ne_zero _).symm, _,
            (Matrix.monomialUnitsEquiv (Fin k) S p).isUnit, Or.inl (zero_add _)⟩⟩
      invFun := fun B ↦
        have hB_unit : IsUnit B.1 := by
          obtain ⟨_, U, hU, h0U | hB0⟩ := unitaryCayley_adj.mp B.2
          · exact (zero_add U ▸ h0U) ▸ hU
          · exact absurd (IsZeroSumFree.eq_zero_of_add_eq_zero_right hB0) hU.ne_zero
        (Matrix.monomialUnitsEquiv (Fin k) S).symm hB_unit.unit
      left_inv := fun p ↦ by
        refine (congrArg (Matrix.monomialUnitsEquiv (Fin k) S).symm ?_).trans
          ((Matrix.monomialUnitsEquiv (Fin k) S).symm_apply_apply p)
        exact Units.ext rfl
      right_inv := fun _ ↦ Subtype.ext <| by simp }
  rw [← ENat.card_congr e, enatCard_monomial_param hk S]

/-- Over any semiring `S` and `1 ≤ k` satisfying unit-shift non-fixation and unit-shift
right-injectivity, every `A : Matrix (Fin k) (Fin k) S` has `ℕ∞`-degree at least
`k! * ENat.card Sˣ ^ k` in `unitaryCayley (Matrix (Fin k) (Fin k) S)`. -/
theorem le_enatCard_neighborSet_of_add_unit_cancel {S : Type*} [Semiring S] {k : ℕ} (hk : 1 ≤ k)
    (hne : ∀ (x : S) (u : Sˣ), x + (u : S) ≠ x)
    (hinj : ∀ (x : S) {u v : Sˣ}, x + (u : S) = x + (v : S) → u = v)
    (A : Matrix (Fin k) (Fin k) S) :
    (k.factorial : ℕ∞) * ENat.card Sˣ ^ k ≤
      ENat.card ((unitaryCayley (Matrix (Fin k) (Fin k) S)).neighborSet A) := by
  obtain ⟨hadj, hinj_map⟩ := monomial_shift_ne_and_inj hk hne hinj A
  rw [← enatCard_monomial_param hk S]
  exact ENat.card_le_card_of_injective
    (f := fun p ↦ (⟨A + (Matrix.monomialUnit p.1 p.2 : Matrix (Fin k) (Fin k) S), hadj p⟩ :
      (unitaryCayley (Matrix (Fin k) (Fin k) S)).neighborSet A))
    (fun _ _ hEq ↦ hinj_map (congrArg Subtype.val hEq))

/-- Over any nontrivial additively cancellative semiring `S` and `1 ≤ k`, every vertex `A` in
`unitaryCayley (Matrix (Fin k) (Fin k) S)` has `ℕ∞`-degree at least `k! * ENat.card Sˣ ^ k`. -/
theorem le_enatCard_neighborSet_unitaryCayley_matrix {S : Type*} [Semiring S] [Nontrivial S]
    [IsCancelAdd S] {k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin k) (Fin k) S) :
    (k.factorial : ℕ∞) * ENat.card Sˣ ^ k ≤
      ENat.card ((unitaryCayley (Matrix (Fin k) (Fin k) S)).neighborSet A) :=
  le_enatCard_neighborSet_of_add_unit_cancel hk
    (fun x u h ↦ Units.ne_zero u (add_left_cancel (h.trans (add_zero x).symm)))
    (fun _ _ _ h ↦ Units.ext (add_left_cancel h)) A

/-- Over a finite nontrivial entire zero-sum-free semiring `S` with `1 ≤ k`, unit-shift
non-fixation, and unit-shift right-injectivity, the minimum degree of
`unitaryCayley (Matrix (Fin k) (Fin k) S)` is `k! * Fintype.card Sˣ ^ k` (attained at `0`). -/
theorem minDegree_unitaryCayley_matrix_eq_of_add_unit_cancel {S : Type*} [Semiring S]
    [Fintype S] [Fintype Sˣ] [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S] {k : ℕ}
    (hk : 1 ≤ k) [DecidableRel (unitaryCayley (Matrix (Fin k) (Fin k) S)).Adj]
    (hne : ∀ (x : S) (u : Sˣ), x + (u : S) ≠ x)
    (hinj : ∀ (x : S) {u v : Sˣ}, x + (u : S) = x + (v : S) → u = v) :
    (unitaryCayley (Matrix (Fin k) (Fin k) S)).minDegree = k.factorial * Fintype.card Sˣ ^ k := by
  let G := unitaryCayley (Matrix (Fin k) (Fin k) S)
  have hdeg0 : G.degree 0 = k.factorial * Fintype.card Sˣ ^ k := by
    have h0 := enatCard_neighborSet_zero_unitaryCayley_matrix (S := S) hk
    rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card,
      G.card_neighborSet_eq_degree 0] at h0; exact_mod_cast h0
  refine le_antisymm (hdeg0 ▸ G.minDegree_le_degree 0)
    (G.le_minDegree_of_forall_le_degree _ fun A ↦ ?_)
  have hA := le_enatCard_neighborSet_of_add_unit_cancel hk hne hinj A
  rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card,
    G.card_neighborSet_eq_degree A] at hA; exact_mod_cast hA

/-- Sharp repaired finite upper bound on `(unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum`:
for every finite nontrivial entire zero-sum-free semiring `S` and `2 ≤ k` satisfying unit-shift
non-fixation `x + u ≠ x` and unit-shift right-injectivity `x + u = x + v → u = v`,
`k! * |Sˣ|^k ≤ |S|^{k^2}` and `indepNum ≤ |S|^{k^2} - k! * |Sˣ|^k`. -/
theorem indepNum_unitaryCayley_matrix_le_of_add_unit_cancel {S : Type*} [Semiring S]
    [Fintype S] [Fintype Sˣ] [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S] {k : ℕ}
    (hk : 2 ≤ k) (hne : ∀ (x : S) (u : Sˣ), x + (u : S) ≠ x)
    (hinj : ∀ (x : S) {u v : Sˣ}, x + (u : S) = x + (v : S) → u = v) :
    k.factorial * Fintype.card Sˣ ^ k ≤ Fintype.card S ^ (k ^ 2) ∧
      (unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum ≤
        Fintype.card S ^ (k ^ 2) - k.factorial * Fintype.card Sˣ ^ k := by
  classical
  obtain ⟨Z, hZ⟩ := (unitaryCayley (Matrix (Fin k) (Fin k) S)).exists_isNIndepSet_indepNum
  let zeroSet : Finset (Matrix (Fin k) (Fin k) S) := {0}
  have h0_ind : (unitaryCayley (Matrix (Fin k) (Fin k) S)).IsIndepSet (zeroSet : Set _) := by
    intro _ hx _ hy hxy; simp [zeroSet] at hx hy; exact absurd (hx.trans hy.symm) hxy
  have h1_le : 1 ≤ Z.card := by
    have hle := h0_ind.card_le_indepNum; rw [Finset.card_singleton, ← hZ.card_eq] at hle; exact hle
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h1_le
  have hdisj : Disjoint Z ((unitaryCayley (Matrix (Fin k) (Fin k) S)).neighborFinset v) :=
    Finset.disjoint_left.mpr fun w hwZ hwn ↦
      hZ.isIndepSet hv hwZ (mem_neighborFinset _ _ _ |>.mp hwn).ne
        (mem_neighborFinset _ _ _ |>.mp hwn)
  have hdeg_le : k.factorial * Fintype.card Sˣ ^ k ≤
      ((unitaryCayley (Matrix (Fin k) (Fin k) S)).neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree,
      ← minDegree_unitaryCayley_matrix_eq_of_add_unit_cancel (by omega) hne hinj]
    exact minDegree_le_degree _ v
  have hsum_le : (unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum +
      k.factorial * Fintype.card Sˣ ^ k ≤ Fintype.card S ^ (k ^ 2) := by
    calc
      (unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum + k.factorial * Fintype.card Sˣ ^ k
        ≤ Z.card + ((unitaryCayley (Matrix (Fin k) (Fin k) S)).neighborFinset v).card := by
          rw [hZ.card_eq]; omega
      _ = (Z ∪ (unitaryCayley (Matrix (Fin k) (Fin k) S)).neighborFinset v).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Fintype.card (Matrix (Fin k) (Fin k) S) := Finset.card_le_univ _
      _ = Fintype.card S ^ (k ^ 2) := Matrix.card_matrix_fin k S
  exact ⟨by omega, by omega⟩

/-- Joint intended-domain non-vacuity witness on `AdjoinZero (ZMod 2)` (`|S| = 3`, `|Sˣ| = 1`):
for every `2 ≤ k`, `AdjoinZero (ZMod 2)` simultaneously satisfies all hypotheses of both the
repaired lower bound and the repaired upper bound on
`(unitaryCayley (Matrix (Fin k) (Fin k) (AdjoinZero (ZMod 2)))).indepNum`. -/
theorem repaired_bounds_unitaryCayley_matrix_adjoinZero_zmod_two {k : ℕ} (hk : 2 ≤ k) :
    let S := AdjoinZero (ZMod 2)
    (3 : ℚ) ^ (k ^ 2) -
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℚ) * (-1) ^ i * ((3 : ℚ) ^ (k - i) - 1) ^ k +
        ((1 + 1) ^ k + (1 - 1) ^ k) / 2 - 1 ≤
      ((unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum : ℚ) ∧
      (unitaryCayley (Matrix (Fin k) (Fin k) S)).indepNum ≤ 3 ^ (k ^ 2) - k.factorial := by
  intro S
  have : Subsingleton Sˣ := (AdjoinZero.unitsMulEquiv (ZMod 2)).symm.toEquiv.subsingleton
  have hcardS : Fintype.card S = 3 := by rw [AdjoinZero.card, ZMod.card 2]
  have hcardU : Fintype.card Sˣ = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨1, fun u ↦ Subsingleton.elim u 1⟩
  refine ⟨by simpa [hcardS, hcardU] using
      indepNum_unitaryCayley_matrix_ge_of_subsingleton_units (S := S) hk, ?_⟩
  simpa [hcardS, hcardU] using (indepNum_unitaryCayley_matrix_le_of_add_unit_cancel (S := S) hk
    AdjoinZero.add_unit_ne_self (fun x _ _ h ↦ (AdjoinZero.add_unit_right_inj x).mp h)).2

end UpperBoundAndErratumFive

/-! ### 6. Exact Independence Number of `Γ(M_2(𝔹))` via Kwok's Bound -/

end SimpleGraph

namespace Matrix

/-- The `2 × 2` all-ones matrix `Matrix.of ![![1, 1], ![1, 1]]` over `BoolSemifield`. -/
def boolAllOnes : Matrix (Fin 2) (Fin 2) BoolSemifield := Matrix.of ![![1, 1], ![1, 1]]

/-- Definitional expansion of `Matrix.boolAllOnes`. -/
theorem boolAllOnes_def : boolAllOnes = Matrix.of ![![1, 1], ![1, 1]] := rfl

@[simp, grind =]
theorem boolAllOnes_apply (i j : Fin 2) : boolAllOnes i j = 1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `Matrix.boolAllOnes` has neither a zero row nor a zero column. -/
@[simp]
theorem not_hasZeroRowOrCol_boolAllOnes : ¬ HasZeroRowOrCol boolAllOnes := by
  rw [not_hasZeroRowOrCol_iff]; exact ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ ⟨0, by simp⟩⟩

end Matrix

namespace SimpleGraph

open _root_.SimpleGraph

section BoolSemifieldFinTwo

open Papers.arxiv_2311_08018.Matrix

/-- Kwok's degree-edge bound on the independence number of a finite simple graph `G`:
`G.indepNum * G.maxDegree + G.edgeFinset.card ≤ G.maxDegree * Fintype.card V`, since every edge of
`G` is incident to at least one vertex in the complement of a maximum independent set. -/
theorem indepNum_mul_maxDegree_add_card_edgeFinset_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.indepNum * G.maxDegree + G.edgeFinset.card ≤ G.maxDegree * Fintype.card V := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hsub : G.edgeFinset ⊆ Iᶜ.biUnion (fun v ↦ G.incidenceFinset v) := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u w =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      have hnot_both : u ∉ I ∨ w ∉ I := by
        by_contra! hboth; exact hI.isIndepSet hboth.1 hboth.2 he.ne he
      rw [Finset.mem_biUnion]
      exact hnot_both.elim
        (fun hu ↦ ⟨u, Finset.mem_compl.mpr hu,
          mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_iff.mpr ⟨he, Or.inl rfl⟩)⟩)
        (fun hw ↦ ⟨w, Finset.mem_compl.mpr hw,
          mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_iff.mpr ⟨he, Or.inr rfl⟩)⟩)
  have hedge_le : G.edgeFinset.card ≤ (Fintype.card V - G.indepNum) * G.maxDegree :=
    (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <| by
      simp_rw [card_incidenceFinset_eq_degree]
      exact (Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, Finset.card_compl, hI.card_eq])
  have hind_le : G.indepNum ≤ Fintype.card V := hI.card_eq ▸ I.card_le_univ
  calc
    G.indepNum * G.maxDegree + G.edgeFinset.card
      ≤ (G.indepNum + (Fintype.card V - G.indepNum)) * G.maxDegree := by
        rw [Nat.add_mul]; exact Nat.add_le_add_left hedge_le _
    _ = G.maxDegree * Fintype.card V := by rw [Nat.add_sub_of_le hind_le, mul_comm]

/-- The `10`-element maximum independent set
`insert boolAllOnes (zeroRowOrColFinset 2 BoolSemifield)` in
`unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)`. -/
noncomputable def boolFinTwoIndepFinset : Finset (Matrix (Fin 2) (Fin 2) BoolSemifield) :=
  insert boolAllOnes (zeroRowOrColFinset 2 BoolSemifield)

/-- Definitional expansion of `SimpleGraph.boolFinTwoIndepFinset`. -/
theorem boolFinTwoIndepFinset_def :
    boolFinTwoIndepFinset = insert boolAllOnes (zeroRowOrColFinset 2 BoolSemifield) := rfl

@[simp, grind =]
theorem mem_boolFinTwoIndepFinset {A : Matrix (Fin 2) (Fin 2) BoolSemifield} :
    A ∈ boolFinTwoIndepFinset ↔ A = boolAllOnes ∨ HasZeroRowOrCol A := by
  rw [boolFinTwoIndepFinset_def, Finset.mem_insert, mem_zeroRowOrColFinset]

private lemma isUnit_matrix_fin_two_boolSemifield_iff
    {U : Matrix (Fin 2) (Fin 2) BoolSemifield} :
    IsUnit U ↔ U = 1 ∨ U = (Equiv.swap 0 1).permMatrix BoolSemifield := by
  refine ⟨fun hU ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ isUnit_one) fun h2 ↦ h2 ▸ by
    simpa using Matrix.isUnit_diagonal_mul_permMatrix
      (fun _ : Fin 2 ↦ (1 : BoolSemifieldˣ)) (Equiv.swap 0 1)⟩
  obtain ⟨d, σ, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix U).mp hU
  have hd : Matrix.diagonal (fun i : Fin 2 ↦ (d i : BoolSemifield)) = 1 := Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [BoolSemifield.isUnit_iff_eq_one.mp (d i).isUnit]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hd, Matrix.one_mul]
  exact (by fin_cases σ <;> decide : σ = 1 ∨ σ = Equiv.swap 0 1).imp
    (fun h ↦ by simp [h]) (fun h ↦ by rw [h])

private lemma unitaryCayley_matrix_fin_two_boolSemifield_adj_iff
    {A B : Matrix (Fin 2) (Fin 2) BoolSemifield} :
    (unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)).Adj A B ↔
      A ≠ B ∧ (A + 1 = B ∨ B + 1 = A ∨
        A + (Equiv.swap 0 1).permMatrix BoolSemifield = B ∨
        B + (Equiv.swap 0 1).permMatrix BoolSemifield = A) := by
  rw [unitaryCayley_adj]
  refine and_congr_right fun _ ↦ ⟨fun ⟨U, hU, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hAB | hBA <;>
      rcases isUnit_matrix_fin_two_boolSemifield_iff.mp hU with rfl | rfl <;> tauto
  · rcases h with h1 | h2 | h3 | h4
    · exact ⟨1, isUnit_one, Or.inl h1⟩
    · exact ⟨1, isUnit_one, Or.inr h2⟩
    · exact ⟨_, isUnit_matrix_fin_two_boolSemifield_iff.mpr (Or.inr rfl), Or.inl h3⟩
    · exact ⟨_, isUnit_matrix_fin_two_boolSemifield_iff.mpr (Or.inr rfl), Or.inr h4⟩

/-- `SimpleGraph.boolFinTwoIndepFinset` is a `10`-independent set in
`unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)`. -/
theorem isNIndepSet_boolFinTwoIndepFinset :
    (unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)).IsNIndepSet 10
      boolFinTwoIndepFinset := by
  have hone_add : ∀ x : BoolSemifield, 1 + x = 1 := fun x ↦
    (BoolSemifield.eq_zero_or_eq_one x).elim (fun h ↦ h ▸ add_zero 1)
      (fun h ↦ h ▸ BoolSemifield.one_add_one)
  have hnot_adj_all : ∀ X : Matrix (Fin 2) (Fin 2) BoolSemifield, HasZeroRowOrCol X →
      ¬ (unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)).Adj boolAllOnes X := by
    intro X hX hadj
    obtain ⟨hne, U, hU, h1 | h2⟩ := unitaryCayley_adj.mp hadj
    · exact hne (h1.symm.trans (Matrix.ext fun i j ↦ by simp [hone_add])).symm
    · obtain ⟨_, σ, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix U).mp hU
      rcases hX with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
      · let j : Fin 2 := 1 - σ i₀
        have hj : σ i₀ ≠ j := by dsimp [j]; generalize σ i₀ = x; fin_cases x <;> decide
        have hentry := congr_fun₂ h2 i₀ j
        rw [Matrix.add_apply, Matrix.diagonal_mul_permMatrix_apply] at hentry
        simp [hi₀ j, hj] at hentry
      · let i : Fin 2 := σ⁻¹ (1 - j₀)
        have hi : σ i ≠ j₀ := by dsimp [i]; rw [Equiv.apply_symm_apply]; fin_cases j₀ <;> decide
        have hentry := congr_fun₂ h2 i j₀
        rw [Matrix.add_apply, Matrix.diagonal_mul_permMatrix_apply] at hentry
        simp [hj₀ i, hi] at hentry
  refine ⟨fun A hA B hB hAB hadj ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, mem_boolFinTwoIndepFinset] at hA hB
    rcases hA with rfl | hA₀ <;> rcases hB with rfl | hB₀
    · exact hAB rfl
    · exact hnot_adj_all B hB₀ hadj
    · exact hnot_adj_all A hA₀ hadj.symm
    · exact isIndepSet_zeroRowOrColFinset 2
        (mem_zeroRowOrColFinset.mpr hA₀) (mem_zeroRowOrColFinset.mpr hB₀) hAB hadj
  · have hc := Matrix.card_zeroRowOrColFinset 2 BoolSemifield
    rw [BoolSemifield.card_eq_two] at hc; norm_num [Finset.sum_range_succ] at hc
    have hW₀_card : (zeroRowOrColFinset 2 BoolSemifield).card = 9 := by exact_mod_cast hc
    rw [boolFinTwoIndepFinset_def, Finset.card_insert_of_notMem (by simp), hW₀_card]

/-- Every `2 × 2` Boolean matrix outside `SimpleGraph.boolFinTwoIndepFinset` is adjacent to
`Matrix.boolAllOnes` in `unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)`. -/
theorem adj_boolAllOnes_of_notMem_boolFinTwoIndepFinset
    {M : Matrix (Fin 2) (Fin 2) BoolSemifield} (hM : M ∉ boolFinTwoIndepFinset) :
    (unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)).Adj M boolAllOnes := by
  rw [mem_boolFinTwoIndepFinset, not_or] at hM; obtain ⟨hne, hnot_zero⟩ := hM
  have hadd1 : ∀ x : BoolSemifield, x + 1 = 1 := fun x ↦
    (BoolSemifield.eq_zero_or_eq_one x).elim (fun h ↦ h ▸ zero_add 1)
      (fun h ↦ h ▸ BoolSemifield.one_add_one)
  rw [unitaryCayley_matrix_fin_two_boolSemifield_adj_iff]
  refine ⟨hne, ?_⟩
  by_cases hdiag : M 0 0 = 1 ∧ M 1 1 = 1
  · right; right; left
    rw [show (Equiv.swap (0 : Fin 2) 1).permMatrix BoolSemifield =
      Matrix.diagonal (fun _ : Fin 2 ↦ (1 : BoolSemifield)) *
        (Equiv.swap 0 1).permMatrix BoolSemifield by simp]
    ext i j; rw [Matrix.add_apply, Matrix.diagonal_mul_permMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [hdiag.1, hdiag.2, hadd1]
  · left
    have hdiag0 : M 0 0 = 0 ∨ M 1 1 = 0 :=
      (BoolSemifield.eq_zero_or_eq_one (M 0 0)).elim Or.inl fun h1 ↦
        Or.inr ((BoolSemifield.eq_zero_or_eq_one (M 1 1)).resolve_right fun h1' ↦ hdiag ⟨h1, h1'⟩)
    obtain ⟨h01, h10⟩ := offDiag_ne_zero_of_not_hasZeroRowOrCol hnot_zero hdiag0
    have hM01 := (BoolSemifield.eq_zero_or_eq_one (M 0 1)).resolve_left h01
    have hM10 := (BoolSemifield.eq_zero_or_eq_one (M 1 0)).resolve_left h10
    ext i j; fin_cases i <;> fin_cases j <;> simp [hadd1, hM01, hM10]

/-- Deleting `Matrix.boolAllOnes` from `unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)`
leaves an induced subgraph `Γ'` on `15` vertices with `18` edges, maximum degree `3`, and
independence number at most `9`. -/
theorem card_edgeFinset_and_maxDegree_induce_ne_boolAllOnes :
    let V' := {M : Matrix (Fin 2) (Fin 2) BoolSemifield // M ≠ boolAllOnes}
    let Γ' := (unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)).induce
      {M : Matrix (Fin 2) (Fin 2) BoolSemifield | M ≠ boolAllOnes}
    ∀ [DecidableRel Γ'.Adj],
      Fintype.card V' = 15 ∧ Γ'.edgeFinset.card = 18 ∧ Γ'.maxDegree = 3 ∧ Γ'.indepNum ≤ 9 := by
  intro V' Γ' hdec_arbitrary
  let decG : DecidableRel (unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)).Adj :=
    fun A B ↦ decidable_of_iff' _ unitaryCayley_matrix_fin_two_boolSemifield_adj_iff
  let decΓ : DecidableRel Γ'.Adj := fun u v ↦ decG u.1 v.1
  have hV' : Fintype.card V' = 15 := by
    have hcompl := Fintype.card_subtype_compl (fun M : Matrix (Fin 2) (Fin 2) BoolSemifield ↦
      M = boolAllOnes)
    have h1 : Fintype.card {M : Matrix (Fin 2) (Fin 2) BoolSemifield // M = boolAllOnes} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨boolAllOnes, rfl⟩, fun x ↦ Subtype.ext x.2⟩
    rw [Matrix.card_matrix_fin, BoolSemifield.card_eq_two, h1] at hcompl; omega
  obtain rfl : hdec_arbitrary = decΓ := Subsingleton.elim _ _
  have hedge : Γ'.edgeFinset.card = 18 := by decide
  have hmax : Γ'.maxDegree = 3 := by decide
  have hkwok := indepNum_mul_maxDegree_add_card_edgeFinset_le Γ'
  have hind9 : Γ'.indepNum ≤ 9 := by
    change Γ'.indepNum * Γ'.maxDegree + Γ'.edgeFinset.card ≤ Γ'.maxDegree * Fintype.card V' at hkwok
    rw [hmax, hedge, hV'] at hkwok; omega
  exact ⟨hV', hedge, hmax, hind9⟩

/-- The independence number of `unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)` is `10`,
matching the repaired lower bound with equality. -/
theorem indepNum_unitaryCayley_matrix_fin_two_boolSemifield :
    (unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)).indepNum = 10 := by
  classical
  let G := unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)
  refine le_antisymm ?_ (isNIndepSet_boolFinTwoIndepFinset.card_eq ▸
    isNIndepSet_boolFinTwoIndepFinset.isIndepSet.card_le_indepNum)
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  by_cases hall : boolAllOnes ∈ S
  · refine isNIndepSet_boolFinTwoIndepFinset.card_eq ▸ Finset.card_le_card fun M hMS ↦ ?_
    by_contra hnot
    have hadj := adj_boolAllOnes_of_notMem_boolFinTwoIndepFinset hnot
    exact hS.isIndepSet hMS hall hadj.ne hadj
  · let Γ' := G.induce {M : Matrix (Fin 2) (Fin 2) BoolSemifield | M ≠ boolAllOnes}
    let emb : {M : Matrix (Fin 2) (Fin 2) BoolSemifield // M ∈ S} ↪
        ↑{M : Matrix (Fin 2) (Fin 2) BoolSemifield | M ≠ boolAllOnes} :=
      ⟨fun x ↦ ⟨x.1, fun hEq ↦ hall (hEq ▸ x.2)⟩, fun _ _ hEq ↦ Subtype.ext
        (congrArg (fun z : ↑{M : Matrix (Fin 2) (Fin 2) BoolSemifield | M ≠ boolAllOnes} ↦ z.1)
          hEq)⟩
    have hS'_ind : Γ'.IsIndepSet (S.attach.map emb) := by
      intro u hu v hv huv hadj
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hv
      exact hS.isIndepSet x.2 y.2 (fun hEq ↦ huv (Subtype.ext hEq)) hadj
    have hle9 : S.card ≤ 9 := by
      simpa using hS'_ind.card_le_indepNum.trans
        card_edgeFinset_and_maxDegree_induce_ne_boolAllOnes.2.2.2
    omega

/-- The extended independence number of `unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)` is
`10`. -/
theorem eindepNum_unitaryCayley_matrix_fin_two_boolSemifield :
    (unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)).eindepNum = 10 := by
  rw [eindepNum_eq_natCast_indepNum, indepNum_unitaryCayley_matrix_fin_two_boolSemifield]; rfl

end BoolSemifieldFinTwo

end SimpleGraph

end Papers.arxiv_2311_08018
