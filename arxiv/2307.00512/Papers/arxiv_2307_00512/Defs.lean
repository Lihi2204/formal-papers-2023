module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoran Kong, "A Correction on a Proof of a
   Combinatorial Property of the Set of Minimal Vectors in Root Lattices $\mathbb{A}_n$",
   arXiv:2307.00512v1, https://arxiv.org/abs/2307.00512v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_00512/README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic

import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Core Definitions and Basis/Determinant Bridges for Type-`A_n` Minimal Vectors

This module defines the combinatorial set of roots associated with a basis of a free
`ℤ`-module, half-systems, characteristic determinants (Definition 6.1.4 of Martinet), the
codimension-one submodule `M'`, twin systems, and the projected set `S'`, together with
elementary basis-extraction and determinant bridges under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_00512.typeASetOfBasis`: the root set
  `{±e_i} ∪ {±(e_i - e_j) | i < j}` associated to a family `e : Fin n → M`.
* `Papers.arxiv_2307_00512.IsHalfSystem`: predicate for a half-system `H ⊆ S` choosing
  exactly one vector from each antipodal pair `{x, -x} ⊆ S`.
* `Papers.arxiv_2307_00512.charMinor`, `Papers.arxiv_2307_00512.IsCharDet`: characteristic
  determinant of order `r ≤ n` for `(B, S)` (Definition 6.1.4).
* `Papers.arxiv_2307_00512.submodTail`, `Papers.arxiv_2307_00512.tailBasis`,
  `Papers.arxiv_2307_00512.tailProj`: the submodule `M'` spanned by `e_2, …, e_n`, its
  basis, and the coordinate projection `M →ₗ[ℤ] M'`.
* `Papers.arxiv_2307_00512.twinSet`, `Papers.arxiv_2307_00512.projectedSet`: twin systems
  `{x ∈ M' \ {0} | x ∈ S ∧ e_1 + x ∈ S}` and the corrected projected set `S'`.
* `Papers.arxiv_2307_00512.exists_basis_mem_of_hypotheses`: extraction of a `ℤ`-basis of `M`
  contained in `S` from the rank and generating hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2307.00512v1`):
  - Theorem  (conclusion set): `typeASetOfBasis`,
    `ncard_typeASetOfBasis`.
  - Section 2: `charMinor`, `IsCharDet`.
  - Section 2 ( setup) and Section 3.1 (`S'`): `IsHalfSystem`,
    `submodTail`, `tailBasis`, `tailProj`, `twinSet`, `projectedSet`.

## Formalization Notes

None in the core definitions; errata in Section 3.3 are treated in
`MistakesAndCounterexample.lean`.
-/

public section

namespace Papers.arxiv_2307_00512

section TypeASet

variable {M : Type*} [AddCommGroup M]

/-- The set of vectors `{±e_i | i} ∪ {±(e_i - e_j) | i < j}` associated to a tuple
`e : Fin n → M`. -/
def typeASetOfBasis {n : ℕ} (e : Fin n → M) : Set M :=
  {x | ∃ i : Fin n, x = e i ∨ x = -e i} ∪
    {x | ∃ i j : Fin n, i < j ∧ (x = e i - e j ∨ x = -(e i - e j))}

/-- Definitional unfolding of `typeASetOfBasis`. -/
theorem typeASetOfBasis_def {n : ℕ} (e : Fin n → M) :
    typeASetOfBasis e =
      {x | ∃ i : Fin n, x = e i ∨ x = -e i} ∪
        {x | ∃ i j : Fin n, i < j ∧ (x = e i - e j ∨ x = -(e i - e j))} := by
  rfl

theorem mem_typeASetOfBasis_iff {n : ℕ} (e : Fin n → M) (x : M) :
    x ∈ typeASetOfBasis e ↔
      (∃ i : Fin n, x = e i ∨ x = -e i) ∨
        (∃ i j : Fin n, i < j ∧ (x = e i - e j ∨ x = -(e i - e j))) :=
  Iff.rfl

/-- Every basis vector belongs to `typeASetOfBasis e`. -/
@[simp]
theorem apply_mem_typeASetOfBasis {n : ℕ} (e : Fin n → M) (i : Fin n) :
    e i ∈ typeASetOfBasis e :=
  Or.inl ⟨i, Or.inl rfl⟩

/-- Every negated basis vector belongs to `typeASetOfBasis e`. -/
@[simp]
theorem neg_apply_mem_typeASetOfBasis {n : ℕ} (e : Fin n → M) (i : Fin n) :
    -e i ∈ typeASetOfBasis e :=
  Or.inl ⟨i, Or.inr rfl⟩

/-- Every difference `e i - e j` with `i ≠ j` belongs to `typeASetOfBasis e`. -/
theorem sub_mem_typeASetOfBasis {n : ℕ} (e : Fin n → M) {i j : Fin n} (hij : i ≠ j) :
    e i - e j ∈ typeASetOfBasis e := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Or.inr ⟨i, j, hlt, Or.inl rfl⟩
  · refine Or.inr ⟨j, i, hgt, Or.inr ?_⟩
    rw [neg_sub]

/-- `typeASetOfBasis e` is closed under negation. -/
theorem neg_mem_typeASetOfBasis {n : ℕ} (e : Fin n → M) {x : M}
    (hx : x ∈ typeASetOfBasis e) : -x ∈ typeASetOfBasis e := by
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl⟩
  · exact Or.inl ⟨i, Or.inr rfl⟩
  · rw [neg_neg]; exact Or.inl ⟨i, Or.inl rfl⟩
  · exact Or.inr ⟨i, j, hij, Or.inr rfl⟩
  · rw [neg_neg]; exact Or.inr ⟨i, j, hij, Or.inl rfl⟩

/-- `typeASetOfBasis e` is always finite. -/
theorem finite_typeASetOfBasis {n : ℕ} (e : Fin n → M) : (typeASetOfBasis e).Finite := by
  have hsub : typeASetOfBasis e ⊆
      (Set.range e ∪ Set.range (fun i ↦ -e i)) ∪
        (Set.range (fun p : Fin n × Fin n ↦ e p.1 - e p.2) ∪
          Set.range (fun p : Fin n × Fin n ↦ -(e p.1 - e p.2))) := by
    intro x hx
    rcases hx with ⟨i, rfl | rfl⟩ | ⟨i, j, _, rfl | rfl⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr (Or.inl ⟨(i, j), rfl⟩)
    · exact Or.inr (Or.inr ⟨(i, j), rfl⟩)
  exact (((Set.finite_range e).union (Set.finite_range _)).union
    ((Set.finite_range _).union (Set.finite_range _))).subset hsub

/-- `0` does not lie in `typeASetOfBasis e` when `e` is linearly independent. -/
theorem zero_notMem_typeASetOfBasis {n : ℕ} {e : Fin n → M}
    (he : LinearIndependent ℤ e) : (0 : M) ∉ typeASetOfBasis e := by
  intro h0
  rcases h0 with ⟨i, hi | hi⟩ | ⟨i, j, hij, hij' | hij'⟩
  · exact he.ne_zero i hi.symm
  · exact he.ne_zero i (neg_eq_zero.mp hi.symm)
  · exact hij.ne (he.injective (sub_eq_zero.mp hij'.symm))
  · exact hij.ne (he.injective (sub_eq_zero.mp (neg_eq_zero.mp hij'.symm)))

/-- The cardinality of `typeASetOfBasis e` is `n * (n + 1)` whenever `e : Fin n → M` is
`ℤ`-linearly independent. -/
theorem ncard_typeASetOfBasis {n : ℕ} {e : Fin n → M}
    (he : LinearIndependent ℤ e) : (typeASetOfBasis e).ncard = n * (n + 1) := by
  let ι := (Bool × Fin n) ⊕ (Bool × {p : Fin n × Fin n // p.1 < p.2})
  let f : ι → M := Sum.elim
    (fun p ↦ if p.1 then e p.2 else -e p.2)
    (fun p ↦ if p.1 then e p.2.1.1 - e p.2.1.2 else -(e p.2.1.1 - e p.2.1.2))
  have hrange : Set.range f = typeASetOfBasis e := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      rcases a with ⟨b, i⟩ | ⟨b, ⟨⟨i, j⟩, hij⟩⟩
      · cases b
        · exact Or.inl ⟨i, Or.inr rfl⟩
        · exact Or.inl ⟨i, Or.inl rfl⟩
      · cases b
        · exact Or.inr ⟨i, j, hij, Or.inr rfl⟩
        · exact Or.inr ⟨i, j, hij, Or.inl rfl⟩
    · rintro (⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl⟩)
      · exact ⟨Sum.inl (true, i), by simp [f]⟩
      · exact ⟨Sum.inl (false, i), by simp [f]⟩
      · exact ⟨Sum.inr (true, ⟨(i, j), hij⟩), by simp [f]⟩
      · exact ⟨Sum.inr (false, ⟨(i, j), hij⟩), by simp [f]⟩
  let coord : ι → Fin n → ℤ := fun a k ↦ match a with
    | Sum.inl (b, i) => (if b then 1 else -1) * (if i = k then 1 else 0)
    | Sum.inr (b, p) =>
        (if b then 1 else -1) *
          ((if p.1.1 = k then 1 else 0) - (if p.1.2 = k then 1 else 0))
  have hsum : ∀ a : ι, ∑ k : Fin n, coord a k • e k = f a := by
    intro a
    rcases a with ⟨b, i⟩ | ⟨b, ⟨⟨i, j⟩, hij⟩⟩
    · rw [Finset.sum_eq_single i]
      · cases b <;> simp [coord, f]
      · intro k _ hki
        simp [coord, hki.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))) (fun k _ hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [coord, Ne.symm hk.1, Ne.symm hk.2]),
        Finset.sum_pair hij.ne]
      cases b <;> simp [coord, f, hij.ne, hij.ne', sub_eq_add_neg, add_comm]
  have hcoord_inl : ∀ (b : Bool) (i k : Fin n),
      coord (Sum.inl (b, i)) k = (if b then 1 else -1) * (if i = k then 1 else 0) :=
    fun _ _ _ ↦ rfl
  have hcoord_inr : ∀ (b : Bool) (p : {p : Fin n × Fin n // p.1 < p.2}) (k : Fin n),
      coord (Sum.inr (b, p)) k =
        (if b then 1 else -1) *
          ((if p.1.1 = k then 1 else 0) - (if p.1.2 = k then 1 else 0)) :=
    fun _ _ _ ↦ rfl
  have hinj : Function.Injective f := by
    intro a₁ a₂ ha
    have hlin : ∑ k : Fin n, (coord a₁ k - coord a₂ k) • e k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hsum a₁, hsum a₂, ha, sub_self]
    have hdiff := Fintype.linearIndependent_iff.mp he (fun k ↦ coord a₁ k - coord a₂ k) hlin
    have hcoord_eq : ∀ k, coord a₁ k = coord a₂ k := fun k ↦ sub_eq_zero.mp (hdiff k)
    have hsupp_inl : ∀ (b : Bool) (i k : Fin n), coord (Sum.inl (b, i)) k ≠ 0 ↔ k = i := by
      intro b i k
      rw [hcoord_inl]
      by_cases hik : i = k
      · subst hik; cases b <;> simp
      · cases b <;> simp [hik, Ne.symm hik]
    have hsupp_inr : ∀ (b : Bool) (p : {p : Fin n × Fin n // p.1 < p.2}) (k : Fin n),
        coord (Sum.inr (b, p)) k ≠ 0 ↔ k = p.1.1 ∨ k = p.1.2 := by
      intro b ⟨⟨i, j⟩, hij⟩ k
      rw [hcoord_inr]
      by_cases hki : i = k <;> by_cases hkj : j = k
      · exact False.elim (hij.ne (hki.trans hkj.symm))
      · subst hki; cases b <;> simp [hkj, Ne.symm hkj]
      · subst hkj; cases b <;> simp [hki, Ne.symm hki]
      · cases b <;> simp [hki, hkj, Ne.symm hki, Ne.symm hkj]
    rcases a₁ with ⟨b₁, i₁⟩ | ⟨b₁, ⟨⟨i₁, j₁⟩, hij₁⟩⟩ <;>
      rcases a₂ with ⟨b₂, i₂⟩ | ⟨b₂, ⟨⟨i₂, j₂⟩, hij₂⟩⟩
    · have hne1 : coord (Sum.inl (b₁, i₁)) i₁ ≠ 0 := (hsupp_inl b₁ i₁ i₁).mpr rfl
      rw [hcoord_eq i₁, hsupp_inl] at hne1
      obtain rfl : i₁ = i₂ := hne1
      have h := hcoord_eq i₁
      rw [hcoord_inl, hcoord_inl] at h
      cases b₁ <;> cases b₂ <;> simp_all
    · exfalso
      have hi2 : i₂ = i₁ := by
        have hne : coord (Sum.inr (b₂, ⟨(i₂, j₂), hij₂⟩)) i₂ ≠ 0 :=
          (hsupp_inr b₂ ⟨(i₂, j₂), hij₂⟩ i₂).mpr (Or.inl rfl)
        rw [← hcoord_eq i₂, hsupp_inl] at hne
        exact hne
      have hj2 : j₂ = i₁ := by
        have hne : coord (Sum.inr (b₂, ⟨(i₂, j₂), hij₂⟩)) j₂ ≠ 0 :=
          (hsupp_inr b₂ ⟨(i₂, j₂), hij₂⟩ j₂).mpr (Or.inr rfl)
        rw [← hcoord_eq j₂, hsupp_inl] at hne
        exact hne
      exact hij₂.ne (hi2.trans hj2.symm)
    · exfalso
      have hi1 : i₁ = i₂ := by
        have hne : coord (Sum.inr (b₁, ⟨(i₁, j₁), hij₁⟩)) i₁ ≠ 0 :=
          (hsupp_inr b₁ ⟨(i₁, j₁), hij₁⟩ i₁).mpr (Or.inl rfl)
        rw [hcoord_eq i₁, hsupp_inl] at hne
        exact hne
      have hj1 : j₁ = i₂ := by
        have hne : coord (Sum.inr (b₁, ⟨(i₁, j₁), hij₁⟩)) j₁ ≠ 0 :=
          (hsupp_inr b₁ ⟨(i₁, j₁), hij₁⟩ j₁).mpr (Or.inr rfl)
        rw [hcoord_eq j₁, hsupp_inl] at hne
        exact hne
      exact hij₁.ne (hi1.trans hj1.symm)
    · have hset : ({i₁, j₁} : Finset (Fin n)) = {i₂, j₂} := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [← hsupp_inr b₁ ⟨(i₁, j₁), hij₁⟩ k, hcoord_eq k, hsupp_inr b₂ ⟨(i₂, j₂), hij₂⟩ k]
      have hmin : i₁ = i₂ := by
        have h1 : i₁ = Finset.min' {i₁, j₁} (by simp) :=
          le_antisymm (Finset.le_min' _ _ _ fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> [rfl; exact hij₁.le])
            (Finset.min'_le _ _ (by simp))
        have h2 : i₂ = Finset.min' {i₂, j₂} (by simp) :=
          le_antisymm (Finset.le_min' _ _ _ fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> [rfl; exact hij₂.le])
            (Finset.min'_le _ _ (by simp))
        rw [h1, h2]
        congr 1
      have hmax : j₁ = j₂ := by
        have h1 : j₁ = Finset.max' {i₁, j₁} (by simp) :=
          le_antisymm (Finset.le_max' _ _ (by simp))
            (Finset.max'_le _ _ _ fun x hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> [exact hij₁.le; rfl])
        have h2 : j₂ = Finset.max' {i₂, j₂} (by simp) :=
          le_antisymm (Finset.le_max' _ _ (by simp))
            (Finset.max'_le _ _ _ fun x hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> [exact hij₂.le; rfl])
        rw [h1, h2]
        congr 1
      rcases hmin with rfl
      rcases hmax with rfl
      have h := hcoord_eq i₁
      dsimp only [coord] at h
      cases b₁ <;> cases b₂ <;> simp [hij₁.ne'] at h <;> rfl
  rw [← hrange, Set.ncard_range_of_injective hinj]
  have hpairs : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
    let ePair : {p : Fin n × Fin n // p.1 < p.2} ≃
        {s : Finset (Fin n) // s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n))} :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij.ne⟩⟩
        invFun := fun ⟨s, hs⟩ ↦
          have hcard : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
          let a := s.min' (Finset.card_pos.mp (by omega))
          let b := s.max' (Finset.card_pos.mp (by omega))
          ⟨(a, b), by
            have hb : b ∈ s := Finset.max'_mem _ _
            refine lt_of_le_of_ne (Finset.min'_le _ _ hb) ?_
            intro heq
            have hsub : s ⊆ {a} := fun x hx ↦ Finset.mem_singleton.mpr
              (le_antisymm ((Finset.le_max' _ _ hx).trans_eq heq.symm) (Finset.min'_le _ _ hx))
            have hle1 : s.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
            omega⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          refine Subtype.ext (Prod.ext ?_ ?_)
          · exact le_antisymm (Finset.min'_le _ _ (by simp))
              (Finset.le_min' _ (by simp) _ fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> [rfl; exact hij.le])
          · exact le_antisymm (Finset.max'_le _ (by simp) _ fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> [exact hij.le; rfl])
              (Finset.le_max' _ _ (by simp))
        right_inv := fun ⟨s, hs⟩ ↦ by
          ext x
          have hcard : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
          dsimp
          constructor
          · intro hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.min'_mem _ _
            · exact Finset.max'_mem _ _
          · intro hx
            set a := s.min' (Finset.card_pos.mp (by omega))
            set b := s.max' (Finset.card_pos.mp (by omega))
            have hab : a ≠ b := by
              intro h
              have hsub : s ⊆ {a} := fun y hy ↦ Finset.mem_singleton.mpr
                (le_antisymm ((Finset.le_max' _ _ hy).trans_eq h.symm) (Finset.min'_le _ _ hy))
              have hle1 := (Finset.card_le_card hsub).trans (by simp : ({a} : Finset _).card ≤ 1)
              omega
            have hsub : {a, b} ⊆ s := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact Finset.min'_mem _ _
              · exact Finset.max'_mem _ _
            have heq : ({a, b} : Finset (Fin n)) = s :=
              Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, hcard])
            rw [← heq] at hx
            exact hx }
    rw [Fintype.card_congr ePair, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hchoose : 2 * n.choose 2 + 2 * n = n * (n + 1) := by
    rw [Nat.choose_two_right]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_one_sub_one]
      have hdiv : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨(m + 1) * k, by rw [hk]; ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by rw [hk]; ring⟩
      rw [Nat.mul_div_cancel' hdiv]
      ring
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, hpairs]
  omega

end TypeASet

section HalfSystem

variable {M : Type*} [AddCommGroup M]

/-- A half-system of a symmetric set `S ⊆ M` is a subset `H ⊆ S` selecting exactly one
representative from each antipodal pair `{x, -x}`. -/
def IsHalfSystem (S H : Set M) : Prop :=
  H ⊆ S ∧ (∀ x ∈ S, x ∈ H ∨ -x ∈ H) ∧ (∀ x ∈ H, -x ∉ H)

/-- Definitional unfolding of `IsHalfSystem`. -/
theorem isHalfSystem_def (S H : Set M) :
    IsHalfSystem S H ↔ H ⊆ S ∧ (∀ x ∈ S, x ∈ H ∨ -x ∈ H) ∧ (∀ x ∈ H, -x ∉ H) :=
  Iff.rfl

/-- Every zero-free symmetric subset of a `2`-torsion-free abelian group admits a half-system. -/
theorem exists_isHalfSystem {S : Set M} (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (htors : ∀ x : M, x ≠ 0 → x ≠ -x) : ∃ H : Set M, IsHalfSystem S H := by
  let s : Setoid M :=
    { r := fun x y ↦ x = y ∨ x = -y
      iseqv :=
        { refl := fun x ↦ Or.inl rfl
          symm := by
            rintro x y (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (neg_neg _).symm
          trans := by
            rintro x y z (rfl | rfl) (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (neg_neg _) } }
  let H : Set M := {x ∈ S | x = (@Quotient.mk M s x).out}
  refine ⟨H, fun _ hx ↦ hx.1, ?_, ?_⟩
  · intro x hx
    have hout : s.r (@Quotient.mk M s x).out x := Quotient.mk_out x
    rcases hout with h1 | h1
    · exact Or.inl ⟨hx, h1.symm⟩
    · have hq : @Quotient.mk M s (-x) = @Quotient.mk M s x :=
        Quotient.sound (Or.inr rfl)
      exact Or.inr ⟨hneg x hx, by rw [hq, h1]⟩
  · intro x hx hnx
    have hq : @Quotient.mk M s (-x) = @Quotient.mk M s x :=
      Quotient.sound (Or.inr rfl)
    have h1 : x = (@Quotient.mk M s x).out := hx.2
    have h2 : -x = (@Quotient.mk M s (-x)).out := hnx.2
    rw [hq, ← h1] at h2
    exact htors x (fun hx0 ↦ h0 (hx0 ▸ hx.1)) h2.symm

/-- A half-system of a symmetric set `S` has half the `ℕ∞`-cardinality of `S`. -/
theorem IsHalfSystem.encard_eq_two_mul {S H : Set M} (hH : IsHalfSystem S H)
    (hneg : ∀ x ∈ S, -x ∈ S) : S.encard = 2 * H.encard := by
  have hunion : S = H ∪ Neg.neg '' H := by
    ext x
    constructor
    · intro hx
      rcases hH.2.1 x hx with h | h
      · exact Or.inl h
      · exact Or.inr ⟨-x, h, neg_neg x⟩
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact hH.1 hx
      · exact hneg y (hH.1 hy)
  have hdisj : Disjoint H (Neg.neg '' H) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    exact hH.2.2 y hy hx
  have hinj : Function.Injective (Neg.neg : M → M) := neg_injective
  rw [hunion, Set.encard_union_eq hdisj, hinj.encard_image H, two_mul]

/-- A half-system of a symmetric set `S` has half the `ℕ`-cardinality of `S`. -/
theorem IsHalfSystem.ncard_eq_two_mul {S H : Set M} (hH : IsHalfSystem S H)
    (hneg : ∀ x ∈ S, -x ∈ S) : S.ncard = 2 * H.ncard := by
  have h := hH.encard_eq_two_mul hneg
  simp only [Set.ncard_def, h, two_mul]
  by_cases hfin : H.Finite
  · rw [ENat.toNat_add hfin.encard_lt_top.ne hfin.encard_lt_top.ne]
  · have htop : H.encard = ⊤ := Set.Infinite.encard_eq hfin
    simp [htop]

/-- A half-system `H` is finite iff `S` is finite (when `S` is symmetric). -/
theorem IsHalfSystem.finite_iff {S H : Set M} (hH : IsHalfSystem S H)
    (hneg : ∀ x ∈ S, -x ∈ S) : H.Finite ↔ S.Finite := by
  rw [← Set.encard_lt_top_iff, ← Set.encard_lt_top_iff, hH.encard_eq_two_mul hneg, two_mul,
    ENat.add_lt_top]
  exact ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩

end HalfSystem

section TorsionAndMinor

variable {M : Type*} [AddCommGroup M]

/-- In a free `ℤ`-module, `x ≠ 0` implies `x ≠ -x`. -/
theorem ne_neg_of_ne_zero [Module.Free ℤ M] {x : M} (hx : x ≠ 0) : x ≠ -x := by
  intro h
  have h2 : (2 : ℤ) • x = 0 := by
    rw [two_zsmul]
    exact add_eq_zero_iff_eq_neg.mpr h
  have hzero : x = 0 := (smul_eq_zero.mp h2).resolve_left (by decide)
  exact hx hzero

/-- The `r × r` minor extracted from the coordinate matrix of `x : Fin r → M` in the basis
`B : Module.Basis (Fin n) ℤ M` along row embedding `row`. -/
def charMinor {n : ℕ} (B : Module.Basis (Fin n) ℤ M) {r : ℕ}
    (row : Fin r ↪ Fin n) (x : Fin r → M) : ℤ :=
  Matrix.det (Matrix.of fun i j ↦ B.repr (x j) (row i))

/-- Definitional unfolding of `charMinor`. -/
theorem charMinor_def {n : ℕ} (B : Module.Basis (Fin n) ℤ M) {r : ℕ}
    (row : Fin r ↪ Fin n) (x : Fin r → M) :
    charMinor B row x = Matrix.det (Matrix.of fun i j ↦ B.repr (x j) (row i)) := by
  rfl

/-- At order `r = n` with the identity row embedding, `charMinor` equals `B.det`. -/
@[simp]
theorem charMinor_refl {n : ℕ} (B : Module.Basis (Fin n) ℤ M) (x : Fin n → M) :
    charMinor B (Function.Embedding.refl (Fin n)) x = B.det x := by
  rw [charMinor_def, B.det_apply]
  congr 1

/-- Predicate stating that `d` is a characteristic determinant of order `r` for `(B, S)`, i.e.
`r ≤ n` and `d` is an `r × r` minor extracted from the `B`-coordinate matrix of distinct
elements of `S`. -/
def IsCharDet {n : ℕ} (B : Module.Basis (Fin n) ℤ M) (S : Set M) (r : ℕ) (d : ℤ) : Prop :=
  r ≤ n ∧ ∃ (row : Fin r ↪ Fin n) (col : Fin r → M),
    Function.Injective col ∧ (∀ j, col j ∈ S) ∧ charMinor B row col = d

theorem isCharDet_def {n : ℕ} (B : Module.Basis (Fin n) ℤ M) (S : Set M) (r : ℕ) (d : ℤ) :
    IsCharDet B S r d ↔
      r ≤ n ∧ ∃ (row : Fin r ↪ Fin n) (col : Fin r → M),
        Function.Injective col ∧ (∀ j, col j ∈ S) ∧ charMinor B row col = d :=
  Iff.rfl

end TorsionAndMinor

section RankAndBasis

variable {M : Type*} [AddCommGroup M]

/-- Changing bases in a free `ℤ`-module preserves the absolute value of `B.det`. -/
theorem abs_det_basis_eq {n : ℕ} (B B' : Module.Basis (Fin n) ℤ M) (v : Fin n → M) :
    |B'.det v| = |B.det v| := by
  have hmul : B'.toMatrix v = B'.toMatrix B * B.toMatrix v :=
    (B'.toMatrix_mul_toMatrix B v).symm
  have hdet : B'.det v = B'.det B * B.det v := by
    rw [B'.det_apply, hmul, Matrix.det_mul, ← B'.det_apply, ← B.det_apply]
  have hunit : IsUnit (B'.det B) := B'.isUnit_det B
  obtain h1 | h1 := Int.isUnit_iff.mp hunit <;> simp [hdet, h1]

/-- If `v : Fin n → M` is not `ℤ`-linearly independent, then `B.det v = 0`. -/
theorem det_eq_zero_of_not_linearIndependent {n : ℕ} (B : Module.Basis (Fin n) ℤ M)
    {v : Fin n → M} (hli : ¬ LinearIndependent ℤ v) : B.det v = 0 := by
  by_contra h0
  apply hli
  have hdetQ : ((B.toMatrix v).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [← Int.cast_det, ← B.det_apply]
    exact Int.cast_ne_zero.mpr h0
  have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hdetQ
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  have hcQ : ∑ j, (c j : ℚ) • ((B.toMatrix v).map (Int.cast : ℤ → ℚ)).col j = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.map_apply,
      Module.Basis.toMatrix_apply, smul_eq_mul, Pi.zero_apply]
    have hcoord := congrArg (fun m ↦ B.repr m i) hc
    rw [map_zero, map_sum, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_apply'] at hcoord
    simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoord
    have hcast : ((∑ j : Fin n, c j * B.repr (v j) i : ℤ) : ℚ) = 0 := by
      exact_mod_cast hcoord
    push_cast at hcast
    exact hcast
  intro j
  exact Int.cast_injective (α := ℚ) (Fintype.linearIndependent_iff.mp hcols _ hcQ j)

/-- If every `n` `ℤ`-linearly independent elements of `S` generate `M`, then
`B.det v ∈ {-1, 0, 1}` for any `v : Fin n → M` with entries in `S`. -/
theorem det_mem_of_hypotheses {n : ℕ} (B : Module.Basis (Fin n) ℤ M) {S : Set M}
    (hgen : ∀ v : Fin n → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {v : Fin n → M} (hv : ∀ i, v i ∈ S) :
    B.det v = 0 ∨ B.det v = 1 ∨ B.det v = -1 := by
  by_cases hli : LinearIndependent ℤ v
  · have hspan := hgen v hv hli
    have hunit : IsUnit (B.det v) := (B.is_basis_iff_det).mp ⟨hli, hspan⟩
    exact Or.inr (Int.isUnit_iff.mp hunit)
  · exact Or.inl (det_eq_zero_of_not_linearIndependent B hli)

private theorem map_mem_span_rat {W : Type*} [AddCommGroup W] [Module ℚ W]
    (φ : M →ₗ[ℤ] W) (S : Set M) {x : M} (hx : x ∈ Submodule.span ℤ S) :
    φ x ∈ Submodule.span ℚ (φ '' S) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
    exact Submodule.smul_mem _ _ hx

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- From `Module.finrank ℤ (Submodule.span ℤ S) = n` inside a rank-`n` free `ℤ`-module `M`,
one can extract `n` `ℤ`-linearly independent elements of `S`. -/
theorem exists_linearIndependent_mem_of_finrank_span {n : ℕ}
    (hrank : Module.finrank ℤ M = n) {S : Set M}
    (hspan : Module.finrank ℤ (Submodule.span ℤ S) = n) :
    ∃ v : Fin n → M, (∀ i, v i ∈ S) ∧ LinearIndependent ℤ v := by
  let b₀ : Module.Basis (Fin n) ℤ M := Module.finBasisOfFinrankEq ℤ M hrank
  let φ : M →ₗ[ℤ] (Fin n → ℚ) :=
    { toFun := fun x i ↦ (b₀.repr x i : ℚ)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply b₀.repr.injective
    ext i
    exact Int.cast_injective (α := ℚ) (congrFun hxy i)
  let N := Submodule.span ℤ S
  obtain ⟨k, bNk⟩ := Submodule.basisOfPid b₀ N
  have hk : k = n := by
    have hcard : Module.finrank ℤ N = k := by
      rw [Module.finrank_eq_card_basis bNk, Fintype.card_fin]
    dsimp only [N] at hcard
    rw [hspan] at hcard
    exact hcard.symm
  let bN : Module.Basis (Fin n) ℤ N := bNk.reindex (finCongr hk)
  let w : Fin n → (Fin n → ℚ) := fun i ↦ φ (bN i : M)
  have hw_li : LinearIndependent ℚ w := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    let d : ℕ := ∏ i : Fin n, (c i).den
    have hd_pos : 0 < d := Finset.prod_pos fun i _ ↦ (c i).pos
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    let z : Fin n → ℤ := fun i ↦ (c i).num * (d / (c i).den : ℕ)
    have hzc : ∀ i, (z i : ℚ) = (d : ℚ) * c i := by
      intro i
      have hdiv : (c i).den ∣ d :=
        Finset.dvd_prod_of_mem (fun j ↦ (c j).den) (Finset.mem_univ i)
      have hden0 : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).pos.ne'
      simp only [z, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdiv hden0]
      have hrat : ((c i).num : ℚ) / ((c i).den : ℚ) = c i := Rat.num_div_den (c i)
      rw [mul_div_assoc', mul_comm ((c i).num : ℚ), ← mul_div_assoc', hrat]
    have hsum0 : φ (∑ i, z i • (bN i : M)) = 0 := by
      rw [map_sum]
      simp only [map_zsmul]
      have hsmul : ∑ i, z i • φ (bN i : M) = ∑ i, ((d : ℚ) * c i) • w i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ext k
        simp [w, hzc i]
      rw [hsmul]
      have hdsmul : ∑ i, ((d : ℚ) * c i) • w i = (d : ℚ) • ∑ i, c i • w i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
      rw [hdsmul, hc, smul_zero]
    have hsumM : ∑ i, z i • (bN i : M) = 0 := hφ_inj (hsum0.trans (map_zero φ).symm)
    have hsumN : ∑ i, z i • bN i = 0 := by
      apply N.injective_subtype
      simpa using hsumM
    have hz0 := Fintype.linearIndependent_iff.mp bN.linearIndependent z hsumN
    intro i
    have hq0 : (d : ℚ) * c i = 0 := by
      rw [← hzc i, hz0 i, Int.cast_zero]
    exact (mul_eq_zero.mp hq0).resolve_left hd0
  have hmem_spanQ : ∀ i : Fin n, w i ∈ Submodule.span ℚ (φ '' S) :=
    fun i ↦ map_mem_span_rat φ S (bN i).2
  have hle_rank : n ≤ Module.finrank ℚ (Submodule.span ℚ (φ '' S)) := by
    have hle : Submodule.span ℚ (Set.range w) ≤ Submodule.span ℚ (φ '' S) :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem_spanQ)
    have hfr := Submodule.finrank_mono hle
    rwa [finrank_span_eq_card hw_li, Fintype.card_fin] at hfr
  have hge_rank : Module.finrank ℚ (Submodule.span ℚ (φ '' S)) ≤ n := by
    have hle := Submodule.finrank_le (Submodule.span ℚ (φ '' S))
    simpa using hle
  have heq_rank : Module.finrank ℚ (Submodule.span ℚ (φ '' S)) = n :=
    le_antisymm hge_rank hle_rank
  obtain ⟨g, hg_mem, _, hg_li⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq (K := ℚ) (s := φ '' S)
  have hg_mem' : ∀ i : Fin n, g (Fin.cast heq_rank.symm i) ∈ φ '' S := fun i ↦ hg_mem _
  choose v hvS hv_eq using hg_mem'
  refine ⟨v, hvS, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
  have hcQ : ∑ i, (c i : ℚ) • g (Fin.cast heq_rank.symm i) = 0 := by
    have hmap := congrArg φ hc
    rw [map_zero, map_sum] at hmap
    refine Eq.trans ?_ hmap
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hv_eq i, Int.cast_smul_eq_zsmul ℚ, map_zsmul]
  have hli_cast : LinearIndependent ℚ (fun i : Fin n ↦ g (Fin.cast heq_rank.symm i)) :=
    hg_li.comp _ (Fin.cast_injective heq_rank.symm)
  intro i
  exact Int.cast_injective (α := ℚ) (Fintype.linearIndependent_iff.mp hli_cast _ hcQ i)

/-- Under the rank and generating hypotheses, there exists a `ℤ`-basis of `M` consisting of
elements of `S`. -/
theorem exists_basis_mem_of_hypotheses {n : ℕ} (hrank : Module.finrank ℤ M = n) {S : Set M}
    (hspan : Module.finrank ℤ (Submodule.span ℤ S) = n)
    (hgen : ∀ v : Fin n → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    ∃ B : Module.Basis (Fin n) ℤ M, ∀ i, B i ∈ S := by
  obtain ⟨v, hvS, hli⟩ := exists_linearIndependent_mem_of_finrank_span hrank hspan
  exact ⟨Module.Basis.mk hli (hgen v hvS hli).ge, fun i ↦ by simpa using hvS i⟩

end RankAndBasis

section TailSubmodule

variable {M : Type*} [AddCommGroup M]

/-- The codimension-one submodule `M' = span_ℤ {B 1, …, B m}` for `B : Basis (Fin (m+1)) ℤ M`. -/
noncomputable def submodTail {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) : Submodule ℤ M :=
  Submodule.span ℤ (Set.range fun i : Fin m ↦ B i.succ)

theorem submodTail_def {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) :
    submodTail B = Submodule.span ℤ (Set.range fun i : Fin m ↦ B i.succ) := by
  rfl

/-- An element of `M` lies in `submodTail B` iff its `0`-th coordinate in `B` vanishes. -/
@[simp]
theorem mem_submodTail_iff {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (x : M) :
    x ∈ submodTail B ↔ B.repr x 0 = 0 := by
  constructor
  · intro hx
    rw [submodTail_def] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      simp [Fin.succ_ne_zero]
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  · intro hx0
    have hsum : x = ∑ i : Fin m, B.repr x i.succ • B i.succ := by
      have htotal := (B.sum_repr x).symm
      rw [Fin.sum_univ_succ, hx0, zero_smul, zero_add] at htotal
      exact htotal
    rw [hsum, submodTail_def]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- `submodTail B` is a free `ℤ`-module of rank `m` with canonical basis `i ↦ B i.succ`. -/
noncomputable def tailBasis {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) :
    Module.Basis (Fin m) ℤ (submodTail B) :=
  let v : Fin m → submodTail B := fun i ↦
    ⟨B i.succ, (mem_submodTail_iff B (B i.succ)).mpr (by simp [Fin.succ_ne_zero])⟩
  Module.Basis.mk
    ((B.linearIndependent.comp Fin.succ (Fin.succ_injective m)).of_comp
      (submodTail B).subtype (v := v))
    (fun ⟨x, hx⟩ _ ↦ by
      rw [submodTail_def] at hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
      obtain ⟨c, hc⟩ := hx
      refine ⟨c, Subtype.ext ?_⟩
      rw [Submodule.coe_sum]
      calc ∑ i : Fin m, ((c i • v i : submodTail B) : M)
          = ∑ i : Fin m, c i • B i.succ := Finset.sum_congr rfl fun i _ ↦ rfl
        _ = x := hc)

@[simp]
theorem coe_tailBasis {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (i : Fin m) :
    (tailBasis B i : M) = B i.succ := by
  simp [tailBasis]

/-- `submodTail B` has `ℤ`-finrank `m`. -/
theorem finrank_submodTail {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) :
    Module.finrank ℤ (submodTail B) = m := by
  rw [Module.finrank_eq_card_basis (tailBasis B), Fintype.card_fin]

/-- `submodTail B` is free and finite over `ℤ`. -/
scoped instance instFreeSubmodTail {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) :
    Module.Free ℤ (submodTail B) :=
  Module.Free.of_basis (tailBasis B)

scoped instance instFiniteSubmodTail {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) :
    Module.Finite ℤ (submodTail B) :=
  Module.Finite.of_basis (tailBasis B)

/-- The projection `M →ₗ[ℤ] submodTail B` suppressing the `0`-th coordinate in `B`. -/
noncomputable def tailProj {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) :
    M →ₗ[ℤ] submodTail B :=
  B.constr ℤ (Fin.cases 0 (tailBasis B))

@[simp]
theorem tailProj_zero {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) :
    tailProj B (B 0) = 0 := by
  simp [tailProj]

@[simp]
theorem tailProj_succ {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (i : Fin m) :
    tailProj B (B i.succ) = tailBasis B i := by
  simp [tailProj]

@[simp]
theorem repr_tailProj {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (x : M) (i : Fin m) :
    (tailBasis B).repr (tailProj B x) i = B.repr x i.succ := by
  conv_lhs => rw [← B.sum_repr x]
  rw [map_sum, Fin.sum_univ_succ]
  simp only [map_zsmul, tailProj_zero, smul_zero, zero_add, tailProj_succ,
    map_sum, Module.Basis.repr_self, Finset.sum_apply',
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_eq_of_ne hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Every `x : M` decomposes as `B.repr x 0 • B 0 + (tailProj B x : M)`. -/
theorem smul_zero_add_tailProj {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (x : M) :
    B.repr x 0 • B 0 + (tailProj B x : M) = x := by
  conv_rhs => rw [← B.sum_repr x, Fin.sum_univ_succ]
  congr 1
  rw [← (tailBasis B).sum_repr (tailProj B x), Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, coe_tailBasis, repr_tailProj]

@[simp]
theorem tailProj_coe_submodTail {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M)
    (x : submodTail B) : tailProj B (x : M) = x := by
  apply (tailBasis B).repr.injective
  ext i
  rw [repr_tailProj]
  have hsum : (x : M) = ∑ j : Fin m, (tailBasis B).repr x j • B j.succ := by
    conv_lhs => rw [← (tailBasis B).sum_repr x, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, coe_tailBasis]
  conv_lhs => rw [hsum, map_sum]
  simp only [map_zsmul, B.repr_self, Finset.sum_apply',
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_eq_of_ne (Fin.succ_injective _ |>.ne hji.symm)]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem coe_tailProj_eq_self_iff {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (x : M) :
    (tailProj B x : M) = x ↔ B.repr x 0 = 0 := by
  constructor
  · intro h
    rw [← h]
    exact (mem_submodTail_iff B _).mp (tailProj B x).2
  · intro h
    have hdec := smul_zero_add_tailProj B x
    rwa [h, zero_smul, zero_add] at hdec

@[simp]
theorem tailProj_add_smul_zero {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M)
    (c : ℤ) (x : M) : tailProj B (x + c • B 0) = tailProj B x := by
  simp [map_add]

/-- Twin-system representatives in `submodTail B`: `x ∈ M'` such that both `x ∈ S`
and `e₁ + x ∈ S`. -/
def twinSet {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (S : Set M) : Set (submodTail B) :=
  {x : submodTail B | (x : M) ∈ S ∧ B 0 + (x : M) ∈ S}

theorem twinSet_def {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (S : Set M) :
    twinSet B S = {x : submodTail B | (x : M) ∈ S ∧ B 0 + (x : M) ∈ S} := by
  rfl

@[simp]
theorem mem_twinSet_iff {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (S : Set M)
    (x : submodTail B) :
    x ∈ twinSet B S ↔ (x : M) ∈ S ∧ B 0 + (x : M) ∈ S := by
  rw [twinSet_def, Set.mem_ofPred_eq]

/-- The projected set `S' ⊆ M'`: nonzero elements of `submodTail B` that lift to `x`,
`x + B 0`, or `x - B 0` in `S`. -/
def projectedSet {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (S : Set M) :
    Set (submodTail B) :=
  {x : submodTail B | x ≠ 0 ∧ ((x : M) ∈ S ∨ (x : M) + B 0 ∈ S ∨ (x : M) - B 0 ∈ S)}

theorem projectedSet_def {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (S : Set M) :
    projectedSet B S =
      {x : submodTail B | x ≠ 0 ∧ ((x : M) ∈ S ∨ (x : M) + B 0 ∈ S ∨ (x : M) - B 0 ∈ S)} := by
  rfl

@[simp]
theorem mem_projectedSet_iff {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) (S : Set M)
    (x : submodTail B) :
    x ∈ projectedSet B S ↔
      x ≠ 0 ∧ ((x : M) ∈ S ∨ (x : M) + B 0 ∈ S ∨ (x : M) - B 0 ∈ S) := by
  rw [projectedSet_def, Set.mem_ofPred_eq]

/-- Every element of `twinSet B S` belongs to `projectedSet B S` when `0 ∉ S`. -/
theorem twinSet_subset_projectedSet {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M)
    {S : Set M} (h0 : (0 : M) ∉ S) : twinSet B S ⊆ projectedSet B S := by
  intro x hx
  rw [mem_twinSet_iff] at hx
  rw [mem_projectedSet_iff]
  refine ⟨fun hx0 ↦ h0 (by simpa [hx0] using hx.1), Or.inl hx.1⟩

end TailSubmodule

end Papers.arxiv_2307_00512
