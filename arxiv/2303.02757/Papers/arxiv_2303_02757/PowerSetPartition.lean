module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Preechaya Sanyatit,
   "Union vertex-distinguishing edge colorings", arXiv:2303.02757 (v1),
   https://arxiv.org/abs/2303.02757v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2303_02757.SetStarDoubling

import Mathlib.Tactic.FinCases

/-!
# Power-Set Partitions into Set-Star Forests

This module establishes partitions of the family of nonempty subsets `{A : Set (Fin k) |
A.Nonempty}` and of the full power set `Set.univ : Set (Set (Fin k))` into set-star forests of
arbitrary prescribed sizes summing to `2 ^ k - 1` and `2 ^ k` respectively, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2303_02757.nonemptySubsets_isSetStarForest_fin`: `Fin r`-indexed partition of
  `{A : Set (Fin k) | A.Nonempty}` into a set-star forest whenever `∑ i, m i = 2 ^ k - 1`.
- `Papers.arxiv_2303_02757.nonemptySubsets_isSetStarForest`: general `[Fintype ι]`-indexed
  partition of `{A : Set (Fin k) | A.Nonempty}` into a set-star forest whenever
  `∑ i, m i = 2 ^ k - 1`.
- `Papers.arxiv_2303_02757.univ_isSetStarForest`: general `[Fintype ι]`-indexed partition of
  `Set.univ : Set (Set (Fin k))` into a set-star forest whenever `∑ i, m i = 2 ^ k`.
- `Papers.arxiv_2303_02757.univ_isSetStarForest_fin`: `Fin r`-indexed partition of
  `Set.univ : Set (Set (Fin k))` into a set-star forest whenever `∑ i, m i = 2 ^ k`.

## Source correspondence

Anchored to `main.tex`:

- `sec:proof`, `\label{thm:set}` (lines 177–180, 260–281): `nonemptySubsets_isSetStarForest`
  and `nonemptySubsets_isSetStarForest_fin`.
- `sec:conclude` (lines 289–290): `univ_isSetStarForest` and `univ_isSetStarForest_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_02757

open Set

/-! ### 1. Partitioning nonempty subsets into set-star forests -/

private lemma sum_mod_two_eq_card_filter_odd {ι : Type*} (s : Finset ι) (m : ι → ℕ) :
    (∑ i ∈ s, m i) % 2 = (s.filter (fun i ↦ Odd (m i))).card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    split_ifs with hoa
    · rw [Finset.card_insert_of_notMem (by simp [ha])]
      have ha1 : m a % 2 = 1 := Nat.odd_iff.mp hoa; omega
    · have ha0 : m a % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hoa); omega

private lemma exists_odd_partition_step {r k : ℕ} {m : Fin r → ℕ}
    (hsum : ∑ i, m i = 2 ^ (k + 1) - 1) :
    ∃ (s t : ℕ) (τ : (Unit ⊕ (Fin s × Fin 2) ⊕ Fin t) ≃ Fin r),
      Odd (m (τ (.inl ()))) ∧
      (∀ (j : Fin s) (b : Fin 2), Odd (m (τ (.inr (.inl (j, b)))))) ∧
      (∀ v : Fin t, Even (m (τ (.inr (.inr v))))) ∧
      ((m (τ (.inl ())) - 1) / 2 +
        (∑ j : Fin s,
          (m (τ (.inr (.inl (j, 0)))) + m (τ (.inr (.inl (j, 1))))) / 2) +
        ∑ v : Fin t, m (τ (.inr (.inr v))) / 2 = 2 ^ k - 1) := by
  let O : Finset (Fin r) := Finset.univ.filter (fun i ↦ Odd (m i))
  let E : Finset (Fin r) := Finset.univ.filter (fun i ↦ ¬ Odd (m i))
  have hmod := sum_mod_two_eq_card_filter_odd Finset.univ m
  have hpow2 : 2 ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ]; have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have hOcard_odd : O.card % 2 = 1 := by rw [← hmod, hsum, Nat.pow_succ]; omega
  obtain ⟨i₀, hi₀O⟩ := Finset.card_pos.mp (by omega : 0 < O.card)
  let S : Finset (Fin r) := O.erase i₀
  have hScard : S.card = 2 * (S.card / 2) := by
    have : S.card % 2 = 0 := by rw [Finset.card_erase_of_mem hi₀O]; omega
    omega
  let s : ℕ := S.card / 2
  let t : ℕ := E.card
  let e : Fin (2 * s) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  let eE : Fin t ≃ E := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let pairEquiv : Fin s × Fin 2 ≃ Fin (2 * s) :=
    { toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun u := (⟨u.1 / 2, by omega⟩, ⟨u.1 % 2, by omega⟩)
      left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv u := Fin.ext (by dsimp; omega) }
  let eO : Unit ⊕ ↥S ≃ ↥O :=
    { toFun := fun | .inl () => ⟨i₀, hi₀O⟩ | .inr x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩
      invFun x := if hx : x.1 = i₀ then .inl () else .inr ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
      left_inv := fun
        | .inl () => by simp
        | .inr x => by simp [Finset.ne_of_mem_erase x.2]
      right_inv x := by by_cases hx : x.1 = i₀ <;> simp [Subtype.ext_iff, hx] }
  let eOE : ↥O ⊕ ↥E ≃ Fin r :=
    { toFun := fun | .inl x => x.1 | .inr y => y.1
      invFun i := if hi : Odd (m i) then .inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        else .inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      left_inv := fun
        | .inl x => by have hx := (Finset.mem_filter.mp x.2).2; simp [hx]
        | .inr y => by have hy := (Finset.mem_filter.mp y.2).2; simp [hy]
      right_inv i := by by_cases hi : Odd (m i) <;> simp [hi] }
  let τ : Unit ⊕ (Fin s × Fin 2) ⊕ Fin t ≃ Fin r :=
    (Equiv.sumCongr (.refl _) (Equiv.sumCongr (pairEquiv.trans e) eE)).trans
      ((Equiv.sumAssoc Unit ↥S ↥E).symm.trans ((Equiv.sumCongr eO (.refl _)).trans eOE))
  have hi₀_odd : Odd (m (τ (.inl ()))) := (Finset.mem_filter.mp hi₀O).2
  have hS_odd : ∀ j b, Odd (m (τ (.inr (.inl (j, b))))) := fun j b ↦
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (e (pairEquiv (j, b))).2)).2
  have hE_even : ∀ v, Even (m (τ (.inr (.inr v)))) := fun v ↦
    Nat.not_odd_iff_even.mp (Finset.mem_filter.mp (eE v).2).2
  refine ⟨s, t, τ, hi₀_odd, hS_odd, hE_even, ?_⟩
  have hsum_τ : m (τ (.inl ())) +
      (∑ j : Fin s, (m (τ (.inr (.inl (j, 0)))) + m (τ (.inr (.inl (j, 1)))))) +
      ∑ v : Fin t, m (τ (.inr (.inr v))) = 2 ^ (k + 1) - 1 := by
    rw [← hsum, ← τ.sum_comp m, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
      Fintype.sum_sum_type, Fintype.sum_prod_type, ← add_assoc]
    simp only [Fin.sum_univ_two]
  have hdouble_i0 : 2 * ((m (τ (.inl ())) - 1) / 2) + 1 = m (τ (.inl ())) := by
    have h0m : m (τ (.inl ())) % 2 = 1 := Nat.odd_iff.mp hi₀_odd; omega
  have hdouble_S : 2 * (∑ j : Fin s,
      (m (τ (.inr (.inl (j, 0)))) + m (τ (.inr (.inl (j, 1))))) / 2) =
      ∑ j : Fin s, (m (τ (.inr (.inl (j, 0)))) + m (τ (.inr (.inl (j, 1))))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1m : m (τ (.inr (.inl (j, 0)))) % 2 = 1 := Nat.odd_iff.mp (hS_odd j 0)
    have h2m : m (τ (.inr (.inl (j, 1)))) % 2 = 1 := Nat.odd_iff.mp (hS_odd j 1)
    omega
  have hdouble_E : 2 * (∑ v : Fin t, m (τ (.inr (.inr v))) / 2) =
      ∑ v : Fin t, m (τ (.inr (.inr v))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hem : m (τ (.inr (.inr v))) % 2 = 0 := Nat.even_iff.mp (hE_even v); omega
  have h2pow : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
  omega

private lemma nonemptySubsets_step_split {k : ℕ}
    (L : Set (Set (Fin (k + 1))))
    (hL : L = {A : Set (Fin (k + 1)) | A.Nonempty ∧ Fin.last k ∉ A}) :
    L ∪ appendElem (Fin.last k) L ∪ {{Fin.last k}} =
      {A : Set (Fin (k + 1)) | A.Nonempty} := by
  subst hL; ext B
  simp only [mem_union, mem_singleton_iff, mem_appendElem_iff]
  constructor
  · rintro ((hB | ⟨A, -, rfl⟩) | rfl)
    exacts [hB.1, ⟨Fin.last k, mem_union_right A rfl⟩, ⟨Fin.last k, rfl⟩]
  · intro hB
    by_cases hlast : Fin.last k ∈ B
    · by_cases hsingle : B = {Fin.last k}
      · exact .inr hsingle
      · refine .inl (.inr ⟨B \ {Fin.last k}, ⟨?_, by simp⟩, ?_⟩)
        · by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
          exact hsingle (Subset.antisymm hempty (singleton_subset_iff.mpr hlast))
        · ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
          exact ⟨by rintro (⟨hy, _⟩ | rfl); exacts [hy, hlast],
            fun hy ↦ by by_cases hy' : y = Fin.last k <;> simp [hy, hy']⟩
    · exact .inl (.inl ⟨hB, hlast⟩)

private lemma castSucc_image_nonemptySubsets (k : ℕ) :
    Set.image (Set.image (Fin.castSucc : Fin k → Fin (k + 1)))
      {A : Set (Fin k) | A.Nonempty} =
      {A : Set (Fin (k + 1)) | A.Nonempty ∧ Fin.last k ∉ A} := by
  ext B; simp only [mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨hA.image _, fun h ↦ ?_⟩
    rcases h with ⟨j, -, hj⟩
    exact (Fin.castSucc_lt_last j).ne hj
  · rintro ⟨hB, hlast⟩
    refine ⟨Fin.castSucc ⁻¹' B, ?_, ?_⟩
    · obtain ⟨y, hy⟩ := hB
      exact ⟨⟨y.1, Fin.val_lt_last (fun h ↦ hlast (h ▸ hy))⟩, by simpa [Fin.castSucc] using hy⟩
    · ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨j, hj, heq⟩ ↦ heq ▸ hj, fun hy ↦
        ⟨⟨y.1, Fin.val_lt_last (fun h ↦ hlast (h ▸ hy))⟩, hy, Fin.ext (Fin.val_castSucc _)⟩⟩

private lemma disjoint_double_pieces {α : Type*} {x : α} {S₁ S₂ : Set (Set α)}
    (hdisj : Disjoint S₁ S₂) (hx₁ : ∀ A ∈ S₁, x ∉ A) (hx₂ : ∀ A ∈ S₂, x ∉ A) :
    Disjoint (S₁ ∪ appendElem x S₁) (S₂ ∪ appendElem x S₂) := by
  rw [Set.disjoint_left]
  intro B h1 h2
  simp only [mem_union, mem_appendElem_iff] at h1 h2
  rcases h1 with hB₁ | ⟨A₁, hA₁, rfl⟩ <;> rcases h2 with hB₂ | ⟨A₂, hA₂, hB₂⟩
  · exact Set.disjoint_left.mp hdisj hB₁ hB₂
  · exact hx₁ B hB₁ (hB₂ ▸ mem_union_right A₂ rfl)
  · exact hx₂ (A₁ ∪ {x}) hB₂ (mem_union_right A₁ rfl)
  · have heq : A₁ = A₂ := by
      ext y; by_cases hyx : y = x
      · subst hyx; exact iff_of_false (hx₁ A₁ hA₁) (hx₂ A₂ hA₂)
      · simpa [hyx] using (Set.ext_iff.mp hB₂ y).symm
    exact Set.disjoint_left.mp hdisj hA₁ (heq ▸ hA₂)

private lemma disjoint_double_singleton {α : Type*} {x : α} {S : Set (Set α)}
    (hne : ∀ A ∈ S, A.Nonempty) (hx : ∀ A ∈ S, x ∉ A) :
    Disjoint (S ∪ appendElem x S) {{x}} := by
  rw [Set.disjoint_left]
  intro B h1 hBx
  simp only [mem_union, mem_appendElem_iff] at h1
  rcases h1 with hB | ⟨A, hA, rfl⟩
  · exact hx {x} ((mem_singleton_iff.mp hBx) ▸ hB) (mem_singleton x)
  · obtain ⟨y, hy⟩ := hne A hA
    have hyx : y = x := (mem_singleton_iff.mp hBx).subset (mem_union_left {x} hy)
    exact hx A hA (hyx ▸ hy)

private lemma nonemptySubsets_isSetStarForest_step {k : ℕ}
    (ih : ∀ {r : ℕ} {m : Fin r → ℕ},
      ∑ i, m i = 2 ^ k - 1 → IsSetStarForest m {A : Set (Fin k) | A.Nonempty})
    {r : ℕ} {m : Fin r → ℕ} (hsum : ∑ i, m i = 2 ^ (k + 1) - 1) :
    IsSetStarForest m {A : Set (Fin (k + 1)) | A.Nonempty} := by
  obtain ⟨s, t, τ, hi₀_odd, hS_odd, hE_even, hsum'⟩ := exists_odd_partition_step hsum
  let eIdx : Fin (Fintype.card (Unit ⊕ Fin s ⊕ Fin t)) ≃ Unit ⊕ Fin s ⊕ Fin t :=
    (Fintype.equivFin (Unit ⊕ Fin s ⊕ Fin t)).symm
  let m' : (Unit ⊕ Fin s ⊕ Fin t) → ℕ := fun u ↦ match u with
    | .inl () => (m (τ (.inl ())) - 1) / 2
    | .inr (.inl j) => (m (τ (.inr (.inl (j, 0)))) + m (τ (.inr (.inl (j, 1))))) / 2
    | .inr (.inr v) => m (τ (.inr (.inr v))) / 2
  have hsum_fin : ∑ a : Fin (Fintype.card (Unit ⊕ Fin s ⊕ Fin t)), m' (eIdx a) = 2 ^ k - 1 := by
    rw [eIdx.sum_comp m', Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
      ← add_assoc]
    dsimp only [m']; exact hsum'
  obtain ⟨𝒜', h𝒜', hdisj', hunion'⟩ := isSetStarForest_iff.mp ((ih hsum_fin).reindex eIdx.symm)
  let ℒ : (Unit ⊕ Fin s ⊕ Fin t) → Set (Set (Fin (k + 1))) :=
    fun u ↦ (Set.image Fin.castSucc) '' 𝒜' u
  have h𝒜'_star : ∀ u, IsSetStar (m' u) (𝒜' u) := by simpa [Function.comp_def] using h𝒜'
  have hℒ_star : ∀ u, IsSetStar (m' u) (ℒ u) :=
    fun u ↦ (h𝒜'_star u).image (Fin.castSucc_injective k)
  have hℒ_disj : Pairwise (fun u v ↦ Disjoint (ℒ u) (ℒ v)) := fun u v huv ↦ by
    dsimp only; rw [Set.disjoint_left]; rintro _ ⟨A, hA, rfl⟩ ⟨B, hB, hAB⟩
    exact Set.disjoint_left.mp (hdisj' huv) hA
      ((Set.image_injective.mpr (Fin.castSucc_injective k) hAB) ▸ hB)
  have hℒ_union : (⋃ u, ℒ u) = {A : Set (Fin (k + 1)) | A.Nonempty ∧ Fin.last k ∉ A} := by
    rw [← Set.image_iUnion, hunion', castSucc_image_nonemptySubsets]
  have hℒ_sub : ∀ u, ℒ u ⊆ {A : Set (Fin (k + 1)) | A.Nonempty ∧ Fin.last k ∉ A} :=
    fun u A hA ↦ hℒ_union ▸ mem_iUnion_of_mem u hA
  have hℒ_ne : ∀ u A, A ∈ ℒ u → A.Nonempty := fun u A hA ↦ (hℒ_sub u hA).1
  have hℒ_notLast : ∀ u A, A ∈ ℒ u → Fin.last k ∉ A := fun u A hA ↦ (hℒ_sub u hA).2
  let x : Fin (k + 1) := Fin.last k
  let ℬ₀ : Set (Set (Fin (k + 1))) := ℒ (.inl ()) ∪ appendElem x (ℒ (.inl ())) ∪ {{x}}
  have hℬ₀_star : IsSetStar (m (τ (.inl ()))) ℬ₀ := by
    have hodd : m (τ (.inl ())) % 2 = 1 := Nat.odd_iff.mp hi₀_odd
    rw [show m (τ (.inl ())) = 2 * m' (.inl ()) + 1 by dsimp [m']; omega]
    exact (hℒ_star (.inl ())).union_appendElem_union_singleton (hℒ_ne _) (hℒ_notLast _)
  have hpair : ∀ j : Fin s, ∃ P : Fin 2 → Set (Set (Fin (k + 1))),
      IsSetStar (m (τ (.inr (.inl (j, 0))))) (P 0) ∧
      IsSetStar (m (τ (.inr (.inl (j, 1))))) (P 1) ∧
      Disjoint (P 0) (P 1) ∧
      P 0 ∪ P 1 = ℒ (.inr (.inl j)) ∪ appendElem x (ℒ (.inr (.inl j))) := fun j ↦ by
    obtain ⟨P, hP_star, hP_disj, hP_union⟩ := isSetStarForest_iff.mp
      ((hℒ_star (.inr (.inl j))).union_appendElem_isSetStarForest_of_odd_pair
        (hℒ_notLast _) (hS_odd j 0) (hS_odd j 1) rfl)
    refine ⟨P, hP_star 0, hP_star 1, hP_disj (by decide), ?_⟩
    rw [← hP_union]; ext B; simp [Fin.exists_fin_two]
  choose P hP₀ hP₁ hP_disj hP_union using hpair
  let ℰ : Fin t → Set (Set (Fin (k + 1))) := fun v ↦
    ℒ (.inr (.inr v)) ∪ appendElem x (ℒ (.inr (.inr v)))
  have hℰ_star : ∀ v : Fin t, IsSetStar (m (τ (.inr (.inr v)))) (ℰ v) := fun v ↦ by
    have hev : m (τ (.inr (.inr v))) % 2 = 0 := Nat.even_iff.mp (hE_even v)
    rw [show m (τ (.inr (.inr v))) = 2 * m' (.inr (.inr v)) by dsimp [m']; omega]
    exact (hℒ_star (.inr (.inr v))).union_appendElem (hℒ_notLast _)
  let 𝒜_sub : (Unit ⊕ (Fin s × Fin 2) ⊕ Fin t) → Set (Set (Fin (k + 1)))
    | .inl () => ℬ₀
    | .inr (.inl (j, b)) => P j b
    | .inr (.inr v) => ℰ v
  let proj : (Unit ⊕ (Fin s × Fin 2) ⊕ Fin t) → (Unit ⊕ Fin s ⊕ Fin t)
    | .inl () => .inl ()
    | .inr (.inl (j, _)) => .inr (.inl j)
    | .inr (.inr v) => .inr (.inr v)
  have hsub_double : ∀ u : Unit ⊕ (Fin s × Fin 2) ⊕ Fin t, u ≠ .inl () →
      𝒜_sub u ⊆ ℒ (proj u) ∪ appendElem x (ℒ (proj u)) := by
    rintro (⟨⟩ | ⟨j, b⟩ | v) hu
    · exact absurd rfl hu
    · rw [← hP_union j]; fin_cases b; exacts [subset_union_left, subset_union_right]
    · exact Subset.rfl
  have hf_sub : IsSetStarForest (m ∘ τ) {A : Set (Fin (k + 1)) | A.Nonempty} := by
    refine isSetStarForest_iff.mpr ⟨𝒜_sub, ?_, ?_, ?_⟩
    · rintro (⟨⟩ | ⟨j, b⟩ | v)
      · exact hℬ₀_star
      · fin_cases b; exacts [hP₀ j, hP₁ j]
      · exact hℰ_star v
    · intro u₁ u₂ hne
      by_cases hp : proj u₁ = proj u₂
      · rcases u₁ with ⟨⟩ | ⟨j₁, b₁⟩ | v₁ <;> rcases u₂ with ⟨⟩ | ⟨j₂, b₂⟩ | v₂ <;>
          simp only [proj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hp
        · exact absurd rfl hne
        · obtain rfl := hp
          have hb : b₁ ≠ b₂ := fun h ↦
            hne (congrArg (fun b ↦ (Sum.inr (Sum.inl (j₁, b)) :
              Unit ⊕ (Fin s × Fin 2) ⊕ Fin t)) h)
          fin_cases b₁ <;> fin_cases b₂
          exacts [absurd rfl hb, hP_disj j₁, (hP_disj j₁).symm, absurd rfl hb]
        · exact absurd (congrArg (fun v ↦ (Sum.inr (Sum.inr v) :
            Unit ⊕ (Fin s × Fin 2) ⊕ Fin t)) hp) hne
      · have hd := disjoint_double_pieces (hℒ_disj hp) (hℒ_notLast _) (hℒ_notLast _)
        by_cases hu1 : u₁ = .inl ()
        · subst hu1
          exact Disjoint.mono_right (hsub_double u₂ (fun h ↦ hne h.symm))
            (Disjoint.union_left hd (disjoint_double_singleton (hℒ_ne _) (hℒ_notLast _)).symm)
        · by_cases hu2 : u₂ = .inl ()
          · subst hu2
            exact Disjoint.mono_left (hsub_double u₁ hu1)
              (Disjoint.union_right hd (disjoint_double_singleton (hℒ_ne _) (hℒ_notLast _)))
          · exact hd.mono (hsub_double u₁ hu1) (hsub_double u₂ hu2)
    · rw [← nonemptySubsets_step_split (⋃ u, ℒ u) hℒ_union]
      refine Subset.antisymm (iUnion_subset fun u B hB ↦ ?_) ?_
      · rcases u with ⟨⟩ | ⟨j, b⟩ | v
        · simp only [𝒜_sub, ℬ₀, mem_union, mem_appendElem_iff, mem_singleton_iff] at hB
          rcases hB with (hL | ⟨A, hA, rfl⟩) | rfl
          exacts [.inl (.inl (mem_iUnion_of_mem (.inl ()) hL)),
            .inl (.inr (mem_appendElem_iff.mpr ⟨A, mem_iUnion_of_mem (.inl ()) hA, rfl⟩)), .inr rfl]
        · have hB' := hsub_double (.inr (.inl (j, b))) (by simp) hB
          simp only [proj, mem_union, mem_appendElem_iff] at hB'
          rcases hB' with hL | ⟨A, hA, rfl⟩
          exacts [.inl (.inl (mem_iUnion_of_mem (.inr (.inl j)) hL)),
            .inl (.inr (mem_appendElem_iff.mpr ⟨A, mem_iUnion_of_mem (.inr (.inl j)) hA, rfl⟩))]
        · simp only [𝒜_sub, ℰ, mem_union, mem_appendElem_iff] at hB
          rcases hB with hL | ⟨A, hA, rfl⟩
          exacts [.inl (.inl (mem_iUnion_of_mem (.inr (.inr v)) hL)),
            .inl (.inr (mem_appendElem_iff.mpr ⟨A, mem_iUnion_of_mem (.inr (.inr v)) hA, rfl⟩))]
      · have hin : ∀ u : Unit ⊕ Fin s ⊕ Fin t,
            ℒ u ∪ appendElem x (ℒ u) ⊆ ⋃ w, 𝒜_sub w := by
          rintro (⟨⟩ | j | v) C hC
          · exact mem_iUnion_of_mem (.inl ()) (Or.inl hC)
          · rw [← hP_union j] at hC; rcases hC with hC0 | hC1
            exacts [mem_iUnion_of_mem (.inr (.inl (j, 0))) hC0,
              mem_iUnion_of_mem (.inr (.inl (j, 1))) hC1]
          · exact mem_iUnion_of_mem (.inr (.inr v)) hC
        intro B hB
        simp only [mem_union, mem_appendElem_iff, mem_singleton_iff] at hB
        rcases hB with (hL | ⟨A, hA, rfl⟩) | rfl
        · obtain ⟨u, hu⟩ := mem_iUnion.mp hL; exact hin u (.inl hu)
        · obtain ⟨u, hu⟩ := mem_iUnion.mp hA
          exact hin u (.inr (mem_appendElem_iff.mpr ⟨A, hu, rfl⟩))
        · exact mem_iUnion_of_mem (.inl ()) (Or.inr rfl)
  simpa [Function.comp_def] using hf_sub.reindex τ.symm

private theorem nonemptySubsets_isSetStarForest_aux :
    ∀ {k r : ℕ} {m : Fin r → ℕ},
      ∑ i, m i = 2 ^ k - 1 → IsSetStarForest m {A : Set (Fin k) | A.Nonempty}
  | 0, r, m, hsum => by
    have hm0 : ∀ i : Fin r, m i = 0 := fun i ↦
      Finset.sum_eq_zero_iff.mp (by simpa using hsum) i (Finset.mem_univ i)
    refine isSetStarForest_iff.mpr ⟨fun _ ↦ ∅, fun i ↦ ?_, fun _ _ _ ↦ disjoint_empty _, ?_⟩
    · rw [hm0 i]; exact isSetStar_zero_iff.mpr rfl
    · ext A; simp only [mem_iUnion, mem_empty_iff_false]
      exact ⟨fun ⟨_, h⟩ ↦ False.elim h, fun ⟨x, _⟩ ↦ x.elim0⟩
  | _ + 1, _, _, hsum =>
    nonemptySubsets_isSetStarForest_step (fun h ↦ nonemptySubsets_isSetStarForest_aux h) hsum

/-- `Fin r`-indexed version of `nonemptySubsets_isSetStarForest`: `{A : Set (Fin k) | A.Nonempty}`
is an `(m₀, ..., m_{r-1})`-forest whenever `∑ i, m i = 2 ^ k - 1`. -/
theorem nonemptySubsets_isSetStarForest_fin {r k : ℕ} {m : Fin r → ℕ}
    (hsum : ∑ i, m i = 2 ^ k - 1) :
    IsSetStarForest m {A : Set (Fin k) | A.Nonempty} :=
  nonemptySubsets_isSetStarForest_aux hsum

/-- Partitioning `{A : Set (Fin k) | A.Nonempty}` into a set-star forest of arbitrary sizes
summing to `2 ^ k - 1`. -/
theorem nonemptySubsets_isSetStarForest {ι : Type*} [Fintype ι] {m : ι → ℕ} {k : ℕ}
    (hsum : ∑ i, m i = 2 ^ k - 1) :
    IsSetStarForest m {A : Set (Fin k) | A.Nonempty} := by
  let e := Fintype.equivFin ι
  have hsum' : ∑ j : Fin (Fintype.card ι), m (e.symm j) = 2 ^ k - 1 := by
    rwa [e.symm.sum_comp]
  simpa [Function.comp_def] using (nonemptySubsets_isSetStarForest_fin hsum').reindex e

/-! ### 2. Partitioning the full power set into set-star forests -/

private lemma not_three_dvd_two_pow (k : ℕ) : ¬ 3 ∣ 2 ^ k := by
  have hmod : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; rcases ih with h | h <;> omega
  omega

/-- Partitioning the full power set `Set.univ : Set (Set (Fin k))` into a set-star forest of
arbitrary sizes summing to `2 ^ k`. -/
theorem univ_isSetStarForest {ι : Type*} [Fintype ι] {m : ι → ℕ} {k : ℕ}
    (hsum : ∑ i, m i = 2 ^ k) :
    IsSetStarForest m (Set.univ : Set (Set (Fin k))) := by
  classical
  have hex : ∃ i₀ : ι, 1 ≤ m i₀ ∧ m i₀ ≠ 3 := by
    by_contra! hbad
    have h3 : 3 ∣ 2 ^ k := hsum ▸ Finset.dvd_sum fun i _ ↦ by
      rcases Nat.eq_zero_or_pos (m i) with h0 | hpos
      exacts [h0 ▸ dvd_zero 3, (hbad i hpos) ▸ dvd_rfl]
    exact not_three_dvd_two_pow k h3
  obtain ⟨i₀, hi₀1, hi₀3⟩ := hex
  let m' : ι → ℕ := Function.update m i₀ (m i₀ - 1)
  have hsum' : ∑ i, m' i = 2 ^ k - 1 := by
    have h1 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i₀)
    have h2 := Finset.add_sum_erase Finset.univ m' (Finset.mem_univ i₀)
    have her : ∑ i ∈ Finset.univ.erase i₀, m' i = ∑ i ∈ Finset.univ.erase i₀, m i :=
      Finset.sum_congr rfl fun i hi ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hi) (m i₀ - 1) m
    have hi₀_eq : m' i₀ = m i₀ - 1 := Function.update_self i₀ (m i₀ - 1) m
    omega
  obtain ⟨𝒜, h𝒜, hdisj, hunion⟩ := isSetStarForest_iff.mp (nonemptySubsets_isSetStarForest hsum')
  have hempty : ∀ i : ι, (∅ : Set (Fin k)) ∉ 𝒜 i := fun i hmem ↦
    Set.not_nonempty_empty (hunion ▸ mem_iUnion_of_mem i hmem :
      (∅ : Set (Fin k)) ∈ {A : Set (Fin k) | A.Nonempty})
  let 𝒜' : ι → Set (Set (Fin k)) := Function.update 𝒜 i₀ (insert ∅ (𝒜 i₀))
  refine isSetStarForest_iff.mpr ⟨𝒜', fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · by_cases hi : i = i₀
    · subst hi; rw [show 𝒜' i = insert ∅ (𝒜 i) from Function.update_self i _ 𝒜]
      exact IsSetStar.insert_empty hi₀1 hi₀3 (hempty i)
        ((Function.update_self i (m i - 1) m) ▸ h𝒜 i)
    · rw [show 𝒜' i = 𝒜 i from Function.update_of_ne hi _ 𝒜,
        show m i = m' i from (Function.update_of_ne hi _ m).symm]
      exact h𝒜 i
  · dsimp only
    by_cases hi : i = i₀
    · subst hi; rw [show 𝒜' i = insert ∅ (𝒜 i) from Function.update_self i _ 𝒜,
        show 𝒜' j = 𝒜 j from Function.update_of_ne hij.symm _ 𝒜]
      exact disjoint_insert_left.mpr ⟨hempty j, hdisj hij⟩
    · by_cases hj : j = i₀
      · subst hj; rw [show 𝒜' i = 𝒜 i from Function.update_of_ne hi _ 𝒜,
          show 𝒜' j = insert ∅ (𝒜 j) from Function.update_self j _ 𝒜]
        exact disjoint_insert_right.mpr ⟨hempty i, hdisj hij⟩
      · rw [show 𝒜' i = 𝒜 i from Function.update_of_ne hi _ 𝒜,
          show 𝒜' j = 𝒜 j from Function.update_of_ne hj _ 𝒜]
        exact hdisj hij
  · ext A; simp only [mem_univ, iff_true, mem_iUnion]
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact ⟨i₀, by dsimp only [𝒜']; rw [Function.update_self]; exact mem_insert _ _⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hunion ▸ hAne : A ∈ ⋃ i, 𝒜 i)
      refine ⟨i, ?_⟩
      by_cases hi0 : i = i₀
      · subst hi0; dsimp only [𝒜']; rw [Function.update_self]; exact mem_insert_of_mem _ hi
      · dsimp only [𝒜']; rw [Function.update_of_ne hi0]; exact hi

/-- `Fin r`-indexed version of `univ_isSetStarForest`: `Set.univ : Set (Set (Fin k))` is an
`(m₀, ..., m_{r-1})`-forest whenever `∑ i, m i = 2 ^ k`. -/
theorem univ_isSetStarForest_fin {r k : ℕ} {m : Fin r → ℕ}
    (hsum : ∑ i, m i = 2 ^ k) :
    IsSetStarForest m (Set.univ : Set (Set (Fin k))) :=
  univ_isSetStarForest hsum

end Papers.arxiv_2303_02757
