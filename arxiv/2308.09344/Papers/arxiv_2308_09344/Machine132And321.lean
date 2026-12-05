module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Bao, Giulio Cerbai, Yunseo
   Choi, Katelyn Gan, Owen Zhang, "On a conjecture on pattern-avoiding machines",
   arXiv:2308.09344 (v1), https://arxiv.org/abs/2308.09344. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Krattenthaler
public import PaperLib.Combinatorics.PermutationPattern.MeshPattern
public import PaperLib.Combinatorics.PermutationPattern.StackSorting

/-!
# Characterization of `(132, 321)`-Sortable Permutations

Establishes the pattern-avoidance characterization of permutations sortable by the
`(132, 321)`-machine in Section 3 of Bao, Cerbai, Choi, Gan, and Zhang, *On a conjecture on
pattern-avoiding machines* (`arXiv:2308.09344v1`), proved under standard Lean axioms.

## Main declarations

- `ltr_min_output_order`: left-to-right minima remain in the `(132, 321)`-stack until all
  remaining input elements have entered, so any element appearing to their right in the output
  lies strictly to their left in the input.
- `avoids_perm123_of_mem_sort132_321`: every `(132, 321)`-sortable permutation avoids `123`.
- `sort132_321_eq_sort132_inter_avoids123`: on `123`-avoiding permutations the `(132, 321)`-machine
  agrees with the `132`-machine, yielding `Sort_n(132, 321) = Sort_n(132) ∩ Av_n(123)`.
- `avoids_perm132Star_of_mem_sort132_321`: every `(132, 321)`-sortable permutation avoids the
  bivincular mesh pattern `132*`.
- `gt_of_not_isLRMin_of_lt`: in a `123`-avoiding permutation, every entry strictly to the right of
  a non-left-to-right minimum is strictly smaller than it.
- `not_ltr_min_adj_output_order`: in `Av_n(123, 132*)`, every non-left-to-right minimum exits the
  `(132, 321)`-stack before the next input element enters.
- `mem_sort132_321_of_avoids_perm123_perm132Star`: every permutation in `Av_n(123, 132*)` is
  `(132, 321)`-sortable.
- `sort132_321_eq_avoids_perm123_perm132Star`: exact equality
  `Sort_n(132, 321) = Av_n(123, 132*)` for all `n : ℕ`.

## Source correspondence

Corresponds to the first part of Section 3 (`\label{section_132_321}`, lines 383–454) of
`arXiv:2308.09344v1`:

- Lemma 3.1 (`\label{ltr}`): `ltr_min_output_order`.
- Proposition 3.2 (`\label{avoid_123}`): `avoids_perm123_of_mem_sort132_321`.
- Display equation at line 407 (`\Sort_n(132, 321) = \Sort_n(132) \cap \Av(123)`):
  `sort132_321_eq_sort132_inter_avoids123`.
- Proposition 3.3 (`\label{avoid_132}`): `avoids_perm132Star_of_mem_sort132_321`.
- Lemma 3.4 (`\label{ltr2}`): `gt_of_not_isLRMin_of_lt`.
- Lemma 3.5 (`\label{not-ltr}`): `not_ltr_min_adj_output_order`.
- Proposition 3.6 (`\label{sufficent}`): `mem_sort132_321_of_avoids_perm123_perm132Star`.
- Theorem 3.7 (`\label{char}`): `sort132_321_eq_avoids_perm123_perm132Star`.
-/

public section

namespace Papers.arxiv_2308_09344

open Equiv (Perm)
open Equiv.Perm PatternPerm MeshPattern
open List (ListContainsPattern ListAvoidsPattern StackSortReachable stackSortWithAux
  stackSortWith_def stackSortWithAux_nil stackSortWithAux_cons_of_push
  stackSortWithAux_cons_of_pop stackSortWithAux_perm stackSortWith_perm mem_stackSortWithAux
  stackSortWith_stack_avoids stackSortWith_sublist_of_reachable idxOf_lt_of_above_in_stack
  idxOf_lt_of_pop_step stackSortWith_erase_perm321_of_avoids_perm123
  listAvoidsPattern_ofFn_iff listAvoidsPattern_of_length_lt)

private abbrev T132_321 : Finset PatternPerm := {perm132, perm321}

private theorem perm132_ne_perm321 : perm132 ≠ perm321 := by decide

private theorem avoids123_iff_avoidsPattern_perm123 {n : ℕ} (ω : Perm (Fin n)) :
    ω.Avoids123 ↔ ω.AvoidsPattern perm123 := by
  rw [avoids123_def, avoidsPattern_perm123_iff]
  exact ⟨fun h i j k hij hjk ⟨h1, h2⟩ ↦ h ⟨i, j, k, hij, hjk, h1, h2⟩,
    fun h ⟨i, j, k, hij, hjk, h1, h2⟩ ↦ h i j k hij hjk ⟨h1, h2⟩⟩

/-! ### List-level pattern helpers for `132` and `321` -/

private theorem listContainsPattern_perm132_triple {a b c : ℕ} (hac : a < c) (hcb : c < b) :
    ListContainsPattern perm132 [a, b, c] := by
  let f : Fin perm132.size → Fin 3 := fun i ↦ ⟨i.val, i.isLt⟩
  refine ⟨f, fun _ _ hij ↦ hij, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp only [f]
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hac.trans hcb⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hac⟩
  · exact ⟨fun h ↦ absurd h (lt_asymm (hac.trans hcb)), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun h ↦ absurd h (lt_asymm hcb), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (lt_asymm hac), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hcb⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩

private theorem listContainsPattern_perm321_triple {a b c : ℕ} (hcb : c < b) (hba : b < a) :
    ListContainsPattern perm321 [a, b, c] := by
  let f : Fin perm321.size → Fin 3 := fun i ↦ ⟨i.val, i.isLt⟩
  refine ⟨f, fun _ _ hij ↦ hij, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp only [f]
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun h ↦ absurd h (lt_asymm hba), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (lt_asymm (hcb.trans hba)), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hba⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun h ↦ absurd h (lt_asymm hcb), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hcb.trans hba⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hcb⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩

private theorem listContainsPattern_perm132_of_split {p₀ p₁ p₂ p₃ : List ℕ} {a b c : ℕ}
    (hac : a < c) (hcb : c < b) :
    ListContainsPattern perm132 (p₀ ++ a :: p₁ ++ b :: p₂ ++ c :: p₃) := by
  have hsub : List.Sublist [a, b, c] (p₀ ++ a :: p₁ ++ b :: p₂ ++ c :: p₃) := by
    simp [List.append_assoc]
  exact (listContainsPattern_perm132_triple hac hcb).of_sublist hsub

private theorem listContainsPattern_perm321_of_split {p₀ p₁ p₂ p₃ : List ℕ} {a b c : ℕ}
    (hcb : c < b) (hba : b < a) :
    ListContainsPattern perm321 (p₀ ++ a :: p₁ ++ b :: p₂ ++ c :: p₃) := by
  have hsub : List.Sublist [a, b, c] (p₀ ++ a :: p₁ ++ b :: p₂ ++ c :: p₃) := by
    simp [List.append_assoc]
  exact (listContainsPattern_perm321_triple hcb hba).of_sublist hsub

private theorem avoids_T132_321_cons_of_tail_pairwise {x : ℕ} {stk : List ℕ}
    (h : stk.Pairwise (· ≤ ·)) :
    ∀ π ∈ T132_321, ListAvoidsPattern π (x :: stk) := by
  have htail : ∀ {a b : ℕ} (ha : a < (x :: stk).length) (hb : b < (x :: stk).length),
      1 ≤ a → a < b → (x :: stk)[a]'ha ≤ (x :: stk)[b]'hb := by
    intro a b ha hb ha1 hab
    cases a with
    | zero => omega
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_succ]
        exact List.pairwise_iff_getElem.mp h a' b' (by simp at ha; omega) (by simp at hb; omega)
          (by omega)
  intro π hπ
  simp only [T132_321, Finset.mem_insert, Finset.mem_singleton] at hπ
  rcases hπ with rfl | rfl
  · rintro ⟨f, hf, hiso⟩
    let i₀ : Fin perm132.size := ⟨0, by decide⟩
    let i₁ : Fin perm132.size := ⟨1, by decide⟩
    let i₂ : Fin perm132.size := ⟨2, by decide⟩
    have h01 : (f i₀).val < (f i₁).val := hf (by decide : i₀ < i₁)
    have h12 : (f i₁).val < (f i₂).val := hf (by decide : i₁ < i₂)
    have h21 : (x :: stk)[(f i₂).val] < (x :: stk)[(f i₁).val] := (hiso i₂ i₁).mpr (by decide)
    exact Nat.not_lt_of_ge (htail (f i₁).isLt (f i₂).isLt (by omega) h12) h21
  · rintro ⟨f, hf, hiso⟩
    let i₀ : Fin perm321.size := ⟨0, by decide⟩
    let i₁ : Fin perm321.size := ⟨1, by decide⟩
    let i₂ : Fin perm321.size := ⟨2, by decide⟩
    have h01 : (f i₀).val < (f i₁).val := hf (by decide : i₀ < i₁)
    have h12 : (f i₁).val < (f i₂).val := hf (by decide : i₁ < i₂)
    have h21 : (x :: stk)[(f i₂).val] < (x :: stk)[(f i₁).val] := (hiso i₂ i₁).mpr (by decide)
    exact Nat.not_lt_of_ge (htail (f i₁).isLt (f i₂).isLt (by omega) h12) h21

private def idx3 (a b c : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private theorem listContainsPattern_of_three_indices {π : PatternPerm} (hsz : π.size = 3)
    {l : List ℕ} {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < l.length)
    (hiso : ∀ x y : Fin 3,
      l[(idx3 a b c x)]'(by fin_cases x <;> dsimp [idx3] <;> omega) <
        l[(idx3 a b c y)]'(by fin_cases y <;> dsimp [idx3] <;> omega) ↔
      π.perm (x.cast hsz.symm) < π.perm (y.cast hsz.symm)) :
    ListContainsPattern π l := by
  cases π with
  | mk sz perm =>
    dsimp only at hsz
    subst hsz
    refine ⟨fun x ↦ ⟨idx3 a b c x, by fin_cases x <;> dsimp [idx3] <;> omega⟩, ?_, hiso⟩
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [Fin.lt_def, idx3] at hxy ⊢ <;> omega

private theorem listContainsPattern_perm132_of_three_indices {l : List ℕ} {a b c : ℕ}
    (hab : a < b) (hbc : b < c) (hc : c < l.length)
    (hac : l[a]'(hab.trans (hbc.trans hc)) < l[c]'hc)
    (hcb : l[c]'hc < l[b]'(hbc.trans hc)) :
    ListContainsPattern perm132 l := by
  refine listContainsPattern_of_three_indices rfl hab hbc hc fun x y ↦ ?_
  fin_cases x <;> fin_cases y <;> dsimp only [idx3]
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hac.trans hcb⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hac⟩
  · exact ⟨fun h ↦ absurd h (lt_asymm (hac.trans hcb)), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun h ↦ absurd h (lt_asymm hcb), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (lt_asymm hac), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hcb⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩

private theorem listContainsPattern_perm321_of_three_indices {l : List ℕ} {a b c : ℕ}
    (hab : a < b) (hbc : b < c) (hc : c < l.length)
    (hcb : l[c]'hc < l[b]'(hbc.trans hc))
    (hba : l[b]'(hbc.trans hc) < l[a]'(hab.trans (hbc.trans hc))) :
    ListContainsPattern perm321 l := by
  refine listContainsPattern_of_three_indices rfl hab hbc hc fun x y ↦ ?_
  fin_cases x <;> fin_cases y <;> dsimp only [idx3]
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun h ↦ absurd h (lt_asymm hba), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (lt_asymm (hcb.trans hba)), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hba⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · exact ⟨fun h ↦ absurd h (lt_asymm hcb), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hcb.trans hba⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ hcb⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩

private theorem avoids_T132_321_cons_adj_of_cons {u v : ℕ} {stk : List ℕ}
    (hnodup : (v :: stk).Nodup) (hadj : v = u + 1)
    (hav : ∀ π ∈ T132_321, ListAvoidsPattern π (v :: stk)) :
    ∀ π ∈ T132_321, ListAvoidsPattern π (u :: v :: stk) := by
  intro π hπ
  simp only [T132_321, Finset.mem_insert, Finset.mem_singleton] at hπ
  rcases hπ with rfl | rfl
  · rintro ⟨f, hf, hiso⟩
    let i₀ : Fin perm132.size := ⟨0, by decide⟩
    let i₁ : Fin perm132.size := ⟨1, by decide⟩
    let i₂ : Fin perm132.size := ⟨2, by decide⟩
    have h01 : (f i₀).val < (f i₁).val := hf (by decide : i₀ < i₁)
    have h12 : (f i₁).val < (f i₂).val := hf (by decide : i₁ < i₂)
    have h02_val : (u :: v :: stk)[(f i₀).val] < (u :: v :: stk)[(f i₂).val] :=
      (hiso i₀ i₂).mpr (by decide)
    have h21_val : (u :: v :: stk)[(f i₂).val] < (u :: v :: stk)[(f i₁).val] :=
      (hiso i₂ i₁).mpr (by decide)
    have hlen1 := (f i₁).isLt
    have hlen2 := (f i₂).isLt
    rcases h0 : (f i₀).val with _ | a₀
    · rcases h1 : (f i₁).val with _ | (_ | a₁)
      · omega
      · simp [h0, h1, hadj] at h02_val h21_val
        omega
      · rcases h2 : (f i₂).val with _ | c₂
        · omega
        · simp only [h1, h2] at h12
          simp only [h1, List.length_cons] at hlen1
          simp only [h2, List.length_cons] at hlen2
          simp only [h0, h2, List.getElem_cons_zero, List.getElem_cons_succ] at h02_val
          simp only [h1, h2, List.getElem_cons_succ] at h21_val
          have hb_lt : a₁ + 1 < (v :: stk).length := by simp only [List.length_cons]; omega
          have hc_lt : c₂ < (v :: stk).length := by simp only [List.length_cons]; omega
          have hne_v : (v :: stk)[c₂]'hc_lt ≠ (v :: stk)[0] :=
            (List.Nodup.getElem_inj_iff hnodup).ne.mpr (by omega)
          have hgt_v : (v :: stk)[0] < (v :: stk)[c₂]'hc_lt :=
            lt_of_le_of_ne (by simp only [List.getElem_cons_zero]; omega) hne_v.symm
          exact hav perm132 (Finset.mem_insert_self _ _)
            (listContainsPattern_perm132_of_three_indices (Nat.zero_lt_succ a₁) (by omega) hc_lt
              hgt_v h21_val)
    · have hlen0 := (f i₀).isLt
      rcases h1 : (f i₁).val with _ | b₁
      · omega
      · rcases h2 : (f i₂).val with _ | c₂
        · omega
        · simp only [h0, h1, h2] at h01 h12
          simp only [h0, List.length_cons] at hlen0
          simp only [h1, List.length_cons] at hlen1
          simp only [h2, List.length_cons] at hlen2
          simp only [h0, h1, h2, List.getElem_cons_succ] at h02_val h21_val
          have hc_lt : c₂ < (v :: stk).length := by simp only [List.length_cons]; omega
          exact hav perm132 (Finset.mem_insert_self _ _)
            (listContainsPattern_perm132_of_three_indices (by omega) (by omega) hc_lt
              h02_val h21_val)
  · rintro ⟨f, hf, hiso⟩
    let i₀ : Fin perm321.size := ⟨0, by decide⟩
    let i₁ : Fin perm321.size := ⟨1, by decide⟩
    let i₂ : Fin perm321.size := ⟨2, by decide⟩
    have h01 : (f i₀).val < (f i₁).val := hf (by decide : i₀ < i₁)
    have h12 : (f i₁).val < (f i₂).val := hf (by decide : i₁ < i₂)
    have h10_val : (u :: v :: stk)[(f i₁).val] < (u :: v :: stk)[(f i₀).val] :=
      (hiso i₁ i₀).mpr (by decide)
    have h21_val : (u :: v :: stk)[(f i₂).val] < (u :: v :: stk)[(f i₁).val] :=
      (hiso i₂ i₁).mpr (by decide)
    have hlen1 := (f i₁).isLt
    have hlen2 := (f i₂).isLt
    rcases h0 : (f i₀).val with _ | a₀
    · rcases h1 : (f i₁).val with _ | (_ | a₁)
      · omega
      · simp [h0, h1, hadj] at h10_val
      · rcases h2 : (f i₂).val with _ | c₂
        · omega
        · simp only [h1, h2] at h12
          simp only [h1, List.length_cons] at hlen1
          simp only [h2, List.length_cons] at hlen2
          simp only [h0, h1, List.getElem_cons_zero, List.getElem_cons_succ] at h10_val
          simp only [h1, h2, List.getElem_cons_succ] at h21_val
          have hb_lt : a₁ + 1 < (v :: stk).length := by simp only [List.length_cons]; omega
          have hc_lt : c₂ < (v :: stk).length := by simp only [List.length_cons]; omega
          have h1_lt_v : (v :: stk)[a₁ + 1]'hb_lt < (v :: stk)[0] := by
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            omega
          exact hav perm321 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (listContainsPattern_perm321_of_three_indices (Nat.zero_lt_succ a₁) (by omega) hc_lt
              h21_val h1_lt_v)
    · have hlen0 := (f i₀).isLt
      rcases h1 : (f i₁).val with _ | b₁
      · omega
      · rcases h2 : (f i₂).val with _ | c₂
        · omega
        · simp only [h0, h1, h2] at h01 h12
          simp only [h0, List.length_cons] at hlen0
          simp only [h1, List.length_cons] at hlen1
          simp only [h2, List.length_cons] at hlen2
          simp only [h0, h1, h2, List.getElem_cons_succ] at h10_val h21_val
          have hc_lt : c₂ < (v :: stk).length := by simp only [List.length_cons]; omega
          exact hav perm321 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (listContainsPattern_perm321_of_three_indices (by omega) (by omega) hc_lt
              h21_val h10_val)

private theorem stackSortWithAux_rec_T {T : Finset PatternPerm}
    {motive : List ℕ → List ℕ → Prop}
    (nil : ∀ stk, motive [] stk)
    (push : ∀ x rem' stk, (stk = [] ∨ ∀ π ∈ T, ListAvoidsPattern π (x :: stk)) →
      motive rem' (x :: stk) → motive (x :: rem') stk)
    (pop : ∀ x y rem' stk', (¬ ∀ π ∈ T, ListAvoidsPattern π (x :: y :: stk')) →
      motive (x :: rem') stk' → motive (x :: rem') (y :: stk')) :
    ∀ (rem stk : List ℕ), motive rem stk := by
  suffices h : ∀ (fuel : ℕ) (rem stk : List ℕ),
      2 * rem.length + stk.length ≤ fuel → motive rem stk from
    fun rem stk ↦ h (2 * rem.length + stk.length) rem stk le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro rem stk hf
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrem
    exact nil stk
  | succ fuel ih =>
    intro rem stk hf
    cases rem with
    | nil => exact nil stk
    | cons x rem' =>
      by_cases hcond : stk = [] ∨ ∀ π ∈ T, ListAvoidsPattern π (x :: stk)
      · refine push x rem' stk hcond (ih rem' (x :: stk) ?_)
        simp at hf ⊢; omega
      · cases stk with
        | nil => exact absurd (Or.inl rfl) hcond
        | cons y stk' =>
          have hnot : ¬ ∀ π ∈ T, ListAvoidsPattern π (x :: y :: stk') := fun hall ↦
            hcond (Or.inr hall)
          refine pop x y rem' stk' hnot (ih (x :: rem') stk' ?_)
          simp at hf ⊢; omega

/-! ### Stack dynamics for `(132, 321)`-avoiding stacks -/

private theorem idxOf_append_right_of_not_mem {l₁ l₂ : List ℕ} {a : ℕ} (ha : a ∉ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a := by
  induction l₁ with
  | nil => simp
  | cons b l₁' ih =>
    have hab : b ≠ a := fun h ↦ ha (h ▸ List.mem_cons_self)
    have ha' : a ∉ l₁' := fun h ↦ ha (List.mem_cons_of_mem b h)
    rw [List.cons_append, List.idxOf_cons_ne _ hab, ih ha', List.length_cons]
    omega

private theorem idxOf_lt_of_append_left {out s : List ℕ} {u v : ℕ}
    (hnodup : (out ++ s).Nodup) (hu : u ∈ s) (hv : v ∈ s) (hlt : s.idxOf u < s.idxOf v) :
    (out ++ s).idxOf u < (out ++ s).idxOf v := by
  have hdisj := (List.nodup_append.mp hnodup).2.2
  have hu_out : u ∉ out := fun h ↦ hdisj u h u hu rfl
  have hv_out : v ∉ out := fun h ↦ hdisj v h v hv rfl
  rw [idxOf_append_right_of_not_mem hu_out, idxOf_append_right_of_not_mem hv_out]
  omega

private theorem exists_reachable_head_split (T : Finset PatternPerm) (x : ℕ) :
    ∀ (p₀ p₁ stk : List ℕ),
      ∃ (out stk' : List ℕ),
        StackSortReachable T (p₀ ++ x :: p₁, stk) (x :: p₁, stk') ∧
        stackSortWithAux T (p₀ ++ x :: p₁) stk = out ++ stackSortWithAux T (x :: p₁) stk' := by
  intro p₀ p₁ stk
  suffices h : ∀ (rem stk : List ℕ) (p₀ : List ℕ),
      rem = p₀ ++ x :: p₁ →
      ∃ (out stk' : List ℕ),
        StackSortReachable T (rem, stk) (x :: p₁, stk') ∧
        stackSortWithAux T rem stk = out ++ stackSortWithAux T (x :: p₁) stk' from
    h (p₀ ++ x :: p₁) stk p₀ rfl
  intro rem stk
  induction rem, stk using stackSortWithAux_rec_T (T := T) with
  | nil stk =>
    intro p₀ hrem
    simp at hrem
  | push a rem' stk hp ih =>
    intro p₀ hrem
    cases p₀ with
    | nil =>
      simp only [List.nil_append] at hrem
      rcases List.cons.inj hrem with ⟨rfl, rfl⟩
      exact ⟨[], stk, StackSortReachable.refl _ _, rfl⟩
    | cons b p₀' =>
      simp only [List.cons_append] at hrem
      rcases List.cons.inj hrem with ⟨rfl, rfl⟩
      obtain ⟨out, stk', hr, heq⟩ := ih p₀' rfl
      refine ⟨out, stk', (StackSortReachable.push hp).trans hr, ?_⟩
      rw [stackSortWithAux_cons_of_push T a _ stk hp, heq]
  | pop a y rem' stk' hp ih =>
    intro p₀ hrem
    cases p₀ with
    | nil =>
      simp only [List.nil_append] at hrem
      rcases List.cons.inj hrem with ⟨rfl, rfl⟩
      exact ⟨[], y :: stk', StackSortReachable.refl _ _, rfl⟩
    | cons b p₀' =>
      obtain ⟨out, stk'', hr, heq⟩ := ih (b :: p₀') hrem
      refine ⟨y :: out, stk'', (StackSortReachable.pop hp).trans hr, ?_⟩
      rw [stackSortWithAux_cons_of_pop T a y rem' stk' hp, heq, List.cons_append]

private theorem exists_push_head (T : Finset PatternPerm) (v : ℕ) (rem : List ℕ) :
    ∀ (stk : List ℕ),
      ∃ (out stk' : List ℕ),
        StackSortReachable T (v :: rem, stk) (rem, v :: stk') ∧
        stackSortWithAux T (v :: rem) stk = out ++ stackSortWithAux T rem (v :: stk') := by
  intro stk
  induction stk with
  | nil =>
    refine ⟨[], [], StackSortReachable.push (Or.inl rfl), ?_⟩
    rw [stackSortWithAux_cons_of_push T v rem [] (Or.inl rfl)]
    rfl
  | cons y stk' ih =>
    by_cases hp : ∀ π ∈ T, ListAvoidsPattern π (v :: y :: stk')
    · refine ⟨[], y :: stk', StackSortReachable.push (Or.inr hp), ?_⟩
      rw [stackSortWithAux_cons_of_push T v rem (y :: stk') (Or.inr hp)]
      rfl
    · obtain ⟨out, stk'', hr, heq⟩ := ih
      refine ⟨y :: out, stk'', (StackSortReachable.pop hp).trans hr, ?_⟩
      rw [stackSortWithAux_cons_of_pop T v y rem stk' hp, heq, List.cons_append]

private theorem exists_push_of_lt_stack {x : ℕ} {p₁ : List ℕ} :
    ∀ (stk : List ℕ),
      (∀ z ∈ stk, x < z) →
      ∃ (out bot : List ℕ),
        (x :: bot).Pairwise (· ≤ ·) ∧
        StackSortReachable T132_321 (x :: p₁, stk) (p₁, x :: bot) ∧
        stackSortWithAux T132_321 (x :: p₁) stk =
          out ++ stackSortWithAux T132_321 p₁ (x :: bot) := by
  intro stk hlt
  induction stk with
  | nil =>
    refine ⟨[], [], List.pairwise_singleton _ x, StackSortReachable.push (Or.inl rfl), ?_⟩
    rw [stackSortWithAux_cons_of_push T132_321 x p₁ [] (Or.inl rfl)]
    rfl
  | cons y stk' ih =>
    by_cases hpw : (y :: stk').Pairwise (· ≤ ·)
    · have hxpw : (x :: y :: stk').Pairwise (· ≤ ·) :=
        List.pairwise_cons.mpr ⟨fun z hz ↦ Nat.le_of_lt (hlt z hz), hpw⟩
      have hav : ∀ π ∈ T132_321, ListAvoidsPattern π (x :: y :: stk') :=
        avoids_T132_321_cons_of_tail_pairwise hpw
      refine ⟨[], y :: stk', hxpw, StackSortReachable.push (Or.inr hav), ?_⟩
      rw [stackSortWithAux_cons_of_push T132_321 x p₁ (y :: stk') (Or.inr hav)]
      rfl
    · have hpop : ¬ ∀ π ∈ T132_321, ListAvoidsPattern π (x :: y :: stk') := by
        intro hall
        have h132 : ListAvoidsPattern perm132 (x :: y :: stk') :=
          hall perm132 (Finset.mem_insert_self _ _)
        apply hpw
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        by_contra hnot
        have hba : (y :: stk')[b] < (y :: stk')[a] := Nat.lt_of_not_ge hnot
        have hxb : x < (y :: stk')[b] := hlt _ (List.getElem_mem hb)
        exact h132 (listContainsPattern_perm132_of_three_indices (Nat.zero_lt_succ a)
          (Nat.succ_lt_succ hab) (Nat.succ_lt_succ hb)
          (by simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using hxb)
          (by simpa only [List.getElem_cons_succ] using hba))
      obtain ⟨out, bot, hbot, hr, heq⟩ := ih fun z hz ↦ hlt z (List.mem_cons_of_mem y hz)
      refine ⟨y :: out, bot, hbot, (StackSortReachable.pop hpop).trans hr, ?_⟩
      rw [stackSortWithAux_cons_of_pop T132_321 x y p₁ stk' hpop, heq, List.cons_append]

private theorem exists_top_of_reachable_lrMin_pair {s₁ s₂ : List ℕ × List ℕ}
    {x : ℕ} {bot : List ℕ}
    (hbot : (x :: bot).Pairwise (· ≤ ·))
    (hr : StackSortReachable T132_321 s₁ s₂)
    (hstk : s₁.1 = [] ∨ ∃ top : List ℕ, s₁.2 = top ++ x :: bot) :
    s₂.1 = [] ∨ ∃ top' : List ℕ, s₂.2 = top' ++ x :: bot := by
  induction hr with
  | refl _ _ => exact hstk
  | @push z r s _ =>
    rcases hstk with hnil | ⟨top, rfl⟩
    · cases hnil
    · exact Or.inr ⟨z :: top, rfl⟩
  | @pop z y r s hp =>
    rcases hstk with hnil | ⟨top, heq⟩
    · cases hnil
    · cases top with
      | nil =>
        simp only [List.nil_append] at heq
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact absurd (avoids_T132_321_cons_of_tail_pairwise (x := z) hbot) hp
      | cons w top' =>
        simp only [List.cons_append] at heq
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact Or.inr ⟨top', rfl⟩
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hstk)

private theorem idxOf_lt_of_in_stack_above_lrMin {rem top bot : List ℕ} {x u : ℕ}
    (hnodup : ((top ++ x :: bot).reverse ++ rem).Nodup)
    (hbot : (x :: bot).Pairwise (· ≤ ·))
    (hu : u ∈ top ++ rem) :
    (stackSortWithAux T132_321 rem (top ++ x :: bot)).idxOf u <
      (stackSortWithAux T132_321 rem (top ++ x :: bot)).idxOf x := by
  suffices h : ∀ (rem stk : List ℕ) (top : List ℕ),
      stk = top ++ x :: bot →
      (stk.reverse ++ rem).Nodup →
      u ∈ top ++ rem →
      (stackSortWithAux T132_321 rem stk).idxOf u < (stackSortWithAux T132_321 rem stk).idxOf x from
    h rem (top ++ x :: bot) top rfl hnodup hu
  intro rem stk
  induction rem, stk using stackSortWithAux_rec_T (T := T132_321) with
  | nil stk =>
    intro top hstk hnodup hu
    have hstk_nodup : stk.Nodup := by
      rw [← List.nodup_reverse]
      exact (List.nodup_append.mp hnodup).1
    subst hstk
    rw [List.append_nil] at hu
    rcases List.append_of_mem hu with ⟨t₁, t₂, rfl⟩
    exact idxOf_lt_of_above_in_stack T132_321 (rem := []) (stk := t₁ ++ u :: t₂ ++ x :: bot)
      (top := t₁) (mid := t₂) (bot := bot) (a := u) (b := x)
      (by simpa using List.nodup_reverse.mpr hstk_nodup) (by simp [List.append_assoc])
  | push z rem' stk hp ih =>
    intro top hstk hnodup hu
    rw [stackSortWithAux_cons_of_push T132_321 z rem' stk hp]
    have hnodup' : ((z :: stk).reverse ++ rem').Nodup := by
      simpa [List.reverse_cons, List.append_assoc] using hnodup
    have hu' : u ∈ (z :: top) ++ rem' := by
      simp only [List.mem_append, List.mem_cons] at hu ⊢
      rcases hu with ht | rfl | hr
      · exact Or.inl (Or.inr ht)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hr
    exact ih (z :: top) (congrArg (z :: ·) hstk) hnodup' hu'
  | pop z y rem' stk' hp ih =>
    intro top hstk hnodup hu
    cases top with
    | nil =>
      simp only [List.nil_append] at hstk
      rcases List.cons.inj hstk with ⟨rfl, rfl⟩
      exact absurd (avoids_T132_321_cons_of_tail_pairwise (x := z) hbot) hp
    | cons w top' =>
      simp only [List.cons_append] at hstk
      rcases List.cons.inj hstk with ⟨rfl, rfl⟩
      rw [stackSortWithAux_cons_of_pop T132_321 z y rem' (top' ++ x :: bot) hp]
      have hmid := List.nodup_middle.mp
        (by simpa [List.reverse_cons, List.append_assoc] using hnodup :
          ((top' ++ x :: bot).reverse ++ y :: (z :: rem')).Nodup)
      have ⟨hy_not_mem, hnodup'⟩ := List.nodup_cons.mp hmid
      have hyx : y ≠ x := by
        intro heq; subst heq
        apply hy_not_mem
        simp
      by_cases hyu : y = u
      · subst hyu
        rw [List.idxOf_cons_self,
          List.idxOf_cons_ne (l := stackSortWithAux T132_321 (z :: rem') (top' ++ x :: bot)) hyx]
        exact Nat.zero_lt_succ _
      · have hu' : u ∈ top' ++ (z :: rem') := by
          simp only [List.mem_append, List.mem_cons] at hu ⊢
          rcases hu with (rfl | ht) | hr
          · exact absurd rfl hyu
          · exact Or.inl ht
          · exact Or.inr hr
        rw [List.idxOf_cons_ne (l := stackSortWithAux T132_321 (z :: rem') (top' ++ x :: bot)) hyu,
          List.idxOf_cons_ne (l := stackSortWithAux T132_321 (z :: rem') (top' ++ x :: bot)) hyx]
        exact Nat.succ_lt_succ (ih top' rfl hnodup' hu')

private theorem idxOf_lt_of_lrMin_split {p₀ p₁ : List ℕ} {x u : ℕ}
    (hnodup : (p₀ ++ x :: p₁).Nodup)
    (hlr : ∀ z ∈ p₀, x < z)
    (hu : u ∈ p₁) :
    (List.stackSortWith T132_321 (p₀ ++ x :: p₁)).idxOf u <
      (List.stackSortWith T132_321 (p₀ ++ x :: p₁)).idxOf x := by
  rw [stackSortWith_def]
  obtain ⟨out₁, stk₁, hr₁, heq₁⟩ := exists_reachable_head_split T132_321 x p₀ p₁ []
  have hsub₁ : List.Sublist (stk₁.reverse ++ (x :: p₁)) (p₀ ++ x :: p₁) :=
    stackSortWith_sublist_of_reachable hr₁
  have hstk₁_lt : ∀ z ∈ stk₁, x < z := by
    intro z hz
    have hz_mem : z ∈ p₀ ++ x :: p₁ := hsub₁.mem (List.mem_append_left _ (List.mem_reverse.mpr hz))
    simp only [List.mem_append, List.mem_cons] at hz_mem
    rcases hz_mem with hz₀ | rfl | hz₁
    · exact hlr z hz₀
    · exact absurd (List.mem_append_left p₁ (List.mem_reverse.mpr hz))
        (List.nodup_cons.mp (List.nodup_middle.mp (hnodup.sublist hsub₁))).1
    · exfalso
      have hdisj := (List.nodup_append.mp (hnodup.sublist hsub₁)).2.2
      exact hdisj z (List.mem_reverse.mpr hz) z (List.mem_cons_of_mem x hz₁) rfl
  obtain ⟨out₂, bot, hbot, _, heq₂⟩ := exists_push_of_lt_stack (p₁ := p₁) stk₁ hstk₁_lt
  rw [heq₁, heq₂, ← List.append_assoc]
  have hperm_all :
      ((out₁ ++ out₂) ++ stackSortWithAux T132_321 p₁ (x :: bot)).Perm (p₀ ++ x :: p₁) := by
    rw [List.append_assoc, ← heq₂, ← heq₁]
    exact stackSortWith_perm T132_321 (p₀ ++ x :: p₁)
  have hnodup_all : ((out₁ ++ out₂) ++ stackSortWithAux T132_321 p₁ (x :: bot)).Nodup :=
    hperm_all.nodup_iff.mpr hnodup
  have hnodup_rem : (([] ++ x :: bot).reverse ++ p₁).Nodup := by
    have hperm_rem : (stackSortWithAux T132_321 p₁ (x :: bot)).Perm ((x :: bot).reverse ++ p₁) :=
      stackSortWithAux_perm T132_321 p₁ (x :: bot)
    exact hperm_rem.nodup_iff.mp (List.nodup_append.mp hnodup_all).2.1
  have hu_mem : u ∈ stackSortWithAux T132_321 p₁ (x :: bot) :=
    mem_stackSortWithAux.mpr (List.mem_append_right _ hu)
  have hx_mem : x ∈ stackSortWithAux T132_321 p₁ (x :: bot) :=
    mem_stackSortWithAux.mpr (List.mem_append_left _ (List.mem_reverse.mpr List.mem_cons_self))
  refine idxOf_lt_of_append_left hnodup_all hu_mem hx_mem ?_
  exact idxOf_lt_of_in_stack_above_lrMin (top := []) hnodup_rem hbot (by simpa using hu)

private theorem idxOf_lt_of_in_stack_before_larger_321 {rem top mid bot : List ℕ} {u v w : ℕ}
    (hnodup : ((top ++ v :: mid ++ u :: bot).reverse ++ rem).Nodup)
    (huv : u < v) (hvw : v < w) (hw : w ∈ rem) :
    (stackSortWithAux T132_321 rem (top ++ v :: mid ++ u :: bot)).idxOf v <
      (stackSortWithAux T132_321 rem (top ++ v :: mid ++ u :: bot)).idxOf w := by
  suffices h : ∀ (rem stk : List ℕ) (top : List ℕ),
      stk = top ++ v :: mid ++ u :: bot →
      (stk.reverse ++ rem).Nodup →
      w ∈ rem →
      (stackSortWithAux T132_321 rem stk).idxOf v < (stackSortWithAux T132_321 rem stk).idxOf w from
    h rem (top ++ v :: mid ++ u :: bot) top rfl hnodup hw
  intro rem stk
  induction rem, stk using stackSortWithAux_rec_T (T := T132_321) with
  | nil stk =>
    intro _ _ _ hw
    simp at hw
  | push z rem' stk hp ih =>
    intro top hstk hnodup hw
    have hzw : z ≠ w := by
      rintro rfl
      have h321 : ListAvoidsPattern perm321 (z :: stk) := by
        rcases hp with rfl | hall
        · exact listAvoidsPattern_of_length_lt (by simp)
        · exact hall perm321 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      apply h321
      rw [hstk]
      simpa [List.append_assoc] using
        listContainsPattern_perm321_of_split (p₀ := []) (p₁ := top) (p₂ := mid) (p₃ := bot)
          huv hvw
    rw [stackSortWithAux_cons_of_push T132_321 z rem' stk hp]
    have hnodup' : ((z :: stk).reverse ++ rem').Nodup := by
      simpa [List.reverse_cons, List.append_assoc] using hnodup
    have hw' : w ∈ rem' := (List.mem_cons.mp hw).resolve_left hzw.symm
    exact ih (z :: top) (congrArg (z :: ·) hstk) hnodup' hw'
  | pop z y rem' stk' hp ih =>
    intro top hstk hnodup hw
    cases top with
    | nil =>
      simp only [List.nil_append] at hstk
      rcases List.cons.inj hstk with ⟨rfl, rfl⟩
      exact idxOf_lt_of_pop_step T132_321 hnodup hp (List.mem_append_right _ hw)
    | cons a top' =>
      simp only [List.cons_append] at hstk
      rcases List.cons.inj hstk with ⟨rfl, rfl⟩
      rw [stackSortWithAux_cons_of_pop T132_321 z y rem' (top' ++ v :: mid ++ u :: bot) hp]
      have hmid := List.nodup_middle.mp
        (by simpa [List.reverse_cons, List.append_assoc] using hnodup :
          ((top' ++ v :: mid ++ u :: bot).reverse ++ y :: (z :: rem')).Nodup)
      have ⟨hy_not_mem, hnodup'⟩ := List.nodup_cons.mp hmid
      have hyv : y ≠ v := by
        intro heq; subst heq
        apply hy_not_mem
        simp
      have hyw : y ≠ w := by
        intro heq; subst heq
        apply hy_not_mem
        simp [hw]
      rw [List.idxOf_cons_ne
            (l := stackSortWithAux T132_321 (z :: rem') (top' ++ v :: mid ++ u :: bot)) hyv,
          List.idxOf_cons_ne
            (l := stackSortWithAux T132_321 (z :: rem') (top' ++ v :: mid ++ u :: bot)) hyw]
      exact Nat.succ_lt_succ (ih top' rfl hnodup' hw)

private theorem idxOf_lt_of_in_stack_before_smaller_132 {rem rem₁ rem₂ top mid bot : List ℕ}
    {m x y z : ℕ}
    (hnodup : ((top ++ x :: mid ++ m :: bot).reverse ++ rem).Nodup)
    (hym : y < m) (hmx : m < x) (hrem : rem = rem₁ ++ y :: rem₂) (hz : z ∈ y :: rem₂) :
    (stackSortWithAux T132_321 rem (top ++ x :: mid ++ m :: bot)).idxOf x <
      (stackSortWithAux T132_321 rem (top ++ x :: mid ++ m :: bot)).idxOf z := by
  suffices h : ∀ (rem stk : List ℕ) (top rem₁ : List ℕ),
      stk = top ++ x :: mid ++ m :: bot →
      rem = rem₁ ++ y :: rem₂ →
      (stk.reverse ++ rem).Nodup →
      (stackSortWithAux T132_321 rem stk).idxOf x < (stackSortWithAux T132_321 rem stk).idxOf z from
    h rem (top ++ x :: mid ++ m :: bot) top rem₁ rfl hrem hnodup
  intro rem stk
  induction rem, stk using stackSortWithAux_rec_T (T := T132_321) with
  | nil stk =>
    intro _ rem₁ _ hrem _
    simp at hrem
  | push z₀ rem' stk hp ih =>
    intro top rem₁ hstk hrem hnodup
    have hzy : z₀ ≠ y := by
      rintro rfl
      have h132 : ListAvoidsPattern perm132 (z₀ :: stk) := by
        rcases hp with rfl | hall
        · exact listAvoidsPattern_of_length_lt (by simp)
        · exact hall perm132 (Finset.mem_insert_self _ _)
      apply h132
      rw [hstk]
      simpa [List.append_assoc] using
        listContainsPattern_perm132_of_split (p₀ := []) (p₁ := top) (p₂ := mid) (p₃ := bot)
          hym hmx
    cases rem₁ with
    | nil =>
      simp only [List.nil_append] at hrem
      exact absurd (List.cons.inj hrem).1 hzy
    | cons a rem₁' =>
      simp only [List.cons_append] at hrem
      rcases List.cons.inj hrem with ⟨rfl, rfl⟩
      rw [stackSortWithAux_cons_of_push T132_321 z₀ _ stk hp]
      have hnodup' : ((z₀ :: stk).reverse ++ (rem₁' ++ y :: rem₂)).Nodup := by
        simpa [List.reverse_cons, List.append_assoc] using hnodup
      exact ih (z₀ :: top) rem₁' (congrArg (z₀ :: ·) hstk) rfl hnodup'
  | pop z₀ w rem' stk' hp ih =>
    intro top rem₁ hstk hrem hnodup
    cases top with
    | nil =>
      simp only [List.nil_append] at hstk
      rcases List.cons.inj hstk with ⟨rfl, rfl⟩
      have hz' : z ∈ z₀ :: rem' := hrem ▸ List.mem_append_right _ hz
      exact idxOf_lt_of_pop_step T132_321 hnodup hp
        (List.mem_append_right _ hz')
    | cons a top' =>
      simp only [List.cons_append] at hstk
      rcases List.cons.inj hstk with ⟨rfl, rfl⟩
      rw [stackSortWithAux_cons_of_pop T132_321 z₀ w rem' (top' ++ x :: mid ++ m :: bot) hp]
      have hmid := List.nodup_middle.mp
        (by simpa [List.reverse_cons, List.append_assoc] using hnodup :
          ((top' ++ x :: mid ++ m :: bot).reverse ++ w :: (z₀ :: rem')).Nodup)
      have ⟨hw_not_mem, hnodup'⟩ := List.nodup_cons.mp hmid
      have hwx : w ≠ x := by
        intro heq; subst heq
        apply hw_not_mem
        simp
      have hwz : w ≠ z := by
        intro heq; subst heq
        apply hw_not_mem
        have hz' : w ∈ z₀ :: rem' := hrem ▸ List.mem_append_right _ hz
        simp [hz']
      rw [List.idxOf_cons_ne
            (l := stackSortWithAux T132_321 (z₀ :: rem') (top' ++ x :: mid ++ m :: bot)) hwx,
          List.idxOf_cons_ne
            (l := stackSortWithAux T132_321 (z₀ :: rem') (top' ++ x :: mid ++ m :: bot)) hwz]
      exact Nat.succ_lt_succ (ih top' rem₁ rfl hrem hnodup')

private theorem reach_two_in_stack_of_lrMin {p₀ p₁ p₂ r : List ℕ} {u v : ℕ}
    (hnodup : (p₀ ++ u :: p₁ ++ v :: p₂ ++ r).Nodup)
    (hlr : ∀ z ∈ p₀, u < z)
    (hr : r ≠ []) :
    ∃ (out mid bot : List ℕ),
      (([] ++ v :: mid ++ u :: bot).reverse ++ (p₂ ++ r)).Nodup ∧
      List.stackSortWith T132_321 (p₀ ++ u :: p₁ ++ v :: p₂ ++ r) =
        out ++ stackSortWithAux T132_321 (p₂ ++ r) (v :: mid ++ u :: bot) := by
  let l := p₀ ++ u :: p₁ ++ v :: p₂ ++ r
  rw [stackSortWith_def]
  obtain ⟨out₁, stk₁, hr₁, heq₁⟩ :=
    exists_reachable_head_split T132_321 u p₀ (p₁ ++ v :: p₂ ++ r) []
  have hsub₁ : List.Sublist (stk₁.reverse ++ (u :: p₁ ++ v :: p₂ ++ r)) l := by
    simpa [l, List.append_assoc] using stackSortWith_sublist_of_reachable hr₁
  have hstk₁_lt : ∀ z ∈ stk₁, u < z := by
    intro z hz
    have hz_mem : z ∈ p₀ ∨ z ∈ u :: (p₁ ++ v :: p₂ ++ r) := by
      have hm := hsub₁.mem (List.mem_append_left _ (List.mem_reverse.mpr hz))
      simpa [l, List.append_assoc] using hm
    rcases hz_mem with hz₀ | hz₁
    · exact hlr z hz₀
    · exfalso
      have hdisj := (List.nodup_append.mp (hnodup.sublist hsub₁)).2.2
      exact hdisj z (List.mem_reverse.mpr hz) z hz₁ rfl
  obtain ⟨out₂, bot, hbot, _, heq₂⟩ :=
    exists_push_of_lt_stack (p₁ := p₁ ++ v :: p₂ ++ r) stk₁ hstk₁_lt
  obtain ⟨out₃, stk₃, hr₃, heq₃⟩ :=
    exists_reachable_head_split T132_321 v p₁ (p₂ ++ r) (u :: bot)
  obtain ⟨out₄, stk₄, hr₄, heq₄⟩ := exists_push_head T132_321 v (p₂ ++ r) stk₃
  have hr_v : StackSortReachable T132_321 (p₁ ++ v :: (p₂ ++ r), u :: bot) (p₂ ++ r, v :: stk₄) :=
    hr₃.trans hr₄
  have hrem_ne : p₂ ++ r ≠ [] := by
    intro hnil
    exact hr (List.append_eq_nil_iff.mp hnil).2
  rcases exists_top_of_reachable_lrMin_pair hbot hr_v (Or.inr ⟨[], rfl⟩) with hnil | ⟨top', hstk'⟩
  · exact absurd hnil hrem_ne
  · have hl_eq : l = p₀ ++ u :: (p₁ ++ v :: (p₂ ++ r)) := by simp [l, List.append_assoc]
    have heq₂' :
        stackSortWithAux T132_321 (u :: (p₁ ++ v :: (p₂ ++ r))) stk₁ =
          out₂ ++ stackSortWithAux T132_321 (p₁ ++ v :: (p₂ ++ r)) (u :: bot) := by
      simpa [List.append_assoc] using heq₂
    have hl_eq' : l = p₀ ++ u :: (p₁ ++ v :: p₂ ++ r) := by
      dsimp [l]; simp [List.append_assoc]
    have heq₂'' :
        stackSortWithAux T132_321 (u :: (p₁ ++ v :: p₂ ++ r)) stk₁ =
          out₂ ++ stackSortWithAux T132_321 (p₁ ++ v :: (p₂ ++ r)) (u :: bot) := by
      simpa [List.append_assoc] using heq₂
    have heq_all :
        stackSortWithAux T132_321 l [] =
          (out₁ ++ out₂ ++ out₃ ++ out₄) ++ stackSortWithAux T132_321 (p₂ ++ r) (v :: stk₄) := by
      rw [hl_eq', heq₁, heq₂'', heq₃, heq₄]
      simp [List.append_assoc]
    have hperm_all :
        ((out₁ ++ out₂ ++ out₃ ++ out₄) ++
          stackSortWithAux T132_321 (p₂ ++ r) (v :: stk₄)).Perm l := by
      rw [← heq_all]
      exact stackSortWith_perm T132_321 l
    have hnodup_rem : ((v :: stk₄).reverse ++ (p₂ ++ r)).Nodup := by
      have hperm_rem :
          (stackSortWithAux T132_321 (p₂ ++ r) (v :: stk₄)).Perm
            ((v :: stk₄).reverse ++ (p₂ ++ r)) :=
        stackSortWithAux_perm T132_321 (p₂ ++ r) (v :: stk₄)
      exact hperm_rem.nodup_iff.mp (List.nodup_append.mp (hperm_all.nodup_iff.mpr hnodup)).2.1
    cases top' with
    | nil =>
      simp only [List.nil_append] at hstk'
      rcases List.cons.inj hstk' with ⟨hvu, _⟩
      exfalso
      have hu_not : u ∉ p₀ ++ (p₁ ++ v :: p₂ ++ r) :=
        (List.nodup_cons.mp (List.nodup_middle.mp (by simpa [List.append_assoc] using hnodup :
          (p₀ ++ u :: (p₁ ++ v :: p₂ ++ r)).Nodup))).1
      have hv_mem : v ∈ p₀ ++ (p₁ ++ v :: p₂ ++ r) := by
        simp [List.append_assoc]
      exact hu_not (hvu ▸ hv_mem)
    | cons a mid =>
      simp only [List.cons_append] at hstk'
      rcases List.cons.inj hstk' with ⟨rfl, rfl⟩
      exact ⟨out₁ ++ out₂ ++ out₃ ++ out₄, mid, bot, by simpa using hnodup_rem, heq_all⟩

private theorem split_ofFn_one {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) :
    ∃ p₀ p₁ : List ℕ,
      (List.ofFn fun k : Fin n ↦ (ω k).val) = p₀ ++ (ω i).val :: p₁ ∧
      (∀ z ∈ p₀, ∃ k : Fin n, k < i ∧ (ω k).val = z) ∧
      (∀ k : Fin n, i < k → (ω k).val ∈ p₁) := by
  let l := List.ofFn fun k : Fin n ↦ (ω k).val
  have hlen : l.length = n := List.length_ofFn
  have htake_drop : l = l.take i.val ++ l.drop i.val := (List.take_append_drop i.val l).symm
  have hdrop : l.drop i.val = (ω i).val :: l.drop (i.val + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    congr 1
    exact List.getElem_ofFn (by rw [hlen]; exact i.isLt)
  refine ⟨l.take i.val, l.drop (i.val + 1),
    by conv_lhs => change l; rw [htake_drop, hdrop], ?_, ?_⟩
  · intro z hz
    rcases List.mem_iff_getElem.mp hz with ⟨r, hr, rfl⟩
    rw [List.length_take, hlen, Nat.min_eq_left (Nat.le_of_lt i.isLt)] at hr
    refine ⟨⟨r, hr.trans i.isLt⟩, Fin.lt_def.mpr hr, ?_⟩
    rw [List.getElem_take, List.getElem_ofFn]
  · intro k hik
    have hik_val : i.val < k.val := hik
    have hk_lt : k.val - (i.val + 1) < (l.drop (i.val + 1)).length := by
      rw [List.length_drop, hlen]; omega
    have hget : (l.drop (i.val + 1))[k.val - (i.val + 1)]'hk_lt = (ω k).val := by
      rw [List.getElem_drop, List.getElem_ofFn]
      exact congrArg (fun r : Fin n ↦ (ω r).val) (Fin.ext (by dsimp; omega))
    rw [← hget]
    exact List.getElem_mem hk_lt

private theorem split_ofFn_two {n : ℕ} (ω : Perm (Fin n)) {i j : Fin n} (hij : i < j) :
    ∃ p₀ p₁ p₂ : List ℕ,
      (List.ofFn fun k : Fin n ↦ (ω k).val) = p₀ ++ (ω i).val :: p₁ ++ (ω j).val :: p₂ ∧
      p₀.length = i.val ∧
      p₁.length = j.val - (i.val + 1) ∧
      (∀ z ∈ p₀, ∃ k : Fin n, k < i ∧ (ω k).val = z) := by
  let l := List.ofFn fun k : Fin n ↦ (ω k).val
  have hlen : l.length = n := List.length_ofFn
  have h1 : l = l.take i.val ++ l.drop i.val := (List.take_append_drop i.val l).symm
  have h2 : l.drop i.val = (ω i).val :: l.drop (i.val + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    congr 1
    exact List.getElem_ofFn (by rw [hlen]; exact i.isLt)
  have h3 : l.drop (i.val + 1) =
      (l.drop (i.val + 1)).take (j.val - (i.val + 1)) ++
        (l.drop (i.val + 1)).drop (j.val - (i.val + 1)) :=
    (List.take_append_drop _ _).symm
  have h4 : (l.drop (i.val + 1)).drop (j.val - (i.val + 1)) = l.drop j.val := by
    rw [List.drop_drop]
    congr 1; omega
  have h5 : l.drop j.val = (ω j).val :: l.drop (j.val + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    congr 1
    exact List.getElem_ofFn (by rw [hlen]; exact j.isLt)
  refine ⟨l.take i.val, (l.drop (i.val + 1)).take (j.val - (i.val + 1)), l.drop (j.val + 1),
    ?_, ?_, ?_, ?_⟩
  · conv_lhs => change l; rw [h1, h2, h3, h4, h5]
    simp [List.append_assoc]
  · simp [hlen]
  · simp [hlen]
  · intro z hz
    rcases List.mem_iff_getElem.mp hz with ⟨r, hr, rfl⟩
    rw [List.length_take, hlen, Nat.min_eq_left (Nat.le_of_lt i.isLt)] at hr
    refine ⟨⟨r, hr.trans i.isLt⟩, Fin.lt_def.mpr hr, ?_⟩
    rw [List.getElem_take, List.getElem_ofFn]

private theorem split_ofFn_three {n : ℕ} (ω : Perm (Fin n)) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) :
    ∃ p₀ p₁ p₂ p₃ : List ℕ,
      (List.ofFn fun r : Fin n ↦ (ω r).val) =
        p₀ ++ (ω i).val :: p₁ ++ (ω j).val :: p₂ ++ (ω k).val :: p₃ ∧
      (∀ z ∈ p₀, ∃ r : Fin n, r < i ∧ (ω r).val = z) ∧
      (∀ r : Fin n, k < r → (ω r).val ∈ p₃) := by
  let l := List.ofFn fun r : Fin n ↦ (ω r).val
  have hlen : l.length = n := List.length_ofFn
  have h1 : l = l.take i.val ++ l.drop i.val := (List.take_append_drop i.val l).symm
  have h2 : l.drop i.val = (ω i).val :: l.drop (i.val + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    congr 1
    exact List.getElem_ofFn (by rw [hlen]; exact i.isLt)
  have h3 : l.drop (i.val + 1) =
      (l.drop (i.val + 1)).take (j.val - (i.val + 1)) ++
        (l.drop (i.val + 1)).drop (j.val - (i.val + 1)) :=
    (List.take_append_drop _ _).symm
  have h4 : (l.drop (i.val + 1)).drop (j.val - (i.val + 1)) = l.drop j.val := by
    rw [List.drop_drop]; congr 1; omega
  have h5 : l.drop j.val = (ω j).val :: l.drop (j.val + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    congr 1
    exact List.getElem_ofFn (by rw [hlen]; exact j.isLt)
  have h6 : l.drop (j.val + 1) =
      (l.drop (j.val + 1)).take (k.val - (j.val + 1)) ++
        (l.drop (j.val + 1)).drop (k.val - (j.val + 1)) :=
    (List.take_append_drop _ _).symm
  have h7 : (l.drop (j.val + 1)).drop (k.val - (j.val + 1)) = l.drop k.val := by
    rw [List.drop_drop]; congr 1; omega
  have h8 : l.drop k.val = (ω k).val :: l.drop (k.val + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    congr 1
    exact List.getElem_ofFn (by rw [hlen]; exact k.isLt)
  refine ⟨l.take i.val, (l.drop (i.val + 1)).take (j.val - (i.val + 1)),
    (l.drop (j.val + 1)).take (k.val - (j.val + 1)), l.drop (k.val + 1), ?_, ?_, ?_⟩
  · conv_lhs => change l; rw [h1, h2, h3, h4, h5, h6, h7, h8]
    simp [List.append_assoc]
  · intro z hz
    rcases List.mem_iff_getElem.mp hz with ⟨r, hr, rfl⟩
    rw [List.length_take, hlen, Nat.min_eq_left (Nat.le_of_lt i.isLt)] at hr
    refine ⟨⟨r, hr.trans i.isLt⟩, Fin.lt_def.mpr hr, ?_⟩
    rw [List.getElem_take, List.getElem_ofFn]
  · intro r hkr
    have hkr_val : k.val < r.val := hkr
    have hr_lt : r.val - (k.val + 1) < (l.drop (k.val + 1)).length := by
      rw [List.length_drop, hlen]; omega
    have hget : (l.drop (k.val + 1))[r.val - (k.val + 1)]'hr_lt = (ω r).val := by
      rw [List.getElem_drop, List.getElem_ofFn]
      exact congrArg (fun q : Fin n ↦ (ω q).val) (Fin.ext (by dsimp; omega))
    rw [← hget]
    exact List.getElem_mem hr_lt

/-! ### Characterization of `(132, 321)`-sortable permutations -/

/-- If `i` is a left-to-right minimum index of `ω` and `ω i` appears to the left of `ω j` in
`stackSortWith {perm132, perm321} ω`, then `j < i`. -/
theorem ltr_min_output_order {n : ℕ} {ω : Perm (Fin n)} {i j : Fin n}
    (hi : ω.IsLRMin i)
    (hord : (stackSortWith {perm132, perm321} ω).symm (ω i) <
      (stackSortWith {perm132, perm321} ω).symm (ω j)) :
    j < i := by
  by_contra hnot
  have hij_le : i ≤ j := Nat.le_of_not_gt hnot
  rcases eq_or_lt_of_le hij_le with rfl | hij
  · exact lt_irrefl _ hord
  · let l := List.ofFn fun k : Fin n ↦ (ω k).val
    have hnodup : l.Nodup := List.nodup_ofFn.mpr (Fin.val_injective.comp ω.injective)
    obtain ⟨p₀, p₁, heq, hp₀, hp₁⟩ := split_ofFn_one ω i
    have hlr : ∀ z ∈ p₀, (ω i).val < z := by
      intro z hz
      obtain ⟨k, hki, rfl⟩ := hp₀ z hz
      exact (isLRMin_def ω i).mp hi k hki
    have hidx : (List.stackSortWith T132_321 l).idxOf (ω j).val <
        (List.stackSortWith T132_321 l).idxOf (ω i).val := by
      have hnodup' : (p₀ ++ (ω i).val :: p₁).Nodup := heq ▸ hnodup
      have h := idxOf_lt_of_lrMin_split hnodup' hlr (hp₁ j hij)
      rwa [← heq] at h
    have hord' : (List.stackSortWith T132_321 l).idxOf (ω i).val <
        (List.stackSortWith T132_321 l).idxOf (ω j).val := hord
    exact Nat.not_lt_of_gt hidx hord'

/-- Every permutation sortable by the `(132, 321)`-machine avoids `123`. -/
theorem avoids_perm123_of_mem_sort132_321 {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω ∈ pairMachineSortable n perm132 perm321) :
    ω.AvoidsPattern perm123 := by
  rw [avoidsPattern_iff]
  intro h123
  rw [containsPattern_perm123_iff] at h123
  rcases h123 with ⟨i₀, j, k, hi₀j, hjk, hωi₀j, hωjk⟩
  obtain ⟨i, hi_mem, hii₀, hωii₀⟩ := exists_lrMin_le_and_apply_le ω i₀
  have hi : ω.IsLRMin i := (mem_lrMinFinset ω i).mp hi_mem
  have hij : i < j := lt_of_le_of_lt hii₀ hi₀j
  have hωij : ω i < ω j := lt_of_le_of_lt hωii₀ hωi₀j
  let s := stackSortWith {perm132, perm321} ω
  have hs231 : s.AvoidsPattern perm231 := mem_pairMachineSortable_iff.mp hω
  have hji_out : s.symm (ω j) < s.symm (ω i) := by
    rcases lt_trichotomy (s.symm (ω j)) (s.symm (ω i)) with hlt | heq | hgt
    · exact hlt
    · exact absurd (ω.injective (s.symm.injective heq)) hij.ne'
    · exact absurd (ltr_min_output_order hi hgt) (lt_asymm hij)
  have hki_out : s.symm (ω k) < s.symm (ω i) := by
    rcases lt_trichotomy (s.symm (ω k)) (s.symm (ω i)) with hlt | heq | hgt
    · exact hlt
    · exact absurd (ω.injective (s.symm.injective heq)) (hij.trans hjk).ne'
    · exact absurd (ltr_min_output_order hi hgt) (lt_asymm (hij.trans hjk))
  let l := List.ofFn fun r : Fin n ↦ (ω r).val
  have hnodup : l.Nodup := List.nodup_ofFn.mpr (Fin.val_injective.comp ω.injective)
  obtain ⟨p₀, p₁, p₂, p₃, heq, hp₀, _⟩ := split_ofFn_three ω hij hjk
  have hlr : ∀ z ∈ p₀, (ω i).val < z := by
    intro z hz
    obtain ⟨r, hri, rfl⟩ := hp₀ z hz
    exact (isLRMin_def ω i).mp hi r hri
  have hnodup' :
      (p₀ ++ (ω i).val :: p₁ ++ (ω j).val :: p₂ ++ ((ω k).val :: p₃)).Nodup := by
    have hnodup0 : (List.ofFn fun r : Fin n ↦ (ω r).val).Nodup := hnodup
    rw [heq] at hnodup0
    simpa [List.append_assoc] using hnodup0
  obtain ⟨out, mid, bot, hnodup_rem, heq_out⟩ :=
    reach_two_in_stack_of_lrMin (p₀ := p₀) (p₁ := p₁) (p₂ := p₂) (r := (ω k).val :: p₃)
      (u := (ω i).val) (v := (ω j).val) hnodup' hlr (List.cons_ne_nil _ _)
  have hidx_jk : (List.stackSortWith T132_321 l).idxOf (ω j).val <
      (List.stackSortWith T132_321 l).idxOf (ω k).val := by
    have hw : (ω k).val ∈ p₂ ++ ((ω k).val :: p₃) :=
      List.mem_append_right p₂ List.mem_cons_self
    have hinner := idxOf_lt_of_in_stack_before_larger_321 (top := []) (mid := mid) (bot := bot)
      (u := (ω i).val) (v := (ω j).val) (w := (ω k).val)
      hnodup_rem (Fin.lt_def.mp hωij) (Fin.lt_def.mp hωjk) hw
    have heq_l : List.stackSortWith T132_321 l =
        out ++ stackSortWithAux T132_321 (p₂ ++ ((ω k).val :: p₃))
          ((ω j).val :: mid ++ (ω i).val :: bot) := by
      simpa [l, heq, List.append_assoc] using heq_out
    have hnodup_all :
        (out ++ stackSortWithAux T132_321 (p₂ ++ ((ω k).val :: p₃))
          ((ω j).val :: mid ++ (ω i).val :: bot)).Nodup := by
      rw [← heq_l]
      exact hnodup.stackSortWith
    rw [heq_l]
    refine idxOf_lt_of_append_left hnodup_all ?_ ?_ (by simpa using hinner)
    · exact mem_stackSortWithAux.mpr
        (List.mem_append_left _ (List.mem_reverse.mpr List.mem_cons_self))
    · exact mem_stackSortWithAux.mpr (List.mem_append_right _ hw)
  have hjk_out : s.symm (ω j) < s.symm (ω k) := hidx_jk
  apply hs231
  rw [containsPattern_perm231_iff]
  refine ⟨s.symm (ω j), s.symm (ω k), s.symm (ω i), hjk_out, hki_out, ?_, ?_⟩
  · simpa using hωij
  · simpa using hωjk

/-- On `123`-avoiding permutations the `(132, 321)`-machine agrees with the `132`-machine, so the
set of `(132, 321)`-sortable permutations of `Fin n` equals the intersection of the `132`-machine
sortable permutations with the `123`-avoiding permutations. -/
theorem sort132_321_eq_sort132_inter_avoids123 (n : ℕ) :
    pairMachineSortable n perm132 perm321 =
      (Finset.univ.filter fun ω : Perm (Fin n) ↦ westStackSort (stackSortBy perm132 ω) = 1) ∩
        (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern perm123) := by
  ext ω
  simp only [mem_pairMachineSortable, pairMachineSort_def, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hred_of_123 : ω.AvoidsPattern perm123 →
      stackSortWith {perm132, perm321} ω = stackSortBy perm132 ω := by
    intro h123
    ext i
    rw [val_stackSortWith, stackSortBy_def, val_stackSortWith]
    congr 1
    have hlist123 : ListAvoidsPattern perm123 (List.ofFn fun j : Fin n ↦ (ω j).val) :=
      (listAvoidsPattern_ofFn_iff ω perm123).mpr h123
    have herase :
        (({perm132, perm321} : Finset PatternPerm).erase perm321) = {perm132} := by
      ext π
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_right hne, fun h ↦ ⟨h ▸ perm132_ne_perm321, Or.inl h⟩⟩
    rw [stackSortWith_erase_perm321_of_avoids_perm123
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hlist123, herase]
  refine ⟨fun hω ↦ ?_, fun ⟨h132, h123⟩ ↦ ?_⟩
  · have h123 : ω.AvoidsPattern perm123 :=
      avoids_perm123_of_mem_sort132_321 (mem_pairMachineSortable.mpr hω)
    exact ⟨hred_of_123 h123 ▸ hω, h123⟩
  · rwa [hred_of_123 h123]

/-- Every permutation sortable by the `(132, 321)`-machine avoids the bivincular mesh pattern
`132*`. -/
theorem avoids_perm132Star_of_mem_sort132_321 {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω ∈ pairMachineSortable n perm132 perm321) :
    ω.AvoidsMeshPattern perm132Star := by
  rw [avoidsMeshPattern_iff]
  intro h132s
  rw [containsMeshPattern_perm132Star_iff] at h132s
  rcases h132s with ⟨i₀, j, hj, hi₀j, hωi₀k, hadj⟩
  let k : Fin n := ⟨j.val + 1, hj⟩
  have hjk : j < k := Fin.lt_def.mpr (by dsimp [k]; omega)
  have hωkj : ω k < ω j := Fin.lt_def.mpr (by change (ω j).val = (ω k).val + 1 at hadj; omega)
  obtain ⟨i, hi_mem, hii₀, hωii₀⟩ := exists_lrMin_le_and_apply_le ω i₀
  have hi : ω.IsLRMin i := (mem_lrMinFinset ω i).mp hi_mem
  have hij : i < j := lt_of_le_of_lt hii₀ hi₀j
  have hωik : ω i < ω k := lt_of_le_of_lt hωii₀ hωi₀k
  let s := stackSortWith {perm132, perm321} ω
  have hs231 : s.AvoidsPattern perm231 := mem_pairMachineSortable_iff.mp hω
  have hji_out : s.symm (ω j) < s.symm (ω i) := by
    rcases lt_trichotomy (s.symm (ω j)) (s.symm (ω i)) with hlt | heq | hgt
    · exact hlt
    · exact absurd (ω.injective (s.symm.injective heq)) hij.ne'
    · exact absurd (ltr_min_output_order hi hgt) (lt_asymm hij)
  have hki_out : s.symm (ω k) < s.symm (ω i) := by
    rcases lt_trichotomy (s.symm (ω k)) (s.symm (ω i)) with hlt | heq | hgt
    · exact hlt
    · exact absurd (ω.injective (s.symm.injective heq)) (hij.trans hjk).ne'
    · exact absurd (ltr_min_output_order hi hgt) (lt_asymm (hij.trans hjk))
  let l := List.ofFn fun r : Fin n ↦ (ω r).val
  have hnodup : l.Nodup := List.nodup_ofFn.mpr (Fin.val_injective.comp ω.injective)
  have hk_lt_l : k.val < l.length := by rw [List.length_ofFn]; exact k.isLt
  obtain ⟨q₀, q₁, q₂, heq2, hq₀_len, hq₁_len, _⟩ := split_ofFn_two ω hij
  have hq₂ : q₂ = (ω k).val :: l.drop (k.val + 1) := by
    have hlen_prefix : (q₀ ++ (ω i).val :: q₁ ++ [(ω j).val]).length = j.val + 1 := by
      simp [hq₀_len, hq₁_len]; omega
    have hdrop := congrArg (List.drop (j.val + 1)) heq2
    have hrew : q₀ ++ (ω i).val :: q₁ ++ (ω j).val :: q₂ =
        (q₀ ++ (ω i).val :: q₁ ++ [(ω j).val]) ++ q₂ := by simp [List.append_assoc]
    rw [hrew, List.drop_left' hlen_prefix] at hdrop
    have hdrop_k : l.drop (j.val + 1) = (ω k).val :: l.drop (k.val + 1) := by
      rw [show j.val + 1 = k.val from rfl, List.drop_eq_getElem_cons hk_lt_l]
      congr 1
      exact List.getElem_ofFn hk_lt_l
    exact hdrop.symm.trans hdrop_k
  let rem_k := l.drop (k.val + 1)
  have heq_adj : l = (q₀ ++ (ω i).val :: q₁) ++ (ω j).val :: (ω k).val :: rem_k := by
    change (List.ofFn fun r : Fin n ↦ (ω r).val) = _
    rw [heq2, hq₂]
  obtain ⟨out₁, stk₁, hr₁, heq₁⟩ :=
    exists_reachable_head_split T132_321 (ω j).val
      (q₀ ++ (ω i).val :: q₁) ((ω k).val :: rem_k) []
  obtain ⟨out₂, stk₂, hr₂, heq₂⟩ := exists_push_head T132_321 (ω j).val ((ω k).val :: rem_k) stk₁
  have hreach_j :
      StackSortReachable T132_321 (l, []) ((ω k).val :: rem_k, (ω j).val :: stk₂) := by
    rw [heq_adj]
    exact hr₁.trans hr₂
  have hav_j : ∀ π ∈ T132_321, ListAvoidsPattern π ((ω j).val :: stk₂) :=
    stackSortWith_stack_avoids (fun π hπ ↦ by
      simp only [T132_321, Finset.mem_insert, Finset.mem_singleton] at hπ
      rcases hπ with rfl | rfl <;> decide) hreach_j
  have hnodup_j : ((ω j).val :: stk₂).Nodup := by
    have hsub_all := stackSortWith_sublist_of_reachable hreach_j
    exact List.nodup_reverse.mp (List.nodup_append.mp (hnodup.sublist hsub_all)).1
  have hav_k : ∀ π ∈ T132_321, ListAvoidsPattern π ((ω k).val :: (ω j).val :: stk₂) :=
    avoids_T132_321_cons_adj_of_cons hnodup_j hadj hav_j
  have heq_push_k :
      List.stackSortWith T132_321 l =
        (out₁ ++ out₂) ++ stackSortWithAux T132_321 rem_k ((ω k).val :: (ω j).val :: stk₂) := by
    rw [stackSortWith_def, heq_adj, heq₁, heq₂,
      stackSortWithAux_cons_of_push T132_321 (ω k).val rem_k
        ((ω j).val :: stk₂) (Or.inr hav_k),
      List.append_assoc]
  have hnodup_all :
      ((out₁ ++ out₂) ++
        stackSortWithAux T132_321 rem_k ((ω k).val :: (ω j).val :: stk₂)).Nodup := by
    rw [← heq_push_k]
    exact hnodup.stackSortWith
  have hnodup_rem : (((ω k).val :: (ω j).val :: stk₂).reverse ++ rem_k).Nodup := by
    have hperm_rem :
        (stackSortWithAux T132_321 rem_k ((ω k).val :: (ω j).val :: stk₂)).Perm
          (((ω k).val :: (ω j).val :: stk₂).reverse ++ rem_k) :=
      stackSortWithAux_perm T132_321 rem_k ((ω k).val :: (ω j).val :: stk₂)
    exact hperm_rem.nodup_iff.mp (List.nodup_append.mp hnodup_all).2.1
  have hinner :
      (stackSortWithAux T132_321 rem_k ((ω k).val :: (ω j).val :: stk₂)).idxOf (ω k).val <
        (stackSortWithAux T132_321 rem_k ((ω k).val :: (ω j).val :: stk₂)).idxOf (ω j).val :=
    idxOf_lt_of_above_in_stack T132_321 (top := []) (mid := []) hnodup_rem rfl
  have hidx_kj : (List.stackSortWith T132_321 l).idxOf (ω k).val <
      (List.stackSortWith T132_321 l).idxOf (ω j).val := by
    rw [heq_push_k]
    refine idxOf_lt_of_append_left hnodup_all ?_ ?_ hinner
    · exact mem_stackSortWithAux.mpr
        (List.mem_append_left _ (List.mem_reverse.mpr List.mem_cons_self))
    · exact mem_stackSortWithAux.mpr
        (List.mem_append_left _
          (List.mem_reverse.mpr (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hkj_out : s.symm (ω k) < s.symm (ω j) := hidx_kj
  apply hs231
  rw [containsPattern_perm231_iff]
  refine ⟨s.symm (ω k), s.symm (ω j), s.symm (ω i), hkj_out, hji_out, ?_, ?_⟩
  · simpa using hωik
  · simpa using hωkj

/-- If `ω` avoids `123`, `i` is not a left-to-right minimum index of `ω`, and `i < j`, then
`ω j < ω i`. -/
theorem gt_of_not_isLRMin_of_lt {n : ℕ} {ω : Perm (Fin n)} {i j : Fin n}
    (h123 : ω.AvoidsPattern perm123)
    (hi : ¬ ω.IsLRMin i)
    (hij : i < j) :
    ω j < ω i :=
  (isRLMax_def ω i).mp
    ((((avoids123_iff_avoidsPattern_perm123 ω).mpr h123).isLRMin_or_isRLMax i).resolve_left hi)
    j hij

/-- If `ω` avoids `123` and `132*` and `i` is not a left-to-right minimum index of `ω` with
`i.val + 1 < n`, then `ω i` appears to the left of `ω ⟨i.val + 1, hi⟩` in
`stackSortWith {perm132, perm321} ω`. -/
theorem not_ltr_min_adj_output_order {n : ℕ} {ω : Perm (Fin n)} {i : Fin n}
    (h123 : ω.AvoidsPattern perm123)
    (h132s : ω.AvoidsMeshPattern perm132Star)
    (hnot : ¬ ω.IsLRMin i)
    (hi : i.val + 1 < n) :
    (stackSortWith {perm132, perm321} ω).symm (ω i) <
      (stackSortWith {perm132, perm321} ω).symm (ω ⟨i.val + 1, hi⟩) := by
  let ip1 : Fin n := ⟨i.val + 1, hi⟩
  have hip1 : i < ip1 := Fin.lt_def.mpr (by dsimp [ip1]; omega)
  have hωip1_i : ω ip1 < ω i := gt_of_not_isLRMin_of_lt h123 hnot hip1
  have hex_m : ∃ m : Fin n, ω.IsLRMin m ∧ m < i ∧ ω ip1 < ω m ∧ ω m < ω i := by
    by_cases hlr_ip1 : ω.IsLRMin ip1
    · have hnot' : ∃ r : Fin n, r < i ∧ ω r < ω i := by
        rw [isLRMin_def] at hnot
        push Not at hnot
        rcases hnot with ⟨r, hri, hle⟩
        exact ⟨r, hri, lt_of_le_of_ne hle fun heq ↦ hri.ne (ω.injective heq)⟩
      rcases hnot' with ⟨r, hri, hωri⟩
      obtain ⟨m, hm_mem, hmr, hωmr⟩ := exists_lrMin_le_and_apply_le ω r
      have hm : ω.IsLRMin m := (mem_lrMinFinset ω m).mp hm_mem
      have hmi : m < i := lt_of_le_of_lt hmr hri
      exact ⟨m, hm, hmi, (isLRMin_def ω ip1).mp hlr_ip1 m (hmi.trans hip1),
        lt_of_le_of_lt hωmr hωri⟩
    · have hnot_ip1 : ∃ r : Fin n, r < ip1 ∧ ω r < ω ip1 := by
        rw [isLRMin_def] at hlr_ip1
        push Not at hlr_ip1
        rcases hlr_ip1 with ⟨r, hrip1, hle⟩
        exact ⟨r, hrip1, lt_of_le_of_ne hle fun heq ↦ hrip1.ne (ω.injective heq)⟩
      rcases hnot_ip1 with ⟨r, hrip1, hωrip1⟩
      have hri : r < i := by
        have hne : r ≠ i := fun heq ↦ lt_asymm (heq ▸ hωip1_i) hωrip1
        have : r.val < i.val + 1 := hrip1
        exact Fin.lt_def.mpr (by omega)
      obtain ⟨q, hq_mem, hqr, hωqr⟩ := exists_lrMin_le_and_apply_le ω r
      have hq : ω.IsLRMin q := (mem_lrMinFinset ω q).mp hq_mem
      have hqi : q < i := lt_of_le_of_lt hqr hri
      have hωqip1 : ω q < ω ip1 := lt_of_le_of_lt hωqr hωrip1
      have hgap : (ω ip1).val + 1 < (ω i).val := by
        have hle : (ω ip1).val + 1 ≤ (ω i).val := Nat.succ_le_of_lt hωip1_i
        refine lt_of_le_of_ne hle fun heq ↦ h132s ?_
        rw [containsMeshPattern_perm132Star_iff]
        exact ⟨q, i, hi, hqi, hωqip1, heq.symm⟩
      let v : Fin n := ⟨(ω ip1).val + 1, hgap.trans (ω i).isLt⟩
      let m : Fin n := ω.symm v
      have hωm : ω m = v := ω.apply_symm_apply v
      have hωip1_m : ω ip1 < ω m := Fin.lt_def.mpr (by rw [hωm]; dsimp [v]; omega)
      have hωmi : ω m < ω i := Fin.lt_def.mpr (by rw [hωm]; dsimp [v]; exact hgap)
      have hmip1 : m < ip1 := by
        by_contra hnot_lt
        have hip1_le : ip1 ≤ m := Nat.le_of_not_gt hnot_lt
        rcases eq_or_lt_of_le hip1_le with heq | hip1_m
        · exact lt_irrefl _ (heq ▸ hωip1_m)
        · apply h123
          rw [containsPattern_perm123_iff]
          exact ⟨q, ip1, m, hqi.trans hip1, hip1_m, hωqip1, hωip1_m⟩
      have hmi : m < i := by
        have hne : m ≠ i := fun heq ↦ lt_irrefl _ (heq ▸ hωmi)
        have : m.val < i.val + 1 := hmip1
        exact Fin.lt_def.mpr (by omega)
      have hm : ω.IsLRMin m := (isLRMin_def ω m).mpr fun u hum ↦ by
        by_contra hnot_u
        have hωum : ω u < ω m := lt_of_le_of_ne (Nat.le_of_not_gt hnot_u)
          (fun heq ↦ hum.ne (ω.injective heq))
        apply h123
        rw [containsPattern_perm123_iff]
        exact ⟨u, m, i, hum, hmi, hωum, hωmi⟩
      exact ⟨m, hm, hmi, hωip1_m, hωmi⟩
  rcases hex_m with ⟨m, hm, hmi, hωip1_m, hωmi⟩
  let l := List.ofFn fun r : Fin n ↦ (ω r).val
  have hnodup : l.Nodup := List.nodup_ofFn.mpr (Fin.val_injective.comp ω.injective)
  obtain ⟨p₀, p₁, p₂, p₃, heq, hp₀, _⟩ := split_ofFn_three ω hmi hip1
  have hlr : ∀ z ∈ p₀, (ω m).val < z := by
    intro z hz
    obtain ⟨r, hrm, rfl⟩ := hp₀ z hz
    exact (isLRMin_def ω m).mp hm r hrm
  have hnodup' :
      (p₀ ++ (ω m).val :: p₁ ++ (ω i).val :: p₂ ++ ((ω ip1).val :: p₃)).Nodup := by
    have hnodup0 : (List.ofFn fun r : Fin n ↦ (ω r).val).Nodup := hnodup
    rw [heq] at hnodup0
    simpa [List.append_assoc] using hnodup0
  obtain ⟨out, mid, bot, hnodup_rem, heq_out⟩ :=
    reach_two_in_stack_of_lrMin (p₀ := p₀) (p₁ := p₁) (p₂ := p₂) (r := (ω ip1).val :: p₃)
      (u := (ω m).val) (v := (ω i).val) hnodup' hlr (List.cons_ne_nil _ _)
  have hk_mem : (ω ip1).val ∈ p₂ ++ ((ω ip1).val :: p₃) :=
    List.mem_append_right p₂ List.mem_cons_self
  have hinner := idxOf_lt_of_in_stack_before_smaller_132 (top := []) (mid := mid) (bot := bot)
    (m := (ω m).val) (x := (ω i).val) (y := (ω ip1).val) (z := (ω ip1).val)
    (rem₁ := p₂) (rem₂ := p₃)
    hnodup_rem (Fin.lt_def.mp hωip1_m) (Fin.lt_def.mp hωmi) rfl List.mem_cons_self
  have heq_l : List.stackSortWith T132_321 l =
      out ++ stackSortWithAux T132_321 (p₂ ++ ((ω ip1).val :: p₃))
        ((ω i).val :: mid ++ (ω m).val :: bot) := by
    simpa [l, heq, List.append_assoc] using heq_out
  have hnodup_all :
      (out ++ stackSortWithAux T132_321 (p₂ ++ ((ω ip1).val :: p₃))
        ((ω i).val :: mid ++ (ω m).val :: bot)).Nodup := by
    rw [← heq_l]
    exact hnodup.stackSortWith
  have hidx_ik : (List.stackSortWith T132_321 l).idxOf (ω i).val <
      (List.stackSortWith T132_321 l).idxOf (ω ip1).val := by
    rw [heq_l]
    refine idxOf_lt_of_append_left hnodup_all ?_ ?_ (by simpa using hinner)
    · exact mem_stackSortWithAux.mpr
        (List.mem_append_left _ (List.mem_reverse.mpr List.mem_cons_self))
    · exact mem_stackSortWithAux.mpr (List.mem_append_right _ hk_mem)
  exact hidx_ik

/-- Every permutation avoiding `123` and `132*` is sortable by the `(132, 321)`-machine. -/
theorem mem_sort132_321_of_avoids_perm123_perm132Star {n : ℕ} {ω : Perm (Fin n)}
    (h123 : ω.AvoidsPattern perm123)
    (h132s : ω.AvoidsMeshPattern perm132Star) :
    ω ∈ pairMachineSortable n perm132 perm321 := by
  rw [mem_pairMachineSortable_iff, avoidsPattern_iff]
  intro h231
  rw [containsPattern_perm231_iff] at h231
  rcases h231 with ⟨a, b, c, hab, hbc, hca, hab_val⟩
  let s := stackSortWith {perm132, perm321} ω
  let i := ω.symm (s a)
  let j := ω.symm (s b)
  let k := ω.symm (s c)
  have hsi : s a = ω i := (ω.apply_symm_apply (s a)).symm
  have hsj : s b = ω j := (ω.apply_symm_apply (s b)).symm
  have hsk : s c = ω k := (ω.apply_symm_apply (s c)).symm
  have hij_out : s.symm (ω i) < s.symm (ω j) := by simpa [i, j] using hab
  have hjk_out : s.symm (ω j) < s.symm (ω k) := by simpa [j, k] using hbc
  have hik_out : s.symm (ω i) < s.symm (ω k) := hij_out.trans hjk_out
  have hωki : ω k < ω i := by rwa [← hsk, ← hsi]
  have hωij : ω i < ω j := by rwa [← hsi, ← hsj]
  have hωkj : ω k < ω j := hωki.trans hωij
  have houtput_lt_of_not_isLRMin : ∀ {u v : Fin n}, ¬ ω.IsLRMin v → v < u →
      s.symm (ω v) < s.symm (ω u) := by
    suffices h : ∀ (d : ℕ) {u v : Fin n}, u.val - v.val = d → ¬ ω.IsLRMin v → v < u →
        s.symm (ω v) < s.symm (ω u) from
      fun {u v} hv hvu ↦ h (u.val - v.val) rfl hv hvu
    intro d
    induction d with
    | zero =>
      intro u v _ _ hvu
      have : v.val < u.val := hvu
      omega
    | succ d ih =>
      intro u v hd hv hvu
      by_cases hex_lr : ∃ m : Fin n, v < m ∧ m ≤ u ∧ ω.IsLRMin m
      · rcases hex_lr with ⟨m, hvm, hmu, hm⟩
        obtain ⟨w, hw_mem, hwv_le, hωwv_le⟩ := exists_lrMin_le_and_apply_le ω v
        have hw : ω.IsLRMin w := (mem_lrMinFinset ω w).mp hw_mem
        have hwv : w < v := lt_of_le_of_ne hwv_le (fun heq ↦ hv (heq ▸ hw))
        have hωwv : ω w < ω v := lt_of_le_of_ne hωwv_le (fun heq ↦ hwv.ne (ω.injective heq))
        have hωmw : ω m < ω w := (isLRMin_def ω m).mp hm w (hwv.trans hvm)
        let l := List.ofFn fun r : Fin n ↦ (ω r).val
        have hnodup : l.Nodup := List.nodup_ofFn.mpr (Fin.val_injective.comp ω.injective)
        obtain ⟨p₀, p₁, p₂, p₃, heq, hp₀, hp₃⟩ := split_ofFn_three ω hwv hvm
        have hlr_w : ∀ z ∈ p₀, (ω w).val < z := by
          intro z hz
          rcases hp₀ z hz with ⟨r, hrw, rfl⟩
          exact (isLRMin_def ω w).mp hw r hrw
        have hnodup' : (p₀ ++ (ω w).val :: p₁ ++ (ω v).val :: p₂ ++ (ω m).val :: p₃).Nodup := by
          have h0 : (List.ofFn fun r : Fin n ↦ (ω r).val).Nodup := hnodup
          rw [heq] at h0
          exact h0
        obtain ⟨out, mid, bot, hnodup_rem, heq_reach⟩ :=
          reach_two_in_stack_of_lrMin (r := (ω m).val :: p₃) hnodup' hlr_w (List.cons_ne_nil _ _)
        have hu_tail : (ω u).val ∈ (ω m).val :: p₃ := by
          rcases eq_or_lt_of_le hmu with rfl | hmu_lt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hp₃ u hmu_lt)
        have hu_mem : (ω u).val ∈ p₂ ++ (ω m).val :: p₃ :=
          List.mem_append_right _ hu_tail
        have hinner := idxOf_lt_of_in_stack_before_smaller_132 (top := [])
          (rem₁ := p₂) (rem₂ := p₃)
          (by simpa using hnodup_rem) hωmw hωwv rfl hu_tail
        have hnodup_all :
            (out ++ stackSortWithAux T132_321 (p₂ ++ (ω m).val :: p₃)
              ((ω v).val :: mid ++ (ω w).val :: bot)).Nodup := by
          rw [← heq_reach]
          exact hnodup'.stackSortWith
        have hidx_vu : (List.stackSortWith T132_321 l).idxOf (ω v).val <
            (List.stackSortWith T132_321 l).idxOf (ω u).val := by
          rw [show (List.stackSortWith T132_321 l) =
            List.stackSortWith T132_321
              (p₀ ++ (ω w).val :: p₁ ++ (ω v).val :: p₂ ++ (ω m).val :: p₃) from
            congrArg (List.stackSortWith T132_321) heq, heq_reach]
          refine idxOf_lt_of_append_left hnodup_all ?_ ?_ (by simpa using hinner)
          · exact mem_stackSortWithAux.mpr
              (List.mem_append_left _ (List.mem_reverse.mpr List.mem_cons_self))
          · exact mem_stackSortWithAux.mpr (List.mem_append_right _ hu_mem)
        exact hidx_vu
      · have hvu_val : v.val < u.val := hvu
        have hv_succ_lt : v.val + 1 < n := by omega
        let vp1 : Fin n := ⟨v.val + 1, hv_succ_lt⟩
        have hvvp1 : v < vp1 := Fin.lt_def.mpr (by dsimp [vp1]; omega)
        have hadj_out : s.symm (ω v) < s.symm (ω vp1) :=
          not_ltr_min_adj_output_order h123 h132s hv hv_succ_lt
        rcases eq_or_lt_of_le (show vp1 ≤ u from Fin.le_def.mpr (by dsimp [vp1]; omega)) with
          rfl | hvp1u
        · exact hadj_out
        · have hnot_vp1 : ¬ ω.IsLRMin vp1 := fun hlr_vp1 ↦
            hex_lr ⟨vp1, hvvp1, le_of_lt hvp1u, hlr_vp1⟩
          exact hadj_out.trans (ih (by dsimp [vp1]; omega) hnot_vp1 hvp1u)
  have hnon_before_lr : ∀ {u v : Fin n}, ω.IsLRMin u → ¬ ω.IsLRMin v →
      s.symm (ω v) < s.symm (ω u) := by
    intro u v hu hv
    by_cases hvu : v < u
    · exact houtput_lt_of_not_isLRMin hv hvu
    · have huv : u < v := lt_of_le_of_ne (Nat.le_of_not_gt hvu) (fun heq ↦ hv (heq ▸ hu))
      rcases lt_trichotomy (s.symm (ω v)) (s.symm (ω u)) with hlt | heq | hgt
      · exact hlt
      · exact absurd (ω.injective (s.symm.injective heq)) huv.ne'
      · exact absurd (ltr_min_output_order hu hgt) (lt_asymm huv)
  have hlr_dec : ∀ {u v : Fin n}, ω.IsLRMin u → ω.IsLRMin v →
      s.symm (ω u) < s.symm (ω v) → ω u < ω v := by
    intro u v hu _ huv_out
    exact (isLRMin_def ω u).mp hu v (ltr_min_output_order hu huv_out)
  have hnon_dec : ∀ {u v : Fin n}, ¬ ω.IsLRMin u → ¬ ω.IsLRMin v →
      s.symm (ω u) < s.symm (ω v) → ω v < ω u := by
    intro u v hu hv huv_out
    have huv : u < v := by
      by_contra hnot
      have hvu : v < u := lt_of_le_of_ne (Nat.le_of_not_gt hnot)
        (fun heq ↦ huv_out.ne (congrArg (fun x ↦ s.symm (ω x)) heq.symm))
      exact lt_asymm huv_out (houtput_lt_of_not_isLRMin hv hvu)
    exact gt_of_not_isLRMin_of_lt h123 hu huv
  by_cases hi : ω.IsLRMin i
  · have hj : ω.IsLRMin j := by
      by_contra hnj
      exact lt_asymm hij_out (hnon_before_lr hi hnj)
    have hk : ω.IsLRMin k := by
      by_contra hnk
      exact lt_asymm hik_out (hnon_before_lr hi hnk)
    exact lt_asymm hωki ((hlr_dec hi hj hij_out).trans (hlr_dec hj hk hjk_out))
  · by_cases hj : ω.IsLRMin j
    · have hk : ω.IsLRMin k := by
        by_contra hnk
        exact lt_asymm hjk_out (hnon_before_lr hj hnk)
      exact lt_asymm hωkj (hlr_dec hj hk hjk_out)
    · exact lt_asymm hωij (hnon_dec hi hj hij_out)

/-- For every `n : ℕ`, a permutation of `Fin n` is sortable by the `(132, 321)`-machine if and only
if it avoids `123` and `132*`. -/
theorem sort132_321_eq_avoids_perm123_perm132Star (n : ℕ) :
    pairMachineSortable n perm132 perm321 =
      Finset.univ.filter fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern perm123 ∧ ω.AvoidsMeshPattern perm132Star := by
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hω ↦ ⟨avoids_perm123_of_mem_sort132_321 hω,
      avoids_perm132Star_of_mem_sort132_321 hω⟩,
    fun ⟨h123, h132s⟩ ↦ mem_sort132_321_of_avoids_perm123_perm132Star h123 h132s⟩

end Papers.arxiv_2308_09344
