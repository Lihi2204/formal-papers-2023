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

public import PaperLib.Combinatorics.PermutationPattern.StackSorting

/-!
# The `(123, 321)`-Machine: `123`-Avoidance

Formalizes the `123`-avoidance property of `(123, 321)`-sortable permutations from Section 4 of
Bao, Cerbai, Choi, Gan, and Zhang (`arXiv:2308.09344v1`) under standard Lean axioms. Boundary-entry
lemmas continue in `Papers/arxiv-2308.09344/Machine123And321Bounds.lean`, the `0`–`1` swap
invariance in `Papers/arxiv-2308.09344/Machine123And321Swap.lean`, and the enumeration recurrence,
closed-form count, and final equidistribution conjecture in
`Papers/arxiv-2308.09344/Machine123And321Enum.lean`.

## Main declarations

- `Papers.«arxiv-2308.09344».T123_321`: the forbidden pattern pair `{123, 321}`.
- `Papers.«arxiv-2308.09344».stackSortWith_T123_321_eq_perm123`: on `123`-avoiding lists,
  `s_{123, 321}` coincides with `s_{123}`.
- `Papers.«arxiv-2308.09344».avoids_perm123_of_mem_sort123_321`: every `(123, 321)`-sortable
  permutation avoids `123`.
- `Papers.«arxiv-2308.09344».sort123_321_eq_sort123_inter_avoids123`: identity
  `Sort_n(123, 321) = Sort_n(123) ∩ Av_n(123)`.

## Source correspondence

- Proposition 4.1 (`\label{123avoid}`, `paper_single_file.tex` lines 795–802) corresponds to
  `avoids_perm123_of_mem_sort123_321`.
- The Section 4 reduction following Proposition 4.1 (`paper_single_file.tex` lines 804–807)
  corresponds to `sort123_321_eq_sort123_inter_avoids123`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09344

open Equiv.Perm PatternPerm

/-- The forbidden pattern pair `{123, 321}`. -/
abbrev T123_321 : Finset PatternPerm := {perm123, perm321}

theorem mem_T123_321_iff (π : PatternPerm) :
    π ∈ T123_321 ↔ π = perm123 ∨ π = perm321 := by
  simp [T123_321]

theorem stackSortWith_T123_321_eq_perm123 {l : List ℕ}
    (h123 : List.ListAvoidsPattern perm123 l) :
    List.stackSortWith T123_321 l = List.stackSortWith {perm123} l := by
  have herase : T123_321.erase perm321 = {perm123} := by decide
  rw [List.stackSortWith_erase_perm321_of_avoids_perm123 (by decide) h123, herase]

/-! ### List-level pattern and index helpers -/

private theorem sublist_triple_of_append (p₁ p₂ p₃ p₄ : List ℕ) (a b c : ℕ) :
    List.Sublist [a, b, c] (p₁ ++ a :: p₂ ++ b :: p₃ ++ c :: p₄) := by
  simp only [List.append_assoc]
  exact List.sublist_append_of_sublist_right (List.Sublist.cons_cons a
    (List.sublist_append_of_sublist_right (List.Sublist.cons_cons b
      (List.sublist_append_of_sublist_right (List.Sublist.cons_cons c (List.nil_sublist _))))))

private theorem listContainsPattern_of_fin3 {π : PatternPerm} (hsize : π.size = 3)
    {l : List ℕ} {i j k : Fin l.length} (hij : i < j) (hjk : j < k)
    (hiso : ∀ a b : Fin π.size, (π.perm a < π.perm b) ↔
      let f : Fin π.size → Fin l.length :=
        fun r ↦ if r.val = 0 then i else if r.val = 1 then j else k
      l[(f a).val] < l[(f b).val]) :
    List.ListContainsPattern π l := by
  refine ⟨fun r ↦ if r.val = 0 then i else if r.val = 1 then j else k,
    fun a b hab ↦ ?_, fun a b ↦ (hiso a b).symm⟩
  rcases a with ⟨_ | _ | _ | a', ha⟩ <;> rcases b with ⟨_ | _ | _ | b', hb⟩ <;>
    simp_all <;> omega

theorem listContainsPattern_perm123_iff (l : List ℕ) :
    List.ListContainsPattern perm123 l ↔
      ∃ i j k : Fin l.length, i < j ∧ j < k ∧ l[i.val] < l[j.val] ∧ l[j.val] < l[k.val] :=
  ⟨fun ⟨f, hf, hiso⟩ ↦ ⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩,
    hf (by decide), hf (by decide), (hiso _ _).mpr (by decide), (hiso _ _).mpr (by decide)⟩,
    fun ⟨i, j, k, hij, hjk, h1, h2⟩ ↦ listContainsPattern_of_fin3 rfl hij hjk fun a b ↦ by
      fin_cases a <;> fin_cases b
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
      · exact ⟨fun _ ↦ h1, fun _ ↦ by decide⟩
      · exact ⟨fun _ ↦ h1.trans h2, fun _ ↦ by decide⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm h1)⟩
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ by decide⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm (h1.trans h2))⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm h2)⟩
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩⟩

theorem listContainsPattern_perm123_triple {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    List.ListContainsPattern perm123 [a, b, c] :=
  (listContainsPattern_perm123_iff [a, b, c]).mpr
    ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, by simp, by simp, hab, hbc⟩

private theorem listAvoidsPattern_perm123_of_le_two {l : List ℕ} (hl : l.length ≤ 2) :
    List.ListAvoidsPattern perm123 l :=
  List.listAvoidsPattern_of_length_lt (by simp; omega)

theorem listContainsPattern_perm321_iff (l : List ℕ) :
    List.ListContainsPattern perm321 l ↔
      ∃ i j k : Fin l.length, i < j ∧ j < k ∧ l[k.val] < l[j.val] ∧ l[j.val] < l[i.val] :=
  ⟨fun ⟨f, hf, hiso⟩ ↦ ⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩,
    hf (by decide), hf (by decide), (hiso _ _).mpr (by decide), (hiso _ _).mpr (by decide)⟩,
    fun ⟨i, j, k, hij, hjk, h1, h2⟩ ↦ listContainsPattern_of_fin3 rfl hij hjk fun a b ↦ by
      fin_cases a <;> fin_cases b
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm h2)⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm (h1.trans h2))⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ by decide⟩
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm h1)⟩
      · exact ⟨fun _ ↦ h1.trans h2, fun _ ↦ by decide⟩
      · exact ⟨fun _ ↦ h1, fun _ ↦ by decide⟩
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩⟩

theorem listContainsPattern_perm321_triple {a b c : ℕ} (hcb : c < b) (hba : b < a) :
    List.ListContainsPattern perm321 [a, b, c] :=
  (listContainsPattern_perm321_iff [a, b, c]).mpr
    ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, by simp, by simp, hcb, hba⟩

private theorem listAvoidsPattern_perm321_of_le_two {l : List ℕ} (hl : l.length ≤ 2) :
    List.ListAvoidsPattern perm321 l :=
  List.listAvoidsPattern_of_length_lt (by simp; omega)

theorem listAvoidsPattern_T123_321_of_le_two {l : List ℕ} (hl : l.length ≤ 2) :
    ∀ π ∈ T123_321, List.ListAvoidsPattern π l := fun π hπ ↦ by
  rcases (mem_T123_321_iff π).mp hπ with rfl | rfl
  · exact listAvoidsPattern_perm123_of_le_two hl
  · exact listAvoidsPattern_perm321_of_le_two hl

theorem listContainsPattern_perm231_iff (l : List ℕ) :
    List.ListContainsPattern perm231 l ↔
      ∃ i j k : Fin l.length, i < j ∧ j < k ∧ l[k.val] < l[i.val] ∧ l[i.val] < l[j.val] :=
  ⟨fun ⟨f, hf, hiso⟩ ↦ ⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩,
    hf (by decide), hf (by decide), (hiso _ _).mpr (by decide), (hiso _ _).mpr (by decide)⟩,
    fun ⟨i, j, k, hij, hjk, h1, h2⟩ ↦ listContainsPattern_of_fin3 rfl hij hjk fun a b ↦ by
      fin_cases a <;> fin_cases b
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
      · exact ⟨fun _ ↦ h2, fun _ ↦ by decide⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm h1)⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm h2)⟩
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm (h1.trans h2))⟩
      · exact ⟨fun _ ↦ h1, fun _ ↦ by decide⟩
      · exact ⟨fun _ ↦ h1.trans h2, fun _ ↦ by decide⟩
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩⟩

theorem listContainsPattern_perm231_of_idxOf {s : List ℕ} {a b c : ℕ}
    (hb : b ∈ s) (hc : c ∈ s) (ha : a ∈ s) (hab : a < b) (hbc : b < c)
    (hidx_bc : s.idxOf b < s.idxOf c) (hidx_ca : s.idxOf c < s.idxOf a) :
    List.ListContainsPattern perm231 s := by
  refine (listContainsPattern_perm231_iff s).mpr
    ⟨⟨s.idxOf b, List.idxOf_lt_length_iff.mpr hb⟩, ⟨s.idxOf c, List.idxOf_lt_length_iff.mpr hc⟩,
      ⟨s.idxOf a, List.idxOf_lt_length_iff.mpr ha⟩, hidx_bc, hidx_ca, ?_, ?_⟩
  · dsimp only; rw [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha),
      List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)]; exact hab
  · dsimp only; rw [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb),
      List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hc)]; exact hbc

private theorem disjoint_of_nodup_append {l₁ l₂ : List ℕ} (h : (l₁ ++ l₂).Nodup)
    {x : ℕ} (hx₁ : x ∈ l₁) (hx₂ : x ∈ l₂) : False :=
  (List.nodup_append.mp h).2.2 x hx₁ x hx₂ rfl

private theorem mem_append_stackSortWithAux_iff {T : Finset PatternPerm}
    {out rem stk : List ℕ} {x : ℕ} :
    x ∈ out ++ List.stackSortWithAux T rem stk ↔ x ∈ out ∨ x ∈ stk ∨ x ∈ rem := by
  simp only [List.mem_append, List.mem_stackSortWithAux, List.mem_reverse]

private theorem mem_stackSortWithAux_of_mem_stk {T : Finset PatternPerm} {rem stk : List ℕ} {x : ℕ}
    (hx : x ∈ stk) : x ∈ List.stackSortWithAux T rem stk :=
  List.mem_stackSortWithAux.mpr (List.mem_append_left _ (List.mem_reverse.mpr hx))

private theorem mem_stackSortWithAux_of_mem_rem {T : Finset PatternPerm} {rem stk : List ℕ} {x : ℕ}
    (hx : x ∈ rem) : x ∈ List.stackSortWithAux T rem stk :=
  List.mem_stackSortWithAux.mpr (List.mem_append_right _ hx)

private theorem split_at_index {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    ∃ (pref suf : List ℕ) (x : ℕ), pref.length = i ∧ x = l[i] ∧ l = pref ++ x :: suf := by
  refine ⟨l.take i, l.drop (i + 1), l[i], List.length_take_of_le (by omega), rfl, ?_⟩
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons hi]

private theorem exists_min_of_mem {l : List ℕ} {z : ℕ} (hz : z ∈ l) :
    ∃ m ∈ l, m ≤ z ∧ ∀ w ∈ l, m ≤ w := by
  classical
  have hne : l.toFinset.Nonempty := ⟨z, List.mem_toFinset.mpr hz⟩
  exact ⟨l.toFinset.min' hne, List.mem_toFinset.mp (Finset.min'_mem _ hne),
    Finset.min'_le _ z (List.mem_toFinset.mpr hz),
    fun w hw ↦ Finset.min'_le _ w (List.mem_toFinset.mpr hw)⟩

private theorem exists_max_of_mem {l : List ℕ} {z : ℕ} (hz : z ∈ l) :
    ∃ M ∈ l, z ≤ M ∧ ∀ w ∈ l, w ≤ M := by
  classical
  have hne : l.toFinset.Nonempty := ⟨z, List.mem_toFinset.mpr hz⟩
  exact ⟨l.toFinset.max' hne, List.mem_toFinset.mp (Finset.max'_mem _ hne),
    Finset.le_max' _ z (List.mem_toFinset.mpr hz),
    fun w hw ↦ Finset.le_max' _ w (List.mem_toFinset.mpr hw)⟩

/-! ### Stack-sorting decomposition and base-persistence helpers -/

theorem stackSortWithAux_eq_of_reachable {T : Finset PatternPerm}
    {s₁ s₂ : List ℕ × List ℕ} (hr : List.StackSortReachable T s₁ s₂) :
    ∃ out : List ℕ,
      List.stackSortWithAux T s₁.1 s₁.2 = out ++ List.stackSortWithAux T s₂.1 s₂.2 := by
  induction hr with
  | refl _ _ => exact ⟨[], rfl⟩
  | push h => exact ⟨[], List.stackSortWithAux_cons_of_push T _ _ _ h⟩
  | pop h => exact ⟨[_], List.stackSortWithAux_cons_of_pop T _ _ _ _ h⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨out₁, h₁⟩; rcases ih₂ with ⟨out₂, h₂⟩
    exact ⟨out₁ ++ out₂, by rw [h₁, h₂, List.append_assoc]⟩

theorem stackSortReachable_append_rem {T : Finset PatternPerm}
    {s₁ s₂ : List ℕ × List ℕ} (hr : List.StackSortReachable T s₁ s₂) (suf : List ℕ) :
    List.StackSortReachable T (s₁.1 ++ suf, s₁.2) (s₂.1 ++ suf, s₂.2) := by
  induction hr with
  | refl r s => exact List.StackSortReachable.refl (r ++ suf) s
  | push h => exact List.StackSortReachable.push h
  | pop h => exact List.StackSortReachable.pop h
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem exists_reach_split (T : Finset PatternPerm) :
    ∀ {fuel : ℕ} (p₁ p₂ stk : List ℕ), 2 * p₁.length + stk.length ≤ fuel →
      ∃ (out stk' : List ℕ),
        List.StackSortReachable T (p₁ ++ p₂, stk) (p₂, stk') ∧
        List.stackSortWithAux T (p₁ ++ p₂) stk = out ++ List.stackSortWithAux T p₂ stk' ∧
        (out ++ stk'.reverse).Perm (stk.reverse ++ p₁)
  | 0, p₁, p₂, stk, hf => by
    have hp : p₁ = [] := List.eq_nil_of_length_eq_zero (by omega); subst hp
    exact ⟨[], stk, List.StackSortReachable.refl p₂ stk, rfl, List.perm_append_comm⟩
  | fuel + 1, [], p₂, stk, _ =>
    ⟨[], stk, List.StackSortReachable.refl p₂ stk, rfl, List.perm_append_comm⟩
  | fuel + 1, x :: p₁', p₂, stk, hf => by
    by_cases hcond : stk = [] ∨ ∀ π ∈ T, List.ListAvoidsPattern π (x :: stk)
    · rcases exists_reach_split T (fuel := fuel) p₁' p₂ (x :: stk)
        (by simp only [List.length_cons] at hf ⊢; omega) with ⟨out, stk', hr, heq, hperm⟩
      refine ⟨out, stk', (List.StackSortReachable.push hcond).trans hr, ?_, ?_⟩
      · rw [List.cons_append, List.stackSortWithAux_cons_of_push T x (p₁' ++ p₂) stk hcond]
        exact heq
      · simpa [List.reverse_cons, List.append_assoc] using hperm
    · cases stk with
      | nil => exact absurd (Or.inl rfl) hcond
      | cons y stk₁ =>
        have hnot : ¬ ∀ π ∈ T, List.ListAvoidsPattern π (x :: y :: stk₁) := fun h ↦ hcond (Or.inr h)
        rcases exists_reach_split T (fuel := fuel) (x :: p₁') p₂ stk₁
          (by simp only [List.length_cons] at hf ⊢; omega) with ⟨out, stk', hr, heq, hperm⟩
        refine ⟨y :: out, stk', (List.StackSortReachable.pop hnot).trans hr, ?_, ?_⟩
        · rw [List.cons_append, List.stackSortWithAux_cons_of_pop T x y (p₁' ++ p₂) stk₁ hnot,
            ← List.cons_append, heq]; rfl
        · refine (hperm.cons y).trans ?_
          simpa [List.reverse_cons, List.append_assoc] using
            (List.perm_middle (a := y) (l₁ := stk₁.reverse) (l₂ := x :: p₁')).symm

theorem exists_push_step (T : Finset PatternPerm) (x : ℕ) (rem' : List ℕ) :
    ∀ (stk : List ℕ),
      ∃ (popped stk' : List ℕ),
        List.StackSortReachable T (x :: rem', stk) (rem', x :: stk') ∧
        List.stackSortWithAux T (x :: rem') stk =
          popped ++ List.stackSortWithAux T rem' (x :: stk') ∧
        stk = popped ++ stk' ∧
        (stk' = [] ∨ ∀ π ∈ T, List.ListAvoidsPattern π (x :: stk'))
  | [] => ⟨[], [], List.StackSortReachable.push (Or.inl rfl),
      List.stackSortWithAux_cons_of_push T x rem' [] (Or.inl rfl), rfl, Or.inl rfl⟩
  | y :: stk₁ => by
    by_cases hall : ∀ π ∈ T, List.ListAvoidsPattern π (x :: y :: stk₁)
    · exact ⟨[], y :: stk₁, List.StackSortReachable.push (Or.inr hall),
        List.stackSortWithAux_cons_of_push T x rem' (y :: stk₁) (Or.inr hall), rfl, Or.inr hall⟩
    · rcases exists_push_step T x rem' stk₁ with ⟨popped, stk', hr, heq, hstk, hok⟩
      refine ⟨y :: popped, stk', (List.StackSortReachable.pop hall).trans hr, ?_, ?_, hok⟩
      · rw [List.stackSortWithAux_cons_of_pop T x y rem' stk₁ hall, heq]; rfl
      · simp [hstk]

theorem stackSortWithAux_base_cases (T : Finset PatternPerm) (x : ℕ) (bot : List ℕ) :
    ∀ {fuel : ℕ} (rem top : List ℕ), 2 * rem.length + top.length ≤ fuel →
      (∃ out top' : List ℕ,
        List.StackSortReachable T (rem, top ++ x :: bot) ([], top' ++ x :: bot) ∧
        List.stackSortWithAux T rem (top ++ x :: bot) = out ++ top' ++ x :: bot) ∨
      (∃ (out pre rem' : List ℕ) (z : ℕ),
        rem = pre ++ z :: rem' ∧
        List.StackSortReachable T (rem, top ++ x :: bot) (z :: rem', x :: bot) ∧
        List.stackSortWithAux T rem (top ++ x :: bot) =
          out ++ x :: List.stackSortWithAux T (z :: rem') bot ∧
        ¬ ∀ π ∈ T, List.ListAvoidsPattern π (z :: x :: bot))
  | 0, rem, top, hf => by
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (by omega); subst hrem
    exact Or.inl ⟨[], top, List.StackSortReachable.refl [] _, List.stackSortWithAux_nil T _⟩
  | fuel + 1, [], top, _ =>
    Or.inl ⟨[], top, List.StackSortReachable.refl [] _, List.stackSortWithAux_nil T _⟩
  | fuel + 1, w :: rem₁, top, hf => by
    by_cases hcond :
        (top ++ x :: bot) = [] ∨ ∀ π ∈ T, List.ListAvoidsPattern π (w :: top ++ x :: bot)
    · rcases stackSortWithAux_base_cases T x bot (fuel := fuel) rem₁ (w :: top)
        (by simp only [List.length_cons] at hf ⊢; omega) with
        ⟨out, top', hr, heq⟩ | ⟨out, pre, rem', z, hrem_eq, hr, heq, hnot⟩
      · refine Or.inl ⟨out, top', (List.StackSortReachable.push hcond).trans hr, ?_⟩
        rw [List.stackSortWithAux_cons_of_push T w rem₁ (top ++ x :: bot) hcond]; exact heq
      · refine Or.inr ⟨out, w :: pre, rem', z, by simp [hrem_eq],
          (List.StackSortReachable.push hcond).trans hr, ?_, hnot⟩
        rw [List.stackSortWithAux_cons_of_push T w rem₁ (top ++ x :: bot) hcond]; exact heq
    · cases top with
      | nil =>
        have hnot : ¬ ∀ π ∈ T, List.ListAvoidsPattern π (w :: x :: bot) := fun h ↦ hcond (Or.inr h)
        exact Or.inr ⟨[], [], rem₁, w, rfl,
          by simp only [List.nil_append]; exact List.StackSortReachable.refl (w :: rem₁) (x :: bot),
          List.stackSortWithAux_cons_of_pop T w x rem₁ bot hnot, hnot⟩
      | cons y top₁ =>
        have hnot : ¬ ∀ π ∈ T, List.ListAvoidsPattern π (w :: y :: (top₁ ++ x :: bot)) :=
          fun h ↦ hcond (Or.inr h)
        rcases stackSortWithAux_base_cases T x bot (fuel := fuel) (w :: rem₁) top₁
          (by simp only [List.length_cons] at hf ⊢; omega) with
          ⟨out, top', hr, heq⟩ | ⟨out, pre, rem', z, hrem_eq, hr, heq, hnot₂⟩
        · refine Or.inl ⟨y :: out, top', ?_, ?_⟩
          · rw [List.cons_append]
            exact (List.StackSortReachable.pop
              (rem' := rem₁) (stk' := top₁ ++ x :: bot) hnot).trans hr
          · rw [List.cons_append,
              List.stackSortWithAux_cons_of_pop T w y rem₁ (top₁ ++ x :: bot) hnot, heq]; rfl
        · refine Or.inr ⟨y :: out, pre, rem', z, hrem_eq, ?_, ?_, hnot₂⟩
          · rw [List.cons_append]
            exact (List.StackSortReachable.pop
              (rem' := rem₁) (stk' := top₁ ++ x :: bot) hnot).trans hr
          · rw [List.cons_append,
              List.stackSortWithAux_cons_of_pop T w y rem₁ (top₁ ++ x :: bot) hnot, heq]; rfl

theorem stackSortWithAux_bottom_singleton_eq (T : Finset PatternPerm)
    (hsize : ∀ π ∈ T, 3 ≤ π.size) (c : ℕ) (rem top : List ℕ) :
    ∃ out top' : List ℕ,
      List.StackSortReachable T (rem, top ++ [c]) ([], top' ++ [c]) ∧
      List.stackSortWithAux T rem (top ++ [c]) = out ++ top' ++ [c] := by
  rcases stackSortWithAux_base_cases T c [] rem top le_rfl with h | ⟨_, _, _, _, _, _, _, hnot⟩
  · exact h
  · exact absurd (fun π hπ ↦ List.listAvoidsPattern_of_length_lt
      (by have := hsize π hπ; simp; omega)) hnot

theorem stackSortWithAux_bottom_pair_eq (T : Finset PatternPerm)
    (a b : ℕ) (rem top : List ℕ)
    (hok : ∀ w ∈ rem, ∀ π ∈ T, List.ListAvoidsPattern π [w, a, b]) :
    ∃ out top' : List ℕ,
      List.StackSortReachable T (rem, top ++ [a, b]) ([], top' ++ [a, b]) ∧
      List.stackSortWithAux T rem (top ++ [a, b]) = out ++ top' ++ [a, b] := by
  have hcons : ∀ l : List ℕ, l ++ [a, b] = l ++ a :: [b] := fun l ↦ by simp
  rw [hcons top]
  rcases stackSortWithAux_base_cases T a [b] rem top le_rfl with
    ⟨out, top', hr, heq⟩ | ⟨_, _, _, z, hrem_eq, _, _, hnot⟩
  · exact ⟨out, top', by simpa [hcons top'] using hr, by simpa [hcons top'] using heq⟩
  · exact absurd (hok z (by rw [hrem_eq]; simp)) hnot

private theorem idxOf_lt_of_prefix_mem {out rest : List ℕ} {a b : ℕ}
    (hnodup : (out ++ rest).Nodup) (ha : a ∈ out) (hb : b ∈ rest) :
    (out ++ rest).idxOf a < (out ++ rest).idxOf b := by
  have ha_lt : out.idxOf a < out.length := List.idxOf_lt_length_iff.mpr ha
  have hb_not : b ∉ out := fun h ↦ disjoint_of_nodup_append hnodup h hb
  rw [List.idxOf_append_of_notMem hb_not]; rw [List.idxOf_append_of_mem ha]; omega

theorem avoidsPattern_perm231_of_mem_sort123_321 {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (hω : ω ∈ pairMachineSortable n perm123 perm321) :
    List.ListAvoidsPattern perm231
      (List.stackSortWith T123_321 (List.ofFn fun j : Fin n ↦ (ω j).val)) := by
  rw [mem_pairMachineSortable_iff, ← List.listAvoidsPattern_ofFn_iff] at hω
  convert hω using 2
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  rw [List.getElem_ofFn, val_stackSortWith]

private theorem ofFn_nodup {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (List.ofFn fun j : Fin n ↦ (ω j).val).Nodup :=
  List.nodup_ofFn.mpr (Fin.val_injective.comp ω.injective)

/-! ### `123`-avoidance of `(123, 321)`-sortable permutations -/

private theorem stack_below_ltr_min_cases {x : ℕ} {stk' : List ℕ}
    (hnod : (x :: stk').Nodup) (hmin : ∀ y ∈ stk', x < y)
    (hav : stk' = [] ∨ ∀ π ∈ T123_321, List.ListAvoidsPattern π (x :: stk')) :
    stk' = [] ∨ (∃ b, stk' = [b] ∧ x < b) ∨ (∃ b c, stk' = [b, c] ∧ x < c ∧ c < b) := by
  rcases hav with rfl | hall
  · exact Or.inl rfl
  · cases stk' with
    | nil => exact Or.inl rfl
    | cons b stk₁ =>
      cases stk₁ with
      | nil => exact Or.inr (Or.inl ⟨b, rfl, hmin b List.mem_cons_self⟩)
      | cons c stk₂ =>
        have hxb : x < b := hmin b List.mem_cons_self
        have hxc : x < c := hmin c (List.mem_cons_of_mem b List.mem_cons_self)
        have hbc_ne : b ≠ c := fun h ↦
          (List.nodup_cons.mp (List.nodup_cons.mp hnod).2).1 (by simp [h])
        have hcb : c < b := by
          by_contra hle
          exact (hall perm123 (by decide))
            ((listContainsPattern_perm123_triple hxb
              (lt_of_le_of_ne (Nat.le_of_not_gt hle) hbc_ne)).of_sublist
              (sublist_triple_of_append [] [] [] stk₂ x b c))
        cases stk₂ with
        | nil => exact Or.inr (Or.inr ⟨b, c, rfl, hxc, hcb⟩)
        | cons d stk₃ =>
          have hcd_ne : c ≠ d := fun h ↦
            (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnod).2).2).1
              (by simp [h])
          have hdc : d < c := by
            by_contra hle
            exact (hall perm123 (by decide))
              ((listContainsPattern_perm123_triple hxc
                (lt_of_le_of_ne (Nat.le_of_not_gt hle) hcd_ne)).of_sublist
                (sublist_triple_of_append [] [b] [] stk₃ x c d))
          exact absurd
            ((listContainsPattern_perm321_triple hdc hcb).of_sublist
              (sublist_triple_of_append [x] [] [] stk₃ b c d))
            (hall perm321 (by decide))

private theorem pop_ltr_min_trigger_cases {x z : ℕ} {stk' : List ℕ}
    (hcases : stk' = [] ∨ (∃ b, stk' = [b] ∧ x < b) ∨
      (∃ b c, stk' = [b, c] ∧ x < c ∧ c < b))
    (hnot : ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π (z :: x :: stk')) :
    z < x ∨ (∃ b c, stk' = [b, c] ∧ x < c ∧ c < b ∧ b < z) := by
  rcases hcases with rfl | ⟨b, rfl, hxb⟩ | ⟨b, c, rfl, hxc, hcb⟩
  · exact absurd (listAvoidsPattern_T123_321_of_le_two (by simp)) hnot
  · by_cases hzx : z < x
    · exact Or.inl hzx
    · exfalso; apply hnot; intro π hπ
      rcases (mem_T123_321_iff π).mp hπ with rfl | rfl
      · rw [List.listAvoidsPattern_iff, listContainsPattern_perm123_iff]
        rintro ⟨i, j, k, hij, hjk, h1, h2⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2; omega
      · rw [List.listAvoidsPattern_iff, listContainsPattern_perm321_iff]
        rintro ⟨i, j, k, hij, hjk, h1, h2⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2; omega
  · by_cases hzx : z < x
    · exact Or.inl hzx
    · by_cases hbz : b < z
      · exact Or.inr ⟨b, c, rfl, hxc, hcb, hbz⟩
      · exfalso; apply hnot; intro π hπ
        rcases (mem_T123_321_iff π).mp hπ with rfl | rfl
        · rw [List.listAvoidsPattern_iff, listContainsPattern_perm123_iff]
          rintro ⟨i, j, k, hij, hjk, h1, h2⟩
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2 <;> omega
        · rw [List.listAvoidsPattern_iff, listContainsPattern_perm321_iff]
          rintro ⟨i, j, k, hij, hjk, h1, h2⟩
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2 <;> omega

private theorem idxOf_lt_of_nodup_right {p s : List ℕ} (hnod : (p ++ s).Nodup)
    {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hlt : s.idxOf a < s.idxOf b) :
    (p ++ s).idxOf a < (p ++ s).idxOf b := by
  have ha' : a ∉ p := fun h ↦ disjoint_of_nodup_append hnod h ha
  have hb' : b ∉ p := fun h ↦ disjoint_of_nodup_append hnod h hb
  rw [List.idxOf_append_of_notMem ha', List.idxOf_append_of_notMem hb']; omega

private theorem idxOf_lt_of_above_in_stack_right {T : Finset PatternPerm}
    {p rem u₁ u₂ u₃ : List ℕ} {a b : ℕ}
    (hnod : (p ++ List.stackSortWithAux T rem (u₁ ++ a :: u₂ ++ b :: u₃)).Nodup) :
    (p ++ List.stackSortWithAux T rem (u₁ ++ a :: u₂ ++ b :: u₃)).idxOf a <
      (p ++ List.stackSortWithAux T rem (u₁ ++ a :: u₂ ++ b :: u₃)).idxOf b := by
  have hperm := List.stackSortWithAux_perm T rem (u₁ ++ a :: u₂ ++ b :: u₃)
  exact idxOf_lt_of_nodup_right hnod (mem_stackSortWithAux_of_mem_stk (by simp))
    (mem_stackSortWithAux_of_mem_stk (by simp))
    (List.idxOf_lt_of_above_in_stack T (hperm.nodup_iff.mp (List.nodup_append.mp hnod).2.1) rfl)

private theorem mem_tail_of_idxOf_lt_in_stack {p rem u₁ u₂ : List ℕ} {a b : ℕ}
    (hs_nod : (p ++ List.stackSortWithAux T123_321 rem (u₁ ++ a :: u₂)).Nodup)
    (hb_mem : b ∈ u₁ ++ a :: u₂) (hab : a ≠ b)
    (hidx : (p ++ List.stackSortWithAux T123_321 rem (u₁ ++ a :: u₂)).idxOf a <
      (p ++ List.stackSortWithAux T123_321 rem (u₁ ++ a :: u₂)).idxOf b) :
    b ∈ u₂ := by
  by_contra hb_not
  simp only [List.mem_append, List.mem_cons] at hb_mem
  rcases hb_mem with hb_u₁ | rfl | hb_u₂
  · rcases List.append_of_mem hb_u₁ with ⟨w₁, w₂, hw_eq⟩
    have hidx2 := idxOf_lt_of_above_in_stack_right (u₁ := w₁) (u₂ := w₂) (u₃ := u₂)
      (by have h := hs_nod; rw [hw_eq] at h; simpa [List.append_assoc] using h)
    rw [hw_eq] at hidx; simp only [List.append_assoc] at hidx hidx2; omega
  · exact hab rfl
  · exact hb_not hb_u₂

private theorem idxOf_max_lt_of_two_stack_below {b c xM : ℕ} (hcb : c < b) (hbM : b < xM)
    (seg_rem suf top : List ℕ)
    (hnodup : ((top ++ [b, c]).reverse ++ (seg_rem ++ xM :: suf)).Nodup) :
    (List.stackSortWithAux T123_321 (seg_rem ++ xM :: suf) (top ++ [b, c])).idxOf b <
      (List.stackSortWithAux T123_321 (seg_rem ++ xM :: suf) (top ++ [b, c])).idxOf xM ∧
    (List.stackSortWithAux T123_321 (seg_rem ++ xM :: suf) (top ++ [b, c])).idxOf xM <
      (List.stackSortWithAux T123_321 (seg_rem ++ xM :: suf) (top ++ [b, c])).idxOf c := by
  have htot_nodup := hnodup.stackSortWithAux (T := T123_321)
  have htop_eq : top ++ [b, c] = top ++ b :: [c] := by simp
  rw [htop_eq] at hnodup ⊢
  have hcontra : ∀ (p_seg s_suf out_prev tail_prev : List ℕ),
      seg_rem ++ xM :: suf = p_seg ++ xM :: s_suf →
      List.stackSortWithAux T123_321 (p_seg ++ xM :: s_suf) (top ++ b :: [c]) =
        out_prev ++ b :: tail_prev →
      c ∈ tail_prev → xM ∈ out_prev → False := by
    intro p_seg s_suf out_prev tail_prev hrem_s heq_prev hc_tail hxM_prev
    have htot' := hrem_s ▸ htot_nodup
    have hnod_prev : (out_prev ++ b :: tail_prev).Nodup := heq_prev ▸ htot'
    have hnod_s : ((top ++ b :: [c]).reverse ++ (p_seg ++ xM :: s_suf)).Nodup := hrem_s ▸ hnodup
    rcases exists_reach_split T123_321 p_seg (xM :: s_suf) (top ++ b :: [c]) le_rfl with
      ⟨out_s, stk_s, _, heq_s, _⟩
    rcases exists_push_step T123_321 xM s_suf stk_s with ⟨pop_k, stk_k, _, heq_k, _, hok_k⟩
    have heq_two : out_prev ++ b :: tail_prev =
        (out_s ++ pop_k) ++ List.stackSortWithAux T123_321 s_suf (xM :: stk_k) := by
      rw [← heq_prev, heq_s, heq_k, List.append_assoc]
    have hnod_two := heq_two ▸ hnod_prev
    have hidx_xb : (out_prev ++ b :: tail_prev).idxOf xM < (out_prev ++ b :: tail_prev).idxOf b :=
      idxOf_lt_of_prefix_mem hnod_prev hxM_prev List.mem_cons_self
    have h_in_k : ∀ y, y = b ∨ y = c → y ∈ stk_k := by
      intro y hy; by_contra hy_not
      have hm : y ∈ (out_s ++ pop_k) ++ List.stackSortWithAux T123_321 s_suf (xM :: stk_k) := by
        rw [← heq_two]
        rcases hy with hy_eq | hy_eq
        · rw [hy_eq]; exact List.mem_append_right _ List.mem_cons_self
        · rw [hy_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem b hc_tail)
      rw [mem_append_stackSortWithAux_iff, List.mem_cons] at hm
      rcases hm with h1 | (hy_xM | h2) | h3
      · have hidx := idxOf_lt_of_prefix_mem hnod_two h1
          (mem_stackSortWithAux_of_mem_stk List.mem_cons_self)
        rw [← heq_two] at hidx
        rcases hy with hy_eq | hy_eq
        · rw [hy_eq] at hidx; omega
        · rw [hy_eq] at hidx
          have hc_not : c ∉ out_prev := fun h ↦
            disjoint_of_nodup_append hnod_prev h (List.mem_cons_of_mem b hc_tail)
          have hb_not : b ∉ out_prev := fun h ↦
            disjoint_of_nodup_append hnod_prev h List.mem_cons_self
          have hidx_bc : (out_prev ++ b :: tail_prev).idxOf b <
              (out_prev ++ b :: tail_prev).idxOf c := by
            rw [List.idxOf_append_of_notMem hb_not, List.idxOf_append_of_notMem hc_not,
              List.idxOf_cons_self, List.idxOf_cons_ne _ (by omega : b ≠ c)]
            omega
          omega
      · rcases hy with hy_eq | hy_eq <;> rw [hy_eq] at hy_xM <;> omega
      · exact hy_not h2
      · have hnod1 : (c :: (b :: (top.reverse ++ p_seg ++ xM :: s_suf))).Nodup := by
          simpa [List.append_assoc] using hnod_s
        rcases hy with hy_eq | hy_eq
        · rw [hy_eq] at h3
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnod1).2).1 (by simp [h3])
        · rw [hy_eq] at h3
          exact (List.nodup_cons.mp hnod1).1 (by simp [h3])
    have hb_in_k := h_in_k b (Or.inl rfl)
    have hc_in_k := h_in_k c (Or.inr rfl)
    rcases List.append_of_mem hb_in_k with ⟨u₁, u₂, hu_eq⟩
    have hc_u₂ : c ∈ u₂ := by
      have hidx_bc :
          (List.stackSortWithAux T123_321 (p_seg ++ xM :: s_suf) (top ++ b :: [c])).idxOf b <
          (List.stackSortWithAux T123_321 (p_seg ++ xM :: s_suf) (top ++ b :: [c])).idxOf c :=
        List.idxOf_lt_of_above_in_stack T123_321 hnod_s
          (by simp : top ++ b :: [c] = top ++ b :: [] ++ c :: [])
      rw [heq_s, heq_k, ← List.append_assoc, hu_eq] at hidx_bc
      have hnod_bc : ((out_s ++ pop_k) ++
          List.stackSortWithAux T123_321 s_suf ((xM :: u₁) ++ b :: u₂)).Nodup := by
        have h1 := htot'; rw [heq_s, heq_k, ← List.append_assoc, hu_eq] at h1; exact h1
      exact mem_tail_of_idxOf_lt_in_stack hnod_bc
        (List.mem_cons_of_mem xM (by simpa [← hu_eq] using hc_in_k)) (by omega) hidx_bc
    rcases List.append_of_mem hc_u₂ with ⟨w₁, w₂, hw_eq⟩
    rcases hok_k with hnil | hall_k
    · rw [hnil] at hb_in_k; cases hb_in_k
    · exact (hall_k perm321 (by decide))
        ((listContainsPattern_perm321_triple hcb hbM).of_sublist
          (by rw [hu_eq, hw_eq]; simp))
  rcases stackSortWithAux_base_cases T123_321 b [c] (seg_rem ++ xM :: suf) top le_rfl with
    ⟨_, top', hr_never, _⟩ | ⟨out_b, pre_b, rem_b, z, hrem_eq, _, heq_pop, _⟩
  · exfalso
    rcases stackSortWithAux_eq_of_reachable hr_never with ⟨out_never, heq_never⟩
    have heq_prev : List.stackSortWithAux T123_321 (seg_rem ++ xM :: suf) (top ++ b :: [c]) =
        (out_never ++ top') ++ b :: [c] := by
      rw [heq_never, List.stackSortWithAux_nil, List.append_assoc]
    have hxM_prev : xM ∈ out_never ++ top' := by
      have hm : xM ∈ (out_never ++ top') ++ b :: [c] :=
        heq_prev ▸ mem_stackSortWithAux_of_mem_rem (by simp)
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with (h | h) | hxM_b | hxM_c
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h
      · omega
      · rcases hxM_c with h | h <;> [omega; cases h]
    exact hcontra seg_rem suf (out_never ++ top') [c] rfl heq_prev List.mem_cons_self hxM_prev
  · have hz_before_suf : xM ∈ z :: rem_b := by
      by_contra hxM_not
      have hxM_pre : xM ∈ pre_b :=
        (List.mem_append.mp (hrem_eq ▸ by simp : xM ∈ pre_b ++ z :: rem_b)).resolve_right hxM_not
      rcases List.append_of_mem hxM_pre with ⟨p₁, p₂, hp_eq⟩
      have hrem_xM : seg_rem ++ xM :: suf = p₁ ++ xM :: (p₂ ++ z :: rem_b) := by
        rw [hrem_eq, hp_eq, List.append_assoc]; rfl
      have hxM_out_b : xM ∈ out_b := by
        have hm : xM ∈ out_b ++ b :: List.stackSortWithAux T123_321 (z :: rem_b) [c] :=
          heq_pop ▸ mem_stackSortWithAux_of_mem_rem (by simp)
        simp only [List.mem_append, List.mem_cons] at hm
        rcases hm with h | hxM_b | h
        · exact h
        · omega
        · have hm' := List.mem_stackSortWithAux.mp h
          simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hm'
          rcases hm' with hc | hzr
          · omega
          · exact absurd hzr hxM_not
      exact hcontra p₁ (p₂ ++ z :: rem_b) out_b
        (List.stackSortWithAux T123_321 (z :: rem_b) [c]) hrem_xM (hrem_xM ▸ heq_pop)
        (mem_stackSortWithAux_of_mem_stk List.mem_cons_self) hxM_out_b
    rcases stackSortWithAux_bottom_singleton_eq T123_321
      (fun π hπ ↦ by rcases (mem_T123_321_iff π).mp hπ with rfl | rfl <;> decide)
      c (z :: rem_b) [] with ⟨out_c, top_c', _, heq_c⟩
    set top_c := out_c ++ top_c'
    have heq_c' : List.stackSortWithAux T123_321 (z :: rem_b) [c] = top_c ++ [c] := by
      simpa [top_c, List.append_assoc] using heq_c
    have heq_full : List.stackSortWithAux T123_321 (seg_rem ++ xM :: suf) (top ++ b :: [c]) =
        out_b ++ b :: (top_c ++ [c]) := by rw [heq_pop, heq_c']
    have hnod_full : (out_b ++ b :: (top_c ++ [c])).Nodup := heq_full ▸ htot_nodup
    have hxM_top_c : xM ∈ top_c := by
      have hm : xM ∈ top_c ++ [c] := heq_c' ▸ mem_stackSortWithAux_of_mem_rem hz_before_suf
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with h | hxM_c | h <;> [exact h; omega; cases h]
    rw [heq_full]
    have hidx_b_xM := idxOf_lt_of_prefix_mem
      (by simpa [List.append_assoc] using hnod_full : ((out_b ++ [b]) ++ (top_c ++ [c])).Nodup)
      (by simp : b ∈ out_b ++ [b]) (List.mem_append_left [c] hxM_top_c)
    refine ⟨by simpa [List.append_assoc] using hidx_b_xM, ?_⟩
    have hnod_tail : (top_c ++ [c]).Nodup :=
      (List.nodup_cons.mp (List.nodup_append.mp hnod_full).2.1).2
    have hidx := idxOf_lt_of_prefix_mem hnod_tail hxM_top_c List.mem_cons_self
    have hxM_not_out : xM ∉ out_b := fun h ↦
      disjoint_of_nodup_append hnod_full h
        (List.mem_cons_of_mem b (List.mem_append_left [c] hxM_top_c))
    have hc_not_out : c ∉ out_b := fun h ↦
      disjoint_of_nodup_append hnod_full h
        (List.mem_cons_of_mem b (List.mem_append_right top_c List.mem_cons_self))
    rw [List.idxOf_append_of_notMem hxM_not_out, List.idxOf_append_of_notMem hc_not_out,
      List.idxOf_cons_ne _ (by omega : b ≠ xM), List.idxOf_cons_ne _ (by omega : b ≠ c)]
    omega

private theorem idxOf_231_of_base_persists {xi xj xk : ℕ} (hij : xi < xj) (hjk : xj < xk)
    {seg suf₂ stk' top' : List ℕ} (hxj_seg : xj ∈ seg)
    (hnodup : ((xi :: stk').reverse ++ ((seg ++ [xk]) ++ suf₂)).Nodup)
    (hr_never :
      List.StackSortReachable T123_321 (seg ++ [xk], xi :: stk') ([], top' ++ xi :: stk')) :
    (List.stackSortWithAux T123_321 ((seg ++ [xk]) ++ suf₂) (xi :: stk')).idxOf xj <
      (List.stackSortWithAux T123_321 ((seg ++ [xk]) ++ suf₂) (xi :: stk')).idxOf xk ∧
    (List.stackSortWithAux T123_321 ((seg ++ [xk]) ++ suf₂) (xi :: stk')).idxOf xk <
      (List.stackSortWithAux T123_321 ((seg ++ [xk]) ++ suf₂) (xi :: stk')).idxOf xi := by
  have htot_nodup := hnodup.stackSortWithAux (T := T123_321)
  have hseg_eq' : (seg ++ [xk]) ++ suf₂ = seg ++ xk :: suf₂ := by simp [List.append_assoc]
  have hr_lift := stackSortReachable_append_rem hr_never suf₂
  simp only [List.nil_append] at hr_lift
  rcases stackSortWithAux_eq_of_reachable hr_lift with ⟨out_never, heq_never⟩
  simp only at heq_never
  rcases exists_reach_split T123_321 seg (xk :: suf₂) (xi :: stk') le_rfl with
    ⟨out_seg, stk_seg, _, heq_seg_split, hperm_seg⟩
  rcases exists_push_step T123_321 xk suf₂ stk_seg with
    ⟨pop_k, stk_after_k, _, heq_k_push, hstk_seg_eq, hok_k⟩
  have heq_two : out_never ++ List.stackSortWithAux T123_321 suf₂ (top' ++ xi :: stk') =
      (out_seg ++ pop_k) ++ List.stackSortWithAux T123_321 suf₂ (xk :: stk_after_k) := by
    rw [← heq_never]
    simpa [hseg_eq', List.append_assoc] using
      heq_seg_split.trans (congrArg (out_seg ++ ·) heq_k_push)
  have hnod_two := heq_two ▸ (heq_never ▸ htot_nodup)
  have hxi_in_after_k : xi ∈ stk_after_k := by
    by_contra hxi_not
    have hm : xi ∈ (out_seg ++ pop_k) ++
        List.stackSortWithAux T123_321 suf₂ (xk :: stk_after_k) := by
      rw [← heq_two]; exact List.mem_append_right _ (mem_stackSortWithAux_of_mem_stk (by simp))
    rw [mem_append_stackSortWithAux_iff, List.mem_cons] at hm
    rcases hm with h1 | (hxi_xk | h2) | h3
    · have hidx := idxOf_lt_of_prefix_mem hnod_two h1
        (mem_stackSortWithAux_of_mem_stk List.mem_cons_self)
      rw [← heq_two] at hidx
      have hxk_in_left :
          xk ∈ out_never ++ List.stackSortWithAux T123_321 suf₂ (top' ++ xi :: stk') := by
        rw [heq_two]
        exact List.mem_append_right _ (mem_stackSortWithAux_of_mem_stk List.mem_cons_self)
      rcases List.mem_append.mp hxk_in_left with hxk_o | hxk_t
      · have hidx_k := idxOf_lt_of_prefix_mem (heq_never ▸ htot_nodup) hxk_o
          (mem_stackSortWithAux_of_mem_stk (by simp : xi ∈ top' ++ xi :: stk'))
        omega
      · rw [List.mem_stackSortWithAux, List.reverse_append, List.reverse_cons,
          List.mem_append, List.mem_append, List.mem_append, List.mem_reverse,
          List.mem_reverse, List.mem_singleton] at hxk_t
        rcases hxk_t with ((hxk_stk' | hxk_xi) | hxk_top) | hxk_s
        · exact disjoint_of_nodup_append hnodup
            (List.mem_reverse.mpr (List.mem_cons_of_mem xi hxk_stk'))
            (by simp : xk ∈ (seg ++ [xk]) ++ suf₂)
        · omega
        · rcases List.append_of_mem hxk_top with ⟨v₁, v₂, hv_eq⟩
          have hnod_v : (out_never ++
              List.stackSortWithAux T123_321 suf₂ (v₁ ++ xk :: v₂ ++ xi :: stk')).Nodup := by
            have h := heq_never ▸ htot_nodup; rw [hv_eq] at h; simpa [List.append_assoc] using h
          have hidx_t := idxOf_lt_of_above_in_stack_right hnod_v
          have hidx_t' :
              (out_never ++ List.stackSortWithAux T123_321 suf₂ (top' ++ xi :: stk')).idxOf xk <
              (out_never ++ List.stackSortWithAux T123_321 suf₂ (top' ++ xi :: stk')).idxOf xi := by
            rw [hv_eq]; simpa [List.append_assoc] using hidx_t
          omega
        · exact disjoint_of_nodup_append (List.nodup_append.mp hnodup).2.1
            (by simp : xk ∈ seg ++ [xk]) hxk_s
    · omega
    · exact hxi_not h2
    · exact disjoint_of_nodup_append hnodup
        (List.mem_reverse.mpr List.mem_cons_self) (List.mem_append_right _ h3)
  have hxj_not_in_after_k : xj ∉ stk_after_k := by
    intro hxj_in
    rcases List.append_of_mem hxj_in with ⟨b₁, b₂, hb_eq⟩
    have hidx_xj_xi :
        (out_never ++ List.stackSortWithAux T123_321 suf₂ (top' ++ xi :: stk')).idxOf xj <
        (out_never ++ List.stackSortWithAux T123_321 suf₂ (top' ++ xi :: stk')).idxOf xi := by
      have hm_xj : xj ∈ out_never ++ List.stackSortWithAux T123_321 suf₂ (top' ++ xi :: stk') := by
        rw [← heq_never]
        exact mem_stackSortWithAux_of_mem_rem
          (List.mem_append_left suf₂ (List.mem_append_left [xk] hxj_seg))
      rcases List.mem_append.mp hm_xj with hxj_o | hxj_t
      · exact idxOf_lt_of_prefix_mem (heq_never ▸ htot_nodup) hxj_o
          (mem_stackSortWithAux_of_mem_stk (by simp : xi ∈ top' ++ xi :: stk'))
      · rw [List.mem_stackSortWithAux, List.reverse_append, List.reverse_cons,
          List.mem_append, List.mem_append, List.mem_append, List.mem_reverse,
          List.mem_reverse, List.mem_singleton] at hxj_t
        rcases hxj_t with ((hxj_stk' | hxj_xi) | hxj_top) | hxj_s
        · exact False.elim (disjoint_of_nodup_append hnodup
            (List.mem_reverse.mpr (List.mem_cons_of_mem xi hxj_stk'))
            (List.mem_append_left suf₂ (List.mem_append_left [xk] hxj_seg)))
        · omega
        · rcases List.append_of_mem hxj_top with ⟨v₁, v₂, hv_eq⟩
          have hnod_v : (out_never ++
              List.stackSortWithAux T123_321 suf₂ (v₁ ++ xj :: v₂ ++ xi :: stk')).Nodup := by
            have h := heq_never ▸ htot_nodup; rw [hv_eq] at h; simpa [List.append_assoc] using h
          have hidx_t := idxOf_lt_of_above_in_stack_right hnod_v
          rw [hv_eq]; simpa [List.append_assoc] using hidx_t
        · exact False.elim (disjoint_of_nodup_append (List.nodup_append.mp hnodup).2.1
            (List.mem_append_left [xk] hxj_seg) hxj_s)
    have hxi_b₂ : xi ∈ b₂ := by
      rw [heq_two, hb_eq] at hidx_xj_xi
      have hnod_bc : ((out_seg ++ pop_k) ++
          List.stackSortWithAux T123_321 suf₂ ((xk :: b₁) ++ xj :: b₂)).Nodup := by
        have h1 := hnod_two; rw [hb_eq] at h1; simpa [List.append_assoc] using h1
      exact mem_tail_of_idxOf_lt_in_stack hnod_bc
        (List.mem_cons_of_mem xk (show xi ∈ b₁ ++ xj :: b₂ by rwa [← hb_eq])) (by omega)
        (by simpa [List.append_assoc] using hidx_xj_xi)
    rcases List.append_of_mem hxi_b₂ with ⟨c₁, c₂, hc_eq⟩
    rcases hok_k with hnil | hall_k
    · rw [hnil] at hxi_in_after_k; cases hxi_in_after_k
    · exact (hall_k perm321 (by decide))
        ((listContainsPattern_perm321_triple hij hjk).of_sublist
          (by rw [hb_eq, hc_eq]; simp))
  have hxj_in_pop : xj ∈ out_seg ++ pop_k := by
    have hmem_p := hperm_seg.mem_iff.mpr (List.mem_append_right _ hxj_seg)
    rw [hstk_seg_eq, List.reverse_append] at hmem_p
    simp only [List.mem_append, List.mem_reverse] at hmem_p ⊢
    rcases hmem_p with h1 | (h2 | h3)
    · exact Or.inl h1
    · exact absurd h2 hxj_not_in_after_k
    · exact Or.inr h3
  have hs_eq : List.stackSortWithAux T123_321 ((seg ++ [xk]) ++ suf₂) (xi :: stk') =
      (out_seg ++ pop_k) ++ List.stackSortWithAux T123_321 suf₂ (xk :: stk_after_k) := by
    simpa [hseg_eq', List.append_assoc] using
      heq_seg_split.trans (congrArg (out_seg ++ ·) heq_k_push)
  rw [hs_eq]
  refine ⟨idxOf_lt_of_prefix_mem (hs_eq ▸ htot_nodup) hxj_in_pop
    (mem_stackSortWithAux_of_mem_stk List.mem_cons_self), ?_⟩
  rcases List.append_of_mem hxi_in_after_k with ⟨a₁, a₂, ha_eq⟩
  have h := idxOf_lt_of_above_in_stack_right (u₁ := []) (u₂ := a₁) (u₃ := a₂)
    (by have h1 := hs_eq ▸ htot_nodup; rw [ha_eq] at h1; exact h1)
  simpa [ha_eq, List.nil_append] using h

private theorem idxOf_231_of_out_and_base_persists {m xk : ℕ}
    {seg₂ suf₂ stk_m top_m : List ℕ}
    (hnodup : ((m :: stk_m).reverse ++ ((seg₂ ++ [xk]) ++ suf₂)).Nodup)
    (hr_never :
      List.StackSortReachable T123_321 (seg₂ ++ [xk], m :: stk_m) ([], top_m ++ m :: stk_m)) :
    (List.stackSortWithAux T123_321 ((seg₂ ++ [xk]) ++ suf₂) (m :: stk_m)).idxOf xk <
      (List.stackSortWithAux T123_321 ((seg₂ ++ [xk]) ++ suf₂) (m :: stk_m)).idxOf m := by
  have htot_nodup := hnodup.stackSortWithAux (T := T123_321)
  have hr_lift := stackSortReachable_append_rem hr_never suf₂
  simp only [List.nil_append] at hr_lift
  rcases stackSortWithAux_eq_of_reachable hr_lift with ⟨out_never, heq_never⟩
  simp only at heq_never
  rw [heq_never]
  have hm : xk ∈ out_never ++ List.stackSortWithAux T123_321 suf₂ (top_m ++ m :: stk_m) :=
    heq_never ▸ mem_stackSortWithAux_of_mem_rem (by simp)
  rcases List.mem_append.mp hm with h1 | h2
  · exact idxOf_lt_of_prefix_mem (heq_never ▸ htot_nodup) h1
      (mem_stackSortWithAux_of_mem_stk (by simp))
  · rw [List.mem_stackSortWithAux, List.reverse_append, List.reverse_cons,
      List.mem_append, List.mem_append, List.mem_append, List.mem_reverse,
      List.mem_reverse, List.mem_singleton] at h2
    rcases h2 with ((hxk_stk | hxk_m) | hxk_top) | hxk_suf
    · exact False.elim (disjoint_of_nodup_append hnodup
        (List.mem_reverse.mpr (List.mem_cons_of_mem m hxk_stk)) (by simp))
    · subst hxk_m
      exact False.elim (disjoint_of_nodup_append hnodup
        (List.mem_reverse.mpr List.mem_cons_self) (by simp))
    · rcases List.append_of_mem hxk_top with ⟨v₁, v₂, hv_eq⟩
      have hnod_v : (out_never ++
          List.stackSortWithAux T123_321 suf₂ (v₁ ++ xk :: v₂ ++ m :: stk_m)).Nodup := by
        have h := heq_never ▸ htot_nodup; rw [hv_eq] at h; simpa [List.append_assoc] using h
      have h := idxOf_lt_of_above_in_stack_right hnod_v
      rw [hv_eq]; simpa [List.append_assoc] using h
    · exact False.elim (disjoint_of_nodup_append (List.nodup_append.mp hnodup).2.1
        (by simp) hxk_suf)

private theorem getElem_append_cons_right (a b : List ℕ) (x : ℕ) :
    (a ++ x :: b)[a.length]'(by simp) = x := by
  rw [List.getElem_append_right (le_refl _)]; simp

private theorem not_avoids231_of_two_stack_below {l p seg_rem suf top : List ℕ}
    {b c xM : ℕ} (hcb : c < b) (hbM : b < xM)
    (hs_eq : List.stackSortWith T123_321 l =
      p ++ List.stackSortWithAux T123_321 (seg_rem ++ xM :: suf) (top ++ [b, c]))
    (hnod_rem : ((top ++ [b, c]).reverse ++ (seg_rem ++ xM :: suf)).Nodup)
    (hnod_s : (List.stackSortWith T123_321 l).Nodup)
    (hs : List.ListAvoidsPattern perm231 (List.stackSortWith T123_321 l)) : False := by
  have hidx_bcM := idxOf_max_lt_of_two_stack_below hcb hbM seg_rem suf top hnod_rem
  have hnod_bc := hs_eq ▸ hnod_s
  refine hs (listContainsPattern_perm231_of_idxOf ?_ ?_ ?_ hcb hbM ?_ ?_)
  · rw [hs_eq]; exact List.mem_append_right _
      (mem_stackSortWithAux_of_mem_stk (by simp : b ∈ top ++ [b, c]))
  · rw [hs_eq]; exact List.mem_append_right _
      (mem_stackSortWithAux_of_mem_rem (by simp : xM ∈ seg_rem ++ xM :: suf))
  · rw [hs_eq]; exact List.mem_append_right _
      (mem_stackSortWithAux_of_mem_stk (by simp : c ∈ top ++ [b, c]))
  · rw [hs_eq]; exact idxOf_lt_of_nodup_right hnod_bc
      (mem_stackSortWithAux_of_mem_stk (by simp : b ∈ top ++ [b, c]))
      (mem_stackSortWithAux_of_mem_rem (by simp : xM ∈ seg_rem ++ xM :: suf)) hidx_bcM.1
  · rw [hs_eq]; exact idxOf_lt_of_nodup_right hnod_bc
      (mem_stackSortWithAux_of_mem_rem (by simp : xM ∈ seg_rem ++ xM :: suf))
      (mem_stackSortWithAux_of_mem_stk (by simp : c ∈ top ++ [b, c])) hidx_bcM.2

private theorem exists_ltr_min_push_state {pref rem : List ℕ} {x : ℕ}
    (hl : (pref ++ x :: rem).Nodup) (hltr : ∀ y ∈ pref, x < y) :
    ∃ out stk' : List ℕ,
      List.stackSortWith T123_321 (pref ++ x :: rem) =
        out ++ List.stackSortWithAux T123_321 rem (x :: stk') ∧
      (∀ y ∈ stk', x < y) ∧
      ((x :: stk').reverse ++ rem).Nodup ∧
      (stk' = [] ∨ ∀ π ∈ T123_321, List.ListAvoidsPattern π (x :: stk')) := by
  rcases exists_reach_split T123_321 pref (x :: rem) [] le_rfl with ⟨out₀, stk₀, _, heq₀, hperm₀⟩
  rcases exists_push_step T123_321 x rem stk₀ with ⟨pop₀, stk', _, heq₁, hstk₀, hok'⟩
  have hperm_pref : (stk'.reverse ++ pop₀.reverse ++ out₀).Perm pref := by
    have h2 : (stk₀.reverse ++ out₀).Perm pref := by
      simpa using List.perm_append_comm.trans hperm₀
    rwa [hstk₀, List.reverse_append] at h2
  refine ⟨out₀ ++ pop₀, stk', ?_, fun y hy ↦ ?_, ?_, hok'⟩
  · rw [List.stackSortWith_def, heq₀, heq₁, List.append_assoc]
  · exact hltr y (hperm_pref.mem_iff.mp (by simp [hy]))
  · have hnod_perm : (stk'.reverse ++ pop₀.reverse ++ out₀).Nodup :=
      hperm_pref.nodup_iff.mpr (List.nodup_append.mp hl).1
    rw [List.reverse_cons, List.append_assoc, List.nodup_append]
    refine ⟨(List.nodup_append.mp (List.nodup_append.mp hnod_perm).1).1,
      (List.nodup_append.mp hl).2.1, fun z hz₁ w hw₂ hzw ↦ ?_⟩
    subst hzw
    exact disjoint_of_nodup_append hl
      (hperm_pref.mem_iff.mp (List.mem_append_left _ (List.mem_append_left _ hz₁))) hw₂

private theorem not_avoids231_of_base_persists {l out stk' top' seg suf₂ : List ℕ}
    {xi xj xk : ℕ} (hij : xi < xj) (hjk : xj < xk) (hxj_seg : xj ∈ seg)
    (hs_eq : List.stackSortWith T123_321 l =
      out ++ List.stackSortWithAux T123_321 ((seg ++ [xk]) ++ suf₂) (xi :: stk'))
    (hnod_rem : ((xi :: stk').reverse ++ ((seg ++ [xk]) ++ suf₂)).Nodup)
    (hnod_s : (List.stackSortWith T123_321 l).Nodup)
    (hr_never :
      List.StackSortReachable T123_321 (seg ++ [xk], xi :: stk') ([], top' ++ xi :: stk'))
    (hs : List.ListAvoidsPattern perm231 (List.stackSortWith T123_321 l)) : False := by
  have hidx_t := idxOf_231_of_base_persists hij hjk hxj_seg hnod_rem hr_never
  have hnod_r := hs_eq ▸ hnod_s
  refine hs (listContainsPattern_perm231_of_idxOf ?_ ?_ ?_ hij hjk ?_ ?_)
  · rw [hs_eq]; exact List.mem_append_right _ (mem_stackSortWithAux_of_mem_rem (by simp [hxj_seg]))
  · rw [hs_eq]; exact List.mem_append_right _ (mem_stackSortWithAux_of_mem_rem (by simp))
  · rw [hs_eq]; exact List.mem_append_right _ (mem_stackSortWithAux_of_mem_stk List.mem_cons_self)
  · rw [hs_eq]; exact idxOf_lt_of_nodup_right hnod_r
      (mem_stackSortWithAux_of_mem_rem (by simp [hxj_seg]))
      (mem_stackSortWithAux_of_mem_rem (by simp)) hidx_t.1
  · rw [hs_eq]; exact idxOf_lt_of_nodup_right hnod_r
      (mem_stackSortWithAux_of_mem_rem (by simp))
      (mem_stackSortWithAux_of_mem_stk List.mem_cons_self) hidx_t.2

private theorem listAvoidsPattern_perm123_of_stackSort_avoids_perm231 {l : List ℕ}
    (hl : l.Nodup) (hs : List.ListAvoidsPattern perm231 (List.stackSortWith T123_321 l)) :
    List.ListAvoidsPattern perm123 l := by
  classical
  rw [List.listAvoidsPattern_iff, listContainsPattern_perm123_iff]
  rintro ⟨i₀, j₀, k₀, hij₀, hjk₀, h1₀, h2₀⟩
  let P : ℕ → Prop := fun p ↦ ∃ (hp : p < l.length) (j k : Fin l.length),
    ⟨p, hp⟩ < j ∧ j < k ∧ l[p] < l[j.val] ∧ l[j.val] < l[k.val]
  have hex : ∃ p, P p := ⟨i₀.val, i₀.isLt, j₀, k₀, hij₀, hjk₀, h1₀, h2₀⟩
  set i := Nat.find hex
  obtain ⟨hi_raw, j, k, hij_raw, hjk, h1, h2⟩ := Nat.find_spec hex
  have hi : i < l.length := hi_raw
  have hij : ⟨i, hi⟩ < j := hij_raw
  have hltr : ∀ (i' : ℕ) (hi' : i' < i), l[i] < l[i']'(lt_trans hi' hi) := fun i' hi' ↦ by
    by_contra hle
    have hlt := lt_of_le_of_ne (Nat.le_of_not_gt hle) fun heq ↦ by
      have := (List.Nodup.getElem_inj_iff hl).mp heq; omega
    exact Nat.find_min hex (show i' < Nat.find hex from hi')
      ⟨lt_trans hi' hi, j, k, lt_trans (Fin.mk_lt_mk.mpr hi') hij, hjk, hlt.trans h1, h2⟩
  rcases split_at_index hi with ⟨pref, rem_after_i, xi, hlen_pref, hxi_eq, hl_split₁⟩
  have hlen_after_i : rem_after_i.length = l.length - (i + 1) := by
    have := congrArg List.length hl_split₁; simp [hlen_pref] at this; omega
  have hij_val : i < j.val := hij
  rcases split_at_index
    (show j.val - (i + 1) < rem_after_i.length by rw [hlen_after_i]; omega) with
    ⟨mid, rem_after_j, xj, hlen_mid, _, hl_split₂⟩
  have hlen_after_j : rem_after_j.length = l.length - (j.val + 1) := by
    have := congrArg List.length hl_split₂; simp [hlen_mid, hlen_after_i] at this; omega
  have hjk_val : j.val < k.val := hjk
  rcases split_at_index
    (show k.val - (j.val + 1) < rem_after_j.length by rw [hlen_after_j]; omega) with
    ⟨suf₁, suf₂, xk, hlen_suf₁, _, hl_split₃⟩
  have hxj_val : xj = l[j.val] := by
    have hl_j : l = (pref ++ xi :: mid) ++ xj :: rem_after_j := by
      rw [hl_split₁, hl_split₂]; simp [List.append_assoc]
    have hidx : (pref ++ xi :: mid).length = j.val := by simp [hlen_pref, hlen_mid]; omega
    have h2' : ((pref ++ xi :: mid) ++ xj :: rem_after_j)[j.val]'(by
        rw [← hl_j]; exact j.isLt) = xj := by
      simp only [← hidx, getElem_append_cons_right]
    simpa [hl_j] using h2'.symm
  have hxk_val : xk = l[k.val] := by
    have hl_k : l = (pref ++ xi :: mid ++ xj :: suf₁) ++ xk :: suf₂ := by
      rw [hl_split₁, hl_split₂, hl_split₃]; simp [List.append_assoc]
    have hidx : (pref ++ xi :: mid ++ xj :: suf₁).length = k.val := by
      simp [hlen_pref, hlen_mid, hlen_suf₁]; omega
    have h2' : ((pref ++ xi :: mid ++ xj :: suf₁) ++ xk :: suf₂)[k.val]'(by
        rw [← hl_k]; exact k.isLt) = xk := by
      simp only [← hidx, getElem_append_cons_right]
    simpa [hl_k] using h2'.symm
  have hxi_xj : xi < xj := hxi_eq ▸ hxj_val ▸ h1
  have hxj_xk : xj < xk := hxj_val ▸ hxk_val ▸ h2
  let seg := mid ++ xj :: suf₁
  have hl_full : l = pref ++ xi :: ((seg ++ [xk]) ++ suf₂) := by
    rw [hl_split₁, hl_split₂, hl_split₃]; simp [seg, List.append_assoc]
  have hnodup_full : (pref ++ xi :: ((seg ++ [xk]) ++ suf₂)).Nodup := hl_full ▸ hl
  have hpref_ltr : ∀ y ∈ pref, xi < y := fun y hy ↦ by
    rcases List.getElem_of_mem hy with ⟨r, hr, rfl⟩
    have hget : l[r]'(by omega) = pref[r] := by
      simpa [hl_full] using (List.getElem_append_left hr :
        (pref ++ xi :: ((seg ++ [xk]) ++ suf₂))[r]'(by simp; omega) = pref[r])
    rw [← hget, hxi_eq]; exact hltr r (by omega)
  rcases exists_ltr_min_push_state hnodup_full hpref_ltr with
    ⟨out_i, stk', hs_eq₁, hmin_stk', hnodup_rem₁, hok'⟩
  rw [← hl_full] at hs_eq₁
  have hs_nodup : (List.stackSortWith T123_321 l).Nodup := hl.stackSortWith
  have hnod_xi_stk' : (xi :: stk').Nodup :=
    List.nodup_reverse.mp (List.nodup_append.mp hnodup_rem₁).1
  rcases stackSortWithAux_base_cases T123_321 xi stk' (seg ++ [xk]) [] le_rfl with
    ⟨_, top', hr_never, _⟩ | ⟨out₁, pre₁, rem', z, hrem₁_eq, hr_pop, _, hnot_pop⟩
  · exact not_avoids231_of_base_persists hxi_xj hxj_xk (by simp [seg])
      hs_eq₁ hnodup_rem₁ hs_nodup hr_never hs
  · rcases pop_ltr_min_trigger_cases (stack_below_ltr_min_cases hnod_xi_stk' hmin_stk' hok')
      hnot_pop with hz_lt | ⟨b, c, rfl, hxc, hcb, hbz⟩
    · have hz_in_seg : z ∈ seg := by
        have hm : z ∈ seg ++ [xk] := hrem₁_eq ▸ by simp
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with h | h <;> [exact h; omega]
      rcases exists_min_of_mem hz_in_seg with ⟨m, hm_seg, hm_le_z, hm_min⟩
      have hm_lt_xi : m < xi := hm_le_z.trans_lt hz_lt
      rcases List.append_of_mem hm_seg with ⟨seg₁, seg₂, hseg_eq⟩
      have hl_m : l = (pref ++ xi :: seg₁) ++ m :: ((seg₂ ++ [xk]) ++ suf₂) := by
        rw [hl_full, hseg_eq]; simp [List.append_assoc]
      have hnod_lm : ((pref ++ xi :: seg₁) ++ m :: ((seg₂ ++ [xk]) ++ suf₂)).Nodup := hl_m ▸ hl
      have hm_ltr : ∀ y ∈ pref ++ xi :: seg₁, m < y := fun y hy ↦ by
        simp only [List.mem_append, List.mem_cons] at hy
        rcases hy with hp | rfl | hs₁
        · exact hm_lt_xi.trans (hpref_ltr y hp)
        · exact hm_lt_xi
        · have h1 := hnodup_full; simp only [List.append_assoc] at h1
          have hnod_seg : (seg₁ ++ m :: seg₂).Nodup := by
            rw [← hseg_eq]; exact (List.nodup_append.mp
              (List.nodup_cons.mp (List.nodup_append.mp h1).2.1).2).1
          have hy_ne_m : y ≠ m := fun h ↦ by
            subst h; exact disjoint_of_nodup_append hnod_seg hs₁ List.mem_cons_self
          exact lt_of_le_of_ne (hm_min y (by rw [hseg_eq]; simp [hs₁])) hy_ne_m.symm
      rcases exists_ltr_min_push_state hnod_lm hm_ltr with
        ⟨out_m, stk_m, hs_eq_m, hm_min_stk, hnod_m, hok_m⟩
      rw [← hl_m] at hs_eq_m
      have hxi_in_out_m : xi ∈ out_m := by
        by_contra hxi_not_out
        have hxi_in_r :
            xi ∈ List.stackSortWithAux T123_321 ((seg₂ ++ [xk]) ++ suf₂) (m :: stk_m) :=
          (List.mem_append.mp (hs_eq_m ▸ List.mem_stackSortWith.mpr
            (by rw [hl_full]; simp))).resolve_left hxi_not_out
        have hm_in_z_rem : m ∈ z :: rem' := by
          by_contra hm_not_zr
          have hb_in_stk' : ∃ b, b ∈ stk' ∧ xi < b := by
            rcases stack_below_ltr_min_cases hnod_xi_stk' hmin_stk' hok' with
              rfl | ⟨b, rfl, hxb⟩ | ⟨b, c, rfl, _, hcb⟩
            · exact absurd (listAvoidsPattern_T123_321_of_le_two (by simp)) hnot_pop
            · exact ⟨b, List.mem_cons_self, hxb⟩
            · exact ⟨b, List.mem_cons_self, by omega⟩
          rcases hb_in_stk' with ⟨b, hb_mem', hxb⟩
          have hb_pre : b ∈ pref := by
            have hperm_all := (List.Perm.append_left out_i
              (List.stackSortWithAux_perm T123_321 ((seg ++ [xk]) ++ suf₂) (xi :: stk'))).symm.trans
              (by have h := hs_eq₁ ▸ List.stackSortWith_perm T123_321 l; exact h)
            rw [hl_full] at hperm_all
            have hm_full := hperm_all.mem_iff.mp
              (List.mem_append_right out_i (by simp [hb_mem'] :
                b ∈ (xi :: stk').reverse ++ ((seg ++ [xk]) ++ suf₂)))
            simp only [List.mem_append, List.mem_cons] at hm_full
            rcases hm_full with hp | hb_xi | hrest
            · exact hp
            · omega
            · have hnod_r' := hnodup_rem₁
              simp only [List.append_assoc] at hnod_r'
              have hb_rhs : b ∈ seg ++ ([xk] ++ suf₂) := by
                rcases hrest with (h | h | h) | h
                · exact List.mem_append_left _ h
                · subst h; exact List.mem_append_right seg List.mem_cons_self
                · cases h
                · exact List.mem_append_right seg (List.mem_cons_of_mem xk h)
              exact False.elim (disjoint_of_nodup_append hnod_r'
                (List.mem_reverse.mpr (List.mem_cons_of_mem xi hb_mem')) hb_rhs)
          have hidx_xi_b : (List.stackSortWith T123_321 l).idxOf xi <
              (List.stackSortWith T123_321 l).idxOf b := by
            rcases List.append_of_mem hb_mem' with ⟨v₁, v₂, hv_eq⟩
            have hnod_v : (out_i ++ List.stackSortWithAux T123_321
                ((seg ++ [xk]) ++ suf₂) ([] ++ xi :: v₁ ++ b :: v₂)).Nodup := by
              have h := hs_eq₁ ▸ hs_nodup; rw [hv_eq] at h; exact h
            have h := idxOf_lt_of_above_in_stack_right hnod_v
            rw [hs_eq₁, hv_eq]
            simpa [List.nil_append, List.singleton_append] using h
          have hxi_stk_m : xi ∈ stk_m := by
            have hm_r := List.mem_stackSortWithAux.mp hxi_in_r
            rw [List.mem_append, List.reverse_cons, List.mem_append, List.mem_reverse,
              List.mem_singleton] at hm_r
            rcases hm_r with (h1 | hxi_m) | h2
            · exact h1
            · omega
            · exact absurd h2 fun h ↦
                disjoint_of_nodup_append hnod_lm (by simp) (List.mem_cons_of_mem m h)
          have hb_in_m : b ∈ stk_m := by
            have hm2 : b ∈ out_m ++
                List.stackSortWithAux T123_321 ((seg₂ ++ [xk]) ++ suf₂) (m :: stk_m) := by
              rw [← hs_eq_m]; exact List.mem_stackSortWith.mpr (by rw [hl_m]; simp [hb_pre])
            rw [mem_append_stackSortWithAux_iff, List.mem_cons] at hm2
            rcases hm2 with h1 | (hb_m | h2) | h3
            · have := idxOf_lt_of_prefix_mem (hs_eq_m ▸ hs_nodup) h1 hxi_in_r
              rw [← hs_eq_m] at this; omega
            · omega
            · exact h2
            · exact absurd h3 fun h ↦
                disjoint_of_nodup_append hnod_lm (by simp [hb_pre]) (List.mem_cons_of_mem m h)
          rcases List.append_of_mem hxi_stk_m with ⟨u₁, u₂, hu_eq⟩
          have hb_u₂ : b ∈ u₂ := by
            have hidx_xi_b' :
                (out_m ++ List.stackSortWithAux T123_321
                  ((seg₂ ++ [xk]) ++ suf₂) (m :: (u₁ ++ xi :: u₂))).idxOf xi <
                (out_m ++ List.stackSortWithAux T123_321
                  ((seg₂ ++ [xk]) ++ suf₂) (m :: (u₁ ++ xi :: u₂))).idxOf b := by
              rw [← hu_eq, ← hs_eq_m]; exact hidx_xi_b
            exact mem_tail_of_idxOf_lt_in_stack
              (p := out_m) (rem := (seg₂ ++ [xk]) ++ suf₂) (u₁ := m :: u₁) (u₂ := u₂)
              (by have h1 := hs_eq_m ▸ hs_nodup; rw [hu_eq] at h1; exact h1)
              (by rw [hu_eq] at hb_in_m; exact List.mem_cons_of_mem m hb_in_m)
              (ne_of_lt hxb) (by simpa [List.cons_append] using hidx_xi_b')
          rcases List.append_of_mem hb_u₂ with ⟨w₁, w₂, hw_eq⟩
          rcases hok_m with hnil | hall_m
          · rw [hnil] at hxi_stk_m; cases hxi_stk_m
          · exact (hall_m perm123 (by decide))
              ((listContainsPattern_perm123_triple hm_lt_xi hxb).of_sublist
                (by rw [hu_eq, hw_eq]; simp))
        have hidx_xi_m : (List.stackSortWith T123_321 l).idxOf xi <
            (List.stackSortWith T123_321 l).idxOf m := by
          have hr_lift := stackSortReachable_append_rem hr_pop suf₂
          simp only [List.nil_append] at hr_lift
          rcases stackSortWithAux_eq_of_reachable hr_lift with ⟨out_p, heq_p⟩
          have heq_z : List.stackSortWithAux T123_321 ((seg ++ [xk]) ++ suf₂) (xi :: stk') =
              out_p ++ xi :: List.stackSortWithAux T123_321 ((z :: rem') ++ suf₂) stk' := by
            rw [heq_p]; congr 1
            exact List.stackSortWithAux_cons_of_pop T123_321 z xi (rem' ++ suf₂) stk' hnot_pop
          rw [hs_eq₁, heq_z]
          have hnod_z : (out_i ++ (out_p ++
              xi :: List.stackSortWithAux T123_321 ((z :: rem') ++ suf₂) stk')).Nodup := by
            rw [← heq_z, ← hs_eq₁]; exact hs_nodup
          have hnod_tail := (List.nodup_append.mp hnod_z).2.1
          have hxi_not : xi ∉ out_p := fun h ↦
            disjoint_of_nodup_append hnod_tail h List.mem_cons_self
          have hm_mem_tail : m ∈ List.stackSortWithAux T123_321 ((z :: rem') ++ suf₂) stk' :=
            mem_stackSortWithAux_of_mem_rem (List.mem_append_left _ hm_in_z_rem)
          have hm_not : m ∉ out_p := fun h ↦
            disjoint_of_nodup_append hnod_tail h (List.mem_cons_of_mem xi hm_mem_tail)
          refine idxOf_lt_of_nodup_right hnod_z
            (List.mem_append_right out_p List.mem_cons_self)
            (List.mem_append_right out_p (List.mem_cons_of_mem xi hm_mem_tail)) ?_
          rw [List.idxOf_append_of_notMem hxi_not, List.idxOf_append_of_notMem hm_not,
            List.idxOf_cons_self,
            List.idxOf_cons_ne (List.stackSortWithAux T123_321 ((z :: rem') ++ suf₂) stk')
              (by omega : xi ≠ m)]
          omega
        have hidx_m_xi : (List.stackSortWith T123_321 l).idxOf m <
            (List.stackSortWith T123_321 l).idxOf xi := by
          have hm_r := List.mem_stackSortWithAux.mp hxi_in_r
          rw [List.mem_append, List.reverse_cons, List.mem_append, List.mem_reverse,
            List.mem_singleton] at hm_r
          rcases hm_r with (h1 | hxi_m) | h2
          · rcases List.append_of_mem h1 with ⟨u₁, u₂, hu_eq⟩
            have hnod_u : (out_m ++ List.stackSortWithAux T123_321
                ((seg₂ ++ [xk]) ++ suf₂) ([] ++ m :: u₁ ++ xi :: u₂)).Nodup := by
              have h := hs_eq_m ▸ hs_nodup; rw [hu_eq] at h; exact h
            have hidx_t := idxOf_lt_of_above_in_stack_right hnod_u
            rw [hs_eq_m, hu_eq]
            simpa [List.append_assoc, List.nil_append, List.singleton_append] using hidx_t
          · omega
          · exact absurd h2 fun h ↦
              disjoint_of_nodup_append hnod_lm (by simp) (List.mem_cons_of_mem m h)
        omega
      rcases stackSortWithAux_base_cases T123_321 m stk_m (seg₂ ++ [xk]) [] le_rfl with
        ⟨_, top_m, hr_m_never, _⟩ | ⟨_, _, _, w, hrem_m_eq, _, _, hnot_m⟩
      · have hidx_xk_m := idxOf_231_of_out_and_base_persists hnod_m hr_m_never
        have hnod_m_full := hs_eq_m ▸ hs_nodup
        refine hs (listContainsPattern_perm231_of_idxOf ?_ ?_ ?_
          hm_lt_xi (hxi_xj.trans hxj_xk) ?_ ?_)
        · rw [hs_eq_m]; exact List.mem_append_left _ hxi_in_out_m
        · rw [hs_eq_m]
          exact List.mem_append_right out_m (mem_stackSortWithAux_of_mem_rem (by simp))
        · rw [hs_eq_m]; exact List.mem_append_right out_m
            (mem_stackSortWithAux_of_mem_stk List.mem_cons_self)
        · rw [hs_eq_m]; exact idxOf_lt_of_prefix_mem hnod_m_full hxi_in_out_m
            (mem_stackSortWithAux_of_mem_rem (by simp))
        · rw [hs_eq_m]; exact idxOf_lt_of_nodup_right hnod_m_full
            (mem_stackSortWithAux_of_mem_rem (by simp))
            (mem_stackSortWithAux_of_mem_stk List.mem_cons_self) hidx_xk_m
      · have hw_in_seg_xk : w ∈ seg₂ ++ [xk] := by rw [hrem_m_eq]; simp
        have hnod_m_stk : (m :: stk_m).Nodup :=
          List.nodup_reverse.mp (List.nodup_append.mp hnod_m).1
        rcases pop_ltr_min_trigger_cases
          (stack_below_ltr_min_cases hnod_m_stk hm_min_stk hok_m) hnot_m with
          hw_lt_m | ⟨b₁, c₁, rfl, hmc₁, hc₁b₁, hb₁w⟩
        · exfalso; simp only [List.mem_append, List.mem_singleton] at hw_in_seg_xk
          rcases hw_in_seg_xk with hw_s₂ | rfl
          · have := hm_min w (by rw [hseg_eq]; simp [hw_s₂]); omega
          · have := hm_lt_xi.trans (hxi_xj.trans hxj_xk); omega
        · rcases exists_max_of_mem hw_in_seg_xk with ⟨xM, hxM_mem, hw_le_xM, _⟩
          rcases List.append_of_mem hxM_mem with ⟨seg_M, suf_M, hM_eq⟩
          have hrem_M : (seg₂ ++ [xk]) ++ suf₂ = seg_M ++ xM :: (suf_M ++ suf₂) := by
            simp [hM_eq, List.append_assoc]
          exact not_avoids231_of_two_stack_below
            (p := out_m) (seg_rem := seg_M) (suf := suf_M ++ suf₂) (top := [m])
            hc₁b₁ (hb₁w.trans_le hw_le_xM)
            (by rw [hs_eq_m, hrem_M]; rfl) (by simpa [hrem_M] using hnod_m) hs_nodup hs
    · have hz_in_all : z ∈ seg ++ [xk] := by rw [hrem₁_eq]; simp
      rcases exists_max_of_mem hz_in_all with ⟨xM, hxM_mem, hz_le_xM, _⟩
      rcases List.append_of_mem hxM_mem with ⟨seg_M, suf_M, hM_eq⟩
      have hrem_M : (seg ++ [xk]) ++ suf₂ = seg_M ++ xM :: (suf_M ++ suf₂) := by
        simp [hM_eq, List.append_assoc]
      exact not_avoids231_of_two_stack_below
        (p := out_i) (seg_rem := seg_M) (suf := suf_M ++ suf₂) (top := [xi])
        hcb (hbz.trans_le hz_le_xM)
        (by rw [hs_eq₁, hrem_M]; rfl) (by simpa [hrem_M] using hnodup_rem₁) hs_nodup hs

/-- Every `(123, 321)`-sortable permutation avoids the classical pattern `123`. -/
theorem avoids_perm123_of_mem_sort123_321 {n : ℕ} {ω : Equiv.Perm (Fin n)}
    (hω : ω ∈ pairMachineSortable n perm123 perm321) :
    ω.AvoidsPattern perm123 := by
  rw [← List.listAvoidsPattern_ofFn_iff]
  exact listAvoidsPattern_perm123_of_stackSort_avoids_perm231
    (ofFn_nodup ω) (avoidsPattern_perm231_of_mem_sort123_321 hω)

/-- Characterization of `Sort_n(123, 321)` as `Sort_n(123) ∩ Av_n(123)`. -/
theorem sort123_321_eq_sort123_inter_avoids123 (n : ℕ) :
    pairMachineSortable n perm123 perm321 =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
          westStackSort (stackSortBy perm123 ω) = 1) ∩
        (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern perm123) := by
  ext ω
  simp only [mem_pairMachineSortable_iff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
    true_and, stackSortBy_def, westStackSort_eq_one_iff_avoidsPattern_perm231]
  have hcongr : ω.AvoidsPattern perm123 →
      stackSortWith T123_321 ω = stackSortWith {perm123} ω := fun hav ↦ by
    have h123 : List.ListAvoidsPattern perm123 (List.ofFn fun j : Fin n ↦ (ω j).val) :=
      (List.listAvoidsPattern_ofFn_iff ω perm123).mpr hav
    ext i; simp only [val_stackSortWith, stackSortWith_T123_321_eq_perm123 h123]
  refine ⟨fun h ↦ ?_, fun ⟨hsort, hav⟩ ↦ ?_⟩
  · have hav := avoids_perm123_of_mem_sort123_321 (mem_pairMachineSortable_iff.mpr h)
    exact ⟨by rwa [← hcongr hav], hav⟩
  · rwa [hcongr hav]

end Papers.arxiv_2308_09344
