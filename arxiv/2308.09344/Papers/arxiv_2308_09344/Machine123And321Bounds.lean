module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Bao, Giulio Cerbai, Yunseo
   Choi, Katelyn Gan, Owen Zhang, "On a conjecture on pattern-avoiding machines",
   arXiv:2308.09344 (v2), https://arxiv.org/abs/2308.09344. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09344.Machine123And321

/-!
# Boundary Entries of `(123, 321)`-Sortable Permutations

Formalizes the initial-entry and final-entry bounds for `(123, 321)`-sortable permutations from
Section 4 of Bao, Cerbai, Choi, Gan, and Zhang (`arXiv:2308.09344v2`) under standard Lean axioms.
Continues `Papers/arxiv-2308.09344/Machine123And321.lean` and is followed by
`Papers/arxiv-2308.09344/Machine123And321Swap.lean` and
`Papers/arxiv-2308.09344/Machine123And321Enum.lean`.

## Main declarations

- `Papers.«arxiv-2308.09344».first_val_mem_of_mem_sort123_321`: for `n ≥ 1`, every
  `ω ∈ Sort_n(123, 321)` begins with `n - 1` or `n - 2` (in 0-indexed values).
- `Papers.«arxiv-2308.09344».perm213_fin3` and
  `Papers.«arxiv-2308.09344».counterexample_lemma_end_fin3`: witness that `213 ∈ Sort_3(123, 321)`
  ends in `3` (`2` in 0-indexed values).
- `Papers.«arxiv-2308.09344».last_val_mem_of_mem_sort123_321`: for every `n ≥ 1` with `n ≠ 3`,
  every `ω ∈ Sort_n(123, 321)` ends with `0` or `1` (in 0-indexed values).

## Source correspondence

- Lemma 4.2 (`\label{begin}`, `paper_single_file.tex` lines 810–815) corresponds to
  `first_val_mem_of_mem_sort123_321`.
- Lemma 4.3 (`\label{end}`, `paper_single_file.tex` lines 817–822) corresponds to
  `counterexample_lemma_end_fin3` (`n = 3`) and `last_val_mem_of_mem_sort123_321` (`n ≠ 3`).
-/

@[expose] public section

namespace Papers.arxiv_2308_09344

open Equiv.Perm PatternPerm

private theorem sublist_triple_of_append (p₁ p₂ p₃ p₄ : List ℕ) (a b c : ℕ) :
    List.Sublist [a, b, c] (p₁ ++ a :: p₂ ++ b :: p₃ ++ c :: p₄) := by
  simp only [List.append_assoc]
  exact List.sublist_append_of_sublist_right (List.Sublist.cons_cons a
    (List.sublist_append_of_sublist_right (List.Sublist.cons_cons b
      (List.sublist_append_of_sublist_right (List.Sublist.cons_cons c (List.nil_sublist _))))))

private theorem disjoint_of_nodup_append {l₁ l₂ : List ℕ} (h : (l₁ ++ l₂).Nodup)
    {x : ℕ} (hx₁ : x ∈ l₁) (hx₂ : x ∈ l₂) : False :=
  (List.nodup_append.mp h).2.2 x hx₁ x hx₂ rfl

private theorem idxOf_lt_of_prefix_mem {out rest : List ℕ} {a b : ℕ}
    (hnodup : (out ++ rest).Nodup) (ha : a ∈ out) (hb : b ∈ rest) :
    (out ++ rest).idxOf a < (out ++ rest).idxOf b := by
  have ha_lt : out.idxOf a < out.length := List.idxOf_lt_length_iff.mpr ha
  have hb_not : b ∉ out := fun h ↦ disjoint_of_nodup_append hnodup h hb
  rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_notMem hb_not]; omega

private theorem ofFn_nodup {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (List.ofFn fun j : Fin n ↦ (ω j).val).Nodup :=
  List.nodup_ofFn.mpr (Fin.val_injective.comp ω.injective)

/-! ### Initial and final entry bounds -/

theorem perm123_of_append {p₁ p₂ p₃ p₄ : List ℕ} {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    List.ListContainsPattern perm123 (p₁ ++ a :: p₂ ++ b :: p₃ ++ c :: p₄) :=
  (listContainsPattern_perm123_triple hab hbc).of_sublist
    (sublist_triple_of_append p₁ p₂ p₃ p₄ a b c)

theorem perm231_of_append {p₁ p₂ p₃ p₄ : List ℕ} {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    List.ListContainsPattern perm231 (p₁ ++ b :: p₂ ++ c :: p₃ ++ a :: p₄) :=
  ((listContainsPattern_perm231_iff [b, c, a]).mpr
    ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, by simp, by simp,
      by dsimp; omega, by dsimp; omega⟩).of_sublist (sublist_triple_of_append p₁ p₂ p₃ p₄ b c a)

theorem perm321_of_append {p₁ p₂ p₃ p₄ : List ℕ} {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    List.ListContainsPattern perm321 (p₁ ++ c :: p₂ ++ b :: p₃ ++ a :: p₄) :=
  (listContainsPattern_perm321_triple hab hbc).of_sublist
    (sublist_triple_of_append p₁ p₂ p₃ p₄ c b a)

theorem avoids_T123_321_triple_of_not_mono {w a b : ℕ}
    (h123 : ¬ (w < a ∧ a < b)) (h321 : ¬ (b < a ∧ a < w)) :
    ∀ π ∈ T123_321, List.ListAvoidsPattern π [w, a, b] := fun π hπ ↦ by
  rcases (mem_T123_321_iff π).mp hπ with rfl | rfl
  · rw [List.listAvoidsPattern_iff, listContainsPattern_perm123_iff]
    rintro ⟨i, j, k, hij, hjk, h1, h2⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2; omega
  · rw [List.listAvoidsPattern_iff, listContainsPattern_perm321_iff]
    rintro ⟨i, j, k, hij, hjk, h1, h2⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2; omega

private def beforeY (y : ℕ) (s : List ℕ × List ℕ) : List ℕ :=
  s.1.takeWhile (fun w ↦ decide (w ≠ y)) ++ s.2

private theorem exists_min_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    ∃ u ∈ l, u ≤ x ∧ ∀ w ∈ l, u ≤ w := by
  classical
  have hne : l.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr hx⟩
  exact ⟨l.toFinset.min' hne, List.mem_toFinset.mp (Finset.min'_mem _ hne),
    Finset.min'_le _ x (List.mem_toFinset.mpr hx),
    fun w hw ↦ Finset.min'_le _ w (List.mem_toFinset.mpr hw)⟩

private theorem takeWhile_ne_eq_self {x : ℕ} :
    ∀ {l : List ℕ}, x ∉ l → l.takeWhile (fun w ↦ decide (w ≠ x)) = l
  | [], _ => rfl
  | w :: ws, h => by
    have hwx : decide (w ≠ x) = true := decide_eq_true (fun heq ↦ h (heq ▸ List.mem_cons_self))
    have hws : x ∉ ws := fun hmem ↦ h (List.mem_cons_of_mem w hmem)
    simp only [List.takeWhile_cons, hwx, ↓reduceIte, takeWhile_ne_eq_self hws]

private theorem stack_inv_before_y_bottom {c y M : ℕ} (hcy : c < y) (hyM : y < M)
    {s₀ : List ℕ × List ℕ}
    (h123_yM : ∀ {rem stk : List ℕ}, List.StackSortReachable T123_321 s₀ (rem, stk) →
      M ∈ rem → y ∈ stk → False)
    (h123_ab : ∀ {rem stk : List ℕ} {a d : ℕ}, List.StackSortReachable T123_321 s₀ (rem, stk) →
      [a, d].Sublist (stk.reverse ++ rem) → a < d → a ≤ c) :
    ∀ {s₁ s₂ : List ℕ × List ℕ},
      List.StackSortReachable T123_321 s₀ s₁ →
      List.StackSortReachable T123_321 s₁ s₂ →
      (s₁.1.reverse ++ s₁.2).Nodup →
      (∀ z ∈ s₁.1 ++ s₁.2, z ≤ M) →
      (∀ π ∈ T123_321, List.ListAvoidsPattern π s₁.2) →
      (∃ top, s₁.2 = top ++ [c]) →
      (M ∈ s₁.1 ++ s₁.2 → ∀ top_a top_b, s₁.2 = top_a ++ y :: top_b ++ [c] → M ∈ top_b) →
      (M ∉ s₁.1 ++ s₁.2 →
        (y ∈ s₁.1 ++ s₁.2 → ∃ u ∈ beforeY y s₁, u < c ∧ ∀ w ∈ beforeY y s₁, u ≤ w) ∧
        (∀ top_a top_b, s₁.2 = top_a ++ y :: top_b ++ [c] → top_b ≠ [])) →
      (s₂.1.reverse ++ s₂.2).Nodup ∧
      (∀ z ∈ s₂.1 ++ s₂.2, z ≤ M) ∧
      (∀ π ∈ T123_321, List.ListAvoidsPattern π s₂.2) ∧
      (∃ top, s₂.2 = top ++ [c]) ∧
      (M ∈ s₂.1 ++ s₂.2 → ∀ top_a top_b, s₂.2 = top_a ++ y :: top_b ++ [c] → M ∈ top_b) ∧
      (M ∉ s₂.1 ++ s₂.2 →
        (y ∈ s₂.1 ++ s₂.2 → ∃ u ∈ beforeY y s₂, u < c ∧ ∀ w ∈ beforeY y s₂, u ≤ w) ∧
        (∀ top_a top_b, s₂.2 = top_a ++ y :: top_b ++ [c] → top_b ≠ [])) := by
  intro s₁ s₂ hr₀ hr hnod hle hok hbot h1 h2
  induction hr with
  | refl _ _ => exact ⟨hnod, hle, hok, hbot, h1, h2⟩
  | @push x rem' stk hpush =>
    rcases hbot with ⟨top, hstk⟩
    dsimp only at hnod hle hok hstk h1 h2 ⊢
    have hnod2 : (rem'.reverse ++ x :: stk).Nodup := by
      simpa [List.reverse_cons, List.append_assoc] using hnod
    have hle2 : ∀ z ∈ rem' ++ x :: stk, z ≤ M := fun z hz ↦
      hle z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
    have hok2 : ∀ π ∈ T123_321, List.ListAvoidsPattern π (x :: stk) := by
      rcases hpush with rfl | hall
      · exact listAvoidsPattern_T123_321_of_le_two (by simp)
      · exact hall
    refine ⟨hnod2, hle2, hok2, ⟨x :: top, by simp [hstk]⟩, ?_, ?_⟩
    · intro hm top_a top_b heq
      have hm' : M ∈ (x :: rem') ++ stk := by simp at hm ⊢; tauto
      cases top_a with
      | nil =>
        simp only [List.nil_append] at heq
        rcases heq with ⟨rfl, rfl⟩
        simp only [List.mem_append, List.mem_cons] at hm'
        rcases hm' with (h_eq | h_rem) | h_stk
        · omega
        · have hsub_yM : [y, M].Sublist ((top_b ++ [c]).reverse ++ (y :: rem')) := by
            rcases List.append_of_mem h_rem with ⟨r₁, r₂, rfl⟩
            have h1 : [y, M].Sublist (y :: (r₁ ++ M :: r₂)) :=
              (List.Sublist.refl [y]).append (by simp : [M].Sublist (r₁ ++ M :: r₂))
            exact h1.trans (List.sublist_append_right _ _)
          have hyc := h123_ab hr₀ hsub_yM hyM
          omega
        · change M ∈ top_b ++ [c] at h_stk
          simp only [List.mem_append, List.mem_singleton] at h_stk
          rcases h_stk with h | rfl
          · exact h
          · omega
      | cons a top_a' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact h1 hm' top_a' top_b heq.2
    · intro hnot_m
      have hnot_m' : M ∉ (x :: rem') ++ stk := fun hm ↦ hnot_m (by simp at hm ⊢; tauto)
      rcases h2 hnot_m' with ⟨hu_ex, hbot_y⟩
      by_cases hxy : x = y
      · subst hxy
        rcases hu_ex (by simp) with ⟨u, hu_mem, huc, _⟩
        have hby1 : beforeY x (x :: rem', stk) = stk := by simp [beforeY]
        have hx_not_rem : x ∉ rem' := by
          have hnod_r : ((x :: rem').reverse).Nodup := (List.nodup_append.mp hnod).1
          rw [List.reverse_cons] at hnod_r
          exact fun h ↦ disjoint_of_nodup_append hnod_r (List.mem_reverse.mpr h) List.mem_cons_self
        have hby2 : beforeY x (rem', x :: stk) = rem' ++ x :: stk := by
          unfold beforeY
          rw [takeWhile_ne_eq_self hx_not_rem]
        rw [hby1] at hu_mem
        rcases exists_min_of_mem
          (List.mem_append_right rem' (List.mem_cons_of_mem x hu_mem)) with
          ⟨u', hu'_mem, hu'_le, hmin'⟩
        refine ⟨fun _ ↦ ⟨u', by rw [hby2]; exact hu'_mem, lt_of_le_of_lt hu'_le huc,
          fun w hw ↦ hmin' w (by rwa [hby2] at hw)⟩, ?_⟩
        intro top_a top_b heq
        cases top_a with
        | nil =>
          simp only [List.nil_append] at heq
          rcases heq with ⟨_, rfl⟩
          have hu_b : u ∈ top_b := by
            change u ∈ top_b ++ [c] at hu_mem
            simp only [List.mem_append, List.mem_singleton] at hu_mem
            rcases hu_mem with h | rfl
            · exact h
            · omega
          rintro rfl; cases hu_b
        | cons a top_a' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact False.elim ((List.nodup_cons.mp (List.nodup_append.mp hnod2).2.1).1 (by simp))
      · have hby_eq : ∀ w, w ∈ beforeY y (rem', x :: stk) ↔ w ∈ beforeY y (x :: rem', stk) := by
          intro w
          have hdec : decide (x ≠ y) = true := decide_eq_true hxy
          dsimp only [beforeY]
          simp only [List.takeWhile_cons, hdec, ↓reduceIte, List.cons_append, List.mem_append,
            List.mem_cons]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inl h1))
              (fun h2 ↦ h2.elim Or.inl (fun h3 ↦ Or.inr (Or.inr h3))),
            fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inl h1))
              (fun h2 ↦ h2.elim Or.inl (fun h3 ↦ Or.inr (Or.inr h3)))⟩
        refine ⟨fun hy2 ↦ ?_, ?_⟩
        · have hy1 : y ∈ (x :: rem') ++ stk := by
            simp only [List.mem_append, List.mem_cons] at hy2 ⊢; tauto
          rcases hu_ex hy1 with ⟨u, hu_mem, huc, hmin⟩
          exact ⟨u, (hby_eq u).mpr hu_mem, huc, fun w hw ↦ hmin w ((hby_eq w).mp hw)⟩
        · intro top_a top_b heq
          cases top_a with
          | nil =>
            simp only [List.nil_append] at heq
            exact absurd (List.cons.inj heq).1 hxy
          | cons a top_a' =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact hbot_y top_a' top_b heq.2
  | @pop x z rem' stk₁ hnot =>
    rcases hbot with ⟨top, hstk⟩
    dsimp only at hnod hle hok hstk h1 h2 ⊢
    have hnod' : ((rem'.reverse ++ [x]) ++ z :: stk₁).Nodup := by
      simpa [List.reverse_cons] using hnod
    have hnod2 : ((x :: rem').reverse ++ stk₁).Nodup := by
      have hsub : ((rem'.reverse ++ [x]) ++ stk₁).Sublist ((rem'.reverse ++ [x]) ++ z :: stk₁) :=
        (List.Sublist.cons z (List.Sublist.refl stk₁)).append_left (rem'.reverse ++ [x])
      simpa [List.reverse_cons, List.append_assoc] using hnod'.sublist hsub
    have hle2 : ∀ w ∈ (x :: rem') ++ stk₁, w ≤ M := fun w hw ↦
      hle w (by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto)
    have hok2 : ∀ π ∈ T123_321, List.ListAvoidsPattern π stk₁ := fun π hπ ↦ (hok π hπ).tail
    have hz_ne_c : z ≠ c := fun hzc ↦ by
      subst hzc
      cases top with
      | nil =>
        simp only [List.nil_append] at hstk
        rcases hstk with ⟨_, rfl⟩
        exact hnot (listAvoidsPattern_T123_321_of_le_two (by simp))
      | cons a top' =>
        simp only [List.cons_append, List.cons.injEq] at hstk
        rcases hstk with ⟨rfl, rfl⟩
        exact (List.nodup_cons.mp (List.nodup_append.mp hnod').2.1).1 (by simp)
    cases top with
    | nil =>
      simp only [List.nil_append] at hstk
      exact False.elim (hz_ne_c (List.cons.inj hstk).1)
    | cons a top_init =>
      simp only [List.cons_append] at hstk
      have hstk₁_eq : stk₁ = top_init ++ [c] := (List.cons.inj hstk).2
      refine ⟨hnod2, hle2, hok2, ⟨top_init, hstk₁_eq⟩, ?_, ?_⟩
      · intro hm top_a top_b heq
        have hm' : M ∈ (x :: rem') ++ z :: stk₁ := by
          simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto
        exact h1 hm' (z :: top_a) top_b (by rw [heq]; simp)
      · intro hnot_m
        by_cases hzM : z = M
        · subst hzM
          have hnod_stk : (z :: stk₁).Nodup := (List.nodup_append.mp hnod').2.1
          have hx_lt : x < z := lt_of_le_of_ne (hle x (by simp))
            (fun h ↦ disjoint_of_nodup_append hnod' (by simp : x ∈ rem'.reverse ++ [x])
              (h ▸ List.mem_cons_self))
          have hstk₁_lt : ∀ w ∈ stk₁, w < z := fun w hw ↦
            lt_of_le_of_ne (hle w (by simp [hw]))
              (fun h ↦ (List.nodup_cons.mp hnod_stk).1 (h ▸ hw))
          have hx_small : x < c := by
            by_contra hnot_xc
            apply hnot
            intro π hπ
            rcases (mem_T123_321_iff π).mp hπ with rfl | rfl
            · intro hcon
              rcases (listContainsPattern_perm123_iff _).mp hcon with ⟨i, j, k, hij, hjk, h1', h2'⟩
              rcases i with ⟨_ | _ | i', hi⟩
              · simp only [List.getElem_cons_zero] at h1'
                rcases j with ⟨_ | _ | j', hj⟩
                · simp at hij
                · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1'
                  rcases k with ⟨_ | _ | k', hk⟩
                  · simp at hjk
                  · simp only [Fin.lt_def] at hjk; omega
                  · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2'
                    have hk_lt : k' < stk₁.length := by
                      simp only [List.length_cons] at hk ⊢; omega
                    have := hstk₁_lt _ (List.getElem_mem hk_lt); omega
                · rcases k with ⟨_ | _ | k', hk⟩
                  · simp at hjk
                  · simp at hjk
                  · simp only [List.getElem_cons_succ] at h1' h2'
                    have hk_lt : k' < stk₁.length := by
                      simp only [List.length_cons] at hk ⊢; omega
                    set b := stk₁[k']'hk_lt
                    have hb_mem : b ∈ stk₁ := List.getElem_mem hk_lt
                    have hrev_sub : [b, z].Sublist ((z :: stk₁).reverse ++ (x :: rem')) := by
                      rcases List.append_of_mem hb_mem with ⟨s₁, s₂, hsp⟩
                      simp only [List.reverse_cons, List.append_assoc]
                      have hsub_s : [b].Sublist stk₁.reverse := by
                        rw [hsp, List.reverse_append, List.reverse_cons]; simp
                      exact hsub_s.append (by simp : [z].Sublist ([z] ++ x :: rem'))
                    have hbc := h123_ab hr₀ hrev_sub (hstk₁_lt _ hb_mem)
                    have hxb : x < b := lt_trans h1' h2'
                    omega
              · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1'
                rcases j with ⟨_ | _ | j', hj⟩
                · simp at hij
                · simp at hij
                · simp only [List.getElem_cons_succ] at h1'
                  have hj_lt : j' < stk₁.length := by
                    simp only [List.length_cons] at hj ⊢; omega
                  have := hstk₁_lt _ (List.getElem_mem hj_lt); omega
              · rcases j with ⟨_ | _ | j', hj⟩
                · simp at hij
                · simp at hij
                · rcases k with ⟨_ | _ | k', hk⟩
                  · simp at hjk
                  · simp at hjk
                  · simp only [List.getElem_cons_succ] at h1' h2'
                    exact hok perm123 (by decide) ((listContainsPattern_perm123_iff _).mpr
                      ⟨⟨i' + 1, by simp at hi ⊢; omega⟩, ⟨j' + 1, by simp at hj ⊢; omega⟩,
                        ⟨k' + 1, by simp at hk ⊢; omega⟩, Fin.mk_lt_mk.mpr (by simp at hij; omega),
                        Fin.mk_lt_mk.mpr (by simp at hjk; omega), h1', h2'⟩)
            · intro hcon
              rcases (listContainsPattern_perm321_iff _).mp hcon with ⟨i, j, k, hij, hjk, h1', h2'⟩
              rcases i with ⟨_ | _ | i', hi⟩
              · simp only [List.getElem_cons_zero] at h2'
                rcases j with ⟨_ | _ | j', hj⟩
                · simp at hij
                · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2'; omega
                · simp only [List.getElem_cons_succ] at h2'
                  rcases k with ⟨_ | _ | k', hk⟩
                  · simp at hjk
                  · simp at hjk
                  · simp only [List.getElem_cons_succ] at h1'
                    have hj_lt : j' < stk₁.length := by simp at hj ⊢; omega
                    exact hok perm321 (by decide) ((listContainsPattern_perm321_iff _).mpr
                      ⟨⟨0, by simp⟩, ⟨j' + 1, by simp at hj ⊢; omega⟩,
                        ⟨k' + 1, by simp at hk ⊢; omega⟩, Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j'),
                        Fin.mk_lt_mk.mpr (by simp at hjk; omega),
                        h1', hstk₁_lt _ (List.getElem_mem hj_lt)⟩)
              · rcases j with ⟨_ | _ | j', hj⟩
                · simp at hij
                · simp at hij
                · rcases k with ⟨_ | _ | k', hk⟩
                  · simp at hjk
                  · simp at hjk
                  · simp only [List.getElem_cons_succ] at h1' h2'
                    exact hok perm321 (by decide) ((listContainsPattern_perm321_iff _).mpr
                      ⟨⟨0, by simp⟩, ⟨j' + 1, by simp at hj ⊢; omega⟩,
                        ⟨k' + 1, by simp at hk ⊢; omega⟩, Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j'),
                        Fin.mk_lt_mk.mpr (by simp at hjk; omega), h1', h2'⟩)
              · rcases j with ⟨_ | _ | j', hj⟩
                · simp at hij
                · simp at hij
                · rcases k with ⟨_ | _ | k', hk⟩
                  · simp at hjk
                  · simp at hjk
                  · simp only [List.getElem_cons_succ] at h1' h2'
                    exact hok perm321 (by decide) ((listContainsPattern_perm321_iff _).mpr
                      ⟨⟨i' + 1, by simp at hi ⊢; omega⟩, ⟨j' + 1, by simp at hj ⊢; omega⟩,
                        ⟨k' + 1, by simp at hk ⊢; omega⟩, Fin.mk_lt_mk.mpr (by simp at hij; omega),
                        Fin.mk_lt_mk.mpr (by simp at hjk; omega), h1', h2'⟩)
          have hxy : x ≠ y := by omega
          have hx_by : x ∈ beforeY y (x :: rem', stk₁) := by
            simp [beforeY, hxy]
          rcases exists_min_of_mem hx_by with ⟨u, hu_mem, hux, hmin⟩
          refine ⟨fun _ ↦ ⟨u, hu_mem, by omega, hmin⟩, ?_⟩
          intro top_a top_b heq
          have hy_stk₁ : y ∈ stk₁ := by rw [heq]; simp
          have hm_z : z ∈ (x :: rem') ++ z :: stk₁ := by simp
          have hz_b := h1 hm_z (z :: top_a) top_b (by rw [heq]; simp)
          exact False.elim ((List.nodup_cons.mp hnod_stk).1
            (by rw [heq]; simp [hz_b]))
        · have hnot_m' : M ∉ (x :: rem') ++ z :: stk₁ := by
            simp only [List.mem_append, List.mem_cons, not_or] at hnot_m ⊢
            exact ⟨⟨hnot_m.1.1, hnot_m.1.2⟩, Ne.symm hzM, hnot_m.2⟩
          rcases h2 hnot_m' with ⟨hu_ex, hbot_y⟩
          refine ⟨fun hy2 ↦ ?_, ?_⟩
          · have hy1 : y ∈ (x :: rem') ++ z :: stk₁ := by
              simp only [List.mem_append, List.mem_cons] at hy2 ⊢; tauto
            rcases hu_ex hy1 with ⟨u, hu_mem, huc, hmin⟩
            by_cases hzu : z = u
            · subst hzu
              have hnod_z : (z :: stk₁).Nodup := (List.nodup_append.mp hnod').2.1
              have hxz : x ≠ z := fun h ↦
                disjoint_of_nodup_append hnod' (by simp : x ∈ rem'.reverse ++ [x])
                  (h ▸ List.mem_cons_self)
              have hzx : z < x := by
                by_cases hxy : x = y
                · omega
                · exact lt_of_le_of_ne (hmin x (by simp [beforeY, hxy])) hxz.symm
              have hzw : ∀ w ∈ stk₁, z < w := fun w hw ↦
                lt_of_le_of_ne (hmin w (by simp [beforeY, hw]))
                  (fun h ↦ (List.nodup_cons.mp hnod_z).1 (h ▸ hw))
              have hnot' : ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π (x :: z :: stk₁) := hnot
              rw [not_forall] at hnot'
              rcases hnot' with ⟨π, hnot_π⟩
              rw [not_imp] at hnot_π
              rcases (mem_T123_321_iff π).mp hnot_π.1 with rfl | rfl
              · exfalso
                apply hnot_π.2
                intro hcon
                rcases (listContainsPattern_perm123_iff _).mp hcon with
                  ⟨i, j, k, hij, hjk, h1', h2'⟩
                rcases i with ⟨_ | _ | i', hi⟩
                · simp only [List.getElem_cons_zero] at h1'
                  rcases j with ⟨_ | _ | j', hj⟩
                  · simp at hij
                  · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1'; omega
                  · rcases k with ⟨_ | _ | k', hk⟩
                    · simp at hjk
                    · simp at hjk
                    · simp only [List.getElem_cons_succ] at h1' h2'
                      exact hok perm123 (by decide) ((listContainsPattern_perm123_iff _).mpr
                        ⟨⟨0, by simp⟩,
                          ⟨j' + 1, by simp only [List.length_cons] at hj ⊢; omega⟩,
                          ⟨k' + 1, by simp only [List.length_cons] at hk ⊢; omega⟩,
                          Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j'),
                          Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hjk; omega),
                          lt_trans hzx h1', h2'⟩)
                · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1'
                  rcases j with ⟨_ | _ | j', hj⟩
                  · simp at hij
                  · simp at hij
                  · rcases k with ⟨_ | _ | k', hk⟩
                    · simp at hjk
                    · simp at hjk
                    · simp only [List.getElem_cons_succ] at h1' h2'
                      exact hok perm123 (by decide) ((listContainsPattern_perm123_iff _).mpr
                        ⟨⟨0, by simp⟩,
                          ⟨j' + 1, by simp only [List.length_cons] at hj ⊢; omega⟩,
                          ⟨k' + 1, by simp only [List.length_cons] at hk ⊢; omega⟩,
                          Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j'),
                          Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hjk; omega), h1', h2'⟩)
                · rcases j with ⟨_ | _ | j', hj⟩
                  · simp at hij
                  · simp at hij
                  · rcases k with ⟨_ | _ | k', hk⟩
                    · simp at hjk
                    · simp at hjk
                    · simp only [List.getElem_cons_succ] at h1' h2'
                      exact hok perm123 (by decide) ((listContainsPattern_perm123_iff _).mpr
                        ⟨⟨i' + 1, by simp only [List.length_cons] at hi ⊢; omega⟩,
                          ⟨j' + 1, by simp only [List.length_cons] at hj ⊢; omega⟩,
                          ⟨k' + 1, by simp only [List.length_cons] at hk ⊢; omega⟩,
                          Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hij; omega),
                          Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hjk; omega), h1', h2'⟩)
              · by_cases hcon : List.ListContainsPattern perm321 (x :: z :: stk₁)
                · rcases (listContainsPattern_perm321_iff _).mp hcon with
                    ⟨i, j, k, hij, hjk, h1', h2'⟩
                  rcases j with ⟨_ | _ | j', hj⟩
                  · simp at hij
                  · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1'
                    rcases k with ⟨_ | _ | k', hk⟩
                    · simp at hjk
                    · simp at hjk
                    · simp only [List.getElem_cons_succ] at h1'
                      have hk_lt : k' < stk₁.length := by
                        simp only [List.length_cons] at hk ⊢; omega
                      have := hzw _ (List.getElem_mem hk_lt); omega
                  · rcases i with ⟨_ | _ | i', hi⟩
                    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h2'
                      rcases k with ⟨_ | _ | k', hk⟩
                      · simp at hjk
                      · simp at hjk
                      · simp only [List.getElem_cons_succ] at h1' h2'
                        have hj_lt : j' < stk₁.length := by
                          simp only [List.length_cons] at hj ⊢; omega
                        have hk_lt : k' < stk₁.length := by
                          simp only [List.length_cons] at hk ⊢; omega
                        have hsub_jx : [stk₁[j']'hj_lt, x].Sublist
                            ((z :: stk₁).reverse ++ (x :: rem')) := by
                          simp only [List.reverse_cons, List.append_assoc]
                          have h1_s : [stk₁[j']'hj_lt].Sublist stk₁.reverse :=
                            List.singleton_sublist.mpr
                              (List.mem_reverse.mpr (List.getElem_mem hj_lt))
                          have h2_s : [x].Sublist ([z] ++ x :: rem') :=
                            List.singleton_sublist.mpr (by simp)
                          exact h1_s.append h2_s
                        have hj_le_c := h123_ab hr₀ hsub_jx h2'
                        have hk_mem_by : stk₁[k']'hk_lt ∈ beforeY y (x :: rem', stk₁) := by
                          simp [beforeY, List.getElem_mem hk_lt]
                        rcases exists_min_of_mem hk_mem_by with ⟨u', hu'_mem, hu'_le, hmin'⟩
                        exact ⟨u', hu'_mem, by omega, hmin'⟩
                    · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2'
                      have hj_lt : j' < stk₁.length := by
                        simp only [List.length_cons] at hj ⊢; omega
                      have := hzw _ (List.getElem_mem hj_lt); omega
                    · rcases k with ⟨_ | _ | k', hk⟩
                      · simp at hjk
                      · simp at hjk
                      · simp only [List.getElem_cons_succ] at h1' h2'
                        exact False.elim (hok perm321 (by decide)
                          ((listContainsPattern_perm321_iff _).mpr
                            ⟨⟨i' + 1, by simp only [List.length_cons] at hi ⊢; omega⟩,
                              ⟨j' + 1, by simp only [List.length_cons] at hj ⊢; omega⟩,
                              ⟨k' + 1, by simp only [List.length_cons] at hk ⊢; omega⟩,
                              Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hij; omega),
                              Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hjk; omega),
                              h1', h2'⟩))
                · exact False.elim (hnot_π.2 hcon)
            · have hu_mem2 : u ∈ beforeY y (x :: rem', stk₁) := by
                simp only [beforeY, List.mem_append, List.mem_cons] at hu_mem ⊢
                rcases hu_mem with h | rfl | h
                · exact Or.inl h
                · exact absurd rfl hzu
                · exact Or.inr h
              exact ⟨u, hu_mem2, huc, fun w hw ↦ hmin w (by
                simp only [beforeY, List.mem_append, List.mem_cons] at hw ⊢; tauto)⟩
          · intro top_a top_b heq
            exact hbot_y (z :: top_a) top_b (by rw [heq]; simp)
  | @trans _ s_mid _ h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ hr₀ hnod hle hok hbot h1 h2 with ⟨hnod₁, hle₁, hok₁, hbot₁, h1₁, h2₁⟩
    exact ih₂ (hr₀.trans h₁) hnod₁ hle₁ hok₁ hbot₁ h1₁ h2₁

private theorem exists_push_zero_above (c : ℕ) (rem' : List ℕ) :
    ∀ top : List ℕ,
      ∃ pop₀ stk₀' : List ℕ,
        List.StackSortReachable T123_321 (0 :: rem', top ++ [c]) (rem', 0 :: stk₀' ++ [c]) ∧
        List.stackSortWithAux T123_321 (0 :: rem') (top ++ [c]) =
          pop₀ ++ List.stackSortWithAux T123_321 rem' (0 :: stk₀' ++ [c]) ∧
        top = pop₀ ++ stk₀' ∧
        ∀ π ∈ T123_321, List.ListAvoidsPattern π (0 :: stk₀' ++ [c])
  | [] =>
    have hok : ∀ π ∈ T123_321, List.ListAvoidsPattern π [0, c] :=
      listAvoidsPattern_T123_321_of_le_two (by simp)
    ⟨[], [], List.StackSortReachable.push (Or.inr hok),
      List.stackSortWithAux_cons_of_push T123_321 0 rem' [c] (Or.inr hok), rfl, hok⟩
  | a :: top₁ => by
    by_cases hall : ∀ π ∈ T123_321, List.ListAvoidsPattern π (0 :: (a :: top₁) ++ [c])
    · exact ⟨[], a :: top₁, List.StackSortReachable.push (Or.inr hall),
        List.stackSortWithAux_cons_of_push T123_321 0 rem' ((a :: top₁) ++ [c]) (Or.inr hall),
        rfl, hall⟩
    · rcases exists_push_zero_above c rem' top₁ with ⟨pop₀, stk₀', hr, heq, htop_eq, hok⟩
      refine ⟨a :: pop₀, stk₀', (List.StackSortReachable.pop hall).trans hr, ?_,
        by simp [htop_eq], hok⟩
      rw [List.cons_append, List.stackSortWithAux_cons_of_pop T123_321 0 a rem' (top₁ ++ [c]) hall,
        heq]; rfl

private theorem stackSortWithAux_zero_bottom_pair {n c : ℕ} (hc1 : 1 ≤ c) (hcn : c < n)
    {pre0 suf0 : List ℕ} (hnodup : (c :: (pre0 ++ 0 :: suf0)).Nodup)
    (hlt : ∀ z ∈ c :: (pre0 ++ 0 :: suf0), z < n)
    (h123 : List.ListAvoidsPattern perm123 (c :: (pre0 ++ 0 :: suf0))) :
    ∃ pref_s tail_s : List ℕ,
      List.stackSortWith T123_321 (c :: (pre0 ++ 0 :: suf0)) = pref_s ++ 0 :: tail_s ∧
      (tail_s = [c] ∨ ∃ y : ℕ, c < y ∧ y < n ∧ y ∈ pre0 ∧
        (n - 1 ∈ pre0 → y = n - 1) ∧ tail_s = [y, c]) := by
  have hsize3 : ∀ π ∈ T123_321, 3 ≤ π.size := fun π hπ ↦ by
    rcases (mem_T123_321_iff π).mp hπ with rfl | rfl <;> decide
  have hpush_c : List.stackSortWith T123_321 (c :: (pre0 ++ 0 :: suf0)) =
      List.stackSortWithAux T123_321 (pre0 ++ 0 :: suf0) [c] := by
    rw [List.stackSortWith_def, List.stackSortWithAux_cons_of_push _ _ _ _ (Or.inl rfl)]
  rcases stackSortWithAux_bottom_singleton_eq T123_321 hsize3 c pre0 [] with ⟨_, top₀, hr_pre, _⟩
  have hr_lift := stackSortReachable_append_rem hr_pre (0 :: suf0)
  simp only [List.nil_append] at hr_lift
  rcases stackSortWithAux_eq_of_reachable hr_lift with ⟨out_pre, heq_pre⟩
  simp only at heq_pre
  rcases exists_push_zero_above c suf0 top₀ with ⟨pop₀, stk₀', hr_push0, heq_push0, htop₀_eq, hall0⟩
  have hr_full : List.StackSortReachable T123_321
      (c :: (pre0 ++ 0 :: suf0), []) (suf0, 0 :: stk₀' ++ [c]) :=
    (List.StackSortReachable.push (Or.inl rfl)).trans (hr_lift.trans hr_push0)
  have hnod_stk : (0 :: stk₀' ++ [c]).Nodup :=
    List.nodup_reverse.mp (List.nodup_append.mp
      (hnodup.sublist (List.stackSortWith_sublist_of_reachable hr_full))).1
  have hstk₀'_gt : ∀ y ∈ stk₀', c < y := fun y hy ↦ by
    have hy_ne0 : y ≠ 0 := fun h ↦ (List.nodup_cons.mp hnod_stk).1 (by simp [h ▸ hy])
    have hy_nec : y ≠ c := fun h ↦
      disjoint_of_nodup_append (List.nodup_cons.mp hnod_stk).2 (h ▸ hy) List.mem_cons_self
    by_contra hle; rcases List.append_of_mem hy with ⟨u₁, u₂, rfl⟩
    exact (hall0 perm123 (by decide)) (perm123_of_append (p₁ := []) (p₂ := u₁) (p₃ := u₂)
      (p₄ := []) (by omega) (lt_of_le_of_ne (Nat.le_of_not_gt hle) hy_nec))
  rcases stk₀' with _ | ⟨y, _ | ⟨z, stk₀'''⟩⟩
  · have hok_0c : ∀ w ∈ suf0, ∀ π ∈ T123_321, List.ListAvoidsPattern π [w, 0, c] := fun w hw ↦ by
      have hw_ne0 : w ≠ 0 := fun h ↦
        (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_cons.mp hnodup).2).2.1).1 (h ▸ hw)
      exact avoids_T123_321_triple_of_not_mono (by omega) (by omega)
    rcases stackSortWithAux_bottom_pair_eq T123_321 0 c suf0 [] hok_0c with
      ⟨out_end, top_end, _, heq_end⟩
    simp only [List.nil_append] at heq_end
    refine ⟨out_pre ++ pop₀ ++ (out_end ++ top_end), [c], ?_, Or.inl rfl⟩
    rw [hpush_c, heq_pre, heq_push0]
    simp only [List.nil_append, List.cons_append]
    rw [heq_end]; simp [List.append_assoc]
  · have hcy : c < y := hstk₀'_gt y List.mem_cons_self
    have hy_pre : y ∈ pre0 := by
      have hm_pre := (List.stackSortWithAux_sublist_of_reachable hr_pre).mem
        (by simp [htop₀_eq] : y ∈ (top₀ ++ [c]).reverse ++ [])
      simp only [List.mem_append] at hm_pre
      rcases hm_pre with h | h
      · simp at h; omega
      · exact h
    have hok_0yc : ∀ w ∈ suf0, ∀ π ∈ T123_321, List.ListAvoidsPattern π [w, 0, y, c] :=
      fun w hw π hπ ↦ by
        have hw_ne0 : w ≠ 0 := fun h ↦
          (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_cons.mp hnodup).2).2.1).1 (h ▸ hw)
        have hwy : w < y := by
          have hw_ney : w ≠ y := fun h ↦
            disjoint_of_nodup_append (List.nodup_cons.mp hnodup).2
              (h ▸ hy_pre) (List.mem_cons_of_mem 0 hw)
          by_contra hle
          rcases List.append_of_mem hy_pre with ⟨p₁, p₂, rfl⟩
          rcases List.append_of_mem hw with ⟨s₁, s₂, rfl⟩
          have h123' : List.ListAvoidsPattern perm123
              (c :: ((p₁ ++ y :: p₂) ++ 0 :: (s₁ ++ w :: s₂))) := h123
          have hp123 := perm123_of_append (p₁ := []) (p₂ := p₁) (p₃ := p₂ ++ 0 :: s₁) (p₄ := s₂)
            hcy (lt_of_le_of_ne (Nat.le_of_not_gt hle) hw_ney.symm)
          exact h123' (by simpa [List.append_assoc] using hp123)
        rcases (mem_T123_321_iff π).mp hπ with rfl | rfl
        · rw [List.listAvoidsPattern_iff, listContainsPattern_perm123_iff]
          rintro ⟨i, j, k, hij, hjk, h1, h2⟩
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2 <;> omega
        · rw [List.listAvoidsPattern_iff, listContainsPattern_perm321_iff]
          rintro ⟨i, j, k, hij, hjk, h1, h2⟩
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2; omega
    have hn1_imp : n - 1 ∈ pre0 → y = n - 1 := fun hn1_pre ↦ by
      by_contra hy_ne
      have hyM : y < n - 1 := by
        have := hlt y (List.mem_cons_of_mem c (List.mem_append_left (0 :: suf0) hy_pre)); omega
      have hnod_pre0 : (pre0.reverse ++ ([] ++ [c])).Nodup := by
        have hrev : (c :: pre0).reverse = pre0.reverse ++ [c] := by simp
        rw [List.nil_append, ← hrev]
        exact List.nodup_reverse.mpr
          (List.nodup_cons.mpr ⟨fun h ↦ (List.nodup_cons.mp hnodup).1 (List.mem_append_left _ h),
            (List.nodup_append.mp (List.nodup_cons.mp hnodup).2).1⟩)
      have hle_pre0 : ∀ z ∈ pre0 ++ ([] ++ [c]), z ≤ n - 1 := fun z hz ↦ by
        simp only [List.mem_append, List.nil_append, List.mem_singleton] at hz
        rcases hz with h | rfl
        · exact Nat.le_sub_one_of_lt (hlt z (List.mem_cons_of_mem c (List.mem_append_left _ h)))
        · omega
      have h123_yM : ∀ {rem stk},
          List.StackSortReachable T123_321 (pre0, [] ++ [c]) (rem, stk) →
          n - 1 ∈ rem → y ∈ stk → False := fun {rem stk} hreach hn1_rem hy_stk ↦ by
        have hsub : (stk.reverse ++ rem).Sublist (c :: pre0) := by
          simpa using List.stackSortWithAux_sublist_of_reachable hreach
        rcases List.append_of_mem (List.mem_reverse.mpr hy_stk) with ⟨s₁, s₂, hs_eq⟩
        rcases List.append_of_mem hn1_rem with ⟨r₁, r₂, hr_eq⟩
        have hpair : [y, n - 1].Sublist (c :: pre0) := by
          refine List.Sublist.trans ?_ hsub
          rw [hs_eq, hr_eq]
          have h1 : [y].Sublist (s₁ ++ y :: s₂) := by simp
          have h2 : [n - 1].Sublist (r₁ ++ (n - 1) :: r₂) := by simp
          exact h1.append h2
        have hpair_pre : [y, n - 1].Sublist pre0 := by
          cases hpair with
          | cons _ h' => exact h'
          | cons_cons _ => omega
        have htriple : [c, y, n - 1].Sublist (c :: (pre0 ++ 0 :: suf0)) :=
          ((List.sublist_append_left [y, n - 1] (0 :: suf0)).trans
            (hpair_pre.append_right (0 :: suf0))).cons_cons c
        exact h123 ((listContainsPattern_perm123_triple hcy hyM).of_sublist htriple)
      have h123_ab : ∀ {rem stk : List ℕ} {a d : ℕ},
          List.StackSortReachable T123_321 (pre0, [] ++ [c]) (rem, stk) →
          [a, d].Sublist (stk.reverse ++ rem) → a < d → a ≤ c :=
        fun {rem stk a d} hreach hsub_a had ↦ by
          have hsub : (stk.reverse ++ rem).Sublist (c :: pre0) := by
            simpa using List.stackSortWithAux_sublist_of_reachable hreach
          have had_cpre : [a, d].Sublist (c :: pre0) := hsub_a.trans hsub
          by_contra hca
          have hca' : c < a := by omega
          have ha_pre0 : [a, d].Sublist pre0 := by
            cases had_cpre with
            | cons _ h' => exact h'
            | cons_cons _ => omega
          have htriple : [c, a, d].Sublist (c :: (pre0 ++ 0 :: suf0)) :=
            ((List.sublist_append_left [a, d] (0 :: suf0)).trans
              (ha_pre0.append_right (0 :: suf0))).cons_cons c
          exact h123 ((listContainsPattern_perm123_triple hca' had).of_sublist htriple)
      rcases stack_inv_before_y_bottom hcy hyM h123_yM h123_ab
        (List.StackSortReachable.refl pre0 ([] ++ [c])) hr_pre
        hnod_pre0 hle_pre0 (listAvoidsPattern_T123_321_of_le_two (by simp)) ⟨[], rfl⟩
        (fun _ _ _ heq ↦ by have := congrArg List.length heq; simp at this; omega)
        (fun hnot_m ↦ False.elim (hnot_m (by simp [hn1_pre]))) with
        ⟨_, _, _, _, h1_end, h2_end⟩
      by_cases hm_end : n - 1 ∈ ([] : List ℕ) ++ (top₀ ++ [c])
      · have := h1_end hm_end pop₀ [] (by simp [htop₀_eq])
        cases this
      · exact (h2_end hm_end).2 pop₀ [] (by simp [htop₀_eq]) rfl
    rcases stackSortWithAux_base_cases T123_321 0 [y, c] suf0 [] le_rfl with
      ⟨out_end, top_end, _, heq_end⟩ | ⟨_, _, _, w, hrem_eq, _, _, hnot⟩
    · simp only [List.nil_append] at heq_end
      refine ⟨out_pre ++ pop₀ ++ (out_end ++ top_end), [y, c], ?_,
        Or.inr ⟨y, hcy, hlt y (List.mem_cons_of_mem c (List.mem_append_left _ hy_pre)), hy_pre,
          hn1_imp, rfl⟩⟩
      rw [hpush_c, heq_pre, heq_push0]
      simp only [List.nil_append, List.cons_append]
      rw [heq_end]; simp [List.append_assoc]
    · exact absurd (hok_0yc w (by rw [hrem_eq]; simp)) hnot
  · exfalso
    have hcy : c < y := hstk₀'_gt y List.mem_cons_self
    have hcz : c < z := hstk₀'_gt z (List.mem_cons_of_mem y List.mem_cons_self)
    have hyz : y ≠ z := fun h ↦
      (List.nodup_cons.mp (List.nodup_cons.mp hnod_stk).2).1 (by simp [h])
    by_cases hlt_yz : y < z
    · exact (hall0 perm123 (by decide)) (perm123_of_append (p₁ := []) (p₂ := []) (p₃ := [])
        (p₄ := stk₀''' ++ [c]) (by omega : 0 < y) hlt_yz)
    · exact (hall0 perm321 (by decide)) (perm321_of_append (p₁ := [0]) (p₂ := [])
        (p₃ := stk₀''') (p₄ := []) hcz (lt_of_le_of_ne (Nat.le_of_not_gt hlt_yz) hyz.symm))

private theorem not_avoids231_of_ends_max_first {n x₁ : ℕ} (hx₁ : x₁ < n - 2)
    {s pref_s : List ℕ} (hs_eq : s = pref_s ++ [n - 1, x₁])
    (hn_2 : n - 2 ∈ s) (hs231 : List.ListAvoidsPattern perm231 s) : False := by
  have hn2_in_pref : n - 2 ∈ pref_s := by
    rw [hs_eq] at hn_2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn_2
    rcases hn_2 with h | h | h <;> first | exact h | omega
  rcases List.append_of_mem hn2_in_pref with ⟨p₁, p₂, rfl⟩
  have hx₁' : x₁ < n - 2 := hx₁
  have hp231 := perm231_of_append (a := x₁) (b := n - 2) (c := n - 1)
    (p₁ := p₁) (p₂ := p₂) (p₃ := []) (p₄ := []) (by omega) (by omega)
  exact hs231 (by rw [hs_eq]; simpa using hp231)

/-- For `n ≥ 1`, every `(123, 321)`-sortable permutation `ω` has initial value
`(ω ⟨0, hn⟩).val ∈ {n - 1, n - 2}`. -/
theorem first_val_mem_of_mem_sort123_321 {n : ℕ} (hn : 0 < n) {ω : Equiv.Perm (Fin n)}
    (hω : ω ∈ pairMachineSortable n perm123 perm321) :
    (ω ⟨0, hn⟩).val = n - 1 ∨ (ω ⟨0, hn⟩).val = n - 2 := by
  by_contra hnot; push Not at hnot
  set x₁ := (ω ⟨0, hn⟩).val
  have hx₁_lt : x₁ < n - 2 := by have := (ω ⟨0, hn⟩).isLt; omega
  have hn3 : 3 ≤ n := by omega
  let l := List.ofFn fun j : Fin n ↦ (ω j).val
  have hl_nodup : l.Nodup := ofFn_nodup ω
  have h123 : List.ListAvoidsPattern perm123 l :=
    (List.listAvoidsPattern_ofFn_iff ω perm123).mpr (avoids_perm123_of_mem_sort123_321 hω)
  have hs231 : List.ListAvoidsPattern perm231 (List.stackSortWith T123_321 l) :=
    avoidsPattern_perm231_of_mem_sort123_321 hω
  have hmem_l : ∀ k : ℕ, k < n → k ∈ l := fun k hk ↦
    List.mem_ofFn.mpr ⟨ω.symm ⟨k, hk⟩, by simp⟩
  have hlt_l : ∀ z ∈ l, z < n := fun z hz ↦ by
    rcases List.mem_ofFn.mp hz with ⟨j, rfl⟩; exact (ω j).isLt
  set x₂ := (ω ⟨1, by omega⟩).val
  have hl_cons : l = x₁ :: x₂ :: l.drop 2 := by
    have hlen : l.length = n := by simp [l]
    refine List.ext_getElem (by simp [hlen]; omega) fun i hi₁ hi₂ ↦ ?_
    rcases i with _ | _ | i'
    · simp [l, x₁]
    · simp [l, x₂]
    · simp only [List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
  have hx₁_ne_x₂ : x₁ ≠ x₂ := fun h ↦ by
    have := congrArg Fin.val (ω.injective (Fin.ext h))
    simp at this
  have hx₂_cases : x₂ = n - 1 ∨ x₂ < x₁ := by
    by_contra hnot2; push Not at hnot2
    have hn1_drop : n - 1 ∈ l.drop 2 := by
      have hm := hmem_l (n - 1) (by omega); rw [hl_cons] at hm
      simp only [List.mem_cons] at hm
      rcases hm with h | h | h
      · omega
      · omega
      · exact h
    rcases List.append_of_mem hn1_drop with ⟨d₁, d₂, hd_eq⟩
    have := (ω ⟨1, by omega⟩).isLt
    exact h123 (hl_cons ▸ hd_eq ▸ perm123_of_append (p₁ := []) (p₂ := []) (p₃ := d₁) (p₄ := d₂)
      (lt_of_le_of_ne hnot2.2 hx₁_ne_x₂) (by omega))
  rcases hx₂_cases with hx₂_max | hx₂_lt
  · have hok : ∀ w ∈ l.drop 2, ∀ π ∈ T123_321, List.ListAvoidsPattern π [w, n - 1, x₁] :=
      fun w hw ↦ by
        have hw_ne : w ≠ n - 1 := fun h ↦ by
          have hnod1 := (List.nodup_cons.mp (hl_cons ▸ hl_nodup)).2
          rw [hx₂_max] at hnod1; exact (List.nodup_cons.mp hnod1).1 (h ▸ hw)
        have := hlt_l w (hl_cons ▸ by simp [hw])
        exact avoids_T123_321_triple_of_not_mono (by omega) (by omega)
    rcases stackSortWithAux_bottom_pair_eq T123_321 (n - 1) x₁ (l.drop 2) [] hok with
      ⟨out', top', _, heq_end⟩
    have hs_eq : List.stackSortWith T123_321 l = (out' ++ top') ++ [n - 1, x₁] := by
      rw [List.stackSortWith_def, hl_cons, hx₂_max,
        List.stackSortWithAux_cons_of_push _ _ _ _ (Or.inl rfl),
        List.stackSortWithAux_cons_of_push _ _ _ _
          (Or.inr (listAvoidsPattern_T123_321_of_le_two (by simp)))]
      simpa [List.append_assoc] using heq_end
    exact not_avoids231_of_ends_max_first hx₁_lt hs_eq
      (List.mem_stackSortWith.mpr (hmem_l (n - 2) (by omega))) hs231
  · have h0_in_tail : 0 ∈ x₂ :: l.drop 2 :=
      (List.mem_cons.mp (hl_cons ▸ hmem_l 0 hn)).resolve_left (by omega)
    rcases List.append_of_mem h0_in_tail with ⟨pre0, suf0, htail_eq⟩
    have hl_0 : l = x₁ :: (pre0 ++ 0 :: suf0) := by rw [hl_cons, htail_eq]
    rcases stackSortWithAux_zero_bottom_pair (by omega : 1 ≤ x₁) (by omega) (hl_0 ▸ hl_nodup)
      (fun z hz ↦ hlt_l z (hl_0 ▸ hz)) (hl_0 ▸ h123) with
      ⟨pref_s, tail_s, hs_zero, rfl | ⟨y, hx₁y, hyn, hy_pre, hn1_imp, rfl⟩⟩
    · rw [← hl_0] at hs_zero
      have hs_nodup : (List.stackSortWith T123_321 l).Nodup := hl_nodup.stackSortWith
      have hn1_in_pref : n - 1 ∈ pref_s := by
        have hm : n - 1 ∈ pref_s ++ 0 :: [x₁] :=
          hs_zero ▸ List.mem_stackSortWith.mpr (hmem_l (n - 1) (by omega))
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h <;> first | exact h | omega
      have hhead_n1 : ∃ rest_s : List ℕ, pref_s = (n - 1) :: rest_s := by
        cases pref_s with
        | nil => simp at hn1_in_pref
        | cons a rest_s =>
          by_cases ha : a = n - 1
          · exact ⟨rest_s, by subst ha; rfl⟩
          · exfalso
            have hn1_rest := (List.mem_cons.mp hn1_in_pref).resolve_left (Ne.symm ha)
            have ha_lt : a < n - 1 := by
              have := hlt_l a (List.mem_stackSortWith.mp (by rw [hs_zero]; simp)); omega
            have ha_pos : 0 < a := by
              have hne : a ≠ 0 := fun h ↦ by
                subst h; exact (List.nodup_cons.mp (hs_zero ▸ hs_nodup)).1 (by simp)
              omega
            rcases List.append_of_mem hn1_rest with ⟨r₁, r₂, rfl⟩
            exact hs231 (hs_zero ▸ perm231_of_append (p₁ := []) (p₂ := r₁) (p₃ := r₂)
              (p₄ := [x₁]) ha_pos ha_lt)
      rcases hhead_n1 with ⟨rest_s, rfl⟩
      rcases List.append_of_mem (hmem_l (n - 1) (by omega)) with ⟨preM, sufM, hl_M⟩
      have hpreM_ne : preM ≠ [] := by
        rintro rfl; have := congrArg List.head? (hl_cons.symm.trans hl_M); simp at this; omega
      have hpreM_split := (List.dropLast_append_getLast hpreM_ne).symm
      set preM' := preM.dropLast
      set u := preM.getLast hpreM_ne
      have hu_lt : u < n - 2 := by
        have hnod_M : (preM ++ (n - 1) :: sufM).Nodup := hl_M ▸ hl_nodup
        have hu_mem : u ∈ preM := List.getLast_mem hpreM_ne
        have hu_ne_n1 : u ≠ n - 1 := fun h ↦
          disjoint_of_nodup_append hnod_M hu_mem (h ▸ List.mem_cons_self)
        have hu_lt_n : u < n := hlt_l u (hl_M ▸ List.mem_append_left _ hu_mem)
        cases hpre_eq : preM' with
        | nil =>
          have hl_u : l = u :: (n - 1) :: sufM := by simpa [hpreM_split, hpre_eq] using hl_M
          have := (List.cons.inj (hl_cons.symm.trans hl_u)).1; omega
        | cons z zs =>
          have hl_z : l = z :: (zs ++ u :: (n - 1) :: sufM) := by
            rw [hl_M, hpreM_split, hpre_eq, List.append_assoc]; rfl
          have hxz : x₁ = z := (List.cons.inj (hl_cons.symm.trans hl_z)).1; subst hxz
          have hx₁_in_preM' : x₁ ∈ preM' := by rw [hpre_eq]; exact List.mem_cons_self
          rcases List.append_of_mem hx₁_in_preM' with ⟨q₁, q₂, hq_eq⟩
          have hu_ne_x₁ : u ≠ x₁ := fun h ↦ by
            have hnod_p := (List.nodup_append.mp hnod_M).1; rw [hpreM_split, hq_eq, h] at hnod_p
            exact disjoint_of_nodup_append hnod_p (by simp) List.mem_cons_self
          by_contra hle
          exact h123 (hl_M ▸ hpreM_split ▸ hq_eq ▸ perm123_of_append
            (p₁ := q₁) (p₂ := q₂) (p₃ := []) (p₄ := sufM)
            (lt_of_le_of_ne (by omega) hu_ne_x₁.symm) (by omega))
      have hl_M' : l = preM' ++ u :: (n - 1) :: sufM := by
        rw [hl_M, hpreM_split, List.append_assoc]; rfl
      rcases exists_reach_split T123_321 preM' (u :: (n - 1) :: sufM) [] le_rfl with
        ⟨out₁, stk₁, _, heq₁, hperm₁⟩
      rcases exists_push_step T123_321 u ((n - 1) :: sufM) stk₁ with
        ⟨pop₁, stk₂, _, heq₂, hstk₁_eq, hok_u⟩
      rcases exists_push_step T123_321 (n - 1) sufM (u :: stk₂) with
        ⟨pop₂, stk₃, _, heq₃, hu_stk₂_eq, _⟩
      have hs_M : List.stackSortWith T123_321 l =
          (out₁ ++ pop₁ ++ pop₂) ++ List.stackSortWithAux T123_321 sufM ((n - 1) :: stk₃) := by
        rw [List.stackSortWith_def, hl_M', heq₁, heq₂, heq₃]; simp only [List.append_assoc]
      have hperm_all : ((out₁ ++ pop₁ ++ pop₂) ++ stk₃.reverse).Perm (preM' ++ [u]) := by
        have hp_u : (stk₃.reverse ++ pop₂.reverse).Perm (stk₂.reverse ++ [u]) := by
          have h := congrArg List.reverse hu_stk₂_eq
          simp only [List.reverse_cons, List.reverse_append] at h
          rw [h]
        have hp1 : ((out₁ ++ pop₁ ++ pop₂) ++ stk₃.reverse).Perm
            ((out₁ ++ (pop₁ ++ stk₂).reverse) ++ [u]) := by
          have hrev12 : (pop₁ ++ pop₂).Perm (pop₂.reverse ++ pop₁.reverse) := by
            simpa [List.reverse_append] using (List.reverse_perm (pop₁ ++ pop₂)).symm
          have h1 := List.Perm.append_right stk₃.reverse hrev12
          have h2 : ((pop₂.reverse ++ pop₁.reverse) ++ stk₃.reverse).Perm
              ((stk₃.reverse ++ pop₂.reverse) ++ pop₁.reverse) := by
            simpa [List.append_assoc] using List.perm_append_comm_assoc
              (l₁ := pop₂.reverse ++ pop₁.reverse) (l₂ := stk₃.reverse) (l₃ := ([] : List ℕ))
          have h3 := (h1.trans h2).trans (hp_u.append_right pop₁.reverse)
          have h4 : ((stk₂.reverse ++ [u]) ++ pop₁.reverse).Perm
              ((stk₂.reverse ++ pop₁.reverse) ++ [u]) := by
            have := List.perm_append_comm_assoc (l₁ := [u]) (l₂ := pop₁.reverse)
              (l₃ := ([] : List ℕ))
            simpa [List.append_assoc] using this.append_left stk₂.reverse
          simpa [List.reverse_append, List.append_assoc] using
            List.Perm.append_left out₁ (h3.trans h4)
        rw [hstk₁_eq] at hperm₁
        simpa using hp1.trans (hperm₁.append_right [u])
      have hout_empty : out₁ ++ pop₁ ++ pop₂ = [] := by
        cases h : out₁ ++ pop₁ ++ pop₂ with
        | nil => rfl
        | cons b bs =>
          exfalso
          have hb_preM : b ∈ preM := by
            rw [hpreM_split]; exact hperm_all.mem_iff.mp (by rw [h]; exact List.mem_cons_self)
          have := congrArg List.head? (hs_zero.symm.trans (hs_M.trans (by rw [h])))
          simp at this
          exact disjoint_of_nodup_append (hl_M ▸ hl_nodup) hb_preM (this.symm ▸ List.mem_cons_self)
      have hout_parts : out₁ = [] ∧ pop₁ = [] ∧ pop₂ = [] := by
        have h12 := List.append_eq_nil_iff.mp hout_empty
        have h1 := List.append_eq_nil_iff.mp h12.1
        exact ⟨h1.1, h1.2, h12.2⟩
      have hstk₃_eq : stk₃ = u :: stk₂ := by
        rw [hout_parts.2.2, List.nil_append] at hu_stk₂_eq; exact hu_stk₂_eq.symm
      have hperm₂ : stk₂.reverse.Perm preM' := by
        have hp := hperm₁
        rw [hout_parts.1, hstk₁_eq, hout_parts.2.1] at hp
        simpa using hp
      have hs_tail : List.stackSortWithAux T123_321 sufM ((n - 1) :: u :: stk₂) =
          (n - 1) :: rest_s ++ 0 :: [x₁] := by
        have h := hs_zero.symm.trans hs_M
        rw [hout_empty, List.nil_append, hstk₃_eq] at h; exact h.symm
      have hn2_sufM : n - 2 ∈ sufM := by
        by_contra hn2_not
        have hn2_preM : n - 2 ∈ preM := by
          have hm := hmem_l (n - 2) (by omega); rw [hl_M] at hm
          simp only [List.mem_append, List.mem_cons] at hm
          rcases hm with h | h | h <;> first | exact h | omega | exact absurd h hn2_not
        rcases List.append_of_mem hn2_preM with ⟨a₁, a₂, ha_eq⟩
        have hx₁_a₁ : x₁ ∈ a₁ := by
          have h0 := congrArg List.head? (hl_cons.symm.trans (hl_M.trans (by rw [ha_eq])))
          cases a₁ with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.head?_cons,
              Option.some.injEq] at h0
            exact absurd h0 hnot.2
          | cons z zs =>
            simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
            subst h0; exact List.mem_cons_self
        rcases List.append_of_mem hx₁_a₁ with ⟨b₁, b₂, rfl⟩
        exact h123 (hl_M ▸ ha_eq ▸ perm123_of_append (p₁ := b₁) (p₂ := b₂) (p₃ := a₂)
          (p₄ := sufM) hx₁_lt (by omega))
      cases sufM with
      | nil => cases hn2_sufM
      | cons w sufM' =>
        have hnot_w : ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π (w :: (n - 1) :: u :: stk₂) := by
          intro hall
          rw [List.stackSortWithAux_cons_of_push T123_321 w sufM' ((n - 1) :: u :: stk₂)
            (Or.inr hall)] at hs_tail
          have hn1_pos : (List.stackSortWithAux T123_321 sufM'
              (w :: (n - 1) :: u :: stk₂)).idxOf (n - 1) = 0 := by
            rw [hs_tail]; simp
          have hnod_w_stk : ((w :: (n - 1) :: u :: stk₂).reverse ++ sufM').Nodup :=
            (List.stackSortWithAux_perm T123_321 sufM' (w :: (n - 1) :: u :: stk₂)).nodup_iff.mp
              (hs_tail ▸ hs_zero ▸ hs_nodup)
          have hw_lt := List.idxOf_lt_of_above_in_stack T123_321 hnod_w_stk
            (by simp : w :: (n - 1) :: u :: stk₂ = [] ++ w :: [] ++ (n - 1) :: u :: stk₂)
          omega
        have hw_lt : w < n - 1 := by
          have hne : w ≠ n - 1 := fun h ↦
            (List.nodup_cons.mp (List.nodup_append.mp (hl_M ▸ hl_nodup)).2.1).1 (by simp [h])
          have := hlt_l w (hl_M ▸ by simp); omega
        have hstk_lt : ∀ z ∈ u :: stk₂, z < n - 1 := fun z hz ↦ by
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz_stk
          · omega
          · have hz_preM : z ∈ preM := by
              rw [hpreM_split]; exact List.mem_append_left [u] (hperm₂.mem_iff.mp
                (List.mem_reverse.mpr hz_stk))
            have hne : z ≠ n - 1 := fun h ↦
              disjoint_of_nodup_append (hl_M ▸ hl_nodup) hz_preM (h ▸ List.mem_cons_self)
            have := hlt_l z (hl_M ▸ List.mem_append_left _ hz_preM); omega
        have hnot_w_stk : ¬ ∀ π ∈ T123_321, List.ListAvoidsPattern π (w :: u :: stk₂) := by
          intro hall
          have hnod_u_tail : (u :: (n - 1) :: w :: sufM').Nodup :=
            (List.nodup_append.mp (hl_M' ▸ hl_nodup)).2.1
          have hw_neu : w ≠ u := fun h ↦
            (List.nodup_cons.mp hnod_u_tail).1 (by simp [h])
          by_cases hw_eq : w = n - 2
          · apply hnot_w
            intro π hπ
            have hstk_lt_w : ∀ z ∈ u :: stk₂, z < w := fun z hz ↦ by
              have hlt_z := hstk_lt z hz
              have hne_w : z ≠ w := by
                rcases List.mem_cons.mp hz with rfl | hz_stk
                · exact hw_neu.symm
                · have hz_preM' : z ∈ preM' := hperm₂.mem_iff.mp (List.mem_reverse.mpr hz_stk)
                  exact fun h ↦
                    disjoint_of_nodup_append (hl_M' ▸ hl_nodup) hz_preM' (by simp [h])
              omega
            rcases (mem_T123_321_iff π).mp hπ with rfl | rfl
            · intro hcon
              rcases (listContainsPattern_perm123_iff _).mp hcon with ⟨i, j, k, hij, hjk, h1, h2⟩
              rcases k with ⟨_ | _ | k', hk⟩
              · simp at hij hjk
              · simp only [Fin.lt_def] at hij hjk; omega
              · simp only [List.getElem_cons_succ] at h2
                have hk_lt : (u :: stk₂)[k']'(by simp only [List.length_cons] at hk ⊢; omega) < w :=
                  hstk_lt_w _ (List.getElem_mem _)
                have hj_lt : (w :: (n - 1) :: u :: stk₂)[j.val] < w := lt_trans h2 hk_lt
                have hi_lt : (w :: (n - 1) :: u :: stk₂)[i.val] < w := lt_trans h1 hj_lt
                rcases i with ⟨_ | _ | i', hi⟩
                · simp at hi_lt
                · simp at hi_lt; omega
                · rcases j with ⟨_ | _ | j', hj⟩
                  · simp at hij
                  · simp at hij
                  · simp only [List.getElem_cons_succ] at h1
                    have hu_ok : List.ListAvoidsPattern perm123 (u :: stk₂) := by
                      rcases hok_u with hnil | hall_u
                      · rw [hnil]
                        exact listAvoidsPattern_T123_321_of_le_two (by simp) perm123 (by decide)
                      · exact hall_u perm123 (by decide)
                    exact hu_ok ((listContainsPattern_perm123_iff _).mpr
                      ⟨⟨i', by simp only [List.length_cons] at hi ⊢; omega⟩,
                        ⟨j', by simp only [List.length_cons] at hj ⊢; omega⟩,
                        ⟨k', by simp only [List.length_cons] at hk ⊢; omega⟩,
                        Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hij; omega),
                        Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hjk; omega),
                        h1, h2⟩)
            · intro hcon
              rcases (listContainsPattern_perm321_iff _).mp hcon with ⟨i, j, k, hij, hjk, h1, h2⟩
              rcases j with ⟨_ | _ | j', hj⟩
              · simp at hij
              · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h2
                rcases i with ⟨_ | _ | i', hi⟩
                · simp only [List.getElem_cons_zero] at h2; omega
                · simp at hij
                · simp only [List.getElem_cons_succ] at h2
                  have hi' : i' < (u :: stk₂).length := by
                    simp only [List.length_cons] at hi ⊢; omega
                  have := hstk_lt _ (List.getElem_mem hi')
                  omega
              · rcases k with ⟨_ | _ | k', hk⟩
                · simp at hjk
                · simp at hjk
                · simp only [List.getElem_cons_succ] at h1
                  have hj_mem :
                      (u :: stk₂)[j']'(by simp only [List.length_cons] at hj ⊢; omega) ∈
                        u :: stk₂ :=
                    List.getElem_mem _
                  have hj_lt_w :
                      (u :: stk₂)[j']'(by simp only [List.length_cons] at hj ⊢; omega) < w :=
                    hstk_lt_w _ hj_mem
                  rcases i with ⟨_ | _ | i', hi⟩
                  · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h2
                    exact hall perm321 (by decide) ((listContainsPattern_perm321_iff _).mpr
                      ⟨⟨0, by simp⟩,
                        ⟨j' + 1, by simp only [List.length_cons] at hj ⊢; omega⟩,
                        ⟨k' + 1, by simp only [List.length_cons] at hk ⊢; omega⟩,
                        Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j'),
                        Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hjk; omega),
                        h1, h2⟩)
                  · exact hall perm321 (by decide) ((listContainsPattern_perm321_iff _).mpr
                      ⟨⟨0, by simp⟩,
                        ⟨j' + 1, by simp only [List.length_cons] at hj ⊢; omega⟩,
                        ⟨k' + 1, by simp only [List.length_cons] at hk ⊢; omega⟩,
                        Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j'),
                        Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hjk; omega),
                        h1, hj_lt_w⟩)
                  · simp only [List.getElem_cons_succ] at h2
                    exact hall perm321 (by decide) ((listContainsPattern_perm321_iff _).mpr
                      ⟨⟨i' + 1, by simp only [List.length_cons] at hi ⊢; omega⟩,
                        ⟨j' + 1, by simp only [List.length_cons] at hj ⊢; omega⟩,
                        ⟨k' + 1, by simp only [List.length_cons] at hk ⊢; omega⟩,
                        Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hij; omega),
                        Fin.mk_lt_mk.mpr (by simp only [Fin.lt_def] at hjk; omega),
                        h1, h2⟩)
          · have hn2_sufM' : n - 2 ∈ sufM' :=
              (List.mem_cons.mp hn2_sufM).resolve_left (Ne.symm hw_eq)
            have hwu : w < u := by
              by_contra hle
              rcases List.append_of_mem hn2_sufM' with ⟨s₁, s₂, rfl⟩
              have hp123 := perm123_of_append (a := u) (b := w) (c := n - 2)
                (p₁ := preM') (p₂ := [n - 1]) (p₃ := s₁)
                (p₄ := s₂) (lt_of_le_of_ne (by omega) hw_neu.symm) (by omega)
              exact h123 (hl_M' ▸ by simpa [List.append_assoc] using hp123)
            have hx₁_preM' : x₁ ∈ preM' := by
              cases hpre_eq : preM' with
              | nil =>
                have hl_u : l = u :: (n - 1) :: w :: sufM' := by
                  rw [hl_M', hpre_eq]; rfl
                have := congrArg (fun s ↦ s.tail.head?) (hl_cons.symm.trans hl_u)
                simp at this
                have := (ω ⟨0, hn⟩).isLt
                omega
              | cons z zs =>
                have hl_z : l = z :: (zs ++ u :: (n - 1) :: w :: sufM') := by
                  rw [hl_M', hpre_eq]; rfl
                have hxz : x₁ = z := (List.cons.inj (hl_cons.symm.trans hl_z)).1
                subst hxz; exact List.mem_cons_self
            have hux₁ : u < x₁ := by
              have hu_nex₁ : u ≠ x₁ := fun h ↦
                disjoint_of_nodup_append (hl_M' ▸ hl_nodup) (h ▸ hx₁_preM') List.mem_cons_self
              by_contra hle
              rcases List.append_of_mem hx₁_preM' with ⟨q₁, q₂, hq_eq⟩
              have hp123 := perm123_of_append (a := x₁) (b := u) (c := n - 1)
                (p₁ := q₁) (p₂ := q₂) (p₃ := [])
                (p₄ := w :: sufM') (lt_of_le_of_ne (by omega) hu_nex₁.symm) (by omega)
              exact h123 (hl_M' ▸ hq_eq ▸ by simpa [List.append_assoc] using hp123)
            have hx₁_stk₂ : x₁ ∈ stk₂ :=
              List.mem_reverse.mp (hperm₂.mem_iff.mpr hx₁_preM')
            rcases List.append_of_mem hx₁_stk₂ with ⟨t₁, t₂, rfl⟩
            exact hall perm123 (by decide) (perm123_of_append (p₁ := []) (p₂ := []) (p₃ := t₁)
              (p₄ := t₂) hwu hux₁)
        have hs_u : List.stackSortWith T123_321 l =
            (n - 1) :: u :: List.stackSortWithAux T123_321 (w :: sufM') stk₂ := by
          rw [hs_M, hout_empty, List.nil_append, hstk₃_eq,
            List.stackSortWithAux_cons_of_pop T123_321 w (n - 1) sufM' (u :: stk₂) hnot_w,
            List.stackSortWithAux_cons_of_pop T123_321 w u sufM' stk₂ hnot_w_stk]
        have hn2_in_rest : n - 2 ∈ rest_s := by
          have hm : n - 2 ∈ ((n - 1) :: rest_s) ++ 0 :: [x₁] :=
            hs_zero ▸ List.mem_stackSortWith.mpr (hmem_l (n - 2) (by omega))
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with (h | h) | h | h <;> first | exact h | (have := hx₁_lt; omega)
        have hu_in_rest : u ∈ rest_s := by
          have h1 := congrArg List.tail (hs_zero.symm.trans hs_u)
          simp only [List.cons_append, List.tail_cons] at h1
          have hnod_r : (rest_s ++ 0 :: [x₁]).Nodup := (List.nodup_cons.mp (hs_zero ▸ hs_nodup)).2
          have hm : u ∈ rest_s ++ 0 :: [x₁] := by rw [h1]; exact List.mem_cons_self
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h_u0 | h_ux1
          · exact h
          · exfalso
            have h0_eq : (rest_s ++ 0 :: [x₁])[0]'(by rw [h1]; simp) =
                (rest_s ++ 0 :: [x₁])[rest_s.length]'(by simp) := by
              have h0_lhs : (rest_s ++ 0 :: [x₁])[0]'(by rw [h1]; simp) = 0 := by
                simp only [h1, h_u0, List.getElem_cons_zero]
              rw [h0_lhs]; simp
            have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnod_r)
              (a₁ := ⟨0, by rw [h1]; simp⟩) (a₂ := ⟨rest_s.length, by simp⟩) h0_eq)
            cases rest_s with
            | nil => simp at hn2_in_rest
            | cons _ _ => simp at this
          · exfalso
            have hx_eq : (rest_s ++ 0 :: [x₁])[0]'(by rw [h1]; simp) =
                (rest_s ++ 0 :: [x₁])[rest_s.length + 1]'(by simp) := by
              have hx_lhs : (rest_s ++ 0 :: [x₁])[0]'(by rw [h1]; simp) = x₁ := by
                simp only [h1, h_ux1, List.getElem_cons_zero]
              rw [hx_lhs]; simp
            have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnod_r)
              (a₁ := ⟨0, by rw [h1]; simp⟩) (a₂ := ⟨rest_s.length + 1, by simp⟩) hx_eq)
            simp at this
        have hu_pos : 0 < u := by
          have hnod_r := (List.nodup_cons.mp (hs_zero ▸ hs_nodup)).2
          have hne : u ≠ 0 := fun h ↦
            disjoint_of_nodup_append hnod_r (h ▸ hu_in_rest) List.mem_cons_self
          omega
        have hidx_u_n2 : (List.stackSortWith T123_321 l).idxOf u <
            (List.stackSortWith T123_321 l).idxOf (n - 2) := by
          rw [hs_u, List.idxOf_cons_ne _ (by omega : n - 1 ≠ u),
            List.idxOf_cons_ne _ (by omega : n - 1 ≠ n - 2), List.idxOf_cons_self,
            List.idxOf_cons_ne _ (by omega : u ≠ n - 2)]
          exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
        exact hs231 (listContainsPattern_perm231_of_idxOf
          (by rw [hs_u]; simp)
          (List.mem_stackSortWith.mpr (hmem_l (n - 2) (by omega)))
          (List.mem_stackSortWith.mpr (hmem_l 0 hn))
          hu_pos (by have := hu_lt; have := hx₁_lt; omega) hidx_u_n2
          (hs_zero ▸ idxOf_lt_of_prefix_mem (hs_zero ▸ hs_nodup)
            (List.mem_cons_of_mem (n - 1) hn2_in_rest) List.mem_cons_self))
    · rw [← hl_0] at hs_zero
      have hy_n1 : y = n - 1 := by
        have hm := hmem_l (n - 1) (by omega); rw [hl_0] at hm
        simp only [List.mem_cons, List.mem_append] at hm
        rcases hm with h | h | h | hn1_suf
        · omega
        · exact hn1_imp h
        · omega
        · by_contra hy_ne
          rcases List.append_of_mem hy_pre with ⟨p₁, p₂, rfl⟩
          rcases List.append_of_mem hn1_suf with ⟨s₁, s₂, rfl⟩
          have h123' : List.ListAvoidsPattern perm123
              (x₁ :: ((p₁ ++ y :: p₂) ++ 0 :: (s₁ ++ (n - 1) :: s₂))) := by
            rwa [hl_0] at h123
          have hy_lt_n1 : y < n - 1 := by omega
          have hp123 := perm123_of_append (p₁ := []) (p₂ := p₁) (p₃ := p₂ ++ 0 :: s₁) (p₄ := s₂)
            hx₁y hy_lt_n1
          exact h123' (by simpa [List.append_assoc] using hp123)
      subst hy_n1
      have hs_zero' : List.stackSortWith T123_321 l = (pref_s ++ [0]) ++ [n - 1, x₁] := by
        simpa [List.append_assoc] using hs_zero
      exact not_avoids231_of_ends_max_first hx₁_lt hs_zero'
        (List.mem_stackSortWith.mpr (hmem_l (n - 2) (by omega))) hs231

/-- The permutation `213` on `Fin 3` (`[1, 0, 2]` in 0-indexed values). -/
def perm213_fin3 : Equiv.Perm (Fin 3) := PatternPerm.perm213.perm

/-- Concrete `n = 3` witness: `perm213_fin3` belongs to `Sort_3(123, 321)` and has final value
`2 ∉ {0, 1}`. -/
theorem counterexample_lemma_end_fin3 :
    perm213_fin3 ∈ pairMachineSortable 3 perm123 perm321 ∧
      (perm213_fin3 ⟨2, by decide⟩).val = 2 ∧
      ¬ ((perm213_fin3 ⟨2, by decide⟩).val = 0 ∨ (perm213_fin3 ⟨2, by decide⟩).val = 1) := by
  decide

/-- For every `n ≥ 1` with `n ≠ 3`, any `(123, 321)`-sortable permutation `ω` has final value
`(ω ⟨n - 1, _⟩).val ∈ {0, 1}`. -/
theorem last_val_mem_of_mem_sort123_321 {n : ℕ} (hn : 0 < n) (hne : n ≠ 3)
    {ω : Equiv.Perm (Fin n)} (hω : ω ∈ pairMachineSortable n perm123 perm321) :
    (ω ⟨n - 1, by omega⟩).val = 0 ∨ (ω ⟨n - 1, by omega⟩).val = 1 := by
  by_cases hn2 : n ≤ 2
  · have := (ω ⟨n - 1, by omega⟩).isLt; omega
  · have hn4 : 4 ≤ n := by omega
    by_contra hnot; push Not at hnot
    set xn := (ω ⟨n - 1, by omega⟩).val
    have hxn_ge : 2 ≤ xn := by omega
    have hxn_lt : xn < n := (ω ⟨n - 1, by omega⟩).isLt
    let l := List.ofFn fun j : Fin n ↦ (ω j).val
    have hl_nodup : l.Nodup := ofFn_nodup ω
    have h123 : List.ListAvoidsPattern perm123 l :=
      (List.listAvoidsPattern_ofFn_iff ω perm123).mpr (avoids_perm123_of_mem_sort123_321 hω)
    have hs231 : List.ListAvoidsPattern perm231 (List.stackSortWith T123_321 l) :=
      avoidsPattern_perm231_of_mem_sort123_321 hω
    have hmem_l : ∀ k : ℕ, k < n → k ∈ l := fun k hk ↦
      List.mem_ofFn.mpr ⟨ω.symm ⟨k, hk⟩, by simp⟩
    have hlt_l : ∀ z ∈ l, z < n := fun z hz ↦ by
      rcases List.mem_ofFn.mp hz with ⟨j, rfl⟩; exact (ω j).isLt
    set x₁ := (ω ⟨0, hn⟩).val
    have hx₁_cases := first_val_mem_of_mem_sort123_321 hn hω
    have hx₁_ge : 2 ≤ x₁ := by
      have : (ω ⟨0, hn⟩).val = n - 1 ∨ (ω ⟨0, hn⟩).val = n - 2 := hx₁_cases
      omega
    have hx₁_lt : x₁ < n := (ω ⟨0, hn⟩).isLt
    have hl_head : l = x₁ :: l.tail := by
      refine List.ext_getElem (by simp [l]; omega) fun i hi₁ hi₂ ↦ ?_
      rcases i with _ | i' <;> simp [l, x₁]
    have h0_tl : 0 ∈ l.tail := (List.mem_cons.mp (hl_head ▸ hmem_l 0 hn)).resolve_left (by omega)
    rcases List.append_of_mem h0_tl with ⟨pre0, suf0, htl_eq⟩
    have hl_0 : l = x₁ :: (pre0 ++ 0 :: suf0) := by rw [hl_head, htl_eq]
    have hxn_ne_x₁ : xn ≠ x₁ := fun h ↦ by
      have hidx := congrArg Fin.val (ω.injective (Fin.ext h))
      simp at hidx; omega
    rcases stackSortWithAux_zero_bottom_pair (by omega : 1 ≤ x₁) hx₁_lt (hl_0 ▸ hl_nodup)
      (fun z hz ↦ hlt_l z (hl_0 ▸ hz)) (hl_0 ▸ h123) with
      ⟨pref_s, tail_s, hs_zero, htail_cases⟩
    rw [← hl_0] at hs_zero
    have hnod_s := hs_zero ▸ hl_nodup.stackSortWith
    have hnot_tail : ∀ z ∈ tail_s, z ≠ 1 ∧ z ≠ xn := by
      rcases htail_cases with rfl | ⟨y, _, _, hy_pre, _, rfl⟩
      · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact ⟨by omega, hxn_ne_x₁.symm⟩
      · have hxn_ney : xn ≠ y := fun h ↦ by
          subst h
          have hl_last : l[n - 1]'(by simp [l]; omega) = xn := by
            simp only [l, xn, List.getElem_ofFn]
          rcases List.append_of_mem hy_pre with ⟨p₁, p₂, rfl⟩
          have hidx_pos : p₁.length + 1 < (x₁ :: (p₁ ++ xn :: p₂)).length := by simp
          have hget_val : (x₁ :: (p₁ ++ xn :: p₂))[p₁.length + 1]'hidx_pos = xn := by simp
          have hnod_p : (x₁ :: (p₁ ++ xn :: p₂)).Nodup :=
            (List.nodup_append.mp (hl_0 ▸ hl_nodup)).1
          have hidx_n := hnod_p.idxOf_getElem (p₁.length + 1) hidx_pos
          rw [hget_val] at hidx_n
          have hl_0' : l = (x₁ :: (p₁ ++ xn :: p₂)) ++ (0 :: suf0) := by
            rw [hl_0]; simp [List.append_assoc]
          have hidx_l : l.idxOf xn = p₁.length + 1 := by
            rw [hl_0', List.idxOf_append_of_mem (by simp : xn ∈ x₁ :: (p₁ ++ xn :: p₂)), hidx_n]
          have hidx_last : l.idxOf xn = n - 1 := by
            have h0 := hl_nodup.idxOf_getElem (n - 1) (by simp [l]; omega)
            rwa [hl_last] at h0
          have hlen_tot : (x₁ :: (p₁ ++ xn :: p₂)).length + (0 :: suf0).length = n := by
            have := congrArg List.length hl_0
            simp only [List.length_cons, List.length_append, List.length_ofFn, l] at this
            simp only [List.length_cons, List.length_append]
            omega
          simp only [List.length_cons, List.length_append] at hlen_tot
          omega
        intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨by omega, hxn_ney.symm⟩
        · exact ⟨by omega, hxn_ne_x₁.symm⟩
    have h1_pref : 1 ∈ pref_s := by
      have hm : 1 ∈ pref_s ++ 0 :: tail_s :=
        hs_zero ▸ List.mem_stackSortWith.mpr (hmem_l 1 (by omega))
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with h | h | h <;> first | exact h | omega | exact absurd rfl (hnot_tail 1 h).1
    have hxn_pref : xn ∈ pref_s := by
      have hm : xn ∈ pref_s ++ 0 :: tail_s :=
        hs_zero ▸ List.mem_stackSortWith.mpr (hmem_l xn hxn_lt)
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with h | h | h <;> first | exact h | omega | exact absurd rfl (hnot_tail xn h).2
    have hidx_1_0 : (List.stackSortWith T123_321 l).idxOf 1 <
        (List.stackSortWith T123_321 l).idxOf 0 := by
      rw [hs_zero]; exact idxOf_lt_of_prefix_mem hnod_s h1_pref List.mem_cons_self
    have hidx_xn_0 : (List.stackSortWith T123_321 l).idxOf xn <
        (List.stackSortWith T123_321 l).idxOf 0 := by
      rw [hs_zero]; exact idxOf_lt_of_prefix_mem hnod_s hxn_pref List.mem_cons_self
    have hl_last : l = l.dropLast ++ [xn] := by
      have hne : l ≠ [] := by simp [l]; omega
      have hlast : l.getLast hne = xn := by rw [List.getLast_eq_getElem]; simp [l, xn]
      rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
    rcases exists_reach_split T123_321 l.dropLast [xn] [] le_rfl with ⟨out_n, stk_n₀, _, heq_n, _⟩
    rcases exists_push_step T123_321 xn [] stk_n₀ with ⟨pop_n, stk_n, _, heq_pushn, _, hok_n⟩
    have hs_n : List.stackSortWith T123_321 l = (out_n ++ pop_n) ++ (xn :: stk_n) := by
      rw [List.stackSortWith_def, hl_last, heq_n, heq_pushn, List.stackSortWithAux_nil,
        List.append_assoc]
    have hnod_n : ((out_n ++ pop_n) ++ (xn :: stk_n)).Nodup := hs_n ▸ hl_nodup.stackSortWith
    have h0_in_stkn : 0 ∈ stk_n := by
      by_contra h0_not
      have h0_pref : 0 ∈ out_n ++ pop_n := by
        have hm : 0 ∈ (out_n ++ pop_n) ++ (xn :: stk_n) :=
          hs_n ▸ List.mem_stackSortWith.mpr (hmem_l 0 hn)
        simp only [List.mem_append, List.mem_cons] at hm
        rcases hm with (h | h) | h | h <;>
          first | exact List.mem_append_left _ h | exact List.mem_append_right _ h |
            omega | exact absurd h h0_not
      have := idxOf_lt_of_prefix_mem hnod_n h0_pref List.mem_cons_self
      rw [← hs_n] at this; omega
    have h1_in_prefn : 1 ∈ out_n ++ pop_n := by
      by_contra h1_not
      have h1_stkn : 1 ∈ stk_n := by
        have hm : 1 ∈ (out_n ++ pop_n) ++ (xn :: stk_n) :=
          hs_n ▸ List.mem_stackSortWith.mpr (hmem_l 1 (by omega))
        simp only [List.mem_append, List.mem_cons] at hm
        rcases hm with (h | h) | h | h
        · exact absurd (List.mem_append_left _ h) h1_not
        · exact absurd (List.mem_append_right _ h) h1_not
        · omega
        · exact h
      have hnod_stkn : stk_n.Nodup :=
        (List.nodup_cons.mp (List.nodup_append.mp hnod_n).2.1).2
      have hidx_10_stkn : stk_n.idxOf 1 < stk_n.idxOf 0 := by
        have h0_not_p : 0 ∉ out_n ++ pop_n := fun h ↦
          disjoint_of_nodup_append hnod_n h (List.mem_cons_of_mem xn h0_in_stkn)
        have h := hidx_1_0
        rw [hs_n, List.idxOf_append_of_notMem h1_not, List.idxOf_append_of_notMem h0_not_p,
          List.idxOf_cons_ne _ (by omega : xn ≠ 1), List.idxOf_cons_ne _ (by omega : xn ≠ 0)] at h
        omega
      rcases List.append_of_mem h1_stkn with ⟨u₁, u₂, hu_eq⟩
      have h0_u₂ : 0 ∈ u₂ := by
        rw [hu_eq] at h1_stkn h0_in_stkn hidx_10_stkn hnod_stkn
        simp only [List.mem_append, List.mem_cons] at h0_in_stkn
        rcases h0_in_stkn with h0_u₁ | h01 | h0_u₂
        · exfalso
          rw [List.idxOf_append_of_mem h0_u₁,
            List.idxOf_append_of_notMem (fun h ↦
              disjoint_of_nodup_append hnod_stkn h List.mem_cons_self),
            List.idxOf_cons_self] at hidx_10_stkn
          have := List.idxOf_lt_length_iff.mpr h0_u₁; omega
        · omega
        · exact h0_u₂
      rcases List.append_of_mem h0_u₂ with ⟨w₁, w₂, hw_eq⟩
      rcases hok_n with hnil | hall_n
      · rw [hnil] at h0_in_stkn; cases h0_in_stkn
      · have hp321 := perm321_of_append (a := 0) (b := 1) (c := xn)
          (p₁ := []) (p₂ := u₁) (p₃ := w₁) (p₄ := w₂) (by omega) (by omega)
        exact (hall_n perm321 (by decide)) (by rw [hu_eq, hw_eq]; simpa using hp321)
    have hidx_1_xn : (List.stackSortWith T123_321 l).idxOf 1 <
        (List.stackSortWith T123_321 l).idxOf xn := by
      rw [hs_n]; exact idxOf_lt_of_prefix_mem hnod_n h1_in_prefn List.mem_cons_self
    exact hs231 (listContainsPattern_perm231_of_idxOf
      (List.mem_stackSortWith.mpr (hmem_l 1 (by omega)))
      (List.mem_stackSortWith.mpr (hmem_l xn hxn_lt))
      (List.mem_stackSortWith.mpr (hmem_l 0 hn))
      (by omega) (by have := hxn_ge; omega) hidx_1_xn hidx_xn_0)

end Papers.arxiv_2308_09344
