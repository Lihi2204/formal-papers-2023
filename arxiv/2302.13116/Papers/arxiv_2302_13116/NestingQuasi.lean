module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.Synchronicity
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nesting Depth for Visibly Pushdown Languages

This module formalizes Section 4.3 of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown
Languages"* (Göller & Grosshans, `arXiv:2302.13116`):

## Main definitions

* `nestingDepth`: the nesting depth (Horton–Strahler number)
  $\mathrm{nd} : \Sigma^\triangle \to \mathbb{N}$
* `WordStair`, `WordStair.IsNestingMaximal`: nesting-maximal stair factorizations of
  well-matched words

## Main results

* `nestingDepth_one`, `nestingDepth_int`, `nestingDepth_mul`, `nestingDepth_wrap`: defining
  equations of $\mathrm{nd}$
* `exists_nestingMaximalStair`: Lemma `lem:Maximal_stair_factorization`
* `nestingMaximalStair_exists_drop`: Lemma `L nesting induction`
* `bounded_nestingDepth_of_weaklyLengthSynchronous`: Proposition `ptn:Bounded_nesting-depth`
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Prime well-matched block decomposition and nesting depth ($\mathrm{nd}$) -/

/-- Prime (irreducible) well-matched blocks: either a single internal letter or a call-return pair
wrapping a list of prime blocks. -/
private inductive WMBlock {α : Type*} (V : VPAlphabet α) : Type _
  | int (c : α) (hc : V.IsInt c) : WMBlock V
  | wrap (a b : α) (ha : V.IsCall a) (hb : V.IsRet b) (inner : List (WMBlock V)) : WMBlock V

namespace WMBlock

variable {α : Type*} {V : VPAlphabet α}

mutual
  private def toList : WMBlock V → List α
    | .int c _ => [c]
    | .wrap a b _ _ bs => [a] ++ listToList bs ++ [b]

  private def listToList : List (WMBlock V) → List α
    | [] => []
    | b :: bs => b.toList ++ listToList bs
end

private theorem listToList_nil : listToList ([] : List (WMBlock V)) = [] := rfl

private theorem listToList_cons (b : WMBlock V) (bs : List (WMBlock V)) :
    listToList (b :: bs) = b.toList ++ listToList bs := rfl

private theorem listToList_append (bs₁ bs₂ : List (WMBlock V)) :
    listToList (bs₁ ++ bs₂) = listToList bs₁ ++ listToList bs₂ := by
  induction bs₁ with
  | nil => rfl
  | cons b bs ih => simp [listToList_cons, ih, List.append_assoc]

private theorem toList_ne_nil (b : WMBlock V) : b.toList ≠ [] := by
  cases b <;> simp [toList]

private theorem toList_wellMatched_aux :
    (∀ b : WMBlock V, WellMatched V b.toList) ∧
    (∀ bs : List (WMBlock V), WellMatched V (listToList bs)) := by
  suffices h : ∀ n : ℕ,
      (∀ b : WMBlock V, b.toList.length ≤ n → WellMatched V b.toList) ∧
      (∀ bs : List (WMBlock V), (listToList bs).length ≤ n → WellMatched V (listToList bs)) by
    exact ⟨fun b => (h _).1 b le_rfl, fun bs => (h _).2 bs le_rfl⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun b hb => absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hb)) b.toList_ne_nil,
      fun bs hbs => ?_⟩
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hbs)]
    exact .nil
  | succ n ih =>
    constructor
    · intro b hb
      cases b with
      | int c hc => exact .int hc
      | wrap a b' ha hb' inner =>
        have hlen : (listToList inner).length ≤ n := by
          simp [toList, List.length_append] at hb; omega
        exact .wrap ha hb' (ih.2 inner hlen)
    · intro bs hbs
      cases bs with
      | nil => exact .nil
      | cons b rest =>
        simp only [listToList_cons, List.length_append] at hbs ⊢
        have hb_pos : 0 < b.toList.length := List.length_pos_of_ne_nil b.toList_ne_nil
        have hrest_wm : WellMatched V (listToList rest) := ih.2 rest (by omega)
        have hb_wm : WellMatched V b.toList := by
          cases b with
          | int c hc => exact .int hc
          | wrap a b' ha hb' inner =>
            have hlen : (listToList inner).length ≤ n := by
              simp [toList, List.length_append] at hbs; omega
            exact .wrap ha hb' (ih.2 inner hlen)
        exact .append hb_wm hrest_wm

private theorem toList_wellMatched (b : WMBlock V) : WellMatched V b.toList :=
  toList_wellMatched_aux.1 b

private theorem listToList_wellMatched (bs : List (WMBlock V)) :
    WellMatched V (listToList bs) :=
  toList_wellMatched_aux.2 bs

private theorem exists_listToList {w : List α} (hw : WellMatched V w) :
    ∃ bs : List (WMBlock V), listToList bs = w := by
  induction hw with
  | nil => exact ⟨[], rfl⟩
  | int hc => exact ⟨[.int _ hc], by simp [listToList_cons, listToList_nil, toList]⟩
  | wrap ha hb _ ih =>
    obtain ⟨bs, rfl⟩ := ih
    exact ⟨[.wrap _ _ ha hb bs], by simp [listToList_cons, listToList_nil, toList]⟩
  | append _ _ ih₁ ih₂ =>
    obtain ⟨bs₁, rfl⟩ := ih₁
    obtain ⟨bs₂, rfl⟩ := ih₂
    exact ⟨bs₁ ++ bs₂, listToList_append bs₁ bs₂⟩

private theorem wrap_proper_prefix_delta_pos {a b : α} (ha : V.IsCall a) (hb : V.IsRet b)
    (inner : List (WMBlock V)) {p q : List α}
    (hpq : (WMBlock.wrap a b ha hb inner).toList = p ++ q)
    (hp : p ≠ []) (hq : q ≠ []) :
    0 < heightDelta V p := by
  have hlen_p : p.length ≤ ([a] ++ listToList inner).length := by
    have htot := congrArg List.length hpq
    have hq_pos : 0 < q.length := List.length_pos_of_ne_nil hq
    simp only [toList, List.length_append, List.length_singleton] at htot ⊢
    omega
  cases p with
  | nil => exact absurd rfl hp
  | cons x p' =>
    have hx : x = a := by
      have h0 := congrArg (fun l => l[0]?) hpq
      simp only [toList, List.cons_append, List.getElem?_cons_zero] at h0
      exact (Option.some.inj h0).symm
    subst hx
    have hrest : listToList inner ++ [b] = p' ++ q := by
      simpa [toList, List.cons_append] using hpq
    have hp'_le : p'.length ≤ (listToList inner).length := by
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen_p; omega
    have hp'_pre : listToList inner = p' ++ (listToList inner).drop p'.length := by
      have htk := congrArg (List.take p'.length) hrest
      rw [List.take_append_of_le_length hp'_le, List.take_left] at htk
      exact (List.take_append_drop p'.length (listToList inner)).symm.trans (congrArg (· ++ _) htk)
    have hnn := (listToList_wellMatched inner).prefix_heightDelta_nonneg p' _ hp'_pre
    rw [heightDelta_cons, V.letterDelta_call ha]
    omega

private theorem listToList_injective :
    Function.Injective (listToList (V := V)) := by
  suffices h : ∀ n (bs₁ bs₂ : List (WMBlock V)),
      (listToList bs₁).length ≤ n → listToList bs₁ = listToList bs₂ → bs₁ = bs₂ by
    intro bs₁ bs₂ heq; exact h _ bs₁ bs₂ le_rfl heq
  intro n
  induction n with
  | zero =>
    intro bs₁ bs₂ hlen heq
    cases bs₁ with
    | nil =>
      cases bs₂ with
      | nil => rfl
      | cons b₂ r₂ =>
        simp only [listToList_nil, listToList_cons] at heq
        exact absurd (List.append_eq_nil_iff.mp heq.symm).1 b₂.toList_ne_nil
    | cons b₁ r₁ =>
      simp only [listToList_cons, List.length_append] at hlen
      have := List.length_pos_of_ne_nil b₁.toList_ne_nil
      omega
  | succ n ih =>
    intro bs₁ bs₂ hlen heq
    cases bs₁ with
    | nil =>
      cases bs₂ with
      | nil => rfl
      | cons b₂ r₂ =>
        simp only [listToList_nil, listToList_cons] at heq
        exact absurd (List.append_eq_nil_iff.mp heq.symm).1 b₂.toList_ne_nil
    | cons b₁ r₁ =>
      cases bs₂ with
      | nil =>
        simp only [listToList_nil, listToList_cons] at heq
        exact absurd (List.append_eq_nil_iff.mp heq).1 b₁.toList_ne_nil
      | cons b₂ r₂ =>
        simp only [listToList_cons] at heq hlen
        have hb_eq : b₁.toList = b₂.toList := by
          have hlen_eq : b₁.toList.length = b₂.toList.length := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hpre : b₂.toList = b₁.toList ++ b₂.toList.drop b₁.toList.length := by
                have htk := congrArg (List.take b₁.toList.length) heq
                rw [List.take_left, List.take_append_of_le_length (le_of_lt hlt)] at htk
                exact (List.take_append_drop b₁.toList.length b₂.toList).symm.trans
                  (congrArg (· ++ _) htk.symm)
              cases b₂ with
              | int c₂ hc₂ =>
                simp only [toList, List.length_singleton] at hlt
                have := List.length_pos_of_ne_nil b₁.toList_ne_nil
                omega
              | wrap a₂ b₂' ha₂ hb₂' inner₂ =>
                have hpos := wrap_proper_prefix_delta_pos ha₂ hb₂' inner₂ hpre b₁.toList_ne_nil
                  (by intro hd; have :=
                    congrArg List.length hpre; rw [hd] at this; simp at this; omega)
                have h0 := b₁.toList_wellMatched.heightDelta_eq_zero
                omega
            · have hpre : b₁.toList = b₂.toList ++ b₁.toList.drop b₂.toList.length := by
                have htk := congrArg (List.take b₂.toList.length) heq.symm
                rw [List.take_left, List.take_append_of_le_length (le_of_lt hgt)] at htk
                exact (List.take_append_drop b₂.toList.length b₁.toList).symm.trans
                  (congrArg (· ++ _) htk.symm)
              cases b₁ with
              | int c₁ hc₁ =>
                simp only [toList, List.length_singleton] at hgt
                have := List.length_pos_of_ne_nil b₂.toList_ne_nil
                omega
              | wrap a₁ b₁' ha₁ hb₁' inner₁ =>
                have hpos := wrap_proper_prefix_delta_pos ha₁ hb₁' inner₁ hpre b₂.toList_ne_nil
                  (by intro hd; have :=
                    congrArg List.length hpre; rw [hd] at this; simp at this; omega)
                have h0 := b₂.toList_wellMatched.heightDelta_eq_zero
                omega
          have htk := congrArg (List.take b₁.toList.length) heq
          rw [List.take_left, hlen_eq, List.take_left] at htk
          exact htk
        have hr_eq : listToList r₁ = listToList r₂ := by
          rw [hb_eq] at heq; exact List.append_cancel_left heq
        have hr : r₁ = r₂ := by
          have hb_pos : 0 < b₁.toList.length := List.length_pos_of_ne_nil b₁.toList_ne_nil
          rw [List.length_append] at hlen
          exact ih r₁ r₂ (by omega) hr_eq
        have hb : b₁ = b₂ := by
          cases b₁ with
          | int c₁ hc₁ =>
            cases b₂ with
            | int c₂ hc₂ =>
              simp only [toList, List.cons.injEq, and_true] at hb_eq
              subst hb_eq; rfl
            | wrap a₂ b₂' ha₂ hb₂' inner₂ =>
              have hlen_w := congrArg List.length hb_eq
              simp [toList] at hlen_w
          | wrap a₁ b₁' ha₁ hb₁' inner₁ =>
            cases b₂ with
            | int c₂ hc₂ =>
              have hlen_w := congrArg List.length hb_eq
              simp [toList] at hlen_w
            | wrap a₂ b₂' ha₂ hb₂' inner₂ =>
              simp only [toList, List.cons_append, List.cons.injEq] at hb_eq
              obtain ⟨ha_eq, htail⟩ := hb_eq
              subst ha_eq
              have hlast := List.append_inj_right' htail rfl
              have hb'_eq : b₁' = b₂' := (List.cons.inj hlast).1
              subst hb'_eq
              have hinner_l : listToList inner₁ = listToList inner₂ :=
                List.append_cancel_right htail
              have hinner_len : (listToList inner₁).length ≤ n := by
                simp only [toList, List.length_append, List.length_singleton] at hlen
                omega
              have hinner : inner₁ = inner₂ := ih inner₁ inner₂ hinner_len hinner_l
              subst hinner; rfl
        rw [hb, hr]

private noncomputable def ofWellMatched (w : WellMatchedWord V) : List (WMBlock V) :=
  Classical.choose (exists_listToList w.prop)

private theorem listToList_ofWellMatched (w : WellMatchedWord V) :
    listToList (ofWellMatched w) = w.val :=
  Classical.choose_spec (exists_listToList w.prop)

private theorem ofWellMatched_listToList (bs : List (WMBlock V)) :
    ofWellMatched ⟨listToList bs, listToList_wellMatched bs⟩ = bs :=
  listToList_injective (listToList_ofWellMatched _)

private theorem ofWellMatched_one : ofWellMatched (1 : WellMatchedWord V) = [] :=
  listToList_injective (by rw [listToList_ofWellMatched]; rfl)

private theorem ofWellMatched_int {c : α} (hc : V.IsInt c) :
    ofWellMatched (⟨[c], .int hc⟩ : WellMatchedWord V) = [.int c hc] :=
  listToList_injective (by rw [listToList_ofWellMatched]; simp [listToList_cons, listToList_nil,
    toList])

private theorem ofWellMatched_mul (u v : WellMatchedWord V) :
    ofWellMatched (u * v) = ofWellMatched u ++ ofWellMatched v :=
  listToList_injective (by
    rw [listToList_ofWellMatched, listToList_append, listToList_ofWellMatched,
      listToList_ofWellMatched]; rfl)

private theorem ofWellMatched_wrap {a b : α} (ha : V.IsCall a) (hb : V.IsRet b)
    (w : WellMatchedWord V) :
    ofWellMatched ((Context.ofCallRet ha hb).apply w) = [.wrap a b ha hb (ofWellMatched w)] :=
  listToList_injective (by
    rw [listToList_ofWellMatched, Context.ofCallRet_apply]
    simp [listToList_cons, listToList_nil, toList, listToList_ofWellMatched])

-- Compute `(max depth, multiplicity of max depth)` for a list of prime blocks simultaneously
-- with the nesting depth of each prime block.
mutual
  private def depth : WMBlock V → ℕ
    | .int _ _ => 0
    | .wrap _ _ _ _ bs =>
      let p := listDepthCount bs
      if p.1 = 0 ∨ 2 ≤ p.2 then p.1 + 1 else p.1

  private def listDepthCount : List (WMBlock V) → ℕ × ℕ
    | [] => (0, 0)
    | b :: bs =>
      let d := b.depth
      let p := listDepthCount bs
      if p.1 < d then (d, 1)
      else if d < p.1 then p
      else (d, p.2 + 1)
end

private def listDepth (bs : List (WMBlock V)) : ℕ := (listDepthCount bs).1

private theorem listDepth_nil : listDepth ([] : List (WMBlock V)) = 0 := rfl

private theorem listDepth_cons (b : WMBlock V) (bs : List (WMBlock V)) :
    listDepth (b :: bs) = max b.depth (listDepth bs) := by
  dsimp only [listDepth, listDepthCount]
  split_ifs <;> omega

private theorem listDepth_append (bs₁ bs₂ : List (WMBlock V)) :
    listDepth (bs₁ ++ bs₂) = max (listDepth bs₁) (listDepth bs₂) := by
  induction bs₁ with
  | nil => simp [listDepth_nil]
  | cons b bs ih => simp [listDepth_cons, ih, max_assoc]

private theorem depth_le_listDepth_of_mem {b : WMBlock V} {bs : List (WMBlock V)} (hb : b ∈ bs) :
    b.depth ≤ listDepth bs := by
  induction bs with
  | nil => cases hb
  | cons b' rest ih =>
    rw [listDepth_cons]
    rcases List.mem_cons.mp hb with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (ih h') (le_max_right _ _)

private theorem exists_mem_depth_eq_listDepth {bs : List (WMBlock V)} (hpos : 0 < listDepth bs) :
    ∃ b ∈ bs, b.depth = listDepth bs := by
  induction bs with
  | nil => simp [listDepth_nil] at hpos
  | cons b rest ih =>
    rw [listDepth_cons] at hpos ⊢
    rcases le_total b.depth (listDepth rest) with hle | hle
    · rw [max_eq_right hle] at hpos ⊢
      obtain ⟨b', hb', hd'⟩ := ih hpos
      exact ⟨b', List.mem_cons_of_mem b hb', hd'⟩
    · rw [max_eq_left hle]
      exact ⟨b, List.mem_cons_self, rfl⟩

private theorem listDepthCount_snd_eq_count (bs : List (WMBlock V)) (hpos : 0 < listDepth bs) :
    (listDepthCount bs).2 = (bs.filter fun b => decide (b.depth = listDepth bs)).length := by
  induction bs with
  | nil => simp [listDepth_nil] at hpos
  | cons b rest ih =>
    have hcons := listDepth_cons b rest
    change (if (listDepthCount rest).1 < b.depth then (b.depth, 1)
      else if b.depth < (listDepthCount rest).1 then listDepthCount rest
      else (b.depth, (listDepthCount rest).2 + 1)).2 = _
    dsimp only [listDepth] at hcons hpos ih ⊢
    split_ifs with h1 h2
    · have hmax : (listDepthCount (b :: rest)).1 = b.depth := by
        rw [hcons]; omega
      simp only [hmax]
      have hnone : (rest.filter fun x => decide (x.depth = b.depth)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := depth_le_listDepth_of_mem hx
        dsimp [listDepth] at this
        simp only [decide_eq_true_eq]; omega
      simp [hnone]
    · have hmax : (listDepthCount (b :: rest)).1 = (listDepthCount rest).1 := by
        rw [hcons]; omega
      simp only [hmax]
      have hpos' : 0 < (listDepthCount rest).1 := by omega
      have hne : b.depth ≠ (listDepthCount rest).1 := by omega
      simp only [List.filter_cons, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hpos'
    · have heq : b.depth = (listDepthCount rest).1 := by omega
      have hmax : (listDepthCount (b :: rest)).1 = (listDepthCount rest).1 := by
        rw [hcons]; omega
      simp only [hmax]
      have hpos' : 0 < (listDepthCount rest).1 := by omega
      simp only [List.filter_cons, heq, decide_true, ↓reduceIte, List.length_cons]
      exact congrArg (· + 1) (ih hpos')

private theorem two_le_filter_iff_exists_split {β : Type*} (p : β → Bool) (l : List β) :
    2 ≤ (l.filter p).length ↔
      ∃ l₁ l₂, l = l₁ ++ l₂ ∧ (∃ x ∈ l₁, p x = true) ∧ (∃ y ∈ l₂, p y = true) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hpa : p a with
    | true =>
      simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons]
      constructor
      · intro hlen
        have hpos : 0 < (rest.filter p).length := by omega
        obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hpos
        rw [List.mem_filter] at hy
        exact ⟨[a], rest, rfl, ⟨a, List.mem_singleton_self a, hpa⟩, ⟨y, hy.1, hy.2⟩⟩
      · rintro ⟨l₁, l₂, heq, ⟨x, hx, hpx⟩, ⟨y, hy, hpy⟩⟩
        cases l₁ with
        | nil => cases hx
        | cons a' r₁ =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have hmem : y ∈ (r₁ ++ l₂).filter p :=
            List.mem_filter.mpr ⟨List.mem_append_right r₁ hy, hpy⟩
          have hpos : 0 < ((r₁ ++ l₂).filter p).length :=
            List.length_pos_of_mem hmem
          omega
    | false =>
      simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨l₁, l₂, rfl, hx, hy⟩
        exact ⟨a :: l₁, l₂, rfl, let ⟨x, hxm, hpx⟩ := hx; ⟨x, List.mem_cons_of_mem a hxm, hpx⟩, hy⟩
      · rintro ⟨l₁, l₂, heq, ⟨x, hx, hpx⟩, hy⟩
        cases l₁ with
        | nil => cases hx
        | cons a' r₁ =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [hpa] at hpx; cases hpx
          · exact ⟨r₁, l₂, rfl, ⟨x, hx', hpx⟩, hy⟩

private theorem wrap_cond_iff_exists_split (bs : List (WMBlock V)) :
    ((listDepthCount bs).1 = 0 ∨ 2 ≤ (listDepthCount bs).2) ↔
      ∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧ listDepth bs₁ = listDepth bs ∧ listDepth bs₂ = listDepth bs := by
  by_cases h0 : listDepth bs = 0
  · constructor
    · intro _; exact ⟨bs, [], (List.append_nil bs).symm, rfl, by simp [listDepth_nil, h0]⟩
    · intro _; left; exact h0
  · have hpos : 0 < listDepth bs := Nat.pos_of_ne_zero h0
    have hcnt := listDepthCount_snd_eq_count bs hpos
    constructor
    · intro h
      rcases h with h' | h2
      · exact absurd h' h0
      · rw [hcnt, two_le_filter_iff_exists_split] at h2
        obtain ⟨bs₁, bs₂, rfl, ⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩⟩ := h2
        simp only [decide_eq_true_eq] at hdx hdy
        have h1 : listDepth bs₁ = listDepth (bs₁ ++ bs₂) := by
          have hle : listDepth bs₁ ≤ listDepth (bs₁ ++ bs₂) := by
            rw [listDepth_append]; exact le_max_left _ _
          have hge : listDepth (bs₁ ++ bs₂) ≤ listDepth bs₁ := by
            rw [← hdx]; exact depth_le_listDepth_of_mem hx
          omega
        have h2' : listDepth bs₂ = listDepth (bs₁ ++ bs₂) := by
          have hle : listDepth bs₂ ≤ listDepth (bs₁ ++ bs₂) := by
            rw [listDepth_append]; exact le_max_right _ _
          have hge : listDepth (bs₁ ++ bs₂) ≤ listDepth bs₂ := by
            rw [← hdy]; exact depth_le_listDepth_of_mem hy
          omega
        exact ⟨bs₁, bs₂, rfl, h1, h2'⟩
    · rintro ⟨bs₁, bs₂, rfl, h1, h2'⟩
      right
      rw [hcnt, two_le_filter_iff_exists_split]
      obtain ⟨x, hx, hdx⟩ := exists_mem_depth_eq_listDepth (by omega : 0 < listDepth bs₁)
      obtain ⟨y, hy, hdy⟩ := exists_mem_depth_eq_listDepth (by omega : 0 < listDepth bs₂)
      exact ⟨bs₁, bs₂, rfl, ⟨x, hx, by simp [hdx, h1]⟩, ⟨y, hy, by simp [hdy, h2']⟩⟩

private theorem pow_two_le_length_aux :
    (∀ b : WMBlock V, 2 ^ b.depth - 1 ≤ b.toList.length) ∧
    (∀ bs : List (WMBlock V), 2 ^ listDepth bs - 1 ≤ (listToList bs).length) := by
  suffices h : ∀ n : ℕ,
      (∀ b : WMBlock V, b.toList.length ≤ n → 2 ^ b.depth - 1 ≤ b.toList.length) ∧
      (∀ bs : List (WMBlock V), (listToList bs).length ≤ n →
        2 ^ listDepth bs - 1 ≤ (listToList bs).length) by
    exact ⟨fun b => (h _).1 b le_rfl, fun bs => (h _).2 bs le_rfl⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun b hb => absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hb)) b.toList_ne_nil,
      fun bs hbs => ?_⟩
    cases bs with
    | nil => simp [listDepth_nil]
    | cons b _ =>
      simp only [listToList_cons, List.length_append] at hbs
      have := List.length_pos_of_ne_nil b.toList_ne_nil; omega
  | succ n ih =>
    have hblock : ∀ b : WMBlock V, b.toList.length ≤ n + 1 → 2 ^ b.depth - 1 ≤ b.toList.length := by
      intro b hb
      cases b with
      | int c hc => simp [depth, toList]
      | wrap a b' ha hb' inner =>
        simp only [depth, toList, List.length_append, List.length_singleton] at hb ⊢
        have hinner_len : (listToList inner).length ≤ n := by omega
        split_ifs with hc
        · rw [wrap_cond_iff_exists_split] at hc
          obtain ⟨bs₁, bs₂, rfl, h1, h2⟩ := hc
          rw [listToList_append, List.length_append] at hinner_len ⊢
          have ih1 := ih.2 bs₁ (by omega)
          have ih2 := ih.2 bs₂ (by omega)
          rw [h1] at ih1; rw [h2] at ih2
          change 2 ^ (listDepth (bs₁ ++ bs₂) + 1) - 1 ≤ _
          have hpow : 2 ^ (listDepth (bs₁ ++ bs₂) + 1) = 2 * 2 ^ listDepth (bs₁ ++ bs₂) := by
            rw [pow_succ']
          have hge1 : 1 ≤ 2 ^ listDepth (bs₁ ++ bs₂) := Nat.one_le_pow _ _ (by omega)
          omega
        · have ih1 := ih.2 inner hinner_len
          change 2 ^ listDepth inner - 1 ≤ _
          omega
    refine ⟨hblock, fun bs hbs => ?_⟩
    cases bs with
    | nil => simp [listDepth_nil]
    | cons b rest =>
      rw [listToList_cons, List.length_append] at hbs ⊢
      rw [listDepth_cons]
      have hb_pos : 0 < b.toList.length := List.length_pos_of_ne_nil b.toList_ne_nil
      have hb_le := hblock b (by omega)
      have hr_le := ih.2 rest (by omega)
      rcases le_total b.depth (listDepth rest) with hle | hle
      · rw [max_eq_right hle]; omega
      · rw [max_eq_left hle]; omega

end WMBlock

/-- The **nesting depth** (Horton–Strahler number) $\mathrm{nd} : \Sigma^\triangle \to \mathbb{N}$
of a well-matched word (Section 4.3). -/
noncomputable def nestingDepth {α : Type*} {V : VPAlphabet α} (w : WellMatchedWord V) : ℕ :=
  WMBlock.listDepth (WMBlock.ofWellMatched w)

@[simp]
theorem nestingDepth_one {α : Type*} {V : VPAlphabet α} :
    nestingDepth (1 : WellMatchedWord V) = 0 := by
  have _ : (1 : WellMatchedWord V).val = [] := rfl
  simp [nestingDepth, WMBlock.ofWellMatched_one, WMBlock.listDepth_nil]

@[simp]
theorem nestingDepth_int {α : Type*} {V : VPAlphabet α} {c : α} (hc : V.IsInt c) :
    nestingDepth (⟨[c], .int hc⟩ : WellMatchedWord V) = 0 := by
  rw [nestingDepth, WMBlock.ofWellMatched_int hc, WMBlock.listDepth_cons, WMBlock.listDepth_nil]
  rfl

theorem nestingDepth_mul {α : Type*} {V : VPAlphabet α} (u v : WellMatchedWord V) :
    nestingDepth (u * v) = max (nestingDepth u) (nestingDepth v) := by
  simp [nestingDepth, WMBlock.ofWellMatched_mul, WMBlock.listDepth_append]

theorem nestingDepth_wrap {α : Type*} {V : VPAlphabet α} {a b : α}
    (ha : V.IsCall a) (hb : V.IsRet b) (w : WellMatchedWord V) :
    nestingDepth ((Context.ofCallRet ha hb).apply w) =
      @ite _ (∃ u v : WellMatchedWord V,
          w = u * v ∧ nestingDepth u = nestingDepth w ∧ nestingDepth v = nestingDepth w)
        (Classical.propDecidable _)
        (nestingDepth w + 1)
        (nestingDepth w) := by
  classical
  simp only [nestingDepth, WMBlock.ofWellMatched_wrap, WMBlock.listDepth_cons,
    WMBlock.listDepth_nil, Nat.max_zero, WMBlock.depth]
  have hiff :
      ((WMBlock.listDepthCount (WMBlock.ofWellMatched w)).1 = 0 ∨
        2 ≤ (WMBlock.listDepthCount (WMBlock.ofWellMatched w)).2) ↔
      ∃ u v : WellMatchedWord V,
        w = u * v ∧
        WMBlock.listDepth (WMBlock.ofWellMatched u) =
          WMBlock.listDepth (WMBlock.ofWellMatched w) ∧
        WMBlock.listDepth (WMBlock.ofWellMatched v) =
          WMBlock.listDepth (WMBlock.ofWellMatched w) := by
    rw [WMBlock.wrap_cond_iff_exists_split]
    constructor
    · rintro ⟨bs₁, bs₂, hsplit, h1, h2⟩
      refine ⟨⟨WMBlock.listToList bs₁, WMBlock.listToList_wellMatched bs₁⟩,
        ⟨WMBlock.listToList bs₂, WMBlock.listToList_wellMatched bs₂⟩, ?_, ?_, ?_⟩
      · apply WellMatchedWord.ext
        rw [← WMBlock.listToList_ofWellMatched w, hsplit, WMBlock.listToList_append]; rfl
      · rwa [WMBlock.ofWellMatched_listToList]
      · rwa [WMBlock.ofWellMatched_listToList]
    · rintro ⟨u, v, rfl, h1, h2⟩
      exact ⟨WMBlock.ofWellMatched u, WMBlock.ofWellMatched v, WMBlock.ofWellMatched_mul u v,
        h1, h2⟩
  by_cases h :
      (WMBlock.listDepthCount (WMBlock.ofWellMatched w)).1 = 0 ∨
        2 ≤ (WMBlock.listDepthCount (WMBlock.ofWellMatched w)).2
  · simp only [h, hiff.mp h, ↓reduceIte]; rfl
  · simp only [h, mt hiff.mpr h, ↓reduceIte]; rfl

theorem nestingDepth_wrap_ge {α : Type*} {V : VPAlphabet α} {a b : α}
    (ha : V.IsCall a) (hb : V.IsRet b) (w : WellMatchedWord V) :
    nestingDepth w ≤ nestingDepth ((Context.ofCallRet ha hb).apply w) := by
  rw [nestingDepth_wrap ha hb w]; split_ifs <;> omega

theorem nestingDepth_wrap_le_succ {α : Type*} {V : VPAlphabet α} {a b : α}
    (ha : V.IsCall a) (hb : V.IsRet b) (w : WellMatchedWord V) :
    nestingDepth ((Context.ofCallRet ha hb).apply w) ≤ nestingDepth w + 1 := by
  rw [nestingDepth_wrap ha hb w]; split_ifs <;> omega

theorem nestingDepth_wrap_pos {α : Type*} {V : VPAlphabet α} {a b : α}
    (ha : V.IsCall a) (hb : V.IsRet b) (w : WellMatchedWord V) :
    1 ≤ nestingDepth ((Context.ofCallRet ha hb).apply w) := by
  rw [nestingDepth_wrap]
  by_cases h0 : nestingDepth w = 0
  · have hex : ∃ u v : WellMatchedWord V,
        w = u * v ∧ nestingDepth u = nestingDepth w ∧ nestingDepth v = nestingDepth w :=
      ⟨w, 1, (mul_one w).symm, rfl, by simp [h0]⟩
    simp only [hex, ↓reduceIte]; omega
  · split_ifs <;> omega

theorem nestingDepth_eq_zero_of_all_int {α : Type*} {V : VPAlphabet α}
    (w : WellMatchedWord V) (hw : ∀ c ∈ w.val, V.IsInt c) :
    nestingDepth w = 0 := by
  rcases w with ⟨l, hl⟩
  induction l with
  | nil => exact nestingDepth_one
  | cons c rest ih =>
    have hc : V.IsInt c := hw c List.mem_cons_self
    have hrest : WellMatched V rest := (WellMatched.int hc).of_append_left hl
    have heq : (⟨c :: rest, hl⟩ : WellMatchedWord V) = ⟨[c], .int hc⟩ * ⟨rest, hrest⟩ := rfl
    rw [heq, nestingDepth_mul, nestingDepth_int hc,
      ih hrest (fun x hx => hw x (List.mem_cons_of_mem c hx))]
    rfl

theorem pow_two_nestingDepth_sub_one_le_length {α : Type*} {V : VPAlphabet α}
    (w : WellMatchedWord V) :
    2 ^ nestingDepth w - 1 ≤ w.val.length := by
  have h := WMBlock.pow_two_le_length_aux.2 (WMBlock.ofWellMatched w)
  rwa [WMBlock.listToList_ofWellMatched] at h

theorem nestingDepth_le_length {α : Type*} {V : VPAlphabet α} (w : WellMatchedWord V) :
    nestingDepth w ≤ w.val.length := by
  have h1 := pow_two_nestingDepth_sub_one_le_length w
  have h2 : nestingDepth w ≤ 2 ^ nestingDepth w - 1 := by
    induction nestingDepth w with
    | zero => omega
    | succ k ih =>
      have : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
  omega

/-! ### Nesting-maximal stair factorizations (`lem:Maximal_stair_factorization`,
  `L nesting induction`, `ptn:Bounded_nesting-depth`) -/

/-- A stair factorization of a well-matched word:
`ext_{x_1, y_1} ∘ ext_{a_1, b_1} ∘ ⋯ ∘ ext_{x_k, y_k} ∘ ext_{a_k, b_k}(w')`
with `w' ∈ Σ_int*`. -/
inductive WordStair {α : Type*} (V : VPAlphabet α) : Type _
  | base (w' : WellMatchedWord V) (hw' : ∀ c ∈ w'.val, V.IsInt c) : WordStair V
  | step (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a) (hb : V.IsRet b)
      (rest : WordStair V) : WordStair V

namespace WordStair

variable {α : Type*} {V : VPAlphabet α}

/-- The well-matched word represented by a `WordStair`. -/
@[expose] def toWord : WordStair V → WellMatchedWord V
  | .base w' _ => w'
  | .step x y _ _ ha hb rest =>
      (Context.ofPair x y).apply ((Context.ofCallRet ha hb).apply rest.toWord)

@[simp] theorem toWord_base (w' : WellMatchedWord V) (hw' : ∀ c ∈ w'.val, V.IsInt c) :
    (WordStair.base w' hw').toWord = w' := rfl
@[simp] theorem toWord_step (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a) (hb : V.IsRet b)
    (rest : WordStair V) :
    (WordStair.step x y a b ha hb rest).toWord =
      (Context.ofPair x y).apply ((Context.ofCallRet ha hb).apply rest.toWord) := rfl

/-- Number of call-return steps `k` in a `WordStair`. -/
@[expose] def height : WordStair V → ℕ
  | .base _ _ => 0
  | .step _ _ _ _ _ _ rest => 1 + rest.height

@[simp] theorem height_base (w' : WellMatchedWord V) (hw' : ∀ c ∈ w'.val, V.IsInt c) :
    (WordStair.base w' hw').height = 0 := rfl
@[simp] theorem height_step (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a) (hb : V.IsRet b)
    (rest : WordStair V) :
    (WordStair.step x y a b ha hb rest).height = 1 + rest.height := rfl

/-- A `WordStair` is **nesting-maximal** if at every step `i`, adding the hills `(x_i, y_i)` does
not increase the nesting depth of the wrapped word `w_i = a_i ... b_i`. -/
@[expose] def IsNestingMaximal : WordStair V → Prop
  | .base _ _ => True
  | .step x y _ _ ha hb rest =>
      nestingDepth ((Context.ofPair x y).apply ((Context.ofCallRet ha hb).apply rest.toWord)) =
        nestingDepth ((Context.ofCallRet ha hb).apply rest.toWord) ∧
      rest.IsNestingMaximal

/-- The `i`-th inner suffix (`0 ≤ i ≤ height`): `suffix 0 = s`, and `suffix (i+1)` strips one
step. -/
@[expose] def suffix : WordStair V → ℕ → WordStair V
  | s, 0 => s
  | .base w' hw', _ + 1 => .base w' hw'
  | .step _ _ _ _ _ _ rest, i + 1 => rest.suffix i

@[simp] theorem suffix_zero (s : WordStair V) : s.suffix 0 = s := by cases s <;> rfl
@[simp] theorem suffix_step_succ (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a)
    (hb : V.IsRet b) (rest : WordStair V) (i : ℕ) :
    (WordStair.step x y a b ha hb rest).suffix (i + 1) = rest.suffix i := rfl

/-- The wrapped word `u_i = a_i (rest.toWord) b_i` at step index `i < height` (or `w'` at
`i ≥ height`). -/
@[expose] def wrappedWord : WordStair V → ℕ → WellMatchedWord V
  | .base w' _, _ => w'
  | .step _ _ _ _ ha hb rest, 0 => (Context.ofCallRet ha hb).apply rest.toWord
  | .step _ _ _ _ _ _ rest, i + 1 => rest.wrappedWord i

@[simp] theorem wrappedWord_base (w' : WellMatchedWord V) (hw' : ∀ c ∈ w'.val, V.IsInt c) (i : ℕ) :
    (WordStair.base w' hw').wrappedWord i = w' := rfl
@[simp] theorem wrappedWord_step_zero (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a)
    (hb : V.IsRet b) (rest : WordStair V) :
    (WordStair.step x y a b ha hb rest).wrappedWord 0 =
      (Context.ofCallRet ha hb).apply rest.toWord := rfl
@[simp] theorem wrappedWord_step_succ (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a)
    (hb : V.IsRet b) (rest : WordStair V) (i : ℕ) :
    (WordStair.step x y a b ha hb rest).wrappedWord (i + 1) = rest.wrappedWord i := rfl

/-- The left hill `x_i` at step index `i < height` (or `1` at `i ≥ height`). -/
@[expose] def hillLeft : WordStair V → ℕ → WellMatchedWord V
  | .base _ _, _ => 1
  | .step x _ _ _ _ _ _, 0 => x
  | .step _ _ _ _ _ _ rest, i + 1 => rest.hillLeft i

@[simp] theorem hillLeft_base (w' : WellMatchedWord V) (hw' : ∀ c ∈ w'.val, V.IsInt c) (i : ℕ) :
    (WordStair.base w' hw').hillLeft i = 1 := rfl
@[simp] theorem hillLeft_step_zero (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a)
    (hb : V.IsRet b) (rest : WordStair V) :
    (WordStair.step x y a b ha hb rest).hillLeft 0 = x := rfl
@[simp] theorem hillLeft_step_succ (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a)
    (hb : V.IsRet b) (rest : WordStair V) (i : ℕ) :
    (WordStair.step x y a b ha hb rest).hillLeft (i + 1) = rest.hillLeft i := rfl

/-- The right hill `y_i` at step index `i < height` (or `1` at `i ≥ height`). -/
@[expose] def hillRight : WordStair V → ℕ → WellMatchedWord V
  | .base _ _, _ => 1
  | .step _ y _ _ _ _ _, 0 => y
  | .step _ _ _ _ _ _ rest, i + 1 => rest.hillRight i

@[simp] theorem hillRight_base (w' : WellMatchedWord V) (hw' : ∀ c ∈ w'.val, V.IsInt c) (i : ℕ) :
    (WordStair.base w' hw').hillRight i = 1 := rfl
@[simp] theorem hillRight_step_zero (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a)
    (hb : V.IsRet b) (rest : WordStair V) :
    (WordStair.step x y a b ha hb rest).hillRight 0 = y := rfl
@[simp] theorem hillRight_step_succ (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a)
    (hb : V.IsRet b) (rest : WordStair V) (i : ℕ) :
    (WordStair.step x y a b ha hb rest).hillRight (i + 1) = rest.hillRight i := rfl

/-- The prefix stair factorization consisting of the first `i` steps (from step `0` up to `i - 1`,
ending with `.base 1 1`). -/
@[expose] def prefixStair : WordStair V → ℕ → StairFactorization V
  | _, 0 => .base 1 1
  | .base _ _, _ + 1 => .base 1 1
  | .step x y a b ha hb rest, i + 1 => .step x y a b ha hb (rest.prefixStair i)

@[simp] theorem prefixStair_zero (s : WordStair V) : s.prefixStair 0 = .base 1 1 := by
  cases s <;> rfl
@[simp] theorem prefixStair_step_succ (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a)
    (hb : V.IsRet b) (rest : WordStair V) (i : ℕ) :
    (WordStair.step x y a b ha hb rest).prefixStair (i + 1) =
      .step x y a b ha hb (rest.prefixStair i) := rfl

theorem prefixStair_apply_suffix (s : WordStair V) :
    ∀ i ≤ s.height, (s.prefixStair i).toContext.apply (s.suffix i).toWord = s.toWord := by
  induction s with
  | base w' hw' =>
    intro i hi
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    exact WellMatchedWord.ext (by
      simp [prefixStair, suffix, Context.apply_val])
  | step x y a b ha hb rest ih =>
    intro i hi
    cases i with
    | zero =>
      exact WellMatchedWord.ext (by
        simp [prefixStair, suffix, Context.apply_val])
    | succ i =>
      have hi' : i ≤ rest.height := by simp [height] at hi; omega
      simp only [prefixStair, suffix,
        StairFactorization.toContext_step, Context.mul_apply, toWord]
      rw [ih i hi']

theorem prefixStair_add (s : WordStair V) :
    ∀ i j, i + j ≤ s.height →
      (s.prefixStair (i + j)).toContext =
        (s.prefixStair i).toContext * ((s.suffix i).prefixStair j).toContext := by
  induction s with
  | base w' hw' =>
    intro i j hij
    have hi0 : i = 0 := by simp [height] at hij; omega
    have hj0 : j = 0 := by simp [height] at hij; omega
    subst hi0; subst hj0
    ext <;> simp [prefixStair, suffix]
  | step x y a b ha hb rest ih =>
    intro i j hij
    cases i with
    | zero =>
      simp only [Nat.zero_add, prefixStair, suffix]
      ext <;> simp
    | succ i =>
      have hij' : i + j ≤ rest.height := by simp [height] at hij; omega
      rw [Nat.succ_add, prefixStair, StairFactorization.toContext_step, ih i j hij']
      simp only [prefixStair, suffix,
        StairFactorization.toContext_step, mul_assoc]

theorem prefixStair_height (s : WordStair V) :
    ∀ i ≤ s.height, (s.prefixStair i).height = i + 1 := by
  induction s with
  | base w' hw' =>
    intro i hi; have : i = 0 := Nat.le_zero.mp hi; subst this; rfl
  | step x y a b ha hb rest ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i ≤ rest.height := by simp [height] at hi; omega
      simp only [prefixStair, StairFactorization.height_step,
        ih i hi']
      omega

theorem nestingDepth_toWord_eq_wrappedWord_zero {s : WordStair V} (hnm : s.IsNestingMaximal) :
    nestingDepth s.toWord = nestingDepth (s.wrappedWord 0) := by
  cases s with
  | base _ _ => rfl
  | step _ _ _ _ _ _ _ => exact hnm.1

theorem suffix_isNestingMaximal {s : WordStair V} (hnm : s.IsNestingMaximal) :
    ∀ i, (s.suffix i).IsNestingMaximal := by
  induction s with
  | base _ _ => intro i; cases i <;> trivial
  | step _ _ _ _ _ _ rest ih =>
    intro i
    cases i with
    | zero => exact hnm
    | succ i => exact ih hnm.2 i

theorem wrappedWord_eq_suffix_wrappedWord_zero (s : WordStair V) :
    ∀ i, s.wrappedWord i = (s.suffix i).wrappedWord 0 := by
  induction s with
  | base _ _ => intro i; cases i <;> rfl
  | step _ _ _ _ _ _ rest ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem wrappedWord_eq_zero_at_height (s : WordStair V) :
    nestingDepth (s.wrappedWord s.height) = 0 := by
  induction s with
  | base w' hw' => exact nestingDepth_eq_zero_of_all_int w' hw'
  | step _ _ _ _ _ _ rest ih =>
    simp only [height, Nat.one_add, wrappedWord]
    exact ih

theorem wrappedWord_ge_next {s : WordStair V} (hnm : s.IsNestingMaximal) :
    ∀ i < s.height,
      nestingDepth (s.wrappedWord (i + 1)) ≤ nestingDepth (s.wrappedWord i) ∧
      nestingDepth (s.wrappedWord i) ≤ nestingDepth (s.wrappedWord (i + 1)) + 1 := by
  induction s with
  | base _ _ => intro i hi; simp [height] at hi
  | step x y a b ha hb rest ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [wrappedWord]
      have hrest := nestingDepth_toWord_eq_wrappedWord_zero hnm.2
      rw [← hrest]
      exact ⟨nestingDepth_wrap_ge ha hb rest.toWord, nestingDepth_wrap_le_succ ha hb rest.toWord⟩
    | succ i =>
      have hi' : i < rest.height := by simp [height] at hi; omega
      exact ih hnm.2 i hi'

theorem wrappedWord_drop_hills {s : WordStair V} (hnm : s.IsNestingMaximal) :
    ∀ i, i + 1 < s.height →
      nestingDepth (s.wrappedWord i) = nestingDepth (s.wrappedWord (i + 1)) + 1 →
      0 < nestingDepth (s.wrappedWord (i + 1)) →
      nestingDepth (s.hillLeft (i + 1)) = nestingDepth (s.wrappedWord (i + 1)) ∨
        nestingDepth (s.hillRight (i + 1)) = nestingDepth (s.wrappedWord (i + 1)) := by
  induction s with
  | base _ _ => intro i hi; simp [height] at hi
  | step x y a b ha hb rest ih =>
    intro i hi hdrop hpos
    cases i with
    | zero =>
      cases rest with
      | base _ _ => simp [height] at hi
      | step x₂ y₂ a₂ b₂ ha₂ hb₂ rest₂ =>
        simp only [wrappedWord, hillLeft, hillRight] at hdrop hpos ⊢
        have hnm2 : nestingDepth ((Context.ofPair x₂ y₂).apply
              ((Context.ofCallRet ha₂ hb₂).apply rest₂.toWord)) =
            nestingDepth ((Context.ofCallRet ha₂ hb₂).apply rest₂.toWord) := hnm.2.1
        set w₂ := (Context.ofCallRet ha₂ hb₂).apply rest₂.toWord
        set inner := (Context.ofPair x₂ y₂).apply w₂
        change nestingDepth ((Context.ofCallRet ha hb).apply inner) = nestingDepth w₂ + 1 at hdrop
        have hwrap := nestingDepth_wrap ha hb inner
        rw [hnm2] at hwrap
        have hsplit : ∃ u v : WellMatchedWord V,
            inner = u * v ∧ nestingDepth u = nestingDepth inner ∧
            nestingDepth v = nestingDepth inner := by
          by_contra hno
          rw [hnm2] at hno
          simp only [hno, ↓reduceIte] at hwrap
          omega
        obtain ⟨u, v, huv, hdu, hdv⟩ := hsplit
        rw [hnm2] at hdu hdv
        have hinner_eq : inner = x₂ * w₂ * y₂ := WellMatchedWord.ext (by
          simp [inner, Context.apply_val, List.append_assoc])
        -- `w₂` is a single prime `.wrap` block, so any split `x₂ * w₂ * y₂ = u * v` puts `w₂`
        -- entirely in `u` or entirely in `v`!
        have hof := congrArg WMBlock.ofWellMatched (hinner_eq.symm.trans huv)
        rw [WMBlock.ofWellMatched_mul, WMBlock.ofWellMatched_mul, WMBlock.ofWellMatched_mul,
          WMBlock.ofWellMatched_wrap] at hof
        set bx := WMBlock.ofWellMatched x₂
        set by' := WMBlock.ofWellMatched y₂
        set bw := WMBlock.wrap a₂ b₂ ha₂ hb₂ (WMBlock.ofWellMatched rest₂.toWord)
        set bu := WMBlock.ofWellMatched u
        set bv := WMBlock.ofWellMatched v
        have hx_le : nestingDepth x₂ ≤ nestingDepth w₂ := by
          have : max (max (nestingDepth x₂) (nestingDepth w₂)) (nestingDepth y₂) =
              nestingDepth w₂ := by
            rw [← nestingDepth_mul, ← nestingDepth_mul, ← hinner_eq]; exact hnm2
          omega
        have hy_le : nestingDepth y₂ ≤ nestingDepth w₂ := by
          have : max (max (nestingDepth x₂) (nestingDepth w₂)) (nestingDepth y₂) =
              nestingDepth w₂ := by
            rw [← nestingDepth_mul, ← nestingDepth_mul, ← hinner_eq]; exact hnm2
          omega
        by_cases hlen_u : bu.length ≤ bx.length
        · -- `bu` is a prefix of `bx`, so `nestingDepth u ≤ nestingDepth x₂`!
          have hbu_pre : bx = bu ++ bx.drop bu.length := by
            have htk := congrArg (List.take bu.length) hof
            rw [List.append_assoc bx [bw] by', List.take_append_of_le_length hlen_u,
              List.take_left] at htk
            exact (List.take_append_drop bu.length bx).symm.trans (congrArg (· ++ _) htk)
          have hle_ux : nestingDepth u ≤ nestingDepth x₂ := by
            change WMBlock.listDepth bu ≤ WMBlock.listDepth bx
            rw [hbu_pre, WMBlock.listDepth_append]; exact le_max_left _ _
          left; omega
        · -- `bu` extends past `bx`, so `bv` is a suffix of `by'`,
          -- hence `nestingDepth v ≤ nestingDepth y₂`.
          have hbx_lt : bx.length < bu.length := not_le.mp hlen_u
          have hbx1_le : (bx ++ [bw]).length ≤ bu.length := by simp; omega
          have hbv_suf : by' = by'.take (bu.length - (bx ++ [bw]).length) ++ bv := by
            have hdrop_eq := congrArg (List.drop bu.length) hof
            rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le hbx1_le,
              List.nil_append] at hdrop_eq
            exact (List.take_append_drop _ by').symm.trans (congrArg (_ ++ ·) hdrop_eq)
          have hle_vy : nestingDepth v ≤ nestingDepth y₂ := by
            change WMBlock.listDepth bv ≤ WMBlock.listDepth by'
            rw [hbv_suf, WMBlock.listDepth_append]; exact le_max_right _ _
          right; omega
    | succ i =>
      have hi' : i + 1 < rest.height := by simp [height] at hi; omega
      exact ih hnm.2 i hi' hdrop hpos

theorem hill_lt_of_eq_wrappedWord {s : WordStair V} (hnm : s.IsNestingMaximal) :
    ∀ i, i + 1 < s.height →
      nestingDepth (s.wrappedWord i) = nestingDepth (s.wrappedWord (i + 1)) →
      nestingDepth (s.hillLeft (i + 1)) < nestingDepth (s.wrappedWord i) ∧
        nestingDepth (s.hillRight (i + 1)) < nestingDepth (s.wrappedWord i) := by
  induction s with
  | base _ _ => intro i hi; simp [height] at hi
  | step x y a b ha hb rest ih =>
    intro i hi heq
    cases i with
    | zero =>
      cases rest with
      | base _ _ => simp [height] at hi
      | step x₂ y₂ a₂ b₂ ha₂ hb₂ rest₂ =>
        simp only [wrappedWord, hillLeft, hillRight] at heq ⊢
        have hnm2 : nestingDepth ((Context.ofPair x₂ y₂).apply
              ((Context.ofCallRet ha₂ hb₂).apply rest₂.toWord)) =
            nestingDepth ((Context.ofCallRet ha₂ hb₂).apply rest₂.toWord) := hnm.2.1
        set w₂ := (Context.ofCallRet ha₂ hb₂).apply rest₂.toWord
        set inner := (Context.ofPair x₂ y₂).apply w₂
        change nestingDepth ((Context.ofCallRet ha hb).apply inner) = nestingDepth w₂ at heq
        have hinner_eq : inner = x₂ * w₂ * y₂ := WellMatchedWord.ext (by
          simp [inner, Context.apply_val, List.append_assoc])
        have hx_le : nestingDepth x₂ ≤ nestingDepth w₂ := by
          have : max (max (nestingDepth x₂) (nestingDepth w₂)) (nestingDepth y₂) =
              nestingDepth w₂ := by
            rw [← nestingDepth_mul, ← nestingDepth_mul, ← hinner_eq]; exact hnm2
          omega
        have hy_le : nestingDepth y₂ ≤ nestingDepth w₂ := by
          have : max (max (nestingDepth x₂) (nestingDepth w₂)) (nestingDepth y₂) =
              nestingDepth w₂ := by
            rw [← nestingDepth_mul, ← nestingDepth_mul, ← hinner_eq]; exact hnm2
          omega
        have hwrap := nestingDepth_wrap ha hb inner
        rw [hnm2] at hwrap
        change nestingDepth x₂ < nestingDepth ((Context.ofCallRet ha hb).apply inner) ∧
          nestingDepth y₂ < nestingDepth ((Context.ofCallRet ha hb).apply inner)
        constructor
        · by_contra hge
          have hxeq : nestingDepth x₂ = nestingDepth w₂ := by omega
          have hsplit : ∃ u v : WellMatchedWord V,
              inner = u * v ∧ nestingDepth u = nestingDepth inner ∧
              nestingDepth v = nestingDepth inner := by
            refine ⟨x₂, w₂ * y₂, ?_, by rw [hnm2]; exact hxeq, ?_⟩
            · rw [hinner_eq, mul_assoc]
            · rw [hnm2, nestingDepth_mul]; omega
          rw [hnm2] at hsplit
          simp only [hsplit, ↓reduceIte] at hwrap
          omega
        · by_contra hge
          have hyeq : nestingDepth y₂ = nestingDepth w₂ := by omega
          have hsplit : ∃ u v : WellMatchedWord V,
              inner = u * v ∧ nestingDepth u = nestingDepth inner ∧
              nestingDepth v = nestingDepth inner := by
            refine ⟨x₂ * w₂, y₂, hinner_eq, ?_, by rw [hnm2]; exact hyeq⟩
            rw [hnm2, nestingDepth_mul]; omega
          rw [hnm2] at hsplit
          simp only [hsplit, ↓reduceIte] at hwrap
          omega
    | succ i =>
      have hi' : i + 1 < rest.height := by simp [height] at hi; omega
      exact ih hnm.2 i hi' heq

end WordStair

/-- Lemma `lem:Maximal_stair_factorization`: every well-matched word admits a nesting-maximal
stair factorization. -/
theorem exists_nestingMaximalStair {α : Type*} {V : VPAlphabet α} (w : WellMatchedWord V) :
    ∃ s : WordStair V, s.IsNestingMaximal ∧ s.toWord = w := by
  suffices h : ∀ n (bs : List (WMBlock V)), (WMBlock.listToList bs).length ≤ n →
      ∃ s : WordStair V, s.IsNestingMaximal ∧
        s.toWord = ⟨WMBlock.listToList bs, WMBlock.listToList_wellMatched bs⟩ by
    obtain ⟨s, hnm, hto⟩ := h _ (WMBlock.ofWellMatched w) le_rfl
    exact ⟨s, hnm, hto.trans (WellMatchedWord.ext (WMBlock.listToList_ofWellMatched w))⟩
  intro n
  induction n with
  | zero =>
    intro bs hbs
    have hnil : WMBlock.listToList bs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hbs)
    refine ⟨.base 1 (fun _ hc => by cases hc), trivial, WellMatchedWord.ext hnil.symm⟩
  | succ n ih =>
    intro bs hbs
    by_cases hall : ∀ b ∈ bs, ∃ c hc, b = WMBlock.int c hc
    · have hint : ∀ c ∈ WMBlock.listToList bs, V.IsInt c := by
        clear hbs ih
        induction bs with
        | nil => intro _ hc; cases hc
        | cons b rest ihr =>
          obtain ⟨c₀, hc₀, rfl⟩ := hall b List.mem_cons_self
          intro c hc
          simp only [WMBlock.listToList_cons, WMBlock.toList, List.singleton_append,
            List.mem_cons] at hc
          rcases hc with rfl | hc'
          · exact hc₀
          · exact ihr (fun b' hb' => hall b' (List.mem_cons_of_mem _ hb')) c hc'
      exact ⟨.base ⟨WMBlock.listToList bs, WMBlock.listToList_wellMatched bs⟩ hint, trivial, rfl⟩
    · have hpos : 0 < WMBlock.listDepth bs := by
        push Not at hall
        obtain ⟨b, hb_mem, hnot_int⟩ := hall
        cases b with
        | int c hc => exact absurd rfl (hnot_int c hc)
        | wrap a b' ha hb' inner =>
          have h1 : 1 ≤ (WMBlock.wrap a b' ha hb' inner).depth := by
            simp only [WMBlock.depth]; split_ifs <;> omega
          have h2 := WMBlock.depth_le_listDepth_of_mem hb_mem
          omega
      obtain ⟨b, hb_mem, hb_dep⟩ := WMBlock.exists_mem_depth_eq_listDepth hpos
      obtain ⟨bs₁, bs₂, rfl⟩ := List.append_of_mem hb_mem
      cases b with
      | int c hc =>
        simp only [WMBlock.depth] at hb_dep; omega
      | wrap a b' ha hb' inner =>
        have hlen_inner : (WMBlock.listToList inner).length ≤ n := by
          simp only [WMBlock.listToList_append, WMBlock.listToList_cons, WMBlock.toList,
            List.length_append, List.length_singleton] at hbs
          omega
        obtain ⟨s', hnm', hto'⟩ := ih inner hlen_inner
        let x : WellMatchedWord V := ⟨WMBlock.listToList bs₁, WMBlock.listToList_wellMatched bs₁⟩
        let y : WellMatchedWord V := ⟨WMBlock.listToList bs₂, WMBlock.listToList_wellMatched bs₂⟩
        refine ⟨.step x y a b' ha hb' s', ⟨?_, hnm'⟩, ?_⟩
        · have hto_w : (Context.ofPair x y).apply ((Context.ofCallRet ha hb').apply s'.toWord) =
              ⟨WMBlock.listToList (bs₁ ++ WMBlock.wrap a b' ha hb' inner :: bs₂),
                WMBlock.listToList_wellMatched _⟩ := by
            apply WellMatchedWord.ext
            rw [Context.apply_val, Context.ofPair_left, Context.ofPair_right,
              Context.ofCallRet_apply, hto']
            simp [x, y, WMBlock.listToList_append, WMBlock.listToList_cons, WMBlock.toList,
              List.append_assoc]
          have hwrap_w : (Context.ofCallRet ha hb').apply s'.toWord =
              ⟨WMBlock.listToList [WMBlock.wrap a b' ha hb' inner],
                WMBlock.listToList_wellMatched _⟩ := by
            apply WellMatchedWord.ext
            rw [Context.ofCallRet_apply, hto']
            simp [WMBlock.listToList_cons, WMBlock.listToList_nil, WMBlock.toList]
          rw [hto_w, hwrap_w, nestingDepth, nestingDepth, WMBlock.ofWellMatched_listToList,
            WMBlock.ofWellMatched_listToList, WMBlock.listDepth_cons, WMBlock.listDepth_nil,
            Nat.max_zero]
          exact hb_dep.symm
        · apply WellMatchedWord.ext
          rw [WordStair.toWord, Context.apply_val, Context.ofPair_left, Context.ofPair_right,
            Context.ofCallRet_apply, hto']
          simp [x, y, WMBlock.listToList_append, WMBlock.listToList_cons, WMBlock.toList,
            List.append_assoc]

/-- Helper: given any nesting-maximal `WordStair` `s` and any target level `ℓ` with
`1 ≤ ℓ ≤ nestingDepth (s.wrappedWord 0)`, there exists a drop index `h < s.height` with
`nestingDepth (s.wrappedWord h) = ℓ` and `nestingDepth (s.wrappedWord (h + 1)) = ℓ - 1`. -/
private theorem exists_drop_at_level {α : Type*} {V : VPAlphabet α} {s : WordStair V}
    (hnm : s.IsNestingMaximal) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓle : ℓ ≤ nestingDepth (s.wrappedWord 0)) :
    ∃ h < s.height,
      nestingDepth (s.wrappedWord h) = ℓ ∧
      nestingDepth (s.wrappedWord (h + 1)) = ℓ - 1 ∧
      ∀ j < h, ℓ ≤ nestingDepth (s.wrappedWord j) := by
  classical
  let S : Finset ℕ :=
    (Finset.range s.height).filter fun j =>
      nestingDepth (s.wrappedWord j) = ℓ ∧ nestingDepth (s.wrappedWord (j + 1)) = ℓ - 1
  have hne : S.Nonempty := by
    let T : Finset ℕ :=
      (Finset.range (s.height + 1)).filter fun j => nestingDepth (s.wrappedWord j) < ℓ
    have hTne : T.Nonempty := by
      refine ⟨s.height, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩⟩
      rw [s.wrappedWord_eq_zero_at_height]; omega
    let m := T.min' hTne
    have hmT := Finset.min'_mem T hTne
    have hm_le : m ≤ s.height :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmT).1)
    have hm_lt : nestingDepth (s.wrappedWord m) < ℓ := (Finset.mem_filter.mp hmT).2
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_lt; omega
    let h := m - 1
    have hh_lt : h < s.height := by omega
    have hh_ge : ℓ ≤ nestingDepth (s.wrappedWord h) := by
      by_contra hlt
      have hhT : h ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_le.mp hlt⟩
      have := Finset.min'_le T h hhT
      omega
    have hstep := s.wrappedWord_ge_next hnm h hh_lt
    have hm_eq : h + 1 = m := by omega
    rw [hm_eq] at hstep
    refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh_lt, ?_, ?_⟩⟩
    · omega
    · rw [hm_eq]; omega
  let h := S.min' hne
  have hhS := Finset.min'_mem S hne
  have hh_lt : h < s.height := Finset.mem_range.mp (Finset.mem_filter.mp hhS).1
  have hh_eq : nestingDepth (s.wrappedWord h) = ℓ ∧
      nestingDepth (s.wrappedWord (h + 1)) = ℓ - 1 := (Finset.mem_filter.mp hhS).2
  refine ⟨h, hh_lt, hh_eq.1, hh_eq.2, fun j hj => ?_⟩
  by_contra hlt
  have hdec : ∀ a b, a ≤ b → b ≤ s.height →
      nestingDepth (s.wrappedWord b) ≤ nestingDepth (s.wrappedWord a) := by
    intro a b hab hb
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ihb =>
      by_cases hab' : a = b + 1
      · subst hab'; exact le_rfl
      · exact le_trans (s.wrappedWord_ge_next hnm b (by omega)).1 (ihb (by omega) (by omega))
  have hle := hdec j h (le_of_lt hj) (le_of_lt hh_lt)
  rw [hh_eq.1] at hle
  exact hlt hle

/-- Lemma `L nesting induction`: given a nesting-maximal stair factorization `s` of a wrapped word
`u = a_1 v b_1` (so `x_1 = y_1 = 1`) with `d = nestingDepth u > 0`, there exists a drop index
`h < s.height` such that:
1. `nestingDepth (s.wrappedWord h) = d`;
2. `nestingDepth (s.wrappedWord (h + 1)) = d - 1`;
3. `nestingDepth (s.hillLeft j) < d` and `nestingDepth (s.hillRight j) < d` for all `j ≤ h`. -/
theorem nestingMaximalStair_exists_drop {α : Type*} {V : VPAlphabet α}
    (s : WordStair V) (hnm : s.IsNestingMaximal)
    (hx0 : s.hillLeft 0 = 1) (hy0 : s.hillRight 0 = 1)
    (hd : 0 < nestingDepth s.toWord) :
    ∃ h < s.height,
      nestingDepth (s.wrappedWord h) = nestingDepth s.toWord ∧
      nestingDepth (s.wrappedWord (h + 1)) = nestingDepth s.toWord - 1 ∧
      ∀ j ≤ h, nestingDepth (s.hillLeft j) < nestingDepth s.toWord ∧
        nestingDepth (s.hillRight j) < nestingDepth s.toWord := by
  have h0eq : nestingDepth s.toWord = nestingDepth (s.wrappedWord 0) :=
    s.nestingDepth_toWord_eq_wrappedWord_zero hnm
  obtain ⟨h, hh_lt, hhd, hhdm, hge⟩ :=
    exists_drop_at_level hnm (nestingDepth s.toWord) hd (le_of_eq h0eq)
  have hdec : ∀ j ≤ s.height,
      nestingDepth (s.wrappedWord j) ≤ nestingDepth (s.wrappedWord 0) := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      exact le_trans (s.wrappedWord_ge_next hnm j (by omega)).1 (ih (by omega))
  refine ⟨h, hh_lt, hhd, hhdm, fun j hj => ?_⟩
  cases j with
  | zero => rw [hx0, hy0, nestingDepth_one]; exact ⟨hd, hd⟩
  | succ j =>
    have hjeq : nestingDepth (s.wrappedWord j) = nestingDepth (s.wrappedWord (j + 1)) := by
      have h1 := hge j (by omega)
      have h2 := hdec j (by omega)
      have h3 : nestingDepth s.toWord ≤ nestingDepth (s.wrappedWord (j + 1)) := by
        by_cases hlast : j + 1 = h
        · rw [hlast]; omega
        · exact hge (j + 1) (by omega)
      have h4 := hdec (j + 1) (by omega)
      omega
    have hlt := s.hill_lt_of_eq_wrappedWord hnm j (by omega) hjeq
    have hjd : nestingDepth (s.wrappedWord j) = nestingDepth s.toWord := by
      have h1 := hge j (by omega)
      have h2 := hdec j (by omega)
      omega
    rw [hjd] at hlt
    exact hlt

/-- Proposition `ptn:Bounded_nesting-depth`: every weakly length-synchronous VPL has bounded
nesting depth. -/
theorem bounded_nestingDepth_of_weaklyLengthSynchronous {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (hvpl : IsVPL V L) (hwls : IsWeaklyLengthSynchronousVPL V L) :
    ∃ d : ℕ, ∀ w : WellMatchedWord V, w.val ∈ L → nestingDepth w ≤ d := by
  classical
  obtain ⟨hfinR, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  have : Fintype (SyntacticR V L) := Fintype.ofFinite _
  have : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
  let n := extPumpingConst (SyntacticR V L)
  let m := Fintype.card (syntacticExtAlgebra V L).O
  refine ⟨n + m + 1, fun w hwL => ?_⟩
  by_contra hgt
  have hd_ge : n + m + 2 ≤ nestingDepth w := not_le.mp hgt
  obtain ⟨s, hnm, hsto⟩ := exists_nestingMaximalStair w
  have h0eq : nestingDepth (s.wrappedWord 0) = nestingDepth w := by
    rw [← hsto]; exact (s.nestingDepth_toWord_eq_wrappedWord_zero hnm).symm
  -- For each `r : Fin (m + 1)`, pick a drop index `idx r` at level `nestingDepth w - r.val ≥ n +
  -- 2`.
  have hex_drop : ∀ r : Fin (m + 1),
      ∃ h < s.height,
        nestingDepth (s.wrappedWord h) = nestingDepth w - r.val ∧
        nestingDepth (s.wrappedWord (h + 1)) = nestingDepth w - r.val - 1 := by
    intro r
    have hℓ1 : 1 ≤ nestingDepth w - r.val := by have := r.isLt; omega
    have hℓle : nestingDepth w - r.val ≤ nestingDepth (s.wrappedWord 0) := by omega
    obtain ⟨h, hh, h1, h2, _⟩ := exists_drop_at_level hnm (nestingDepth w - r.val) hℓ1 hℓle
    exact ⟨h, hh, h1, h2⟩
  choose idx hidx_lt hidx_eq hidx_next using hex_drop
  -- `idx` is strictly increasing because `nestingDepth (s.wrappedWord j)` is non-increasing in `j`.
  have hdec : ∀ a b, a ≤ b → b ≤ s.height →
      nestingDepth (s.wrappedWord b) ≤ nestingDepth (s.wrappedWord a) := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
    | succ b ihb =>
      by_cases hab' : a = b + 1
      · subst hab'; exact le_rfl
      · exact le_trans (s.wrappedWord_ge_next hnm b (by omega)).1 (ihb (by omega) (by omega))
  have hidx_strict : ∀ r₁ r₂ : Fin (m + 1), r₁ < r₂ → idx r₁ < idx r₂ := by
    intro r₁ r₂ hlt
    by_contra hge
    have hle : idx r₂ ≤ idx r₁ := not_lt.mp hge
    have h1 := hdec (idx r₂) (idx r₁) hle (le_of_lt (hidx_lt r₁))
    rw [hidx_eq r₁, hidx_eq r₂] at h1
    have : r₁.val < r₂.val := hlt
    have := r₂.isLt
    omega
  -- Pigeonhole on `r ↦ ψ_L(s.prefixStair (idx r + 1)) ∈ O_L`!
  let fO : Fin (m + 1) → (syntacticExtAlgebra V L).O :=
    fun r => (syntacticHom V L).toFunO (s.prefixStair (idx r + 1)).toContext
  have hcard : Fintype.card (syntacticExtAlgebra V L).O < Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_fin]; dsimp only [m]; omega
  obtain ⟨r₁, r₂, hne, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt fO hcard
  wlog hr : r₁ < r₂ generalizing r₁ r₂
  · exact this r₂ r₁ hne.symm hsame.symm (lt_of_le_of_ne (not_lt.mp hr) hne.symm)
  have hlt_idx : idx r₁ < idx r₂ := hidx_strict r₁ r₂ hr
  let k₁ := idx r₁ + 1
  let k₂ := idx r₂ + 1
  let δ := k₂ - k₁
  have hδ_pos : 0 < δ := by dsimp only [δ, k₁, k₂]; omega
  have hk2_le : k₁ + δ ≤ s.height := by
    have := hidx_lt r₂; dsimp only [δ, k₁, k₂]; omega
  let e : (syntacticExtAlgebra V L).O := fO r₁
  let st : StairFactorization V := (s.suffix k₁).prefixStair δ
  let c : Context V := st.toContext
  have hc_stab : c ∈ stabCtx (syntacticHom V L) e := by
    change e * (syntacticHom V L).toFunO c = e
    have hmul := s.prefixStair_add k₁ δ hk2_le
    have hk_eq : k₁ + δ = k₂ := by dsimp only [δ, k₁, k₂]; omega
    rw [hk_eq] at hmul
    have hmap := congrArg (syntacticHom V L).toFunO hmul
    rw [map_mul] at hmap
    change fO r₂ = e * (syntacticHom V L).toFunO c at hmap
    rw [← hmap]; exact hsame.symm
  have he_reach : IsReachableO (syntacticExtAlgebra V L)
      ((syntacticHom V L).toFunR '' { u : WellMatchedWord V | u.val ∈ L }) e := by
    refine ⟨(syntacticHom V L).toFunR (s.suffix k₁).toWord, 1, ?_⟩
    change e.1 ((syntacticHom V L).toFunR (s.suffix k₁).toWord) ∈ _
    rw [(syntacticHom V L).map_apply, s.prefixStair_apply_suffix k₁ (by omega), hsto]
    exact ⟨w, hwL, rfl⟩
  have hc_delta : 0 < c.delta := by
    have hsub_le : ∀ (t : WordStair V) (i d : ℕ), i + d ≤ t.height → d ≤ (t.suffix i).height := by
      intro t
      induction t with
      | base _ _ =>
        intro i d hid
        simp only [WordStair.height] at hid
        have hd0 : d = 0 := by omega
        subst hd0; exact Nat.zero_le _
      | step _ _ _ _ _ _ rest ih =>
        intro i d hid
        cases i with
        | zero => simpa [WordStair.suffix] using hid
        | succ i =>
          simp only [WordStair.height] at hid
          exact ih i d (by omega)
    have hht : st.height = δ + 1 := (s.suffix k₁).prefixStair_height δ (hsub_le s k₁ δ hk2_le)
    have hcd : c.delta = (st.height : ℤ) - 1 := st.delta_toContext
    rw [hcd, hht]; omega
  have hbd := stairFactor_hills_le_of_weaklyLengthSynchronous hwls he_reach hc_stab hc_delta
  have hst_eq : stairFactor c = st :=
    stairFactorization_unique (stairFactor_toContext c)
  rw [hst_eq] at hbd
  -- Inspect the first step of `st = (s.suffix k₁).prefixStair δ`: its hills are
  -- `(s.hillLeft (idx r₁ + 1), s.hillRight (idx r₁ + 1))`!
  have hfirst : (s.hillLeft k₁).val.length ≤ n ∧ (s.hillRight k₁).val.length ≤ n := by
    have hgen : ∀ (t : WordStair V) (i d : ℕ), 0 < d → i + d ≤ t.height →
        ((t.suffix i).prefixStair d).hillsBoundedBy n →
        (t.hillLeft i).val.length ≤ n ∧ (t.hillRight i).val.length ≤ n := by
      intro t
      induction t with
      | base _ _ => intro i d hd0 hid; simp [WordStair.height] at hid; omega
      | step x y a b ha hb rest ih =>
        intro i d hd0 hid hbd'
        cases i with
        | zero =>
          cases d with
          | zero => omega
          | succ d =>
            simp only [WordStair.suffix, WordStair.prefixStair,
                StairFactorization.hillsBoundedBy_step] at hbd'
            exact ⟨hbd'.1, hbd'.2.1⟩
        | succ i =>
          simp only [WordStair.height] at hid
          exact ih i d hd0 (by omega) hbd'
    exact hgen s k₁ δ hδ_pos hk2_le hbd
  -- Yet `idx r₁` is a drop from `nestingDepth w - r₁.val ≥ n + 2` to `≥ n + 1`, so one of those
  -- hills has nesting depth `≥ n + 1` and therefore length `≥ n + 1`!
  have hpos_next : 0 < nestingDepth (s.wrappedWord k₁) := by
    dsimp only [k₁]; rw [hidx_next r₁]; have := r₁.isLt; omega
  have hdrop : nestingDepth (s.wrappedWord (idx r₁)) =
      nestingDepth (s.wrappedWord (idx r₁ + 1)) + 1 := by
    rw [hidx_eq r₁, hidx_next r₁]; have := r₁.isLt; omega
  have hbig := s.wrappedWord_drop_hills hnm (idx r₁) (by omega) hdrop hpos_next
  rcases hbig with hl | hr'
  · have hlen := nestingDepth_le_length (s.hillLeft k₁)
    have hge_n : n + 1 ≤ nestingDepth (s.hillLeft k₁) := by
      dsimp only [k₁]; rw [hl, hidx_next r₁]; have := r₁.isLt; omega
    omega
  · have hlen := nestingDepth_le_length (s.hillRight k₁)
    have hge_n : n + 1 ≤ nestingDepth (s.hillRight k₁) := by
      dsimp only [k₁]; rw [hr', hidx_next r₁]; have := r₁.isLt; omega
    omega

end Papers.arxiv_2302_13116
