module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Thiemann, Elias Wenninger, "A Verified
   Efficient Implementation of the Weighted Path Order", arXiv:2307.14671,
   https://arxiv.org/abs/2307.14671. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14671.Terms

/-!
# Indexed Terms and Subterm Indexing

This module formalizes indexed terms, the consecutive subterm-indexing function `indexTerm`,
and Lemma `index_term` from Section 4 of René Thiemann and Elias Wenninger, *A Verified Efficient
Implementation of the Weighted Path Order* (`arXiv:2307.14671`, lines 747–768).

## Main definitions

* `Index`: numeric subterm index (`ℕ`).
* `IndexedTerm`: `Term (F × Term F V × Index) (V × Term F V × Index)`.
* `index`, `stored`, `unindex`: constant-time root index/term accessors and recursive unindexing.
* `indexTerm`: assigns consecutive indices `0, ..., |t| - 1` to all subterm occurrences of `t`.

## Main results

* `unindex_indexTerm`: `unindex (indexTerm t) = t`.
* `index_lt_size_of_subterm_indexTerm`: every subterm of `indexTerm s` has index `< s.size`.
* `subterm_eq_of_index_eq_indexTerm`: indices uniquely identify subterms of `indexTerm s`.
* `indexTerm_spec` (Lemma `index_term`, `main.tex:760`): existence of a reverse index map `ri`
  satisfying `ri (index t) = unindex t ∧ stored t = unindex t` for all subterms `t` of
  `indexTerm s`.
-/

public section

namespace Papers.arxiv_2307_14671

universe u v

/-- Subterm indices used as keys in the memoization dictionary. -/
abbrev Index := ℕ

/-- An indexed term annotates every function symbol and variable with the original subterm rooted
at that position together with a unique numeric `Index` (Section 4 of `arXiv:2307.14671`). -/
abbrev IndexedTerm (F : Type u) (V : Type v) :=
  Term (F × Term F V × Index) (V × Term F V × Index)

section IndexedTermAPI

variable {F : Type u} {V : Type v}

/-- Constant-time accessor for the root index of an indexed term (`index` in `arXiv:2307.14671`). -/
def index : IndexedTerm F V → Index
  | .var (_, _, i) => i
  | .func (_, _, i) _ => i

@[simp]
theorem index_var (x : V) (t : Term F V) (i : Index) :
    index (Term.var (x, t, i) : IndexedTerm F V) = i := by rfl

@[simp]
theorem index_func (f : F) (t : Term F V) (i : Index) (ss : List (IndexedTerm F V)) :
    index (Term.func (f, t, i) ss) = i := by rfl

/-- Constant-time accessor for the original term stored at the root (`stored` in
`arXiv:2307.14671`). -/
def stored : IndexedTerm F V → Term F V
  | .var (_, t, _) => t
  | .func (_, t, _) _ => t

@[simp]
theorem stored_var (x : V) (t : Term F V) (i : Index) :
    stored (Term.var (x, t, i) : IndexedTerm F V) = t := by rfl

@[simp]
theorem stored_func (f : F) (t : Term F V) (i : Index) (ss : List (IndexedTerm F V)) :
    stored (Term.func (f, t, i) ss) = t := by rfl

/-- Recursively erase the index and stored-term annotations (`unindex` in `arXiv:2307.14671`). -/
def unindex : IndexedTerm F V → Term F V
  | .var (x, _, _) => .var x
  | .func (f, _, _) ss => .func f (listUnindex ss)
where
  /-- Map `unindex` over a list of indexed terms. -/
  listUnindex : List (IndexedTerm F V) → List (Term F V)
    | [] => []
    | s :: ss => unindex s :: listUnindex ss

@[simp]
theorem unindex_var (x : V) (t : Term F V) (i : Index) :
    unindex (Term.var (x, t, i) : IndexedTerm F V) = .var x := by rfl

private theorem unindex_listUnindex_eq_map (ss : List (IndexedTerm F V)) :
    unindex.listUnindex ss = ss.map unindex := by
  induction ss with
  | nil => rfl
  | cons a as ih => simp [unindex.listUnindex, ih]

@[simp]
theorem unindex_func (f : F) (t : Term F V) (i : Index) (ss : List (IndexedTerm F V)) :
    unindex (Term.func (f, t, i) ss) = .func f (ss.map unindex) := by
  simp [unindex, unindex_listUnindex_eq_map]

/-- Unindexing preserves term size. -/
@[simp]
theorem size_unindex (t : IndexedTerm F V) : (unindex t).size = t.size := by
  induction t using Term.ind with
  | hvar x =>
    rcases x with ⟨x, orig, i⟩
    simp
  | hfunc f ss ih =>
    rcases f with ⟨f, orig, i⟩
    simp only [unindex_func, Term.size_func, List.map_map]
    congr 1
    congr 1
    exact List.map_congr_left (fun u hu => ih u hu)

/-- Enumerate all subterm occurrences of a term as a list. -/
def subtermList : Term F V → List (Term F V)
  | .var x => [.var x]
  | .func f ss => .func f ss :: listSubterms ss
where
  /-- Concatenate `subtermList` over a list of terms. -/
  listSubterms : List (Term F V) → List (Term F V)
    | [] => []
    | s :: ss => subtermList s ++ listSubterms ss

private theorem mem_listSubterms_iff {t : Term F V} {ss : List (Term F V)} :
    t ∈ subtermList.listSubterms ss ↔ ∃ u ∈ ss, t ∈ subtermList u := by
  induction ss with
  | nil => simp [subtermList.listSubterms]
  | cons a as ih =>
    simp [subtermList.listSubterms, ih]

/-- Membership in `subtermList s` is equivalent to `Subterm t s`. -/
theorem mem_subtermList_iff {t s : Term F V} : t ∈ subtermList s ↔ Subterm t s := by
  induction s using Term.ind with
  | hvar x =>
    simp [subtermList]
  | hfunc f ss ih =>
    simp only [subtermList, List.mem_cons, mem_listSubterms_iff, Subterm.func_iff]
    constructor
    · rintro (rfl | ⟨u, hu, hmem⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, (ih u hu).mp hmem⟩
    · rintro (rfl | ⟨u, hu, hsub⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, (ih u hu).mpr hsub⟩

/-- The length of `subtermList t` equals `t.size`, and the sum of immediate arities of all
subterms equals `t.size - 1`. -/
theorem subtermList_length_and_arity_sum (t : Term F V) :
    (subtermList t).length = t.size ∧
    ((subtermList t).map Term.arity).sum + 1 = t.size := by
  induction t using Term.ind with
  | hvar x =>
    simp [subtermList]
  | hfunc f ss ih =>
    have hlist :
        ∀ ls : List (Term F V),
          (∀ u ∈ ls, (subtermList u).length = u.size ∧
            ((subtermList u).map Term.arity).sum + 1 = u.size) →
          (subtermList.listSubterms ls).length = (ls.map Term.size).sum ∧
          ((subtermList.listSubterms ls).map Term.arity).sum + ls.length =
            (ls.map Term.size).sum := by
      intro ls
      induction ls with
      | nil =>
        intro _
        simp [subtermList.listSubterms]
      | cons a as ihas =>
        intro hmem
        have ha := hmem a (List.mem_cons_self ..)
        have htail := ihas (fun u hu => hmem u (List.mem_cons_of_mem _ hu))
        simp only [subtermList.listSubterms, List.length_append, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons, List.length_cons]
        omega
    rcases hlist ss ih with ⟨hlen, hsum⟩
    simp only [subtermList, List.length_cons, List.map_cons, List.sum_cons,
      Term.arity_func, Term.size_func, hlen]
    omega

/-- Assign consecutive indices starting from `n` to all subterms of a term (post-order),
returning the indexed term and the next unused index `n + t.size`. -/
def indexTermAux : Term F V → Index → IndexedTerm F V × Index
  | .var x, n => (.var (x, .var x, n), n + 1)
  | .func f ss, n =>
    let p := listIndex ss n
    (.func (f, .func f ss, p.2) p.1, p.2 + 1)
where
  /-- Thread consecutive indexing across a list of argument terms. -/
  listIndex : List (Term F V) → Index → List (IndexedTerm F V) × Index
    | [], n => ([], n)
    | s :: ss, n =>
      let p := indexTermAux s n
      let q := listIndex ss p.2
      (p.1 :: q.1, q.2)

/-- Index all subterms of `t` with consecutive natural numbers `0, ..., |t| - 1`
(`index_term` in `arXiv:2307.14671`). -/
def indexTerm (t : Term F V) : IndexedTerm F V :=
  (indexTermAux t 0).1

/-- Combined structural invariant for `indexTermAux t n`. -/
private theorem indexTermAux_inv (t : Term F V) :
    ∀ n : Index,
      (indexTermAux t n).2 = n + t.size ∧
      unindex (indexTermAux t n).1 = t ∧
      (∀ u, Subterm u (indexTermAux t n).1 →
        stored u = unindex u ∧ n ≤ index u ∧ index u < (indexTermAux t n).2) ∧
      (∀ u v, Subterm u (indexTermAux t n).1 → Subterm v (indexTermAux t n).1 →
        index u = index v → u = v) := by
  induction t using Term.ind with
  | hvar x =>
    intro n
    refine ⟨by simp [indexTermAux], by simp [indexTermAux], ?_, ?_⟩
    · intro u hu
      simp only [indexTermAux, Subterm.var_iff] at hu
      subst hu
      simp [indexTermAux]
    · intro u v hu hv _
      simp only [indexTermAux, Subterm.var_iff] at hu hv
      rw [hu, hv]
  | hfunc f ss ih =>
    have hlist :
        ∀ (ls : List (Term F V)),
          (∀ s ∈ ls, ∀ n : Index,
            (indexTermAux s n).2 = n + s.size ∧
            unindex (indexTermAux s n).1 = s ∧
            (∀ u, Subterm u (indexTermAux s n).1 →
              stored u = unindex u ∧ n ≤ index u ∧ index u < (indexTermAux s n).2) ∧
            (∀ u v, Subterm u (indexTermAux s n).1 → Subterm v (indexTermAux s n).1 →
              index u = index v → u = v)) →
          ∀ n : Index,
            (indexTermAux.listIndex ls n).2 = n + (ls.map Term.size).sum ∧
            (indexTermAux.listIndex ls n).1.map unindex = ls ∧
            (∀ s' ∈ (indexTermAux.listIndex ls n).1, ∀ u, Subterm u s' →
              stored u = unindex u ∧ n ≤ index u ∧ index u < (indexTermAux.listIndex ls n).2) ∧
            (∀ s₁' ∈ (indexTermAux.listIndex ls n).1, ∀ s₂' ∈ (indexTermAux.listIndex ls n).1,
              ∀ u v, Subterm u s₁' → Subterm v s₂' → index u = index v → u = v) := by
      intro ls
      induction ls with
      | nil =>
        intro _ n
        refine ⟨by simp [indexTermAux.listIndex], by simp [indexTermAux.listIndex], ?_, ?_⟩
        · intro s' hs'; cases hs'
        · intro s₁' hs₁'; cases hs₁'
      | cons a as ihas =>
        intro hmem n
        have ha := hmem a (List.mem_cons_self ..) n
        have htail := ihas (fun s hs => hmem s (List.mem_cons_of_mem _ hs)) (indexTermAux a n).2
        rcases ha with ⟨ha_snd, ha_un, ha_sub, ha_inj⟩
        rcases htail with ⟨ht_snd, ht_un, ht_sub, ht_inj⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [indexTermAux.listIndex]
          simp only [List.map_cons, List.sum_cons]
          rw [ht_snd, ha_snd]
          dsimp only [Index] at *
          omega
        · simp only [indexTermAux.listIndex, List.map_cons, ha_un, ht_un]
        · intro s' hs' u hu
          simp only [indexTermAux.listIndex, List.mem_cons] at hs'
          rcases hs' with rfl | hs'
          · rcases ha_sub u hu with ⟨hsu, hlo, hhi⟩
            refine ⟨hsu, hlo, ?_⟩
            dsimp only [indexTermAux.listIndex]
            rw [ht_snd]
            dsimp only [Index] at *
            omega
          · rcases ht_sub s' hs' u hu with ⟨hsu, hlo, hhi⟩
            refine ⟨hsu, ?_, hhi⟩
            dsimp only [Index] at *
            omega
        · intro s₁' hs₁' s₂' hs₂' u v hu hv hidx
          simp only [indexTermAux.listIndex, List.mem_cons] at hs₁' hs₂'
          rcases hs₁' with rfl | hs₁' <;> rcases hs₂' with rfl | hs₂'
          · exact ha_inj u v hu hv hidx
          · have hhi := (ha_sub u hu).2.2
            have hlo := (ht_sub s₂' hs₂' v hv).2.1
            dsimp only [Index] at *
            omega
          · have hlo := (ht_sub s₁' hs₁' u hu).2.1
            have hhi := (ha_sub v hv).2.2
            dsimp only [Index] at *
            omega
          · exact ht_inj s₁' hs₁' s₂' hs₂' u v hu hv hidx
    intro n
    rcases hlist ss ih n with ⟨hl_snd, hl_un, hl_sub, hl_inj⟩
    have hroot_un :
        unindex (Term.func (f, Term.func f ss, (indexTermAux.listIndex ss n).2)
          (indexTermAux.listIndex ss n).1) = Term.func f ss := by
      simp [hl_un]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [indexTermAux]
      rw [Term.size_func, hl_snd]
      dsimp only [Index] at *
      omega
    · simpa [indexTermAux] using hroot_un
    · intro u hu
      simp only [indexTermAux, Subterm.func_iff] at hu
      rcases hu with rfl | ⟨s', hs', hus'⟩
      · refine ⟨by simp [hroot_un], ?_, ?_⟩
        · rw [index_func, hl_snd]
          dsimp only [Index] at *
          omega
        · dsimp only [indexTermAux]
          rw [index_func]
          dsimp only [Index]
          omega
      · rcases hl_sub s' hs' u hus' with ⟨hsu, hlo, hhi⟩
        refine ⟨hsu, hlo, ?_⟩
        dsimp only [indexTermAux, Index] at *
        omega
    · intro u v hu hv hidx
      simp only [indexTermAux, Subterm.func_iff] at hu hv
      rcases hu with rfl | ⟨s₁', hs₁', hus₁⟩ <;> rcases hv with rfl | ⟨s₂', hs₂', hvs₂⟩
      · rfl
      · have hhi := (hl_sub s₂' hs₂' v hvs₂).2.2
        simp only [index_func] at hidx
        dsimp only [Index] at *
        omega
      · have hhi := (hl_sub s₁' hs₁' u hus₁).2.2
        simp only [index_func] at hidx
        dsimp only [Index] at *
        omega
      · exact hl_inj s₁' hs₁' s₂' hs₂' u v hus₁ hvs₂ hidx

/-- The ending index of `indexTermAux t n` is `n + t.size`. -/
theorem indexTermAux_snd (t : Term F V) (n : Index) : (indexTermAux t n).2 = n + t.size :=
  (indexTermAux_inv t n).1

/-- Unindexing `indexTerm t` recovers `t` (`unindex (index_term t) = t`, `main.tex:767`). -/
@[simp]
theorem unindex_indexTerm (t : Term F V) : unindex (indexTerm t) = t :=
  (indexTermAux_inv t 0).2.1

/-- For every subterm `u` of `indexTerm s`, its stored term equals `unindex u`. -/
theorem stored_eq_unindex_of_subterm_indexTerm {s : Term F V} {u : IndexedTerm F V}
    (hu : Subterm u (indexTerm s)) : stored u = unindex u :=
  ((indexTermAux_inv s 0).2.2.1 u hu).1

/-- Every subterm of `indexTerm s` receives an index strictly less than `s.size`. -/
theorem index_lt_size_of_subterm_indexTerm {s : Term F V} {u : IndexedTerm F V}
    (hu : Subterm u (indexTerm s)) : index u < s.size := by
  have h := ((indexTermAux_inv s 0).2.2.1 u hu).2.2
  rw [indexTermAux_snd, Nat.zero_add] at h
  exact h

/-- Indices uniquely identify subterms of `indexTerm s`. -/
theorem subterm_eq_of_index_eq_indexTerm {s : Term F V} {u v : IndexedTerm F V}
    (hu : Subterm u (indexTerm s)) (hv : Subterm v (indexTerm s)) (hidx : index u = index v) :
    u = v :=
  (indexTermAux_inv s 0).2.2.2 u v hu hv hidx

/-- Explicit reverse-index lookup map on the subterms of an indexed term. -/
private def revIndexOf (default : Term F V) (s : IndexedTerm F V) (i : Index) : Term F V :=
  match (subtermList s).find? (fun u => index u == i) with
  | some u => unindex u
  | none => default

/-- Lemma `index_term` (`arXiv:2307.14671`, Section 4, line 760):
for every term `s`, there exists a reverse index function `ri : Index → Term F V` such that
every subterm `t` of `indexTerm s` satisfies `ri (index t) = unindex t ∧ stored t = unindex t`. -/
theorem indexTerm_spec (s : Term F V) :
    ∃ ri : Index → Term F V,
      ∀ t, Subterm t (indexTerm s) → ri (index t) = unindex t ∧ stored t = unindex t := by
  refine ⟨revIndexOf s (indexTerm s), ?_⟩
  intro t ht
  refine ⟨?_, stored_eq_unindex_of_subterm_indexTerm ht⟩
  unfold revIndexOf
  cases hfind : (subtermList (indexTerm s)).find? (fun u => index u == index t) with
  | none =>
    have hmem : t ∈ subtermList (indexTerm s) := mem_subtermList_iff.mpr ht
    have hfalse := List.find?_eq_none.mp hfind t hmem
    simp at hfalse
  | some u =>
    have hu_mem : u ∈ subtermList (indexTerm s) := List.mem_of_find?_eq_some hfind
    have hu_sub : Subterm u (indexTerm s) := mem_subtermList_iff.mp hu_mem
    have hu_idx : index u = index t := by
      have hpred := List.find?_some hfind
      simpa using hpred
    have heq : u = t := subterm_eq_of_index_eq_indexTerm hu_sub ht hu_idx
    simp [heq]

end IndexedTermAPI

end Papers.arxiv_2307_14671
