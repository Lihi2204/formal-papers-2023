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
# The Weighted Path Order and Recursive Path Order

This module formalizes the recursive definition and direct executable implementation of the
Weighted Path Order (Section 3 of René Thiemann and Elias Wenninger, *A Verified Efficient
Implementation of the Weighted Path Order*, `arXiv:2307.14671`, lines 661–713), together with
the Recursive Path Order instantiation (`main.tex:896–901`).

## Main definitions

* `wpoProp`, `wpoStrict`, `wpoWeak`: relational strict and non-strict WPO (`≻_WPO`, `≻sim_WPO`).
* `wpo`: direct executable recursive WPO returning `(s ≻_WPO t, s ≻sim_WPO t)`.
* `rpoProp`, `rpoStrict`, `rpoWeak`, `rpo`: lexicographic Recursive Path Order.

## Main results

* `wpoStrict_iff`, `wpoWeak_iff`: defining recursive equivalences matching Section 3 of
  `arXiv:2307.14671`.
* `wpoStrict_le_wpoWeak`: strict WPO implies non-strict WPO.
* `wpo_eq`, `wpo_spec`, `wpo_fst_iff`, `wpo_snd_iff`: unfolding and exact soundness/completeness
  of executable `wpo` against `wpoStrict` and `wpoWeak`.
* `wpoStrict_trivial_eq_rpoStrict`, `wpoWeak_trivial_eq_rpoWeak`, `rpo_spec`: RPO as WPO with
  the trivial reduction pair `(∅, ⊤)`.
-/

public section

namespace Papers.arxiv_2307_14671

universe u v

section RelationalWPO

variable {F : Type u} {V : Type v}

/-- Combined recursive definition of `(s ≻_WPO t, s ≻sim_WPO t)` by well-founded recursion on
`s.size + t.size` (Section 3 of `arXiv:2307.14671`, lines 673–706). -/
def wpoProp (prec : F → F → Prop) (gt ge : Term F V → Term F V → Prop)
    (s t : Term F V) : Prop × Prop :=
  (gt s t ∨
    (ge s t ∧
      match s with
      | .var _ => False
      | .func f ss =>
        (∃ (u : {u // u ∈ ss}), (wpoProp prec gt ge u.1 t).2) ∨
        match t with
        | .var _ => False
        | .func g ts =>
          (∀ (v : {v // v ∈ ts}), (wpoProp prec gt ge (.func f ss) v.1).1) ∧
          (prec f g ∨
            (f = g ∧
              ∃ hlen : ss.length = ts.length,
                ∃ (i : ℕ) (hi : i < ss.length),
                  (∀ (j : ℕ) (hj : j < i),
                    (wpoProp prec gt ge (ss[j]'(lt_trans hj hi))
                      (ts[j]'(hlen ▸ lt_trans hj hi))).2) ∧
                  (wpoProp prec gt ge (ss[i]'hi) (ts[i]'(hlen ▸ hi))).1))),
   gt s t ∨
    (ge s t ∧
      match s with
      | .var x => t = .var x
      | .func f ss =>
        (∃ (u : {u // u ∈ ss}), (wpoProp prec gt ge u.1 t).2) ∨
        match t with
        | .var _ => False
        | .func g ts =>
          (∀ (v : {v // v ∈ ts}), (wpoProp prec gt ge (.func f ss) v.1).1) ∧
          (prec f g ∨
            (f = g ∧
              ∃ hlen : ss.length = ts.length,
                (∃ (i : ℕ) (hi : i < ss.length),
                  (∀ (j : ℕ) (hj : j < i),
                    (wpoProp prec gt ge (ss[j]'(lt_trans hj hi))
                      (ts[j]'(hlen ▸ lt_trans hj hi))).2) ∧
                  (wpoProp prec gt ge (ss[i]'hi) (ts[i]'(hlen ▸ hi))).1) ∨
                (∀ (i : ℕ) (hi : i < ss.length),
                  (wpoProp prec gt ge (ss[i]'hi) (ts[i]'(hlen ▸ hi))).2)))))
termination_by s.size + t.size
decreasing_by
  · have hlt := Term.size_lt_of_mem_args (f := f) u.2; omega
  · have hlt := Term.size_lt_of_mem_args (f := g) v.2; omega
  · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem (lt_trans hj hi))
    have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ lt_trans hj hi))
    omega
  · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
    have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ hi))
    omega
  · have hlt := Term.size_lt_of_mem_args (f := f) u.2; omega
  · have hlt := Term.size_lt_of_mem_args (f := g) v.2; omega
  · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem (lt_trans hj hi))
    have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ lt_trans hj hi))
    omega
  · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
    have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ hi))
    omega
  · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
    have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ hi))
    omega

/-- The strict Weighted Path Order relation `s ≻_WPO t` (Section 3 of `arXiv:2307.14671`). -/
def wpoStrict (prec : F → F → Prop) (gt ge : Term F V → Term F V → Prop)
    (s t : Term F V) : Prop :=
  (wpoProp prec gt ge s t).1

/-- The non-strict Weighted Path Order relation `s ≻sim_WPO t` (Section 3 of `arXiv:2307.14671`). -/
def wpoWeak (prec : F → F → Prop) (gt ge : Term F V → Term F V → Prop)
    (s t : Term F V) : Prop :=
  (wpoProp prec gt ge s t).2

/-- Defining recursive equivalence for `wpoStrict` (clauses 1, 2a, 2b of `main.tex:677–702`). -/
theorem wpoStrict_iff (prec : F → F → Prop) (gt ge : Term F V → Term F V → Prop)
    (s t : Term F V) :
    wpoStrict prec gt ge s t ↔
      gt s t ∨
      (ge s t ∧
        ((∃ f ss, s = .func f ss ∧ ∃ u ∈ ss, wpoWeak prec gt ge u t) ∨
         (∃ f ss g ts, s = .func f ss ∧ t = .func g ts ∧
           (∀ v ∈ ts, wpoStrict prec gt ge s v) ∧
           (prec f g ∨
             (f = g ∧ ss.length = ts.length ∧
               LexExtStrict (wpoStrict prec gt ge) (wpoWeak prec gt ge) ss ts))))) := by
  unfold wpoStrict
  rw [wpoProp.eq_def]
  dsimp only
  cases s with
  | var x =>
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact Or.inl h
      · exact False.elim h
    · rintro (h | ⟨_, ⟨f, ss, h1, _⟩ | ⟨f, ss, g, ts, h1, _⟩⟩)
      · exact Or.inl h
      · cases h1
      · cases h1
  | func f ss =>
    cases t with
    | var y =>
      constructor
      · rintro (h | ⟨hge, ⟨⟨u, hu⟩, hw⟩ | h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hge, Or.inl ⟨f, ss, rfl, u, hu, hw⟩⟩
        · exact False.elim h
      · rintro (h | ⟨hge, ⟨f', ss', h1, u, hu, hw⟩ | ⟨f', ss', g, ts, _, h2, _⟩⟩)
        · exact Or.inl h
        · cases h1
          exact Or.inr ⟨hge, Or.inl ⟨⟨u, hu⟩, hw⟩⟩
        · cases h2
    | func g ts =>
      constructor
      · rintro (h | ⟨hge, ⟨⟨u, hu⟩, hw⟩ | ⟨hall, hprec | ⟨rfl, hlen, i, hi, hlt, hgt⟩⟩⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hge, Or.inl ⟨f, ss, rfl, u, hu, hw⟩⟩
        · exact Or.inr ⟨hge, Or.inr ⟨f, ss, g, ts, rfl, rfl,
            fun v hv => hall ⟨v, hv⟩, Or.inl hprec⟩⟩
        · exact Or.inr ⟨hge, Or.inr ⟨f, ss, f, ts, rfl, rfl,
            fun v hv => hall ⟨v, hv⟩, Or.inr ⟨rfl, hlen,
              lexExtStrict_iff.mpr ⟨hlen, i, hi, hlt, hgt⟩⟩⟩⟩
      · rintro (h | ⟨hge, ⟨f', ss', h1, u, hu, hw⟩ |
            ⟨f', ss', g', ts', h1, h2, hall, hprec | ⟨heq, _, hlex⟩⟩⟩)
        · exact Or.inl h
        · cases h1
          exact Or.inr ⟨hge, Or.inl ⟨⟨u, hu⟩, hw⟩⟩
        · cases h1; cases h2
          exact Or.inr ⟨hge, Or.inr ⟨fun ⟨v, hv⟩ => hall v hv, Or.inl hprec⟩⟩
        · cases h1; cases h2
          rcases lexExtStrict_iff.mp hlex with ⟨hlen, i, hi, hlt, hgt⟩
          exact Or.inr ⟨hge, Or.inr ⟨fun ⟨v, hv⟩ => hall v hv,
            Or.inr ⟨heq, hlen, i, hi, hlt, hgt⟩⟩⟩

/-- Defining recursive equivalence for `wpoWeak` (`main.tex:704–706`). -/
theorem wpoWeak_iff (prec : F → F → Prop) (gt ge : Term F V → Term F V → Prop)
    (s t : Term F V) :
    wpoWeak prec gt ge s t ↔
      gt s t ∨
      (ge s t ∧
        ((∃ x, s = .var x ∧ t = .var x) ∨
         (∃ f ss, s = .func f ss ∧ ∃ u ∈ ss, wpoWeak prec gt ge u t) ∨
         (∃ f ss g ts, s = .func f ss ∧ t = .func g ts ∧
           (∀ v ∈ ts, wpoStrict prec gt ge s v) ∧
           (prec f g ∨
             (f = g ∧ ss.length = ts.length ∧
               LexExtWeak (wpoStrict prec gt ge) (wpoWeak prec gt ge) ss ts))))) := by
  unfold wpoWeak
  rw [wpoProp.eq_def]
  dsimp only
  cases s with
  | var x =>
    constructor
    · rintro (h | ⟨hge, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hge, Or.inl ⟨x, rfl, rfl⟩⟩
    · rintro (h | ⟨hge, ⟨y, h1, h2⟩ | ⟨f, ss, h1, _⟩ | ⟨f, ss, g, ts, h1, _⟩⟩)
      · exact Or.inl h
      · cases h1; exact Or.inr ⟨hge, h2⟩
      · cases h1
      · cases h1
  | func f ss =>
    cases t with
    | var y =>
      constructor
      · rintro (h | ⟨hge, ⟨⟨u, hu⟩, hw⟩ | h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hge, Or.inr (Or.inl ⟨f, ss, rfl, u, hu, hw⟩)⟩
        · exact False.elim h
      · rintro (h | ⟨hge, ⟨x, h1, _⟩ | ⟨f', ss', h1, u, hu, hw⟩ |
            ⟨f', ss', g, ts, _, h2, _⟩⟩)
        · exact Or.inl h
        · cases h1
        · cases h1; exact Or.inr ⟨hge, Or.inl ⟨⟨u, hu⟩, hw⟩⟩
        · cases h2
    | func g ts =>
      constructor
      · rintro (h | ⟨hge, ⟨⟨u, hu⟩, hw⟩ |
            ⟨hall, hprec | ⟨rfl, hlen, ⟨i, hi, hlt, hgt⟩ | hall_ge⟩⟩⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hge, Or.inr (Or.inl ⟨f, ss, rfl, u, hu, hw⟩)⟩
        · exact Or.inr ⟨hge, Or.inr (Or.inr ⟨f, ss, g, ts, rfl, rfl,
            fun v hv => hall ⟨v, hv⟩, Or.inl hprec⟩)⟩
        · exact Or.inr ⟨hge, Or.inr (Or.inr ⟨f, ss, f, ts, rfl, rfl,
            fun v hv => hall ⟨v, hv⟩, Or.inr ⟨rfl, hlen,
              lexExtWeak_iff.mpr (Or.inl (lexExtStrict_iff.mpr ⟨hlen, i, hi, hlt, hgt⟩))⟩⟩)⟩
        · exact Or.inr ⟨hge, Or.inr (Or.inr ⟨f, ss, f, ts, rfl, rfl,
            fun v hv => hall ⟨v, hv⟩, Or.inr ⟨rfl, hlen,
              lexExtWeak_iff.mpr (Or.inr ⟨hlen, hall_ge⟩)⟩⟩)⟩
      · rintro (h | ⟨hge, ⟨x, h1, _⟩ | ⟨f', ss', h1, u, hu, hw⟩ |
            ⟨f', ss', g', ts', h1, h2, hall, hprec | ⟨heq, _, hlex⟩⟩⟩)
        · exact Or.inl h
        · cases h1
        · cases h1; exact Or.inr ⟨hge, Or.inl ⟨⟨u, hu⟩, hw⟩⟩
        · cases h1; cases h2
          exact Or.inr ⟨hge, Or.inr ⟨fun ⟨v, hv⟩ => hall v hv, Or.inl hprec⟩⟩
        · cases h1; cases h2
          rcases lexExtWeak_iff.mp hlex with hstrict | ⟨hlen, hall_ge⟩
          · rcases lexExtStrict_iff.mp hstrict with ⟨hlen, i, hi, hlt, hgt⟩
            exact Or.inr ⟨hge, Or.inr ⟨fun ⟨v, hv⟩ => hall v hv,
              Or.inr ⟨heq, hlen, Or.inl ⟨i, hi, hlt, hgt⟩⟩⟩⟩
          · exact Or.inr ⟨hge, Or.inr ⟨fun ⟨v, hv⟩ => hall v hv,
              Or.inr ⟨heq, hlen, Or.inr hall_ge⟩⟩⟩

/-- Every strictly WPO-related pair is also non-strictly WPO-related. -/
theorem wpoStrict_le_wpoWeak {prec : F → F → Prop} {gt ge : Term F V → Term F V → Prop}
    {s t : Term F V} (h : wpoStrict prec gt ge s t) : wpoWeak prec gt ge s t := by
  rw [wpoStrict_iff] at h
  rw [wpoWeak_iff]
  rcases h with hgt | ⟨hge, h2a | ⟨f, ss, g, ts, hs, ht, hall, hprec | ⟨rfl, hlen, hlex⟩⟩⟩
  · exact Or.inl hgt
  · exact Or.inr ⟨hge, Or.inr (Or.inl h2a)⟩
  · exact Or.inr ⟨hge, Or.inr (Or.inr ⟨f, ss, g, ts, hs, ht, hall, Or.inl hprec⟩)⟩
  · exact Or.inr ⟨hge, Or.inr (Or.inr ⟨f, ss, f, ts, hs, ht, hall,
      Or.inr ⟨rfl, hlen, hlex.toWeak⟩⟩)⟩

/-! ### Executable Recursive WPO -/

/-- Direct recursive executable implementation of WPO (`wpo` in `arXiv:2307.14671`, lines 711,
804), returning `(s ≻_WPO t, s ≻sim_WPO t)`. -/
def wpo [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) : Term F V × Term F V → Bool × Bool
  | (s, t) =>
    if gt s t then (true, true)
    else if !ge s t then (false, false)
    else
      match s with
      | .var x =>
        match t with
        | .var y => (false, decide (x = y))
        | .func _ _ => (false, false)
      | .func f ss =>
        if ss.attach.any (fun u => (wpo prec gt ge (u.1, t)).2) then (true, true)
        else
          match t with
          | .var _ => (false, false)
          | .func g ts =>
            if ts.attach.all (fun v => (wpo prec gt ge (.func f ss, v.1)).1) then
              if prec f g then (true, true)
              else if f == g && ss.length == ts.length then
                lexExt (fun q => wpo prec gt ge (q.1.1, q.2.1)) ss.attach ts.attach
              else (false, false)
            else (false, false)
termination_by p => p.1.size + p.2.size
decreasing_by
  · have hlt := Term.size_lt_of_mem_args (f := f) u.2; omega
  · have hlt := Term.size_lt_of_mem_args (f := g) v.2; omega
  · have h1 := Term.size_lt_of_mem_args (f := f) q.1.2
    have h2 := Term.size_lt_of_mem_args (f := g) q.2.2
    omega

/-- Unattached unfolding equation for executable `wpo`. -/
theorem wpo_eq [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (s t : Term F V) :
    wpo prec gt ge (s, t) =
      if gt s t then (true, true)
      else if !ge s t then (false, false)
      else
        match s with
        | .var x =>
          match t with
          | .var y => (false, decide (x = y))
          | .func _ _ => (false, false)
        | .func f ss =>
          if ss.any (fun u => (wpo prec gt ge (u, t)).2) then (true, true)
          else
            match t with
            | .var _ => (false, false)
            | .func g ts =>
              if ts.all (fun v => (wpo prec gt ge (.func f ss, v)).1) then
                if prec f g then (true, true)
                else if f == g && ss.length == ts.length then
                  lexExt (wpo prec gt ge) ss ts
                else (false, false)
              else (false, false) := by
  rw [wpo.eq_def]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · cases s with
      | var x => rfl
      | func f ss =>
        dsimp only
        have hany :
            ss.attach.any (fun u => (wpo prec gt ge (u.1, t)).2) =
              ss.any (fun u => (wpo prec gt ge (u, t)).2) := by
          have h := List.any_map (f := Subtype.val) (p := fun u => (wpo prec gt ge (u, t)).2)
            (l := ss.attach)
          have h' : List.map Subtype.val ss.attach = ss := by simp
          rw [h'] at h
          exact h.symm
        rw [hany]
        split
        · rfl
        · cases t with
          | var y => rfl
          | func g ts =>
            dsimp only
            have hall :
                ts.attach.all (fun v => (wpo prec gt ge (.func f ss, v.1)).1) =
                  ts.all (fun v => (wpo prec gt ge (.func f ss, v)).1) := by
              have h := List.all_map (f := Subtype.val)
                (p := fun v => (wpo prec gt ge (.func f ss, v)).1) (l := ts.attach)
              have h' : List.map Subtype.val ts.attach = ts := by simp
              rw [h'] at h
              exact h.symm
            rw [hall]
            split
            · split
              · rfl
              · split
                · exact lexExt_attach (wpo prec gt ge) ss ts
                · rfl
            · rfl

/-- Simultaneous soundness and completeness of executable `wpo` against `wpoStrict` and
`wpoWeak`. -/
theorem wpo_spec [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (s t : Term F V) :
    ((wpo prec gt ge (s, t)).1 = true ↔
      wpoStrict (fun f g => prec f g = true) (fun a b => gt a b = true)
        (fun a b => ge a b = true) s t) ∧
    ((wpo prec gt ge (s, t)).2 = true ↔
      wpoWeak (fun f g => prec f g = true) (fun a b => gt a b = true)
        (fun a b => ge a b = true) s t) := by
  have hstrong : ∀ n (s t : Term F V), s.size + t.size ≤ n →
      ((wpo prec gt ge (s, t)).1 = true ↔
        wpoStrict (fun f g => prec f g = true) (fun a b => gt a b = true)
          (fun a b => ge a b = true) s t) ∧
      ((wpo prec gt ge (s, t)).2 = true ↔
        wpoWeak (fun f g => prec f g = true) (fun a b => gt a b = true)
          (fun a b => ge a b = true) s t) := by
    intro n
    induction n with
    | zero =>
      intro s t hle
      have := s.size_pos
      omega
    | succ k ih =>
      intro s t hle
      rw [wpo_eq, wpoStrict_iff, wpoWeak_iff]
      cases hgt : gt s t with
      | true => simp
      | false =>
        cases hge : ge s t with
        | false => simp
        | true =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, false_or, true_and]
          cases s with
          | var x =>
            cases t with
            | var y =>
              simp only [Bool.false_eq_true, reduceCtorEq, false_and, exists_const, exists_false,
                and_self, or_self, decide_eq_true_eq, Term.var.injEq, exists_eq_left', or_false,
                true_and]
              exact eq_comm
            | func g ts => simp
          | func f ss =>
            have h2a_iff :
                ss.any (fun u => (wpo prec gt ge (u, t)).2) = true ↔
                  ∃ u ∈ ss, wpoWeak (fun f g => prec f g = true)
                    (fun a b => gt a b = true) (fun a b => ge a b = true) u t := by
              rw [List.any_eq_true]
              constructor
              · rintro ⟨u, hu, hwu⟩
                have hlt := Term.size_lt_of_mem_args (f := f) hu
                exact ⟨u, hu, (ih u t (by omega)).2.mp hwu⟩
              · rintro ⟨u, hu, hwu⟩
                have hlt := Term.size_lt_of_mem_args (f := f) hu
                exact ⟨u, hu, (ih u t (by omega)).2.mpr hwu⟩
            cases h2a : ss.any (fun u => (wpo prec gt ge (u, t)).2) with
            | true =>
              simp only [h2a, ↓reduceIte]
              have ⟨u, hu, hwu⟩ := h2a_iff.mp h2a
              constructor
              · exact iff_of_true trivial (Or.inl ⟨f, ss, rfl, u, hu, hwu⟩)
              · exact iff_of_true trivial (Or.inr (Or.inl ⟨f, ss, rfl, u, hu, hwu⟩))
            | false =>
              have hno2a : ¬ ∃ u ∈ ss, wpoWeak (fun f g => prec f g = true)
                  (fun a b => gt a b = true) (fun a b => ge a b = true) u t := by
                intro hex
                have := h2a_iff.mpr hex
                rw [h2a] at this
                cases this
              simp only [h2a, Bool.false_eq_true, ↓reduceIte]
              cases t with
              | var y =>
                constructor
                · simp [hno2a]
                · simp [hno2a]
              | func g ts =>
                have hall_iff :
                    ts.all (fun v => (wpo prec gt ge (.func f ss, v)).1) = true ↔
                      ∀ v ∈ ts, wpoStrict (fun f g => prec f g = true)
                        (fun a b => gt a b = true) (fun a b => ge a b = true) (.func f ss) v := by
                  rw [List.all_eq_true]
                  constructor
                  · intro h v hv
                    have hlt := Term.size_lt_of_mem_args (f := g) hv
                    exact (ih (.func f ss) v (by omega)).1.mp (h v hv)
                  · intro h v hv
                    have hlt := Term.size_lt_of_mem_args (f := g) hv
                    exact (ih (.func f ss) v (by omega)).1.mpr (h v hv)
                cases hall : ts.all (fun v => (wpo prec gt ge (.func f ss, v)).1) with
                | false =>
                  have hnoall : ¬ ∀ v ∈ ts, wpoStrict (fun f g => prec f g = true)
                      (fun a b => gt a b = true) (fun a b => ge a b = true) (.func f ss) v := by
                    intro h
                    have := hall_iff.mpr h
                    rw [hall] at this
                    cases this
                  simp only [hall, Bool.false_eq_true, ↓reduceIte]
                  simp [hno2a, hnoall]
                | true =>
                  have hall' := hall_iff.mp hall
                  simp only [hall, ↓reduceIte]
                  cases hprec : prec f g with
                  | true =>
                    simp only [↓reduceIte]
                    constructor
                    · exact iff_of_true trivial
                        (Or.inr ⟨f, ss, g, ts, rfl, rfl, hall', Or.inl hprec⟩)
                    · exact iff_of_true trivial
                        (Or.inr (Or.inr ⟨f, ss, g, ts, rfl, rfl, hall', Or.inl hprec⟩))
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    by_cases hfg : f = g ∧ ss.length = ts.length
                    · rcases hfg with ⟨rfl, hlen⟩
                      simp only [beq_self_eq_true, hlen, Bool.and_self, ↓reduceIte]
                      have hlex1 :
                          (lexExt (wpo prec gt ge) ss ts).1 = true ↔
                            LexExtStrict (wpoStrict (fun f g => prec f g = true)
                              (fun a b => gt a b = true) (fun a b => ge a b = true))
                              (wpoWeak (fun f g => prec f g = true)
                                (fun a b => gt a b = true) (fun a b => ge a b = true)) ss ts := by
                        rw [lexExt_fst_iff _ hlen, lexExtStrict_iff, lexExtStrict_iff]
                        constructor
                        · rintro ⟨hl, i, hi, hlt_i, hgt_i⟩
                          refine ⟨hl, i, hi, ?_, ?_⟩
                          · intro j hj
                            have h1 := Term.size_lt_of_mem_args (f := f)
                              (List.getElem_mem (lt_trans hj hi))
                            have h2 := Term.size_lt_of_mem_args (f := f)
                              (List.getElem_mem (hl ▸ lt_trans hj hi))
                            exact (ih _ _ (by omega)).2.mp (hlt_i j hj)
                          · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
                            have h2 := Term.size_lt_of_mem_args (f := f)
                              (List.getElem_mem (hl ▸ hi))
                            exact (ih _ _ (by omega)).1.mp hgt_i
                        · rintro ⟨hl, i, hi, hlt_i, hgt_i⟩
                          refine ⟨hl, i, hi, ?_, ?_⟩
                          · intro j hj
                            have h1 := Term.size_lt_of_mem_args (f := f)
                              (List.getElem_mem (lt_trans hj hi))
                            have h2 := Term.size_lt_of_mem_args (f := f)
                              (List.getElem_mem (hl ▸ lt_trans hj hi))
                            exact (ih _ _ (by omega)).2.mpr (hlt_i j hj)
                          · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
                            have h2 := Term.size_lt_of_mem_args (f := f)
                              (List.getElem_mem (hl ▸ hi))
                            exact (ih _ _ (by omega)).1.mpr hgt_i
                      have hlex2 :
                          (lexExt (wpo prec gt ge) ss ts).2 = true ↔
                            LexExtWeak (wpoStrict (fun f g => prec f g = true)
                              (fun a b => gt a b = true) (fun a b => ge a b = true))
                              (wpoWeak (fun f g => prec f g = true)
                                (fun a b => gt a b = true) (fun a b => ge a b = true)) ss ts := by
                        rw [lexExt_snd_iff _ hlen, lexExtWeak_iff, lexExtWeak_iff]
                        constructor
                        · rintro (hs | ⟨hl, hall_w⟩)
                          · exact Or.inl (hlex1.mp ((lexExt_fst_iff _ hlen).mpr hs))
                          · refine Or.inr ⟨hl, fun i hi => ?_⟩
                            have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
                            have h2 := Term.size_lt_of_mem_args (f := f)
                              (List.getElem_mem (hl ▸ hi))
                            exact (ih _ _ (by omega)).2.mp (hall_w i hi)
                        · rintro (hs | ⟨hl, hall_w⟩)
                          · exact Or.inl ((lexExt_fst_iff _ hlen).mp (hlex1.mpr hs))
                          · refine Or.inr ⟨hl, fun i hi => ?_⟩
                            have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
                            have h2 := Term.size_lt_of_mem_args (f := f)
                              (List.getElem_mem (hl ▸ hi))
                            exact (ih _ _ (by omega)).2.mpr (hall_w i hi)
                      constructor
                      · rw [hlex1]
                        constructor
                        · intro hl
                          exact Or.inr ⟨f, ss, f, ts, rfl, rfl, hall', Or.inr ⟨rfl, hlen, hl⟩⟩
                        · rintro (⟨_, _, h1, hex⟩ | ⟨_, _, _, _, h1, h2, _, hp | ⟨_, _, hl⟩⟩)
                          · cases h1; exact absurd hex hno2a
                          · cases h1; cases h2; rw [hprec] at hp; cases hp
                          · cases h1; cases h2; exact hl
                      · rw [hlex2]
                        constructor
                        · intro hl
                          exact Or.inr (Or.inr
                            ⟨f, ss, f, ts, rfl, rfl, hall', Or.inr ⟨rfl, hlen, hl⟩⟩)
                        · rintro (⟨_, h1, _⟩ | ⟨_, _, h1, hex⟩ |
                              ⟨_, _, _, _, h1, h2, _, hp | ⟨_, _, hl⟩⟩)
                          · cases h1
                          · cases h1; exact absurd hex hno2a
                          · cases h1; cases h2; rw [hprec] at hp; cases hp
                          · cases h1; cases h2; exact hl
                    · have hcond : (f == g && ss.length == ts.length) = false := by
                        cases hf : (f == g) <;> cases hl : (ss.length == ts.length)
                        · rfl
                        · rfl
                        · rfl
                        · exfalso
                          exact hfg ⟨eq_of_beq hf, eq_of_beq hl⟩
                      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                      constructor
                      · constructor
                        · intro h; cases h
                        · rintro (⟨_, _, h1, hex⟩ | ⟨_, _, _, _, h1, h2, _, h3 | ⟨hf, hl, _⟩⟩)
                          · cases h1; exact absurd hex hno2a
                          · cases h1; cases h2; rw [hprec] at h3; cases h3
                          · cases h1; cases h2; exact absurd ⟨hf, hl⟩ hfg
                      · constructor
                        · intro h; cases h
                        · rintro (⟨_, h1, _⟩ | ⟨_, _, h1, hex⟩ |
                              ⟨_, _, _, _, h1, h2, _, h3 | ⟨hf, hl, _⟩⟩)
                          · cases h1
                          · cases h1; exact absurd hex hno2a
                          · cases h1; cases h2; rw [hprec] at h3; cases h3
                          · cases h1; cases h2; exact absurd ⟨hf, hl⟩ hfg
  exact hstrong (s.size + t.size) s t le_rfl

/-- First component of executable `wpo` decides `wpoStrict`. -/
theorem wpo_fst_iff [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (s t : Term F V) :
    (wpo prec gt ge (s, t)).1 = true ↔
      wpoStrict (fun f g => prec f g = true) (fun a b => gt a b = true)
        (fun a b => ge a b = true) s t :=
  (wpo_spec prec gt ge s t).1

/-- Second component of executable `wpo` decides `wpoWeak`. -/
theorem wpo_snd_iff [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (gt ge : Term F V → Term F V → Bool) (s t : Term F V) :
    (wpo prec gt ge (s, t)).2 = true ↔
      wpoWeak (fun f g => prec f g = true) (fun a b => gt a b = true)
        (fun a b => ge a b = true) s t :=
  (wpo_spec prec gt ge s t).2

/-! ### Recursive Path Order (RPO) as an Instance of WPO -/

/-- The trivial reduction pair `(∅, ⊤)` where `gt` is empty and `ge` relates all terms
(`arXiv:2307.14671`, Section 4, lines 899–901). -/
theorem trivial_isReductionPair :
    IsReductionPair (F := F) (V := V) (fun _ _ => False) (fun _ _ => True) where
  terminating := WellFounded.intro (fun s => Acc.intro s (fun _ h => False.elim h))
  compat := by rintro _ _ ⟨_, _, _, h, _⟩; exact h
  subst_gt := fun _ _ _ h => False.elim h
  subst_ge := fun _ _ _ _ => trivial
  context_ge := fun _ _ _ _ => trivial

/-- Independent recursive definition of the lexicographic Recursive Path Order
`(rpoStrict, rpoWeak)` without any base reduction pair `(gt, ge)`. -/
def rpoProp (prec : F → F → Prop) (s t : Term F V) : Prop × Prop :=
  (match s with
    | .var _ => False
    | .func f ss =>
      (∃ (u : {u // u ∈ ss}), (rpoProp prec u.1 t).2) ∨
      match t with
      | .var _ => False
      | .func g ts =>
        (∀ (v : {v // v ∈ ts}), (rpoProp prec (.func f ss) v.1).1) ∧
        (prec f g ∨
          (f = g ∧
            ∃ hlen : ss.length = ts.length,
              ∃ (i : ℕ) (hi : i < ss.length),
                (∀ (j : ℕ) (hj : j < i),
                  (rpoProp prec (ss[j]'(lt_trans hj hi)) (ts[j]'(hlen ▸ lt_trans hj hi))).2) ∧
                (rpoProp prec (ss[i]'hi) (ts[i]'(hlen ▸ hi))).1)),
   match s with
    | .var x => t = .var x
    | .func f ss =>
      (∃ (u : {u // u ∈ ss}), (rpoProp prec u.1 t).2) ∨
      match t with
      | .var _ => False
      | .func g ts =>
        (∀ (v : {v // v ∈ ts}), (rpoProp prec (.func f ss) v.1).1) ∧
        (prec f g ∨
          (f = g ∧
            ∃ hlen : ss.length = ts.length,
              (∃ (i : ℕ) (hi : i < ss.length),
                (∀ (j : ℕ) (hj : j < i),
                  (rpoProp prec (ss[j]'(lt_trans hj hi)) (ts[j]'(hlen ▸ lt_trans hj hi))).2) ∧
                (rpoProp prec (ss[i]'hi) (ts[i]'(hlen ▸ hi))).1) ∨
              (∀ (i : ℕ) (hi : i < ss.length),
                (rpoProp prec (ss[i]'hi) (ts[i]'(hlen ▸ hi))).2))))
termination_by s.size + t.size
decreasing_by
  · have hlt := Term.size_lt_of_mem_args (f := f) u.2; omega
  · have hlt := Term.size_lt_of_mem_args (f := g) v.2; omega
  · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem (lt_trans hj hi))
    have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ lt_trans hj hi))
    omega
  · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
    have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ hi))
    omega
  · have hlt := Term.size_lt_of_mem_args (f := f) u.2; omega
  · have hlt := Term.size_lt_of_mem_args (f := g) v.2; omega
  · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem (lt_trans hj hi))
    have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ lt_trans hj hi))
    omega
  · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
    have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ hi))
    omega
  · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
    have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ hi))
    omega

/-- Strict lexicographic Recursive Path Order `s ≻_RPO t`. -/
def rpoStrict (prec : F → F → Prop) (s t : Term F V) : Prop := (rpoProp prec s t).1

/-- Non-strict lexicographic Recursive Path Order `s ≻sim_RPO t`. -/
def rpoWeak (prec : F → F → Prop) (s t : Term F V) : Prop := (rpoProp prec s t).2

/-- Direct recursive executable RPO returning `(s ≻_RPO t, s ≻sim_RPO t)`. -/
def rpo [DecidableEq F] [DecidableEq V] (prec : F → F → Bool) :
    Term F V × Term F V → Bool × Bool :=
  wpo prec (fun _ _ => false) (fun _ _ => true)

/-- Executable `rpo` is `wpo` instantiated with the trivial reduction pair `(false, true)`. -/
theorem rpo_eq_wpo [DecidableEq F] [DecidableEq V] (prec : F → F → Bool)
    (p : Term F V × Term F V) :
    rpo prec p = wpo prec (fun _ _ => false) (fun _ _ => true) p := by rfl

/-- Instantiating WPO with the trivial reduction pair `(∅, ⊤)` yields `rpoProp` identically
(`arXiv:2307.14671`, Section 4, lines 899–901). -/
theorem wpoProp_trivial_eq_rpoProp (prec : F → F → Prop) (s t : Term F V) :
    wpoProp prec (fun _ _ => False) (fun _ _ => True) s t = rpoProp prec s t := by
  have hstrong : ∀ n (s t : Term F V), s.size + t.size ≤ n →
      ((wpoProp prec (fun _ _ => False) (fun _ _ => True) s t).1 ↔ (rpoProp prec s t).1) ∧
      ((wpoProp prec (fun _ _ => False) (fun _ _ => True) s t).2 ↔ (rpoProp prec s t).2) := by
    intro n
    induction n with
    | zero =>
      intro s t hle
      have := s.size_pos
      omega
    | succ k ih =>
      intro s t hle
      rw [wpoProp.eq_def, rpoProp.eq_def]
      dsimp only
      simp only [false_or, true_and]
      cases s with
      | var x => exact ⟨Iff.rfl, Iff.rfl⟩
      | func f ss =>
        have h2a :
            (∃ u : {u // u ∈ ss},
              (wpoProp prec (fun _ _ => False) (fun _ _ => True) u.1 t).2) ↔
            ∃ u : {u // u ∈ ss}, (rpoProp prec u.1 t).2 := by
          constructor
          · rintro ⟨u, hu⟩
            have hlt := Term.size_lt_of_mem_args (f := f) u.2
            exact ⟨u, (ih u.1 t (by omega)).2.mp hu⟩
          · rintro ⟨u, hu⟩
            have hlt := Term.size_lt_of_mem_args (f := f) u.2
            exact ⟨u, (ih u.1 t (by omega)).2.mpr hu⟩
        cases t with
        | var y => exact ⟨or_congr_left h2a, or_congr_left h2a⟩
        | func g ts =>
          have hall :
              (∀ v : {v // v ∈ ts},
                (wpoProp prec (fun _ _ => False) (fun _ _ => True) (.func f ss) v.1).1) ↔
              ∀ v : {v // v ∈ ts}, (rpoProp prec (.func f ss) v.1).1 := by
            constructor
            · intro h v
              have hlt := Term.size_lt_of_mem_args (f := g) v.2
              exact (ih (.func f ss) v.1 (by omega)).1.mp (h v)
            · intro h v
              have hlt := Term.size_lt_of_mem_args (f := g) v.2
              exact (ih (.func f ss) v.1 (by omega)).1.mpr (h v)
          have hlex1 : ∀ (hlen : ss.length = ts.length),
              (∃ (i : ℕ) (hi : i < ss.length),
                (∀ (j : ℕ) (hj : j < i),
                  (wpoProp prec (fun _ _ => False) (fun _ _ => True)
                    (ss[j]'(lt_trans hj hi)) (ts[j]'(hlen ▸ lt_trans hj hi))).2) ∧
                (wpoProp prec (fun _ _ => False) (fun _ _ => True)
                  (ss[i]'hi) (ts[i]'(hlen ▸ hi))).1) ↔
              (∃ (i : ℕ) (hi : i < ss.length),
                (∀ (j : ℕ) (hj : j < i),
                  (rpoProp prec (ss[j]'(lt_trans hj hi)) (ts[j]'(hlen ▸ lt_trans hj hi))).2) ∧
                (rpoProp prec (ss[i]'hi) (ts[i]'(hlen ▸ hi))).1) := by
            intro hlen
            constructor
            · rintro ⟨i, hi, hlt_i, hgt_i⟩
              refine ⟨i, hi, fun j hj => ?_, ?_⟩
              · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem (lt_trans hj hi))
                have h2 := Term.size_lt_of_mem_args (f := g)
                  (List.getElem_mem (hlen ▸ lt_trans hj hi))
                exact (ih _ _ (by omega)).2.mp (hlt_i j hj)
              · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
                have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ hi))
                exact (ih _ _ (by omega)).1.mp hgt_i
            · rintro ⟨i, hi, hlt_i, hgt_i⟩
              refine ⟨i, hi, fun j hj => ?_, ?_⟩
              · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem (lt_trans hj hi))
                have h2 := Term.size_lt_of_mem_args (f := g)
                  (List.getElem_mem (hlen ▸ lt_trans hj hi))
                exact (ih _ _ (by omega)).2.mpr (hlt_i j hj)
              · have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
                have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ hi))
                exact (ih _ _ (by omega)).1.mpr hgt_i
          have hlex2 : ∀ (hlen : ss.length = ts.length),
              (∀ (i : ℕ) (hi : i < ss.length),
                (wpoProp prec (fun _ _ => False) (fun _ _ => True)
                  (ss[i]'hi) (ts[i]'(hlen ▸ hi))).2) ↔
              (∀ (i : ℕ) (hi : i < ss.length),
                (rpoProp prec (ss[i]'hi) (ts[i]'(hlen ▸ hi))).2) := by
            intro hlen
            constructor
            · intro h i hi
              have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
              have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ hi))
              exact (ih _ _ (by omega)).2.mp (h i hi)
            · intro h i hi
              have h1 := Term.size_lt_of_mem_args (f := f) (List.getElem_mem hi)
              have h2 := Term.size_lt_of_mem_args (f := g) (List.getElem_mem (hlen ▸ hi))
              exact (ih _ _ (by omega)).2.mpr (h i hi)
          constructor
          · exact or_congr h2a (and_congr hall (or_congr_right
              (and_congr_right fun _ => exists_congr hlex1)))
          · exact or_congr h2a (and_congr hall (or_congr_right
              (and_congr_right fun _ => exists_congr fun hlen =>
                or_congr (hlex1 hlen) (hlex2 hlen))))
  have h := hstrong (s.size + t.size) s t le_rfl
  exact Prod.ext (propext h.1) (propext h.2)

/-- Strict WPO with the trivial reduction pair equals `rpoStrict`. -/
theorem wpoStrict_trivial_eq_rpoStrict (prec : F → F → Prop) :
    wpoStrict (V := V) prec (fun _ _ => False) (fun _ _ => True) = rpoStrict prec := by
  funext s t
  exact congrArg Prod.fst (wpoProp_trivial_eq_rpoProp prec s t)

/-- Non-strict WPO with the trivial reduction pair equals `rpoWeak`. -/
theorem wpoWeak_trivial_eq_rpoWeak (prec : F → F → Prop) :
    wpoWeak (V := V) prec (fun _ _ => False) (fun _ _ => True) = rpoWeak prec := by
  funext s t
  exact congrArg Prod.snd (wpoProp_trivial_eq_rpoProp prec s t)

/-- Executable `rpo` decides `rpoStrict` and `rpoWeak`. -/
theorem rpo_spec [DecidableEq F] [DecidableEq V] (prec : F → F → Bool) (s t : Term F V) :
    ((rpo prec (s, t)).1 = true ↔ rpoStrict (fun f g => prec f g = true) s t) ∧
    ((rpo prec (s, t)).2 = true ↔ rpoWeak (fun f g => prec f g = true) s t) := by
  have hw := wpo_spec prec (fun _ _ : Term F V => false) (fun _ _ : Term F V => true) s t
  have hfalse : (fun _ _ : Term F V => (false : Bool) = true) = (fun _ _ => False) := by
    funext _ _; exact Bool.false_eq_true
  have htrue : (fun _ _ : Term F V => (true : Bool) = true) = (fun _ _ => True) := by
    funext _ _; exact eq_true rfl
  rw [hfalse, htrue, wpoStrict_trivial_eq_rpoStrict, wpoWeak_trivial_eq_rpoWeak] at hw
  exact hw

end RelationalWPO

end Papers.arxiv_2307_14671
