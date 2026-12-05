module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.RegularClosure
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Abstract Pebble and Blind Pebble Transducer Hierarchies

This module formalizes Section 3.2 (`sec:pebble-def`) of Kiefer–Nguyên–Pradic
(`arXiv:2301.09234`): underlined alphabets `Marked Γ`, marking at a position `markAt`,
the combinators `pebble` and `blind`, the hierarchies `Pebble k` and `Blind k`, their
basic closure and inclusion properties (`Blind k ⊆ Pebble k`, `Pebble 1 = IsRegularFun`,
`Blind 1 = IsRegularFun`), and the polynomial growth bound `|f w| ≤ C * |w|^k`.

## Main definitions

* `Papers.arxiv_2301_09234.Marked`: disjoint union `Γ ⊕ Γ` of plain and underlined letters.
* `Papers.arxiv_2301_09234.markAt`: `w[j]` underlined, all other positions plain.
* `Papers.arxiv_2301_09234.pebble` and `Papers.arxiv_2301_09234.blind`: inductive combinators.
* `Papers.arxiv_2301_09234.Pebble` and `Papers.arxiv_2301_09234.Blind`: hierarchies of
  polyregular and polyblind functions.

## Main results

* `Papers.arxiv_2301_09234.exists_markAt_lookahead`: finite-state left/right lookahead deciding
  any finite family of regular languages on `markAt w j`.
* `Papers.arxiv_2301_09234.pebble_one_eq_isRegularFun` and
  `Papers.arxiv_2301_09234.blind_one_eq_isRegularFun`: level 1 equals regular functions.
* `Papers.arxiv_2301_09234.Blind.subset_pebble`: `Blind k ⊆ Pebble k`.
* `Papers.arxiv_2301_09234.Pebble.growth_le` and `Papers.arxiv_2301_09234.Blind.growth_le`:
  functions in `Pebble k` (and `Blind k`) have growth `O(|w|^k)`.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Underlined alphabets and single-position marking -/

/-- Disjoint union of plain letters (`Sum.inl`) and underlined letters (`Sum.inr`). -/
abbrev Marked (Γ : Type*) := Γ ⊕ Γ

/-- Underline position `j` of `w`: `w[0] ... w[j-1] (w[j])_ul w[j+1] ... w[n-1]`. -/
@[expose] def markAt {Γ : Type*} (w : List Γ) (j : Fin w.length) : List (Marked Γ) :=
  (List.finRange w.length).map fun i => if i = j then .inr w[i] else .inl w[i]

/-- Forget underlining from a marked word. -/
@[expose] def unmark {Γ : Type*} : List (Marked Γ) → List Γ :=
  List.map (Sum.elim id id)

theorem unmark_eq_map {Γ : Type*} (w : List (Marked Γ)) :
    unmark w = w.map (Sum.elim id id) := rfl

theorem markAt_length {Γ : Type*} (w : List Γ) (j : Fin w.length) :
    (markAt w j).length = w.length := by
  simp [markAt]

theorem markAt_ne_nil {Γ : Type*} (w : List Γ) (j : Fin w.length) :
    markAt w j ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [markAt_length] at this
  exact absurd this (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2))

theorem markAt_getElem {Γ : Type*} (w : List Γ) (j : Fin w.length)
    {i : ℕ} (hi : i < (markAt w j).length) :
    (markAt w j)[i] = if i = j.1 then .inr (w[i]'(by rw [markAt_length] at hi; exact hi))
      else .inl (w[i]'(by rw [markAt_length] at hi; exact hi)) := by
  have hi' : i < w.length := by rw [markAt_length] at hi; exact hi
  simp only [markAt, List.getElem_map, List.getElem_finRange]
  have hiff : (⟨i, hi'⟩ : Fin w.length) = j ↔ i = j.1 := Fin.ext_iff
  by_cases h : i = j.1
  · simp [h]
  · simp [h, mt hiff.1 h]

theorem unmark_markAt {Γ : Type*} (w : List Γ) (j : Fin w.length) :
    unmark (markAt w j) = w := by
  refine List.ext_getElem (by simp [unmark, markAt_length]) fun i hi _ => ?_
  have hi' : i < (markAt w j).length := by rw [unmark, List.length_map] at hi; exact hi
  simp only [unmark, List.getElem_map]
  rw [markAt_getElem w j hi']
  split_ifs <;> rfl

theorem markAt_eq_append {Γ : Type*} (w : List Γ) (j : Fin w.length) :
    markAt w j =
      (w.take j.1).map Sum.inl ++ ([Sum.inr w[j]] : List (Marked Γ)) ++
        (w.drop (j.1 + 1)).map Sum.inl := by
  have hlen : ((w.take j.1).map Sum.inl ++ ([Sum.inr w[j]] : List (Marked Γ)) ++
      (w.drop (j.1 + 1)).map Sum.inl).length = w.length := by
    simp only [List.length_append, List.length_map, List.length_take, List.length_singleton,
      List.length_drop]
    have hj := j.2
    omega
  refine List.ext_getElem (by rw [markAt_length, hlen]) fun i hi1 hi2 => ?_
  have hiw : i < w.length := by rw [markAt_length] at hi1; exact hi1
  rw [markAt_getElem w j hi1]
  have htake_len : ((w.take j.1).map (Sum.inl : Γ → Marked Γ)).length = j.1 := by
    simp [List.length_take, Nat.le_of_lt j.2]
  by_cases hlt : i < j.1
  · have hne : i ≠ j.1 := Nat.ne_of_lt hlt
    simp only [hne, ↓reduceIte]
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by omega)]
    simp [List.getElem_take]
  · by_cases heq : i = j.1
    · subst heq
      simp only [↓reduceIte]
      rw [List.getElem_append_left (by simp),
        List.getElem_append_right (by omega)]
      simp
    · have hgt : j.1 < i := by omega
      simp only [heq, ↓reduceIte]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, htake_len, List.length_singleton, List.getElem_map,
        List.getElem_drop]
      have hidx : j.1 + 1 + (i - (j.1 + 1)) = i := by omega
      simp [hidx]

theorem markAt_map {Γ Γ' : Type*} (π : Γ → Γ') (w : List Γ) (j : Fin w.length) :
    markAt (w.map π) (j.cast (List.length_map π).symm) =
      (markAt w j).map (Sum.map π π) := by
  refine List.ext_getElem (by simp [markAt_length]) fun i hi1 hi2 => ?_
  have hi_mk : i < (markAt w j).length := by
    rw [markAt_length, List.length_map] at hi1; simpa [markAt_length] using hi1
  rw [markAt_getElem (w.map π) _ hi1, List.getElem_map (f := Sum.map π π), markAt_getElem w j hi_mk]
  simp only [Fin.val_cast, List.getElem_map]
  split_ifs <;> rfl

/-! ## Combinators `pebble` and `blind` and the hierarchies `Pebble k` and `Blind k` -/

/-- Pebble combinator (`sec:pebble-def`): substitute `g i (markAt w j)` at each `(i, j)` in
`fOrigin w`. -/
@[expose] def pebble {Γ I Δ : Type*} (fOrigin : (w : List Γ) → List (I × Fin w.length))
    (g : I → List (Marked Γ) → List Δ) (w : List Γ) : List Δ :=
  (fOrigin w).flatMap fun p => g p.1 (markAt w p.2)

theorem pebble_eq_flatMap {Γ I Δ : Type*} (fOrigin : (w : List Γ) → List (I × Fin w.length))
    (g : I → List (Marked Γ) → List Δ) (w : List Γ) :
    pebble fOrigin g w = (fOrigin w).flatMap fun p => g p.1 (markAt w p.2) := rfl

/-- Blind pebble combinator (`sec:pebble-def`): substitute `h i w` at each `i` in `f w`. -/
@[expose] def blind {Γ I Δ : Type*} (f : List Γ → List I) (h : I → List Γ → List Δ) (w : List Γ) :
    List Δ :=
  (f w).flatMap fun i => h i w

theorem blind_eq_flatMap {Γ I Δ : Type*} (f : List Γ → List I) (h : I → List Γ → List Δ)
    (w : List Γ) :
    blind f h w = (f w).flatMap fun i => h i w := rfl

/-- The hierarchy `Pebble k` of string-to-string functions computed by `k`-pebble transducers.
At level `0`, `Pebble 0` consists of regular functions with finite range (mapping `[] ↦ []`). -/
@[expose] def Pebble {Γ Δ : Type*} : ℕ → Set (List Γ → List Δ)
  | 0 => { f | IsRegularFun f ∧ (Set.range f).Finite }
  | k + 1 =>
      { f | ∃ (I : Type) (_ : Fintype I)
          (fOrigin : (w : List Γ) → List (I × Fin w.length))
          (g : I → List (Marked Γ) → List Δ),
          IsRegularOriginFun fOrigin ∧
          (∀ i, g i ∈ Pebble k) ∧
          f = pebble fOrigin g }

/-- The hierarchy `Blind k` of string-to-string functions computed by blind `k`-pebble transducers.
At level `0`, `Blind 0 = Pebble 0`. -/
@[expose] def Blind {Γ Δ : Type*} : ℕ → Set (List Γ → List Δ)
  | 0 => { f | IsRegularFun f ∧ (Set.range f).Finite }
  | k + 1 =>
      { f | ∃ (I : Type) (_ : Fintype I)
          (f₀ : List Γ → List I)
          (h : I → List Γ → List Δ),
          IsRegularFun f₀ ∧
          (∀ i, h i ∈ Blind k) ∧
          f = blind f₀ h }

theorem Pebble.map_nil {Γ Δ : Type*} {k : ℕ} {f : List Γ → List Δ} (hf : f ∈ Pebble k) :
    f [] = [] := by
  cases k with
  | zero => exact hf.1.map_nil
  | succ k =>
    rcases hf with ⟨I, _, fOrigin, g, hfO, _, rfl⟩
    simp only [pebble]
    have hnil : fOrigin [] = [] := by
      rcases hfO with ⟨Q, _, T, _, hT⟩
      rw [← hT []]
      exact TwoWayDFT.evalOrigin_nil T
    rw [hnil]; rfl

theorem Blind.map_nil {Γ Δ : Type*} {k : ℕ} {f : List Γ → List Δ} (hf : f ∈ Blind k) :
    f [] = [] := by
  cases k with
  | zero => exact hf.1.map_nil
  | succ k =>
    rcases hf with ⟨I, _, f₀, h, hf₀, _, rfl⟩
    simp [blind, hf₀.map_nil]

/-! ## Regularity of singletons and lookahead for `markAt` -/

/-- Every singleton language `{v}` is regular. -/
theorem isRegular_singleton {Δ : Type*} (v : List Δ) :
    ({v} : Language Δ).IsRegular := by
  classical
  rw [isRegular_iff_simpleDFA]
  let D : SimpleDFA (Option (Fin (v.length + 1))) Δ :=
    { start := some ⟨0, Nat.zero_lt_succ _⟩
      step := fun s c =>
        match s with
        | none => none
        | some k =>
          if hk : k.1 < v.length then
            if c = v[k.1] then some ⟨k.1 + 1, by omega⟩ else none
          else none }
  have hrun : ∀ (u : List Δ), D.run u =
      if h : u.length ≤ v.length ∧ u = v.take u.length then
        some ⟨u.length, Nat.lt_succ_of_le h.1⟩
      else none := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp [D, SimpleDFA.run_eq_foldl]
    | append_singleton u c ih =>
      rw [SimpleDFA.run_append_singleton, ih]
      by_cases h1 : u.length ≤ v.length ∧ u = v.take u.length
      · rw [dite_eq_left_of_eq_true (eq_true h1)]
        dsimp only [D]
        by_cases hlt : u.length < v.length
        · rw [dite_eq_left_of_eq_true (eq_true hlt)]
          by_cases hc : c = v[u.length]
          · have h2 : (u ++ [c]).length ≤ v.length ∧ u ++ [c] = v.take (u ++ [c]).length := by
              refine ⟨by simp; omega, ?_⟩
              rw [List.length_append, List.length_singleton, list_take_succ_eq v hlt, ← h1.2, hc]
            rw [dite_eq_left_of_eq_true (eq_true h2)]
            simp only [hc, ↓reduceIte]
            congr 1; exact Fin.ext (by simp)
          · have h2 : ¬ ((u ++ [c]).length ≤ v.length ∧ u ++ [c] = v.take (u ++ [c]).length) := by
              rintro ⟨_, heq⟩
              have hlen_u : (u ++ [c]).length = u.length + 1 := by simp
              have hget := congrArg (fun l => l[u.length]?) heq
              rw [hlen_u, list_take_succ_eq v hlt] at hget
              have htl : (v.take u.length).length = u.length :=
                List.length_take_of_le (Nat.le_of_lt hlt)
              rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
                List.getElem?_append_right (le_of_eq htl), htl, Nat.sub_self] at hget
              exact hc (Option.some.inj hget)
            rw [dite_eq_right_of_eq_false (eq_false h2)]
            simp only [hc, ↓reduceIte]
        · have h2 : ¬ ((u ++ [c]).length ≤ v.length ∧ u ++ [c] = v.take (u ++ [c]).length) := by
            rintro ⟨hle, _⟩; simp at hle; omega
          rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false h2)]
      · have h2 : ¬ ((u ++ [c]).length ≤ v.length ∧ u ++ [c] = v.take (u ++ [c]).length) := by
          rintro ⟨hle, heq⟩
          apply h1
          refine ⟨by simp at hle; omega, ?_⟩
          have htake := congrArg (List.take u.length) heq
          rw [List.take_left, List.take_take, Nat.min_eq_left (by simp)] at htake
          exact htake
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
  refine ⟨Option (Fin (v.length + 1)), inferInstance, D,
    fun s => decide (s = some (Fin.last v.length)), fun u => ?_⟩
  change u = v ↔ decide (D.run u = some (Fin.last v.length)) = true
  rw [decide_eq_true_eq, hrun u]
  constructor
  · rintro rfl
    have hu : u.length ≤ u.length ∧ u = u.take u.length := ⟨le_refl _, by simp⟩
    rw [dite_eq_left_of_eq_true (eq_true hu)]
    rfl
  · intro h
    by_cases h1 : u.length ≤ v.length ∧ u = v.take u.length
    · rw [dite_eq_left_of_eq_true (eq_true h1)] at h
      have hlen : u.length = v.length := congrArg Fin.val (Option.some.inj h)
      rw [h1.2, hlen, List.take_length]
    · rw [dite_eq_right_of_eq_false (eq_false h1)] at h; cases h

/-- Finite-state left/right lookahead deciding any finite family of regular languages over
`Marked Γ` on single-marked words `markAt w j`. -/
theorem exists_markAt_lookahead {Γ α : Type*} [Finite α] (L : α → Language (Marked Γ))
    (hL : ∀ a, (L a).IsRegular) :
    ∃ (QL QR : Type) (_ : Fintype QL) (_ : Fintype QR)
      (DL : SimpleDFA QL Γ) (DR : SimpleDFA QR Γ) (dec : QL → Γ → QR → α → Bool),
      ∀ (w : List Γ) (j : Fin w.length) (a : α),
        dec (DL.run (w.take j.1)) w[j] (DR.run (w.drop (j.1 + 1)).reverse) a = true ↔
          markAt w j ∈ L a := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have hex : ∀ i : Fin n,
      ∃ (P : Type) (_ : Fintype P) (D : SimpleDFA P (Marked Γ)) (acc : P → Bool),
        ∀ u, u ∈ L (e.symm i) ↔ acc (D.run u) = true :=
    fun i => isRegular_iff_simpleDFA.1 (hL (e.symm i))
  choose P hPfin D acc hD using hex
  let _ : ∀ i, Fintype (P i) := hPfin
  let QL : Type := ∀ i : Fin n, P i
  let QR : Type := ∀ i : Fin n, P i → P i
  let DL : SimpleDFA QL Γ :=
    { start := fun i => (D i).start
      step := fun qL c i => (D i).step (qL i) (.inl c) }
  let DR : SimpleDFA QR Γ :=
    { start := fun _ p => p
      step := fun qR c i p => qR i ((D i).step p (.inl c)) }
  have hDL : ∀ (u : List Γ) (i : Fin n), DL.run u i = (D i).run (u.map Sum.inl) := by
    intro u i
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u c ih =>
      rw [SimpleDFA.run_append_singleton, List.map_append, List.map_singleton,
        SimpleDFA.run_append_singleton]
      exact congrArg (fun p => (D i).step p (.inl c)) ih
  have hDR : ∀ (u : List Γ) (i : Fin n) (p : P i),
      DR.run u.reverse i p = List.foldl (D i).step p (u.map Sum.inl) := by
    intro u i
    induction u with
    | nil => intro p; rfl
    | cons c cs ih =>
      intro p
      rw [List.reverse_cons, SimpleDFA.run_append_singleton, List.map_cons, List.foldl_cons]
      exact ih ((D i).step p (.inl c))
  refine ⟨QL, QR, inferInstance, inferInstance, DL, DR,
    fun qL c qR a => acc (e a) (qR (e a) ((D (e a)).step (qL (e a)) (.inr c))), fun w j a => ?_⟩
  have ha : e.symm (e a) = a := e.symm_apply_apply a
  dsimp only
  conv_rhs => rw [← ha]
  rw [hD (e a) (markAt w j), markAt_eq_append w j, hDL (w.take j.1) (e a),
    hDR (w.drop (j.1 + 1)) (e a)]
  simp only [SimpleDFA.run_eq_foldl, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## Precomposition, monotonicity, and inclusion `Blind k ⊆ Pebble k` -/

private theorem isRegularOriginFun_comp_map {Γ Γ' Δ : Type*} (π : Γ → Γ')
    {f : (w : List Γ') → List (Δ × Fin w.length)} (hf : IsRegularOriginFun f) :
    IsRegularOriginFun (fun w : List Γ =>
      (f (w.map π)).map fun p => (p.1, p.2.cast (List.length_map π))) := by
  rcases hf with ⟨Q, _, T, htot, hT⟩
  let U : TwoWayDFT Q Γ Δ :=
    { start := T.start
      deltaLeft := T.deltaLeft
      deltaSym := fun q c => T.deltaSym q (π c)
      deltaRight := T.deltaRight }
  have hcast_move : ∀ (w : List Γ) (p : Fin (w.length + 2)) (m : Move),
      movePos (p.cast (by simp : w.length + 2 = (w.map π).length + 2)) m =
        (movePos p m).map (Fin.cast (by simp : w.length + 2 = (w.map π).length + 2)) := by
    intro w p m
    cases m with
    | left =>
      by_cases hp : p.1 = 0
      · have h0 : p = 0 := Fin.ext hp; subst h0
        have h0' : (Fin.cast (by simp : w.length + 2 = (w.map π).length + 2)
            (0 : Fin (w.length + 2))) = 0 := Fin.ext rfl
        rw [h0', movePos_left_zero, movePos_left_zero]; rfl
      · rw [movePos_left_of_pos (by omega : 0 < p.1),
          movePos_left_of_pos (show 0 < (p.cast (by simp :
            w.length + 2 = (w.map π).length + 2)).1 by simp only [Fin.val_cast]; omega)]
        rfl
    | stay => rw [movePos_stay, movePos_stay]; rfl
    | right =>
      by_cases hp : p.1 + 1 < w.length + 2
      · rw [movePos_right_of_lt hp, movePos_right_of_lt (by simp; omega)]
        rfl
      · have hlast : p = Fin.last (w.length + 1) := Fin.ext (by simp; omega)
        subst hlast
        have hlast' : (Fin.cast (by simp : w.length + 2 = (w.map π).length + 2)
            (Fin.last (w.length + 1))) = Fin.last ((w.map π).length + 1) := Fin.ext (by simp)
        rw [hlast', movePos_right_last, movePos_right_last]; rfl
  have hsim : ∀ (w : List Γ) (k : ℕ) (q : Q) (p : Fin (w.length + 2)),
      (T.runAux (w.map π) k (q, p.cast (by simp))).map
        (List.map fun x => (x.1, x.2.cast (List.length_map π))) =
      U.runAux w k (q, p) := by
    intro w k
    induction k with
    | zero => intro q p; rfl
    | succ k ih =>
      intro q p
      rw [TwoWayDFT.runAux_succ, TwoWayDFT.runAux_succ]
      have hst : (T.stepCfg (w.map π) (q, p.cast (by simp))).map
          (fun r => (r.1, r.2.1.cast (by simp : (w.map π).length + 2 = w.length + 2),
            r.2.2.map fun x => (x.1, x.2.cast (List.length_map π)))) =
          U.stepCfg w (q, p) := by
        by_cases hp0 : p.1 = 0
        · have h0 : p = 0 := Fin.ext hp0; subst h0
          have h0' : (Fin.cast (by simp : w.length + 2 = (w.map π).length + 2)
              (0 : Fin (w.length + 2))) = 0 := Fin.ext rfl
          rw [h0', T.stepCfg_left, U.stepCfg_left]; dsimp only [U]
          cases T.deltaLeft q with
          | halt => rfl
          | step q' m =>
            dsimp only
            have hm := hcast_move w 0 m
            rw [h0'] at hm
            rw [hm]
            cases movePos (0 : Fin (w.length + 2)) m with
            | none => rfl
            | some p' =>
              simp only [Option.map_some, List.map_nil, Option.some.injEq, Prod.mk.injEq,
                true_and, and_true]
              exact Fin.ext rfl
        · by_cases hp1 : p.1 ≤ w.length
          · let i : Fin w.length := ⟨p.1 - 1, by omega⟩
            have hpeq : p = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
            rw [hpeq]
            have hcast_p : (Fin.cast (by simp : w.length + 2 = (w.map π).length + 2)
                (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2))) =
                ⟨(i.cast (List.length_map π).symm).1 + 1, by simp⟩ := Fin.ext rfl
            rw [hcast_p, T.stepCfg_sym, U.stepCfg_sym]; dsimp only [U]
            have hget : (w.map π)[i.cast (List.length_map π).symm] = π w[i] := by
              simp [List.getElem_map]
            rw [hget]
            cases T.deltaSym q (π w[i]) with
            | halt => rfl
            | step q' m out =>
              dsimp only
              have hm := hcast_move w ⟨i.1 + 1, by omega⟩ m
              rw [hcast_p] at hm
              rw [hm]
              cases movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m with
              | none => rfl
              | some p' =>
                simp only [Option.map_some, List.map_map, Option.some.injEq, Prod.mk.injEq,
                  true_and]
                refine ⟨Fin.ext rfl, List.map_congr_left fun _ _ => ?_⟩
                exact Prod.ext rfl (Fin.ext rfl)
          · have hlast : p = Fin.last (w.length + 1) :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            subst hlast
            have hlast' : (Fin.cast (by simp : w.length + 2 = (w.map π).length + 2)
                (Fin.last (w.length + 1))) = Fin.last ((w.map π).length + 1) := Fin.ext (by simp)
            rw [hlast', T.stepCfg_right, U.stepCfg_right]; dsimp only [U]
            cases T.deltaRight q with
            | halt => rfl
            | step q' m =>
              dsimp only
              have hm := hcast_move w (Fin.last (w.length + 1)) m
              rw [hlast'] at hm
              rw [hm]
              cases movePos (Fin.last (w.length + 1)) m with
              | none => rfl
              | some p' =>
                simp only [Option.map_some, List.map_nil, Option.some.injEq, Prod.mk.injEq,
                  true_and, and_true]
                exact Fin.ext rfl
      rw [← hst]
      cases hs : T.stepCfg (w.map π) (q, p.cast (by simp)) with
      | none => rfl
      | some r =>
        rcases r with ⟨q', p', out⟩
        simp only [Option.map_some]
        have hp_back : (p'.cast (by simp : (w.map π).length + 2 = w.length + 2)).cast
            (by simp : w.length + 2 = (w.map π).length + 2) = p' := Fin.ext rfl
        have ih' := ih q' (p'.cast (by simp : (w.map π).length + 2 = w.length + 2))
        rw [hp_back] at ih'
        rw [← ih']
        cases T.runAux (w.map π) k (q', p') with
        | none => rfl
        | some res => simp [List.map_append]
  refine ⟨Q, inferInstance, U, fun w => ?_, fun w => ?_⟩
  · rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome (w.map π) (htot (w.map π))) with
      ⟨res, hres⟩
    refine ⟨Fintype.card Q * ((w.map π).length + 2), ?_⟩
    have hs0 := hsim w (Fintype.card Q * ((w.map π).length + 2)) T.start 0
    have h0 : (Fin.cast (by simp : w.length + 2 = (w.map π).length + 2)
        (0 : Fin (w.length + 2))) = 0 := Fin.ext rfl
    rw [h0, hres] at hs0
    rw [show U.start = T.start from rfl, ← hs0]; rfl
  · rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome (w.map π) (htot (w.map π))) with
      ⟨res, hres⟩
    have hs0 := hsim w (Fintype.card Q * ((w.map π).length + 2)) T.start 0
    have h0 : (Fin.cast (by simp : w.length + 2 = (w.map π).length + 2)
        (0 : Fin (w.length + 2))) = 0 := Fin.ext rfl
    rw [h0, hres] at hs0
    dsimp only
    rw [U.evalOrigin_eq_of_runAux w hs0.symm, ← hT (w.map π), T.evalOrigin_eq_of_runAux _ hres]

/-- `Pebble k` is closed under precomposition with letter-to-letter homomorphisms `List.map π`. -/
theorem Pebble.comp_map {Γ Γ' Δ : Type*} [Finite Γ] [Finite Γ'] {k : ℕ} (π : Γ → Γ')
    {f : List Γ' → List Δ} (hf : f ∈ Pebble k) : (fun w => f (w.map π)) ∈ Pebble k := by
  induction k generalizing Γ Γ' Δ with
  | zero =>
    refine ⟨(IsRegularFun.map π).comp hf.1, ?_⟩
    refine hf.2.subset ?_
    rintro y ⟨w, rfl⟩; exact ⟨w.map π, rfl⟩
  | succ k ih =>
    rcases hf with ⟨I, _, fOrigin, g, hfO, hg, rfl⟩
    refine ⟨I, inferInstance,
      fun w => (fOrigin (w.map π)).map fun p => (p.1, p.2.cast (List.length_map π)),
      fun i u => g i (u.map (Sum.map π π)),
      isRegularOriginFun_comp_map π hfO,
      fun i => ih (Sum.map π π) (hg i), ?_⟩
    funext w
    simp only [pebble, List.flatMap_map]
    refine List.flatMap_congr fun p _ => ?_
    have hmk := markAt_map π w (p.2.cast (List.length_map π))
    have hcast : (p.2.cast (List.length_map π)).cast (List.length_map π).symm = p.2 := Fin.ext rfl
    rw [hcast] at hmk
    rw [hmk]

/-- `Blind k` is closed under precomposition with letter-to-letter homomorphisms `List.map π`. -/
theorem Blind.comp_map {Γ Γ' Δ : Type*} [Finite Γ] [Finite Γ'] {k : ℕ} (π : Γ → Γ')
    {f : List Γ' → List Δ} (hf : f ∈ Blind k) : (fun w => f (w.map π)) ∈ Blind k := by
  induction k generalizing Γ Γ' Δ with
  | zero =>
    refine ⟨(IsRegularFun.map π).comp hf.1, ?_⟩
    refine hf.2.subset ?_
    rintro y ⟨w, rfl⟩; exact ⟨w.map π, rfl⟩
  | succ k ih =>
    rcases hf with ⟨I, _, f₀, h, hf₀, hh, rfl⟩
    refine ⟨I, inferInstance, fun w => f₀ (w.map π), fun i w => h i (w.map π),
      (IsRegularFun.map π).comp hf₀, fun i => ih π (hh i), rfl⟩

/-- The `Pebble` hierarchy is monotone: `Pebble k ⊆ Pebble (k + 1)`. -/
theorem Pebble.mono {Γ Δ : Type*} [Finite Γ] {k : ℕ} :
    (Pebble k : Set (List Γ → List Δ)) ⊆ Pebble (k + 1) := by
  intro f hf
  let fOrigin : (w : List Γ) → List (Unit × Fin w.length) := fun w =>
    match w with
    | [] => []
    | _ :: _ => [((), ⟨0, Nat.zero_lt_succ _⟩)]
  have hfO : IsRegularOriginFun fOrigin := by
    let T : TwoWayDFT Bool Γ Unit :=
      { start := false
        deltaLeft := fun _ => .step false .right
        deltaSym := fun b _ => if b then .halt else .step true .stay [()]
        deltaRight := fun _ => .halt }
    have hcons : ∀ (a : Γ) (ws : List Γ),
        T.runAux (a :: ws) 3 (T.start, 0) = some [((), ⟨0, by simp⟩)] := by
      intro a ws
      have h0 : T.stepCfg (a :: ws) (false, 0) = some (false, ⟨1, by simp⟩, []) := by
        rw [T.stepCfg_left]; dsimp only [T]
        rw [movePos_right_of_lt (show (0 : Fin ((a :: ws).length + 2)).1 + 1 <
          (a :: ws).length + 2 by simp)]; rfl
      have h1 : T.stepCfg (a :: ws) (false, ⟨1, by simp⟩) =
          some (true, ⟨1, by simp⟩, [((), ⟨0, by simp⟩)]) := by
        have := T.stepCfg_sym (a :: ws) false ⟨0, by simp⟩
        simpa [T, movePos_stay] using this
      have h2 : T.stepCfg (a :: ws) (true, ⟨1, by simp⟩) = none := by
        have := T.stepCfg_sym (a :: ws) true ⟨0, by simp⟩
        simpa [T] using this
      have hr2 : T.runAux (a :: ws) 1 (true, ⟨1, by simp⟩) = some [] := by
        rw [TwoWayDFT.runAux_succ, h2]
      have hr1 : T.runAux (a :: ws) 2 (false, ⟨1, by simp⟩) = some [((), ⟨0, by simp⟩)] := by
        rw [TwoWayDFT.runAux_succ, h1]; dsimp only; rw [hr2]; rfl
      change T.runAux (a :: ws) 3 (false, 0) = _
      rw [TwoWayDFT.runAux_succ, h0]; dsimp only; rw [hr1]; rfl
    refine ⟨Bool, inferInstance, T, fun w => ?_, fun w => ?_⟩
    · cases w with
      | nil =>
        refine ⟨2, ?_⟩
        have h0 : T.stepCfg [] (false, 0) = some (false, Fin.last 1, []) := by
          rw [T.stepCfg_left]; dsimp only [T]
          rw [movePos_right_of_lt (show (0 : Fin 2).1 + 1 < 2 by simp)]; rfl
        have h1 : T.stepCfg [] (false, Fin.last 1) = none := T.stepCfg_right [] false
        have hr1 : T.runAux [] 1 (false, Fin.last 1) = some [] := by rw [TwoWayDFT.runAux_succ, h1]
        change (T.runAux [] 2 (false, 0)).isSome
        rw [TwoWayDFT.runAux_succ, h0]; dsimp only; rw [hr1]; rfl
      | cons a ws => exact ⟨3, by rw [hcons]; rfl⟩
    · cases w with
      | nil => exact T.evalOrigin_nil
      | cons a ws => exact T.evalOrigin_eq_of_runAux (a :: ws) (hcons a ws)
  refine ⟨Unit, inferInstance, fOrigin, fun _ u => f (unmark u), hfO,
    fun _ => Pebble.comp_map (Sum.elim id id) hf, ?_⟩
  funext w
  cases w with
  | nil => exact Pebble.map_nil hf
  | cons a ws => simp [pebble, fOrigin, unmark_markAt]

/-- The `Blind` hierarchy is monotone: `Blind k ⊆ Blind (k + 1)`. -/
theorem Blind.mono {Γ Δ : Type*} {k : ℕ} :
    (Blind k : Set (List Γ → List Δ)) ⊆ Blind (k + 1) := by
  intro f hf
  refine ⟨Unit, inferInstance, fun w => if w = [] then [] else [()], fun _ => f,
    IsRegularFun.const_of_ne_nil [()], fun _ => hf, ?_⟩
  funext w
  cases w with
  | nil => simp [blind, Blind.map_nil hf]
  | cons a ws => simp [blind]

theorem Pebble.mono_le {Γ Δ : Type*} [Finite Γ] {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (Pebble k₁ : Set (List Γ → List Δ)) ⊆ Pebble k₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Pebble.mono

theorem Blind.mono_le {Γ Δ : Type*} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (Blind k₁ : Set (List Γ → List Δ)) ⊆ Blind k₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Blind.mono

/-- Every blind `k`-pebble function is a `k`-pebble function (`Blind k ⊆ Pebble k`). -/
theorem Blind.subset_pebble {Γ Δ : Type*} [Finite Γ] {k : ℕ} :
    (Blind k : Set (List Γ → List Δ)) ⊆ Pebble k := by
  induction k generalizing Γ Δ with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    intro f hf
    rcases hf with ⟨I, _, f₀, h, hf₀, hh, rfl⟩
    rcases hf₀ with ⟨Q, _, T, htot, hT⟩
    refine ⟨I, inferInstance, T.evalOrigin, fun i u => h i (unmark u),
      ⟨Q, inferInstance, T, htot, fun _ => rfl⟩,
      fun i => Pebble.comp_map (Sum.elim id id) (ih (hh i)), ?_⟩
    funext w
    simp only [blind, pebble, ← hT w, T.eval_eq_map_fst, List.flatMap_map]
    exact List.flatMap_congr fun p _ => by rw [unmark_markAt]

/-! ## Level 1 equals regular functions (`Pebble 1 = Blind 1 = IsRegularFun`) -/

/-- Every function in `Pebble 1` is regular. -/
theorem Pebble.isRegularFun_of_one {Γ Δ : Type*} {f : List Γ → List Δ} (hf : f ∈ Pebble 1) :
    IsRegularFun f := by
  classical
  rcases hf with ⟨I, _, fOrigin, g, ⟨Q, _, T, htot, hT⟩, hg, rfl⟩
  let R (i : I) : Finset (List Δ) := (hg i).2.toFinset
  let α := (i : I) × { v : List Δ // v ∈ R i }
  have hreg : ∀ a : α,
      (show Language (Marked Γ) from g a.1 ⁻¹' ({a.2.1} : Set (List Δ))).IsRegular :=
    fun a => (hg a.1).1.preimage_isRegular (isRegular_singleton a.2.1)
  obtain ⟨QL, QR, _, _, DL, DR, dec, hdec⟩ := exists_markAt_lookahead _ hreg
  let evalG (qL : QL) (c : Γ) (qR : QR) (i : I) : List Δ :=
    match (Finset.univ : Finset { v : List Δ // v ∈ R i }).toList.find?
        (fun v => dec qL c qR ⟨i, v⟩) with
    | some v => v.1
    | none => []
  have hevalG : ∀ (w : List Γ) (j : Fin w.length) (i : I),
      evalG (DL.run (w.take j.1)) w[j] (DR.run (w.drop (j.1 + 1)).reverse) i =
        g i (markAt w j) := by
    intro w j i
    dsimp only [evalG]
    cases hfnd : (Finset.univ : Finset { v : List Δ // v ∈ R i }).toList.find?
        (fun v => dec (DL.run (w.take j.1)) w[j] (DR.run (w.drop (j.1 + 1)).reverse) ⟨i, v⟩) with
    | some v =>
      have htrue := List.find?_some hfnd
      have hmem := (hdec w j ⟨i, v⟩).1 htrue
      exact hmem.symm
    | none =>
      exfalso
      have hmemR : g i (markAt w j) ∈ R i := (hg i).2.mem_toFinset.2 ⟨markAt w j, rfl⟩
      let v0 : { v : List Δ // v ∈ R i } := ⟨g i (markAt w j), hmemR⟩
      have htrue : dec (DL.run (w.take j.1)) w[j] (DR.run (w.drop (j.1 + 1)).reverse)
          ⟨i, v0⟩ = true := (hdec w j ⟨i, v0⟩).2 rfl
      have hfalse := List.find?_eq_none.1 hfnd v0 (Finset.mem_toList.2 (Finset.mem_univ v0))
      exact hfalse htrue
  let M : Lookahead2DFT Q QL QR Γ Δ :=
    { lookL := DL
      lookR := DR
      start := T.start
      deltaLeft := fun q _ => T.deltaLeft q
      deltaSym := fun q c qL qR =>
        match T.deltaSym q c with
        | .halt => .halt
        | .step q' m out => .step q' m (out.flatMap (evalG qL c qR))
      deltaRight := fun q _ => T.deltaRight q }
  have hsim : ∀ (w : List Γ) (k : ℕ) (q : Q) (p : Fin (w.length + 2))
      (res : List (I × Fin w.length)),
      T.runAux w k (q, p) = some res →
      M.runAux w k (q, p) = some (res.flatMap fun x => (g x.1 (markAt w x.2)).map (·, x.2)) := by
    intro w k
    induction k with
    | zero => intro q p res h; simp [TwoWayDFT.runAux_zero] at h
    | succ k ih =>
      intro q p res h
      rw [TwoWayDFT.runAux_succ] at h
      rw [Lookahead2DFT.runAux_succ]
      by_cases hp0 : p.1 = 0
      · have h0 : p = 0 := Fin.ext hp0; subst h0
        rw [T.stepCfg_left] at h
        have hMl : M.stepCfg w (q, 0) =
            match T.deltaLeft q with
            | .halt => none
            | .step q' m => (movePos (0 : Fin (w.length + 2)) m).map fun p' => (q', p', []) := by
          rw [M.stepCfg_left]; rfl
        rw [hMl]
        cases hdl : T.deltaLeft q with
        | halt => rw [hdl] at h; cases h; rfl
        | step q' m =>
          rw [hdl] at h; dsimp only at h ⊢
          cases hm : movePos (0 : Fin (w.length + 2)) m with
          | none => rw [hm] at h; cases h; rfl
          | some p' =>
            rw [hm] at h; simp only [Option.map_some, List.nil_append,
              Option.map_eq_some_iff] at h
            rcases h with ⟨res', hres', rfl⟩
            simp only [Option.map_some, List.nil_append]
            rw [ih q' p' res' hres']; rfl
      · by_cases hp1 : p.1 ≤ w.length
        · let j : Fin w.length := ⟨p.1 - 1, by omega⟩
          have hpeq : p = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
          rw [hpeq] at h ⊢
          rw [T.stepCfg_sym] at h
          have hqL : DL.stateAt w ⟨j.1 + 1, by omega⟩ = DL.run (w.take j.1) := by
            simp [SimpleDFA.stateAt_eq_ite]
          have hqR : Lookahead2DFT.rightStateAt DR w ⟨j.1 + 1, by omega⟩ =
              DR.run (w.drop (j.1 + 1)).reverse := by
            have hle : j.1 + 1 ≤ w.length := by omega
            simp [Lookahead2DFT.rightStateAt_eq_ite, hle]
          have hMs : M.stepCfg w (q, ⟨j.1 + 1, by omega⟩) =
              match T.deltaSym q w[j] with
              | .halt => none
              | .step q' m out =>
                (movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) m).map fun p' =>
                  (q', p', (out.flatMap (evalG (DL.run (w.take j.1)) w[j]
                    (DR.run (w.drop (j.1 + 1)).reverse))).map (·, j)) := by
            rw [M.stepCfg_sym]; dsimp only [M]; rw [hqL, hqR]; cases T.deltaSym q w[j] <;> rfl
          rw [hMs]
          cases hds : T.deltaSym q w[j] with
          | halt => rw [hds] at h; cases h; rfl
          | step q' m out =>
            rw [hds] at h; dsimp only at h ⊢
            cases hm : movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) m with
            | none => rw [hm] at h; cases h; rfl
            | some p' =>
              rw [hm] at h; simp only [Option.map_some, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              rw [Option.map_some]; dsimp only
              rw [ih q' p' res' hres', Option.map_some]
              congr 1
              rw [List.flatMap_append, List.flatMap_map, List.map_flatMap]
              congr 1
              exact List.flatMap_congr fun i _ => by rw [hevalG w j i]
        · have hlast : p = Fin.last (w.length + 1) :=
            Fin.ext (by simp only [Fin.val_last]; omega)
          subst hlast
          rw [T.stepCfg_right] at h
          have hMr : M.stepCfg w (q, Fin.last (w.length + 1)) =
              match T.deltaRight q with
              | .halt => none
              | .step q' m =>
                (movePos (Fin.last (w.length + 1)) m).map fun p' => (q', p', []) := by
            rw [M.stepCfg_right]; rfl
          rw [hMr]
          cases hdr : T.deltaRight q with
          | halt => rw [hdr] at h; cases h; rfl
          | step q' m =>
            rw [hdr] at h; dsimp only at h ⊢
            cases hm : movePos (Fin.last (w.length + 1)) m with
            | none => rw [hm] at h; cases h; rfl
            | some p' =>
              rw [hm] at h; simp only [Option.map_some, List.nil_append,
                Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              simp only [Option.map_some, List.nil_append]
              rw [ih q' p' res' hres']; rfl
  have hMtot : M.IsTotal := fun w => by
    rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome w (htot w)) with ⟨res, hres⟩
    exact ⟨_, by rw [show M.start = T.start from rfl, hsim w _ T.start 0 res hres]; rfl⟩
  obtain ⟨Q', _, V, hVtot, hVeq⟩ := M.exists_twoWayDFT hMtot
  refine ⟨Q', inferInstance, V, hVtot, fun w => ?_⟩
  rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome w (htot w)) with ⟨res, hres⟩
  have hMr : M.runAux w (Fintype.card Q * (w.length + 2)) (M.start, 0) =
      some (res.flatMap fun x => (g x.1 (markAt w x.2)).map (·, x.2)) :=
    hsim w _ T.start 0 res hres
  rw [V.eval_eq_map_fst, hVeq w _ _ hMr, pebble, ← hT w, T.evalOrigin_eq_of_runAux w hres,
    List.map_flatMap]
  exact List.flatMap_congr fun x _ => by simp [List.map_map, Function.comp_def]

/-- Every regular function into a finite alphabet belongs to `Blind 1`. -/
theorem IsRegularFun.mem_blind_one {Γ Δ : Type*} [Finite Γ] [Finite Δ] {f : List Γ → List Δ}
    (hf : IsRegularFun f) : f ∈ Blind 1 := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Δ
  refine ⟨Fin n, inferInstance, fun w => (f w).map e,
    fun i w => if w = [] then [] else [e.symm i],
    hf.comp (IsRegularFun.map e), fun i => ?_, ?_⟩
  · refine ⟨IsRegularFun.const_of_ne_nil [e.symm i], ?_⟩
    refine (Set.finite_singleton ([] : List Δ) |>.union
      (Set.finite_singleton [e.symm i])).subset ?_
    rintro y ⟨w, rfl⟩
    by_cases hw : w = [] <;> simp [hw]
  · funext w
    cases w with
    | nil => simp [blind, hf.map_nil]
    | cons a ws =>
      simp only [blind, List.cons_ne_nil, ↓reduceIte, List.flatMap_map]
      generalize f (a :: ws) = u
      induction u with
      | nil => rfl
      | cons d ds ih =>
        rw [List.flatMap_cons, Equiv.symm_apply_apply, List.singleton_append, ← ih]

/-- Level 1 of the pebble hierarchy equals regular functions (over finite alphabets). -/
theorem pebble_one_eq_isRegularFun {Γ Δ : Type*} [Finite Γ] [Finite Δ] :
    (Pebble 1 : Set (List Γ → List Δ)) = { f | IsRegularFun f } := by
  ext f
  exact ⟨Pebble.isRegularFun_of_one, fun hf => Blind.subset_pebble hf.mem_blind_one⟩

/-- Level 1 of the blind hierarchy equals regular functions (over finite alphabets). -/
theorem blind_one_eq_isRegularFun {Γ Δ : Type*} [Finite Γ] [Finite Δ] :
    (Blind 1 : Set (List Γ → List Δ)) = { f | IsRegularFun f } := by
  ext f
  exact ⟨fun hf => Pebble.isRegularFun_of_one (Blind.subset_pebble hf), IsRegularFun.mem_blind_one⟩

/-! ## Polynomial growth bounds for `Pebble k` and `Blind k` -/

/-- Every function in `Pebble k` has growth `O(|w|^k)`. -/
theorem Pebble.growth_le {Γ Δ : Type*} [Finite Γ] {k : ℕ} {f : List Γ → List Δ}
    (hf : f ∈ Pebble k) :
    ∃ C : ℕ, ∀ w : List Γ, (f w).length ≤ C * w.length ^ k := by
  classical
  induction k generalizing Γ Δ with
  | zero =>
    have hfin : (Set.range fun w => (f w).length).Finite := by
      rw [show (Set.range fun w => (f w).length) = List.length '' Set.range f by ext; simp]
      exact hf.2.image List.length
    obtain ⟨B, hB⟩ := hfin.bddAbove
    refine ⟨B, fun w => ?_⟩
    simpa using hB ⟨w, rfl⟩
  | succ k ih =>
    have := Fintype.ofFinite Γ
    rcases hf with ⟨I, _, fOrigin, g, ⟨Q, _, T, htot, hT⟩, hg, rfl⟩
    have hCg : ∀ i : I, ∃ C : ℕ, ∀ u : List (Marked Γ), (g i u).length ≤ C * u.length ^ k :=
      fun i => ih (hg i)
    choose Cg hCg using hCg
    let C₁ : ℕ := Finset.univ.sup Cg
    let C₀ : ℕ := Fintype.card Q * T.maxOutLen
    refine ⟨C₀ * C₁, fun w => ?_⟩
    simp only [pebble, List.length_flatMap]
    have hsum : ((fOrigin w).map fun p => (g p.1 (markAt w p.2)).length).sum ≤
        (fOrigin w).length * (C₁ * w.length ^ k) := by
      have hle : ∀ p ∈ fOrigin w, (g p.1 (markAt w p.2)).length ≤ C₁ * w.length ^ k := by
        intro p _
        calc (g p.1 (markAt w p.2)).length
            ≤ Cg p.1 * (markAt w p.2).length ^ k := hCg p.1 (markAt w p.2)
          _ = Cg p.1 * w.length ^ k := by rw [markAt_length]
          _ ≤ C₁ * w.length ^ k :=
            Nat.mul_le_mul_right _ (Finset.le_sup (f := Cg) (Finset.mem_univ p.1))
      generalize fOrigin w = l at hle ⊢
      induction l with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hle a List.mem_cons_self
        have h2 := iha (fun p hp => hle p (List.mem_cons_of_mem _ hp))
        omega
    have hlenO : (fOrigin w).length ≤ C₀ * w.length := by
      rw [← hT w]
      exact T.evalOrigin_length_le w (htot w)
    calc ((fOrigin w).map fun p => (g p.1 (markAt w p.2)).length).sum
        ≤ (fOrigin w).length * (C₁ * w.length ^ k) := hsum
      _ ≤ (C₀ * w.length) * (C₁ * w.length ^ k) := Nat.mul_le_mul_right _ hlenO
      _ = C₀ * C₁ * w.length ^ (k + 1) := by rw [pow_succ']; ring

/-- Every function in `Blind k` has growth `O(|w|^k)`. -/
theorem Blind.growth_le {Γ Δ : Type*} [Finite Γ] {k : ℕ} {f : List Γ → List Δ}
    (hf : f ∈ Blind k) :
    ∃ C : ℕ, ∀ w : List Γ, (f w).length ≤ C * w.length ^ k :=
  Pebble.growth_le (Blind.subset_pebble hf)

end Papers.arxiv_2301_09234
