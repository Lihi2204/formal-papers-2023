module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.Defs
public import Papers.arxiv_2309_12059.TripathBase
public import Papers.arxiv_2309_12059.KeyLinear
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup

/-!
# Proto-fork extraction, `GF(2)` branch separation, and product fork-tripath assembly

This module provides the foundational lemmas for `Proposition 10.6 (1)` (`main.tex:1142-1166`):
1. `exists_protoFork_of_not_isCliqueDatabase`: every non-clique database `C` for a `TwoWayDet`
   query `q` contains three facts `a, b, c ∈ C` with `q(a, b) ∧ q(b, c) ∧ ¬q(c, a)`.
2. `exists_branchBoolReal`: using `KeyLinear`'s `exists_sep_walk_of_not_forced_ab`/`_ba`, builds a
   `Bool`-valued realization along any direction list that vanishes through index `i`, is nonzero
   at index `j > i`, and forces `outF i ≠ inF i` when `j = i + 1`.
3. `admitsForkTripath_of_branchReals`: combines Coord 1 (proto-fork + block walk), Coord 2
   (`Nice` triangle-tripath), and Coord 3 (`Fin 3 × Fin M × Fin M → Bool`) into a fork-tripath.
-/

public section

namespace Papers.arxiv_2309_12059

/-! ### 3-edge zig-zag closure and proto-fork extraction from non-clique databases -/

private theorem zigzag3_ab {α : Type*} {S : Schema} {q : Query S}
    {a b c d : Fact α S.arity}
    (h1 : MatchesPair q a b) (h2 : MatchesPair q c b) (h3 : MatchesPair q c d) :
    MatchesPair q a d := by
  rw [matchesPair_iff] at h1 h2 h3 ⊢
  refine ⟨h1.1, h3.2.1, fun i j hij => ?_⟩
  exact (h1.2.2 i j hij).trans ((h2.2.2 i j hij).symm.trans (h3.2.2 i j hij))

private theorem zigzag3_ba {α : Type*} {S : Schema} {q : Query S}
    {a b c d : Fact α S.arity}
    (h1 : MatchesPair q b a) (h2 : MatchesPair q b c) (h3 : MatchesPair q d c) :
    MatchesPair q d a :=
  zigzag3_ab h3 h2 h1

/-- Every non-clique database `C` for a `TwoWayDet` query `q` contains a proto-fork `(a, b, c)`:
three facts `a, b, c ∈ C` satisfying `q(a, b) ∧ q(b, c) ∧ ¬q(c, a)`. -/
theorem exists_protoFork_of_not_isCliqueDatabase {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q) {C : Database α S.arity} (hnc : ¬IsCliqueDatabase q C) :
    ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C,
      MatchesPair q a b ∧ MatchesPair q b c ∧ ¬MatchesPair q c a := by
  by_contra hno
  push Not at hno
  have htri : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C,
      MatchesPair q a b → MatchesPair q b c → MatchesPair q c a :=
    fun a ha b hb c hc h1 h2 => hno a ha b hb c hc h1 h2
  have hreach_elim : ∀ (n : ℕ) (u v : {a : Fact α S.arity // a ∈ C})
      (p : (SolGraph q C).Walk u v), p.length = n →
      ¬KeyEq S u.1 v.1 → ¬MatchesUnord q u.1 v.1 → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v p hp hnk hnm
      cases p with
      | nil => exact hnk rfl
      | @cons _ w _ h01 rest =>
        cases rest with
        | nil => exact hnm h01.2
        | @cons _ x _ h12 rest2 =>
          have hlen_gt : n = rest2.length + 2 := by simp at hp; omega
          have hshorten2 : MatchesUnord q u.1 x.1 → False := fun hux => by
            by_cases heq : u = x
            · subst heq; exact ih rest2.length (by omega) u v rest2 rfl hnk hnm
            · have hadj : (SolGraph q C).Adj u x := ⟨heq, hux⟩
              exact ih (rest2.length + 1) (by omega) u v
                (SimpleGraph.Walk.cons hadj rest2) (by simp) hnk hnm
          rcases h01.2 with h01ab | h01ba <;> rcases h12.2 with h12ab | h12ba
          · exact hshorten2 (Or.inr (htri u.1 u.2 w.1 w.2 x.1 x.2 h01ab h12ab))
          · have hkeq_ux : KeyEq S u.1 x.1 := keyEq_left_of_twoWayDet htwd h12ba h01ab
            cases rest2 with
            | nil => exact hnk hkeq_ux
            | @cons _ y _ h23 rest3 =>
              have hlen3 : n = rest3.length + 3 := by simp at hlen_gt; omega
              rcases h23.2 with h23ab | h23ba
              · have huy : MatchesUnord q u.1 y.1 := Or.inl (zigzag3_ab h01ab h12ba h23ab)
                by_cases heq : u = y
                · subst heq; exact ih rest3.length (by omega) u v rest3 rfl hnk hnm
                · have hadj : (SolGraph q C).Adj u y := ⟨heq, huy⟩
                  exact ih (rest3.length + 1) (by omega) u v
                    (SimpleGraph.Walk.cons hadj rest3) (by simp) hnk hnm
              · have hwy : MatchesUnord q w.1 y.1 :=
                  Or.inl (htri y.1 y.2 x.1 x.2 w.1 w.2 h23ba h12ba)
                by_cases heq : w = y
                · subst heq
                  exact ih (rest3.length + 1) (by omega) u v
                    (SimpleGraph.Walk.cons h01 rest3) (by simp) hnk hnm
                · have hadj : (SolGraph q C).Adj w y := ⟨heq, hwy⟩
                  exact ih (rest3.length + 2) (by omega) u v
                    (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons hadj rest3))
                    (by simp) hnk hnm
          · have hkeq_ux : KeyEq S u.1 x.1 := keyEq_right_of_twoWayDet htwd h12ab h01ba
            cases rest2 with
            | nil => exact hnk hkeq_ux
            | @cons _ y _ h23 rest3 =>
              have hlen3 : n = rest3.length + 3 := by simp at hlen_gt; omega
              rcases h23.2 with h23ab | h23ba
              · have hwy : MatchesUnord q w.1 y.1 :=
                  Or.inr (htri w.1 w.2 x.1 x.2 y.1 y.2 h12ab h23ab)
                by_cases heq : w = y
                · subst heq
                  exact ih (rest3.length + 1) (by omega) u v
                    (SimpleGraph.Walk.cons h01 rest3) (by simp) hnk hnm
                · have hadj : (SolGraph q C).Adj w y := ⟨heq, hwy⟩
                  exact ih (rest3.length + 2) (by omega) u v
                    (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons hadj rest3))
                    (by simp) hnk hnm
              · have huy : MatchesUnord q u.1 y.1 := Or.inr (zigzag3_ba h01ba h12ab h23ba)
                by_cases heq : u = y
                · subst heq; exact ih rest3.length (by omega) u v rest3 rfl hnk hnm
                · have hadj : (SolGraph q C).Adj u y := ⟨heq, huy⟩
                  exact ih (rest3.length + 1) (by omega) u v
                    (SimpleGraph.Walk.cons hadj rest3) (by simp) hnk hnm
          · exact hshorten2 (Or.inl (htri x.1 x.2 w.1 w.2 u.1 u.2 h12ba h01ba))
  apply hnc
  intro comp u v hu hv hnk
  by_contra hnm
  have hreach : (SolGraph q C).Reachable u v :=
    SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
  rcases hreach with ⟨p⟩
  exact hreach_elim p.length u v p rfl hnk hnm

/-! ### Triangle cycling, direction heights, and `BlockGraph` -/

/-- Cyclic traversal of a triangle `(d, e, f)` indexed by integer height `h` (`0 ↦ e, 1 ↦ f,
2 ↦ d` mod 3). -/
@[expose] def triCycle {β : Type*} {S : Schema} (d e f : Fact β S.arity) (h : ℤ) :
    Fact β S.arity :=
  if h % 3 = 0 then e else if h % 3 = 1 then f else d

theorem triCycle_zero {β : Type*} {S : Schema} (d e f : Fact β S.arity) :
    triCycle d e f 0 = e := by simp [triCycle]

theorem triCycle_one {β : Type*} {S : Schema} (d e f : Fact β S.arity) :
    triCycle d e f 1 = f := by simp [triCycle]

theorem triCycle_neg_one {β : Type*} {S : Schema} (d e f : Fact β S.arity) :
    triCycle d e f (-1) = d := by
  unfold triCycle
  have h1 : (-1 : ℤ) % 3 = 2 := by decide
  simp [h1]

theorem triCycle_step {β : Type*} {S : Schema} {q : Query S}
    {d e f : Fact β S.arity} (hde : MatchesPair q d e) (hef : MatchesPair q e f)
    (hfd : MatchesPair q f d) (h : ℤ) :
    MatchesPair q (triCycle d e f h) (triCycle d e f (h + 1)) := by
  unfold triCycle
  have hmod : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · have h1 : (h + 1) % 3 = 1 := by omega
    simp [hm, h1, hef]
  · have h1 : (h + 1) % 3 = 2 := by omega
    simp [hm, h1, hfd]
  · have h1 : (h + 1) % 3 = 0 := by omega
    simp [hm, h1, hde]

theorem triCycle_step_sub {β : Type*} {S : Schema} {q : Query S}
    {d e f : Fact β S.arity} (hde : MatchesPair q d e) (hef : MatchesPair q e f)
    (hfd : MatchesPair q f d) (h : ℤ) :
    MatchesPair q (triCycle d e f (h - 1)) (triCycle d e f h) := by
  simpa using triCycle_step hde hef hfd (h - 1)

theorem triCycle_keys_distinct {β : Type*} {S : Schema} {d e f : Fact β S.arity}
    (hde : ¬KeyEq S d e) (hef : ¬KeyEq S e f) (hdf : ¬KeyEq S d f) (h : ℤ) :
    ¬KeyEq S (triCycle d e f (h - 1)) (triCycle d e f h) ∧
    ¬KeyEq S (triCycle d e f h) (triCycle d e f (h + 1)) ∧
    ¬KeyEq S (triCycle d e f (h - 1)) (triCycle d e f (h + 1)) := by
  unfold triCycle
  have hmod : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · have hm1 : (h - 1) % 3 = 2 := by omega
    have hp1 : (h + 1) % 3 = 1 := by omega
    simp only [hm, hm1, hp1, OfNat.ofNat_ne_zero, ↓reduceIte, one_ne_zero]
    exact ⟨hde, hef, hdf⟩
  · have hm1 : (h - 1) % 3 = 0 := by omega
    have hp1 : (h + 1) % 3 = 2 := by omega
    simp only [hm, hm1, hp1, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero]
    exact ⟨hef, fun h => hdf h.symm, fun h => hde h.symm⟩
  · have hm1 : (h - 1) % 3 = 1 := by omega
    have hp1 : (h + 1) % 3 = 0 := by omega
    simp only [hm, hm1, hp1, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero]
    exact ⟨fun h => hdf h.symm, hde, fun h => hef h.symm⟩

theorem triCycle_mem_triple {β : Type*} {S : Schema} (d e f : Fact β S.arity) (h : ℤ) :
    triCycle d e f h = d ∨ triCycle d e f h = e ∨ triCycle d e f h = f := by
  unfold triCycle; split_ifs <;> simp

/-- Signed net height along a list of edge directions (`true` = `+1`, `false` = `-1`). -/
@[expose] def dirHeight (dirs : List Bool) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    if h : n < dirs.length then dirHeight dirs n + if dirs[n] then 1 else -1
    else dirHeight dirs n

@[simp] theorem dirHeight_zero (dirs : List Bool) : dirHeight dirs 0 = 0 := rfl

theorem dirHeight_succ {dirs : List Bool} {n : ℕ} (hn : n < dirs.length) :
    dirHeight dirs (n + 1) = dirHeight dirs n + if dirs[n] then 1 else -1 := by
  simp [dirHeight, hn]

/-- Block-connectivity graph `BlockGraph q D` on `blockKeys S D` (`main.tex:1156-1160`): two
distinct blocks `κ₁, κ₂` are adjacent iff some `a ∈ B(κ₁)` and `b ∈ B(κ₂)` satisfy `q{a, b}`. -/
@[expose] def BlockGraph {α : Type*} [DecidableEq α] {S : Schema} (q : Query S)
    (D : Database α S.arity) : SimpleGraph {κ : Fin S.keyArity → α // κ ∈ blockKeys S D} where
  Adj u v := u ≠ v ∧ ∃ a ∈ D, ∃ b ∈ D, bkey S a = u.1 ∧ bkey S b = v.1 ∧ MatchesUnord q a b
  symm := ⟨fun _ _ ⟨hne, a, ha, b, hb, hka, hkb, hab⟩ =>
    ⟨hne.symm, b, hb, a, ha, hkb, hka, hab.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Extract a directed block-walk of length `p.length` from a `BlockGraph q C` walk. -/
theorem blockWalk_of_walk {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    {C : Database α S.arity} {u v : {κ : Fin S.keyArity → α // κ ∈ blockKeys S C}}
    (p : (BlockGraph q C).Walk u v) :
    ∃ (wK : Fin (p.length + 1) → Fin S.keyArity → α)
      (wDir : Fin p.length → Bool)
      (wOut wIn : Fin p.length → Fact α S.arity),
      wK 0 = u.1 ∧ wK ⟨p.length, by omega⟩ = v.1 ∧
      ∀ t : Fin p.length,
        bkey S (wOut t) = wK t.castSucc ∧ bkey S (wIn t) = wK t.succ ∧
        (wDir t = true → MatchesPair q (wOut t) (wIn t)) ∧
        (wDir t = false → MatchesPair q (wIn t) (wOut t)) := by
  classical
  induction p with
  | @nil x =>
    exact ⟨fun _ => x.1, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      rfl, rfl, fun t => Fin.elim0 t⟩
  | @cons x y z hadj rest ih =>
    have hlen : (SimpleGraph.Walk.cons hadj rest).length = rest.length + 1 := rfl
    have hne0 : (SimpleGraph.Walk.cons hadj rest).length ≠ 0 := by omega
    have hadj' := hadj
    rcases hadj' with ⟨-, a, -, b, -, hka, hkb, hab⟩
    rcases ih with ⟨wK', wDir', wOut', wIn', h0', hlast', hstep'⟩
    let d0 : Bool := if MatchesPair q a b then true else false
    refine ⟨fun t => if h : t.1 = 0 then x.1 else wK' ⟨t.1 - 1, by have := t.2; omega⟩,
      fun t => if h : t.1 = 0 then d0 else wDir' ⟨t.1 - 1, by have := t.2; omega⟩,
      fun t => if h : t.1 = 0 then a else wOut' ⟨t.1 - 1, by have := t.2; omega⟩,
      fun t => if h : t.1 = 0 then b else wIn' ⟨t.1 - 1, by have := t.2; omega⟩,
      by simp, ?_, fun t => ?_⟩
    · simp only [hne0, ↓reduceDIte]
      convert hlast' using 2; ext; simp [hlen]
    · by_cases ht0 : t.1 = 0
      · simp only [ht0, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
        refine ⟨hka, ?_, fun hd => ?_, fun hd => ?_⟩
        · simp only [show ¬(0 + 1 = 0) by omega, ↓reduceDIte]
          exact hkb.trans h0'.symm
        · by_cases hm : MatchesPair q a b
          · exact hm
          · simp [d0, hm] at hd
        · by_cases hm : MatchesPair q a b
          · simp [d0, hm] at hd
          · exact hab.resolve_left hm
      · have hsucc_ne : t.1 + 1 ≠ 0 := by omega
        have ht_lt : t.1 - 1 < rest.length := by have := t.2; omega
        have hsp := hstep' ⟨t.1 - 1, ht_lt⟩
        have hsub : t.1 + 1 - 1 = (t.1 - 1) + 1 := by omega
        simp only [ht0, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ, hsucc_ne]
        refine ⟨hsp.1, ?_, hsp.2.2.1, hsp.2.2.2⟩
        convert hsp.2.1 using 2; ext; exact hsub

/-! ### Abstract branch realizations and `GF(2)` separating coordinates -/

/-- A realization of a directed branch `dirs` over domain `β`: each non-terminal block `t` has
key-equal incoming/outgoing facts `(inF t, outF t)`, and every edge `t` satisfies `q` in the
direction `dirs[t]`. -/
structure BranchReal {β : Type*} {S : Schema} (q : Query S) (dirs : List Bool) where
  /-- Fact facing the center at block `t`. -/
  inF : Fin (dirs.length + 1) → Fact β S.arity
  /-- Fact facing the leaf at block `t`. -/
  outF : Fin (dirs.length + 1) → Fact β S.arity
  /-- Key-equality at every non-terminal block. -/
  keq : ∀ t : Fin (dirs.length + 1), t.1 < dirs.length → KeyEq S (outF t) (inF t)
  /-- Directed query match at every edge. -/
  edges : ∀ t : Fin dirs.length,
    (dirs[t.1] = true → MatchesPair q (outF t.castSucc) (inF t.succ)) ∧
    (dirs[t.1] = false → MatchesPair q (inF t.succ) (outF t.castSucc))

private structure BranchBoolReal {S : Schema} (q : Query S) (dirs : List Bool) (i j : ℕ) where
  w : Fin (dirs.length + 1) → KeyVec S
  inF : Fin (dirs.length + 1) → Fact Bool S.arity
  outF : Fin (dirs.length + 1) → Fact Bool S.arity
  w_zero_le : ∀ t : Fin (dirs.length + 1), t.1 ≤ i → w t = vzero S
  w_ne_zero : ∀ hj : j ≤ dirs.length, w ⟨j, by omega⟩ ≠ vzero S
  inF_zero_le : ∀ t : Fin (dirs.length + 1), t.1 ≤ i → inF t = fun _ => false
  bkey_inF : ∀ t, bkey S (inF t) = w t
  bkey_outF : ∀ t, bkey S (outF t) = w t
  edges : ∀ t : Fin dirs.length,
    (dirs[t.1] = true → MatchesPair q (outF t.castSucc) (inF t.succ)) ∧
    (dirs[t.1] = false → MatchesPair q (inF t.succ) (outF t.castSucc))
  outF_ne_zero_at_succ : ∀ (hi : i < dirs.length), j = i + 1 →
    outF ⟨i, by omega⟩ ≠ fun _ => false

private theorem exists_branchBoolReal {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    (hinfAB : ¬∃ r : ℕ, ForcedAB q r) (hinfBA : ¬∃ r : ℕ, ForcedBA q r)
    (dirs : List Bool) {i j : ℕ} (hij : i < j) (hjle : j ≤ dirs.length) :
    Nonempty (BranchBoolReal q dirs i j) := by
  classical
  let dirs' : List Bool := dirs.drop i
  have hlen' : dirs'.length = dirs.length - i := List.length_drop
  have h1' : 1 ≤ dirs'.length := by omega
  have hpos1 : 1 ≤ j - i := by omega
  have hposle : j - i ≤ dirs'.length := by omega
  have hw_ex : ∃ w : Fin (dirs'.length + 1) → KeyVec S,
      w 0 = vzero S ∧ w ⟨j - i, by omega⟩ ≠ vzero S ∧
      ∀ k : Fin dirs'.length,
        (dirs'[k.1] = true → KeyStep q (w k.castSucc) (w k.succ)) ∧
        (dirs'[k.1] = false → KeyStep q (w k.succ) (w k.castSucc)) := by
    cases h0 : dirs'[0]'(by omega)
    · exact exists_sep_walk_of_not_forced_ba hinfAB hinfBA dirs' h1' h0 (j - i) hpos1 hposle
    · exact exists_sep_walk_of_not_forced_ab hinfAB hinfBA dirs' h1' h0 (j - i) hpos1 hposle
  rcases hw_ex with ⟨wsub, hw0, hwpos, hwstep⟩
  let w : Fin (dirs.length + 1) → KeyVec S := fun t =>
    if ht : i ≤ t.1 then wsub ⟨t.1 - i, by omega⟩ else vzero S
  have hw_le : ∀ t : Fin (dirs.length + 1), t.1 ≤ i → w t = vzero S := by
    intro t ht
    by_cases hlt : i ≤ t.1
    · have heq : t.1 - i = 0 := by omega
      simp only [w, hlt, ↓reduceDIte]
      convert hw0 using 2; ext; exact heq
    · simp [w, hlt]
  have hw_j : w ⟨j, by omega⟩ ≠ vzero S := by
    have hi_le : i ≤ j := by omega
    simp only [w, hi_le, ↓reduceDIte]
    exact hwpos
  have hedge_step : ∀ t : Fin dirs.length,
      (dirs[t.1] = true → KeyStep q (w t.castSucc) (w t.succ)) ∧
      (dirs[t.1] = false → KeyStep q (w t.succ) (w t.castSucc)) := by
    intro t
    by_cases hti : i ≤ t.1
    · have hti1 : i ≤ t.1 + 1 := by omega
      have hdir_eq : dirs'[t.1 - i]'(by omega) = dirs[t.1] := by
        simp [dirs', List.getElem_drop, Nat.add_sub_of_le hti]
      have hsp := hwstep ⟨t.1 - i, by omega⟩
      have hsucc : (⟨t.1 + 1 - i, by omega⟩ : Fin (dirs'.length + 1)) =
          (⟨t.1 - i, by omega⟩ : Fin dirs'.length).succ := by ext; simp; omega
      have hcast : (⟨t.1 - i, by omega⟩ : Fin (dirs'.length + 1)) =
          (⟨t.1 - i, by omega⟩ : Fin dirs'.length).castSucc := rfl
      constructor
      · intro ht
        simp only [w, Fin.val_castSucc, Fin.val_succ, hti, hti1, ↓reduceDIte]
        rw [hcast, hsucc]
        exact hsp.1 (hdir_eq.trans ht)
      · intro hf
        simp only [w, Fin.val_castSucc, Fin.val_succ, hti, hti1, ↓reduceDIte]
        rw [hcast, hsucc]
        exact hsp.2 (hdir_eq.trans hf)
    · have h1 : t.1 ≤ i := by omega
      have h2 : t.1 + 1 ≤ i := by omega
      rw [hw_le t.castSucc h1, hw_le t.succ h2]
      exact ⟨fun _ => keyStep_zero q, fun _ => keyStep_zero q⟩
  let μ : Fin dirs.length → ℕ → Bool := fun t =>
    if hti : i ≤ t.1 then
      if hd : dirs[t.1] = true then ((hedge_step t).1 hd).choose
      else ((hedge_step t).2 (Bool.eq_false_iff.mpr hd)).choose
    else fun _ => false
  have hμ_spec : ∀ t : Fin dirs.length,
      (dirs[t.1] = true →
        bkey S (μ t ∘ q.atomA) = w t.castSucc ∧ bkey S (μ t ∘ q.atomB) = w t.succ) ∧
      (dirs[t.1] = false →
        bkey S (μ t ∘ q.atomA) = w t.succ ∧ bkey S (μ t ∘ q.atomB) = w t.castSucc) := by
    intro t
    by_cases hti : i ≤ t.1
    · constructor
      · intro ht
        simp only [μ, hti, ↓reduceDIte, ht]
        exact ⟨funext ((hedge_step t).1 ht).choose_spec.1,
          funext ((hedge_step t).1 ht).choose_spec.2⟩
      · intro hf
        have hne : ¬(dirs[t.1] = true) := by simp [hf]
        simp only [μ, hti, ↓reduceDIte, hne]
        exact ⟨funext ((hedge_step t).2 hf).choose_spec.1,
          funext ((hedge_step t).2 hf).choose_spec.2⟩
    · have h1 : t.1 ≤ i := by omega
      have h2 : t.1 + 1 ≤ i := by omega
      simp only [μ, hti, ↓reduceDIte, hw_le t.castSucc h1, hw_le t.succ h2]
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  let edgeOut : Fin dirs.length → Fact Bool S.arity := fun t =>
    if dirs[t.1] = true then μ t ∘ q.atomA else μ t ∘ q.atomB
  let edgeIn : Fin dirs.length → Fact Bool S.arity := fun t =>
    if dirs[t.1] = true then μ t ∘ q.atomB else μ t ∘ q.atomA
  let inF : Fin (dirs.length + 1) → Fact Bool S.arity := fun t =>
    if h0 : t.1 = 0 then fun _ => false else edgeIn ⟨t.1 - 1, by omega⟩
  let outF : Fin (dirs.length + 1) → Fact Bool S.arity := fun t =>
    if ht : t.1 < dirs.length then edgeOut ⟨t.1, ht⟩ else inF t
  refine ⟨⟨w, inF, outF, hw_le, fun _ => hw_j, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    by_cases h0 : t.1 = 0
    · simp only [inF, h0, ↓reduceDIte]
    · have hlt : ¬(i ≤ t.1 - 1) := by omega
      simp only [inF, h0, ↓reduceDIte, edgeIn, μ, hlt]
      split_ifs <;> rfl
  · intro t
    by_cases h0 : t.1 = 0
    · simp only [inF, h0, ↓reduceDIte]
      rw [hw_le t (by omega)]; rfl
    · simp only [inF, h0, ↓reduceDIte, edgeIn]
      let p : Fin dirs.length := ⟨t.1 - 1, by omega⟩
      have hps : p.succ = t := by ext; simp [p]; omega
      cases hd : dirs[p.1]
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hps]; exact ((hμ_spec p).2 hd).1
      · simp only [↓reduceIte]; rw [← hps]; exact ((hμ_spec p).1 hd).2
  · intro t
    by_cases ht : t.1 < dirs.length
    · simp only [outF, ht, ↓reduceDIte, edgeOut]
      let p : Fin dirs.length := ⟨t.1, ht⟩
      cases hd : dirs[p.1]
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ((hμ_spec p).2 hd).2
      · simp only [↓reduceIte]; exact ((hμ_spec p).1 hd).1
    · simp only [outF, ht, ↓reduceDIte]
      by_cases h0 : t.1 = 0
      · simp only [inF, h0, ↓reduceDIte]; rw [hw_le t (by omega)]; rfl
      · simp only [inF, h0, ↓reduceDIte, edgeIn]
        let p : Fin dirs.length := ⟨t.1 - 1, by omega⟩
        have hps : p.succ = t := by ext; simp [p]; omega
        cases hd : dirs[p.1]
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hps]; exact ((hμ_spec p).2 hd).1
        · simp only [↓reduceIte]; rw [← hps]; exact ((hμ_spec p).1 hd).2
  · intro t
    have hout : outF t.castSucc = edgeOut t := by simp [outF, t.2]
    have hin : inF t.succ = edgeIn t := by simp [inF]
    rw [hout, hin]
    constructor
    · intro ht
      simp only [edgeOut, edgeIn, ht, ↓reduceIte]
      exact ⟨μ t, fun _ => rfl, fun _ => rfl⟩
    · intro hf
      simp only [edgeOut, edgeIn, hf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨μ t, fun _ => rfl, fun _ => rfl⟩
  · intro hi hji heq
    have hne : w ⟨i + 1, by omega⟩ ≠ vzero S := hji ▸ hw_j
    have hpos_ex : ∃ p₀ : Fin S.keyArity, w ⟨i + 1, by omega⟩ p₀ = true := by
      by_contra hall; push Not at hall
      exact hne (funext fun p => Bool.eq_false_iff.mpr (hall p))
    rcases hpos_ex with ⟨p₀, hp0⟩
    let t : Fin dirs.length := ⟨i, hi⟩
    have hout : outF ⟨i, by omega⟩ = edgeOut t := by simp [outF, hi, t]
    rw [hout] at heq
    cases hd : dirs[i]'hi
    · have hA := ((hμ_spec t).2 hd).1
      have hmem : q.atomA ⟨p₀.1, Nat.lt_of_lt_of_le p₀.2 S.keyArity_le⟩ ∈ vars q.atomB :=
        htwd.2.2.1 (Finset.mem_image.mpr ⟨p₀, Finset.mem_univ _, rfl⟩)
      rcases Finset.mem_image.mp hmem with ⟨p₁, -, hp1⟩
      have h1 : μ t (q.atomA ⟨p₀.1, Nat.lt_of_lt_of_le p₀.2 S.keyArity_le⟩) = true := by
        have := congrFun hA p₀
        simpa [bkey_apply, t, hp0] using this
      have h2 := congrFun heq p₁
      simp only [edgeOut, t, hd, Bool.false_eq_true, ↓reduceIte, Function.comp_apply, hp1] at h2
      rw [h1] at h2; cases h2
    · have hB := ((hμ_spec t).1 hd).2
      have hmem : q.atomB ⟨p₀.1, Nat.lt_of_lt_of_le p₀.2 S.keyArity_le⟩ ∈ vars q.atomA :=
        htwd.2.2.2 (Finset.mem_image.mpr ⟨p₀, Finset.mem_univ _, rfl⟩)
      rcases Finset.mem_image.mp hmem with ⟨p₁, -, hp1⟩
      have h1 : μ t (q.atomB ⟨p₀.1, Nat.lt_of_lt_of_le p₀.2 S.keyArity_le⟩) = true := by
        have := congrFun hB p₀
        simpa [bkey_apply, t, hp0] using this
      have h2 := congrFun heq p₁
      simp only [edgeOut, t, hd, ↓reduceIte, Function.comp_apply, hp1] at h2
      rw [h1] at h2; cases h2

/-! ### 3-coordinate product fork-tripath assembly -/

/-- Combines Coord 1 (`BranchReal`s from a proto-fork) and Coord 2 (`BranchReal`s from a shifted
`VariableNice` triangle-tripath `Tvn`) with Coord 3 (`GF(2)` separating coordinates) into a
fork-tripath of `q`. -/
theorem admitsForkTripath_of_branchReals {α : Type*} {S : Schema} {q : Query S}
    (htwd : TwoWayDet q)
    (hinfAB : ¬∃ r : ℕ, ForcedAB q r) (hinfBA : ¬∃ r : ℕ, ForcedBA q r)
    {dirsS dirsL dirsR : List Bool} (hS1 : 1 ≤ dirsS.length)
    (bS1 : BranchReal (β := α) q dirsS) (bL1 : BranchReal (β := α) q dirsL)
    (bR1 : BranchReal (β := α) q dirsR)
    (h1_de : MatchesPair q (bL1.inF ⟨0, by omega⟩) (bS1.inF ⟨0, by omega⟩))
    (h1_ef : MatchesPair q (bS1.inF ⟨0, by omega⟩) (bR1.inF ⟨0, by omega⟩))
    (h1_nfd : ¬MatchesPair q (bR1.inF ⟨0, by omega⟩) (bL1.inF ⟨0, by omega⟩))
    (Tvn : Tripath (α := ℕ) q) (hvn : Tvn.VariableNice) (htri : Tvn.IsTriangleTripath)
    (Δ : ℤ)
    (bS2 : BranchReal (β := ℕ) q dirsS) (bL2 : BranchReal (β := ℕ) q dirsL)
    (bR2 : BranchReal (β := ℕ) q dirsR)
    (h2_d : bL2.inF ⟨0, by omega⟩ = triCycle Tvn.d Tvn.e Tvn.f (-Δ - 1))
    (h2_e : bS2.inF ⟨0, by omega⟩ = triCycle Tvn.d Tvn.e Tvn.f (-Δ))
    (h2_f : bR2.inF ⟨0, by omega⟩ = triCycle Tvn.d Tvn.e Tvn.f (-Δ + 1))
    (h2_u0 : bS2.inF ⟨dirsS.length, by omega⟩ = Tvn.u₀)
    (h2_u1 : bL2.inF ⟨dirsL.length, by omega⟩ = Tvn.u₁)
    (h2_u2 : bR2.inF ⟨dirsR.length, by omega⟩ = Tvn.u₂) :
    AdmitsForkTripath q := by
  classical
  let dirsBr : Fin 3 → List Bool
    | ⟨0, _⟩ => dirsS
    | ⟨1, _⟩ => dirsL
    | ⟨2, _⟩ => dirsR
  let M : ℕ := max (dirsS.length + 1) (max (dirsL.length + 1) (dirsR.length + 1))
  let Idx := Fin 3 × Fin M × Fin M
  let Dom := α × ℕ × (Idx → Bool)
  let getReal (br : Fin 3) (i j : Fin M) (h : i.1 < j.1 ∧ j.1 ≤ (dirsBr br).length) :
      BranchBoolReal q (dirsBr br) i.1 j.1 :=
    (exists_branchBoolReal htwd hinfAB hinfBA (dirsBr br) h.1 h.2).some
  let in3 (br : Fin 3) (t : Fin ((dirsBr br).length + 1)) : Idx → Fact Bool S.arity :=
    fun ⟨br', i, j⟩ =>
      if hbr : br' = br then
        if h : i.1 < j.1 ∧ j.1 ≤ (dirsBr br).length then
          (getReal br i j h).inF t
        else fun _ => false
      else fun _ => false
  let out3 (br : Fin 3) (t : Fin ((dirsBr br).length + 1)) : Idx → Fact Bool S.arity :=
    fun ⟨br', i, j⟩ =>
      if hbr : br' = br then
        if h : i.1 < j.1 ∧ j.1 ≤ (dirsBr br).length then
          (getReal br i j h).outF t
        else fun _ => false
      else fun _ => false
  let packFact (f1 : Fact α S.arity) (f2 : Fact ℕ S.arity) (f3 : Idx → Fact Bool S.arity) :
      Fact Dom S.arity := fun r => (f1 r, f2 r, fun idx => f3 idx r)
  have hpack_matches : ∀ {f1 g1 : Fact α S.arity} {f2 g2 : Fact ℕ S.arity}
      {f3 g3 : Idx → Fact Bool S.arity},
      MatchesPair q f1 g1 → MatchesPair q f2 g2 →
      (∀ idx, MatchesPair q (f3 idx) (g3 idx)) →
      MatchesPair q (packFact f1 f2 f3) (packFact g1 g2 g3) := by
    intro f1 g1 f2 g2 f3 g3 h1 h2 h3
    rcases h1 with ⟨μ1, hA1, hB1⟩
    rcases h2 with ⟨μ2, hA2, hB2⟩
    refine ⟨fun v => (μ1 v, μ2 v, fun idx => (h3 idx).choose v), fun r => ?_, fun r => ?_⟩
    · exact Prod.ext (hA1 r) (Prod.ext (hA2 r) (funext fun idx => (h3 idx).choose_spec.1 r))
    · exact Prod.ext (hB1 r) (Prod.ext (hB2 r) (funext fun idx => (h3 idx).choose_spec.2 r))
  have hpack_keq : ∀ {f1 g1 : Fact α S.arity} {f2 g2 : Fact ℕ S.arity}
      {f3 g3 : Idx → Fact Bool S.arity},
      KeyEq S f1 g1 → KeyEq S f2 g2 → (∀ idx, KeyEq S (f3 idx) (g3 idx)) →
      KeyEq S (packFact f1 f2 f3) (packFact g1 g2 g3) := by
    intro f1 g1 f2 g2 f3 g3 h1 h2 h3
    funext r
    exact Prod.ext (congrFun h1 r)
      (Prod.ext (congrFun h2 r) (funext fun idx => congrFun (h3 idx) r))
  have h3_keq : ∀ (br : Fin 3) (t : Fin ((dirsBr br).length + 1)) (idx : Idx),
      KeyEq S (out3 br t idx) (in3 br t idx) := by
    intro br t ⟨br', i, j⟩
    dsimp only [out3, in3]
    split_ifs with hbr h
    · exact ((getReal br i j h).bkey_outF t).trans ((getReal br i j h).bkey_inF t).symm
    · rfl
    · rfl
  have h3_ne : ∀ (br : Fin 3) (t : Fin ((dirsBr br).length + 1)), t.1 < (dirsBr br).length →
      ∃ idx : Idx, out3 br t idx ≠ in3 br t idx := by
    intro br t ht
    have hM_le : (dirsBr br).length + 1 ≤ M := by
      fin_cases br <;> dsimp only [dirsBr, M] <;> omega
    let iF : Fin M := ⟨t.1, by omega⟩
    let jF : Fin M := ⟨t.1 + 1, by omega⟩
    have hh : iF.1 < jF.1 ∧ jF.1 ≤ (dirsBr br).length := ⟨by simp [iF, jF], by simp [jF]; omega⟩
    refine ⟨(br, iF, jF), ?_⟩
    simp only [out3, in3, dite_eq_left rfl, dite_eq_left hh]
    have h_in := (getReal br iF jF hh).inF_zero_le t (by simp [iF])
    have h_out := (getReal br iF jF hh).outF_ne_zero_at_succ ht (by simp [iF, jF])
    rw [h_in]
    convert h_out using 2
  have h3_edges : ∀ (br : Fin 3) (t : Fin (dirsBr br).length) (idx : Idx),
      ((dirsBr br)[t.1] = true → MatchesPair q (out3 br t.castSucc idx) (in3 br t.succ idx)) ∧
      ((dirsBr br)[t.1] = false → MatchesPair q (in3 br t.succ idx) (out3 br t.castSucc idx)) := by
    intro br t ⟨br', i, j⟩
    dsimp only [out3, in3]
    split_ifs with hbr h
    · exact (getReal br i j h).edges t
    · exact ⟨fun _ => ⟨fun _ => false, fun _ => rfl, fun _ => rfl⟩,
        fun _ => ⟨fun _ => false, fun _ => rfl, fun _ => rfl⟩⟩
    · exact ⟨fun _ => ⟨fun _ => false, fun _ => rfl, fun _ => rfl⟩,
        fun _ => ⟨fun _ => false, fun _ => rfl, fun _ => rfl⟩⟩
  have h3_in0 : ∀ (br : Fin 3) (idx : Idx), in3 br ⟨0, by omega⟩ idx = fun _ => false := by
    intro br ⟨br', i, j⟩
    dsimp only [in3]
    split_ifs with hbr h
    · exact (getReal br i j h).inF_zero_le ⟨0, by omega⟩ (Nat.zero_le _)
    · rfl
    · rfl
  have h3_sep : ∀ (br₁ br₂ : Fin 3) (t₁ : Fin ((dirsBr br₁).length + 1))
      (t₂ : Fin ((dirsBr br₂).length + 1)),
      (br₁ ≠ br₂ → (0 < t₁.1 ∨ 0 < t₂.1)) → (br₁ = br₂ → t₁.1 ≠ t₂.1) →
      ∃ idx : Idx, bkey S (in3 br₁ t₁ idx) ≠ bkey S (in3 br₂ t₂ idx) := by
    intro br₁ br₂ t₁ t₂ hdiff hsame
    have hM_le : ∀ br : Fin 3, (dirsBr br).length + 1 ≤ M := fun br => by
      fin_cases br <;> dsimp only [dirsBr, M] <;> omega
    by_cases hbr : br₁ = br₂
    · subst hbr
      have hne := hsame rfl
      have hord : t₁.1 < t₂.1 ∨ t₂.1 < t₁.1 := by omega
      rcases hord with hlt | hlt
      · let iF : Fin M := ⟨t₁.1, by have := hM_le br₁; omega⟩
        let jF : Fin M := ⟨t₂.1, by have := hM_le br₁; omega⟩
        have hh : iF.1 < jF.1 ∧ jF.1 ≤ (dirsBr br₁).length := ⟨hlt, by simp [jF]; omega⟩
        refine ⟨(br₁, iF, jF), ?_⟩
        simp only [in3, dite_eq_left rfl, dite_eq_left hh]
        rw [(getReal br₁ iF jF hh).bkey_inF, (getReal br₁ iF jF hh).bkey_inF,
          (getReal br₁ iF jF hh).w_zero_le t₁ (by simp [iF])]
        exact ((getReal br₁ iF jF hh).w_ne_zero hh.2).symm
      · let iF : Fin M := ⟨t₂.1, by have := hM_le br₁; omega⟩
        let jF : Fin M := ⟨t₁.1, by have := hM_le br₁; omega⟩
        have hh : iF.1 < jF.1 ∧ jF.1 ≤ (dirsBr br₁).length := ⟨hlt, by simp [jF]; omega⟩
        refine ⟨(br₁, iF, jF), ?_⟩
        simp only [in3, dite_eq_left rfl, dite_eq_left hh]
        rw [(getReal br₁ iF jF hh).bkey_inF, (getReal br₁ iF jF hh).bkey_inF,
          (getReal br₁ iF jF hh).w_zero_le t₂ (by simp [iF])]
        exact (getReal br₁ iF jF hh).w_ne_zero hh.2
    · rcases hdiff hbr with ht1 | ht2
      · let iF : Fin M := ⟨0, by have := hM_le br₁; omega⟩
        let jF : Fin M := ⟨t₁.1, by have := hM_le br₁; omega⟩
        have hh : iF.1 < jF.1 ∧ jF.1 ≤ (dirsBr br₁).length := ⟨ht1, by simp [jF]; omega⟩
        refine ⟨(br₁, iF, jF), ?_⟩
        simp only [in3, dite_eq_left rfl, dite_eq_right hbr, dite_eq_left hh]
        rw [(getReal br₁ iF jF hh).bkey_inF]
        exact (getReal br₁ iF jF hh).w_ne_zero hh.2
      · let iF : Fin M := ⟨0, by have := hM_le br₂; omega⟩
        let jF : Fin M := ⟨t₂.1, by have := hM_le br₂; omega⟩
        have hh : iF.1 < jF.1 ∧ jF.1 ≤ (dirsBr br₂).length := ⟨ht2, by simp [jF]; omega⟩
        refine ⟨(br₂, iF, jF), ?_⟩
        simp only [in3, dite_eq_left rfl, dite_eq_right (Ne.symm hbr), dite_eq_left hh]
        rw [(getReal br₂ iF jF hh).bkey_inF]
        exact ((getReal br₂ iF jF hh).w_ne_zero hh.2).symm
  let stemOut (t : Fin (dirsS.length + 1)) : Fact Dom S.arity :=
    packFact (bS1.outF t) (bS2.outF t) (out3 0 t)
  let stemIn (t : Fin (dirsS.length + 1)) : Fact Dom S.arity :=
    packFact (bS1.inF t) (bS2.inF t) (in3 0 t)
  let leftOut (t : Fin (dirsL.length + 1)) : Fact Dom S.arity :=
    packFact (bL1.outF t) (bL2.outF t) (out3 1 t)
  let leftIn (t : Fin (dirsL.length + 1)) : Fact Dom S.arity :=
    packFact (bL1.inF t) (bL2.inF t) (in3 1 t)
  let rightOut (t : Fin (dirsR.length + 1)) : Fact Dom S.arity :=
    packFact (bR1.outF t) (bR2.outF t) (out3 2 t)
  let rightIn (t : Fin (dirsR.length + 1)) : Fact Dom S.arity :=
    packFact (bR1.inF t) (bR2.inF t) (in3 2 t)
  let stemList : List (Fact Dom S.arity × Fact Dom S.arity) :=
    List.ofFn fun idx : Fin (dirsS.length + 1) =>
      let t : Fin (dirsS.length + 1) := ⟨dirsS.length - idx.1, by omega⟩
      (stemIn t, stemOut t)
  let leftList : List (Fact Dom S.arity × Fact Dom S.arity) :=
    List.ofFn fun t : Fin (dirsL.length + 1) => (leftOut t, leftIn t)
  let rightList : List (Fact Dom S.arity × Fact Dom S.arity) :=
    List.ofFn fun t : Fin (dirsR.length + 1) => (rightOut t, rightIn t)
  have hSlen : stemList.length = dirsS.length + 1 := List.length_ofFn
  have hLlen : leftList.length = dirsL.length + 1 := List.length_ofFn
  have hRlen : rightList.length = dirsR.length + 1 := List.length_ofFn
  have hbr_vn := Tvn.isBranching_center
  have hctr2_ne := triCycle_keys_distinct hbr_vn.2.2.1 hbr_vn.2.2.2.1 hbr_vn.2.2.2.2 (-Δ)
  have hkeys_nd : ((stemList.map fun p => bkey S p.1) ++
      (leftList.map fun p => bkey S p.2) ++ (rightList.map fun p => bkey S p.2)).Nodup := by
    have hnd_S : (stemList.map fun p => bkey S p.1).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro u v huv
      have hu : u.1 < dirsS.length + 1 := Nat.lt_of_lt_of_eq u.2 (by rw [List.length_map, hSlen])
      have hv : v.1 < dirsS.length + 1 := Nat.lt_of_lt_of_eq v.2 (by rw [List.length_map, hSlen])
      simp only [List.getElem_map, stemList, List.getElem_ofFn] at huv
      by_contra hne
      have hne' : dirsS.length - u.1 ≠ dirsS.length - v.1 := fun heq => hne (Fin.ext (by omega))
      obtain ⟨idx, hidx⟩ := h3_sep 0 0 ⟨dirsS.length - u.1, by dsimp only [dirsBr]; omega⟩
        ⟨dirsS.length - v.1, by dsimp only [dirsBr]; omega⟩ (fun h => (h rfl).elim) (fun _ => hne')
      apply hidx; funext r
      have hr := congrFun (congrArg (fun x => x.2.2) (congrFun huv r)) idx
      simpa [stemIn, packFact, bkey_apply] using hr
    have hnd_L : (leftList.map fun p => bkey S p.2).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro u v huv
      have hu : u.1 < dirsL.length + 1 := Nat.lt_of_lt_of_eq u.2 (by rw [List.length_map, hLlen])
      have hv : v.1 < dirsL.length + 1 := Nat.lt_of_lt_of_eq v.2 (by rw [List.length_map, hLlen])
      simp only [List.getElem_map, leftList, List.getElem_ofFn] at huv
      by_contra hne
      obtain ⟨idx, hidx⟩ := h3_sep 1 1 ⟨u.1, hu⟩ ⟨v.1, hv⟩ (fun h => (h rfl).elim)
        (fun _ heq => hne (Fin.ext heq))
      apply hidx; funext r
      have hr := congrFun (congrArg (fun x => x.2.2) (congrFun huv r)) idx
      simpa [leftIn, packFact, bkey_apply] using hr
    have hnd_R : (rightList.map fun p => bkey S p.2).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro u v huv
      have hu : u.1 < dirsR.length + 1 := Nat.lt_of_lt_of_eq u.2 (by rw [List.length_map, hRlen])
      have hv : v.1 < dirsR.length + 1 := Nat.lt_of_lt_of_eq v.2 (by rw [List.length_map, hRlen])
      simp only [List.getElem_map, rightList, List.getElem_ofFn] at huv
      by_contra hne
      obtain ⟨idx, hidx⟩ := h3_sep 2 2 ⟨u.1, hu⟩ ⟨v.1, hv⟩ (fun h => (h rfl).elim)
        (fun _ heq => hne (Fin.ext heq))
      apply hidx; funext r
      have hr := congrFun (congrArg (fun x => x.2.2) (congrFun huv r)) idx
      simpa [rightIn, packFact, bkey_apply] using hr
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd_S, hnd_L, fun k₁ hk1 k₂ hk2 heq => ?_⟩, hnd_R, fun k₁ hk1 k₂ hk2 heq => ?_⟩
    · rcases List.mem_map.mp hk1 with ⟨p₁, hp1, rfl⟩
      rcases List.mem_ofFn.mp hp1 with ⟨u, rfl⟩
      rcases List.mem_map.mp hk2 with ⟨p₂, hp2, rfl⟩
      rcases List.mem_ofFn.mp hp2 with ⟨v, rfl⟩
      let t₁ : Fin (dirsS.length + 1) := ⟨dirsS.length - u.1, by omega⟩
      by_cases h0 : t₁.1 = 0 ∧ v.1 = 0
      · have hk2_eq : KeyEq S (bL2.inF ⟨0, by omega⟩) (bS2.inF ⟨0, by omega⟩) := by
          funext r
          have hr : (bkey S (stemIn t₁) r).2.1 = (bkey S (leftIn v) r).2.1 :=
            congrArg (fun x => x.2.1) (congrFun heq r)
          have ht10 : t₁ = ⟨0, by omega⟩ := Fin.ext h0.1
          have hv0 : v = ⟨0, by omega⟩ := Fin.ext h0.2
          rw [ht10, hv0] at hr; exact hr.symm
        rw [h2_d, h2_e] at hk2_eq; exact hctr2_ne.1 hk2_eq
      · obtain ⟨idx, hidx⟩ := h3_sep 0 1 t₁ v (fun _ => by omega) (fun h => by cases h)
        apply hidx; funext r
        have hr := congrFun (congrArg (fun x => x.2.2) (congrFun heq r)) idx
        simpa [stemIn, leftIn, packFact, bkey_apply] using hr
    · rcases List.mem_map.mp hk2 with ⟨p₂, hp2, rfl⟩
      rcases List.mem_ofFn.mp hp2 with ⟨v, rfl⟩
      rcases List.mem_append.mp hk1 with hkS | hkL
      · rcases List.mem_map.mp hkS with ⟨p₁, hp1, rfl⟩
        rcases List.mem_ofFn.mp hp1 with ⟨u, rfl⟩
        let t₁ : Fin (dirsS.length + 1) := ⟨dirsS.length - u.1, by omega⟩
        by_cases h0 : t₁.1 = 0 ∧ v.1 = 0
        · have hk2_eq : KeyEq S (bS2.inF ⟨0, by omega⟩) (bR2.inF ⟨0, by omega⟩) := by
            funext r
            have hr : (bkey S (stemIn t₁) r).2.1 = (bkey S (rightIn v) r).2.1 :=
              congrArg (fun x => x.2.1) (congrFun heq r)
            have ht10 : t₁ = ⟨0, by omega⟩ := Fin.ext h0.1
            have hv0 : v = ⟨0, by omega⟩ := Fin.ext h0.2
            rw [ht10, hv0] at hr; exact hr
          rw [h2_e, h2_f] at hk2_eq; exact hctr2_ne.2.1 hk2_eq
        · obtain ⟨idx, hidx⟩ := h3_sep 0 2 t₁ v (fun _ => by omega) (fun h => by cases h)
          apply hidx; funext r
          have hr := congrFun (congrArg (fun x => x.2.2) (congrFun heq r)) idx
          simpa [stemIn, rightIn, packFact, bkey_apply] using hr
      · rcases List.mem_map.mp hkL with ⟨p₁, hp1, rfl⟩
        rcases List.mem_ofFn.mp hp1 with ⟨u, rfl⟩
        by_cases h0 : u.1 = 0 ∧ v.1 = 0
        · have hk2_eq : KeyEq S (bL2.inF ⟨0, by omega⟩) (bR2.inF ⟨0, by omega⟩) := by
            funext r
            have hr : (bkey S (leftIn u) r).2.1 = (bkey S (rightIn v) r).2.1 :=
              congrArg (fun x => x.2.1) (congrFun heq r)
            have hu0 : u = ⟨0, by omega⟩ := Fin.ext h0.1
            have hv0 : v = ⟨0, by omega⟩ := Fin.ext h0.2
            rw [hu0, hv0] at hr; exact hr
          rw [h2_d, h2_f] at hk2_eq; exact hctr2_ne.2.2 hk2_eq
        · obtain ⟨idx, hidx⟩ := h3_sep 1 2 u v (fun _ => by omega) (fun h => by cases h)
          apply hidx; funext r
          have hr := congrFun (congrArg (fun x => x.2.2) (congrFun heq r)) idx
          simpa [leftIn, rightIn, packFact, bkey_apply] using hr
  let π₂ : Dom → ℕ := fun p => p.2.1
  have hescape_of_vn : ∀ (u : Fact Dom S.arity),
      (π₂ ∘ u = Tvn.u₀ ∨ π₂ ∘ u = Tvn.u₁ ∨ π₂ ∘ u = Tvn.u₂) →
      ¬gSet S (leftIn ⟨0, by omega⟩) (stemIn ⟨0, by omega⟩) (rightIn ⟨0, by omega⟩) ⊆
        key S u := by
    intro u hu hsub
    rcases hvn with ⟨x, hxd, y, hye, z, hzf, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2⟩
    have hsub_pi : ∀ (g : Fact Dom S.arity), key S g ⊆ key S u →
        key S (π₂ ∘ g) ⊆ key S (π₂ ∘ u) := by
      intro g hgu w hw
      rw [key_map] at hw ⊢
      rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
      exact Finset.mem_image.mpr ⟨p, hgu hp, rfl⟩
    have hcontra_tri : ∀ h : ℤ, ¬key S (triCycle Tvn.d Tvn.e Tvn.f h) ⊆ key S (π₂ ∘ u) := by
      intro h hkt
      rcases triCycle_mem_triple Tvn.d Tvn.e Tvn.f h with heq | heq | heq
      · rw [heq] at hkt
        rcases hu with hu' | hu' | hu' <;> rw [hu'] at hkt <;>
          first | exact hx0 (hkt hxd) | exact hx1 (hkt hxd) | exact hx2 (hkt hxd)
      · rw [heq] at hkt
        rcases hu with hu' | hu' | hu' <;> rw [hu'] at hkt <;>
          first | exact hy0 (hkt hye) | exact hy1 (hkt hye) | exact hy2 (hkt hye)
      · rw [heq] at hkt
        rcases hu with hu' | hu' | hu' <;> rw [hu'] at hkt <;>
          first | exact hz0 (hkt hzf) | exact hz1 (hkt hzf) | exact hz2 (hkt hzf)
    rcases gSet_mem_triple S (leftIn ⟨0, by omega⟩) (stemIn ⟨0, by omega⟩)
        (rightIn ⟨0, by omega⟩) with hg | hg | hg <;> rw [hg] at hsub
    · have h2 := hsub_pi _ hsub
      change key S (bL2.inF ⟨0, by omega⟩) ⊆ _ at h2
      rw [h2_d] at h2; exact hcontra_tri (-Δ - 1) h2
    · have h2 := hsub_pi _ hsub
      change key S (bS2.inF ⟨0, by omega⟩) ⊆ _ at h2
      rw [h2_e] at h2; exact hcontra_tri (-Δ) h2
    · have h2 := hsub_pi _ hsub
      change key S (bR2.inF ⟨0, by omega⟩) ⊆ _ at h2
      rw [h2_f] at h2; exact hcontra_tri (-Δ + 1) h2
  let Tfork : Tripath (α := Dom) q := {
    stem := stemList
    leftBranch := leftList
    rightBranch := rightList
    stem_len := by omega
    left_len := by omega
    right_len := by omega
    stem_blocks := fun idx hi hpos => by
      simp only [stemList, List.getElem_ofFn]
      let t : Fin (dirsS.length + 1) := ⟨dirsS.length - idx, by omega⟩
      have ht_lt : t.1 < dirsS.length := by simp [t]; omega
      refine ⟨(hpack_keq (bS1.keq t ht_lt) (bS2.keq t ht_lt) (h3_keq 0 t)).symm, fun heq => ?_⟩
      obtain ⟨j, hj⟩ := h3_ne 0 t ht_lt
      exact hj (funext fun r => (congrFun (congrArg (fun x => x.2.2) (congrFun heq r)) j).symm)
    left_blocks := fun idx hi hlt => by
      simp only [leftList, List.getElem_ofFn]
      let t : Fin (dirsL.length + 1) := ⟨idx, by omega⟩
      have ht_lt : t.1 < dirsL.length := by simp [t]; omega
      refine ⟨hpack_keq (bL1.keq t ht_lt) (bL2.keq t ht_lt) (h3_keq 1 t), fun heq => ?_⟩
      obtain ⟨j, hj⟩ := h3_ne 1 t ht_lt
      exact hj (funext fun r => congrFun (congrArg (fun x => x.2.2) (congrFun heq r)) j)
    right_blocks := fun idx hi hlt => by
      simp only [rightList, List.getElem_ofFn]
      let t : Fin (dirsR.length + 1) := ⟨idx, by omega⟩
      have ht_lt : t.1 < dirsR.length := by simp [t]; omega
      refine ⟨hpack_keq (bR1.keq t ht_lt) (bR2.keq t ht_lt) (h3_keq 2 t), fun heq => ?_⟩
      obtain ⟨j, hj⟩ := h3_ne 2 t ht_lt
      exact hj (funext fun r => congrFun (congrArg (fun x => x.2.2) (congrFun heq r)) j)
    keys_nodup := hkeys_nd
    stem_edges := fun idx hi => by
      simp only [stemList, List.getElem_ofFn]
      let t : Fin dirsS.length := ⟨dirsS.length - (idx + 1), by omega⟩
      have hsucc : (⟨dirsS.length - idx, by omega⟩ : Fin (dirsS.length + 1)) = t.succ := by
        ext; simp [t]; omega
      have hcast : (⟨dirsS.length - (idx + 1), by omega⟩ : Fin (dirsS.length + 1)) = t.castSucc :=
        rfl
      rw [hsucc, hcast]
      cases hd : dirsS[t.1]
      · exact Or.inl (hpack_matches ((bS1.edges t).2 hd) ((bS2.edges t).2 hd)
          fun j => (h3_edges 0 t j).2 hd)
      · exact Or.inr (hpack_matches ((bS1.edges t).1 hd) ((bS2.edges t).1 hd)
          fun j => (h3_edges 0 t j).1 hd)
    left_edges := fun idx hi => by
      simp only [leftList, List.getElem_ofFn]
      let t : Fin dirsL.length := ⟨idx, by omega⟩
      cases hd : dirsL[t.1]
      · exact Or.inr (hpack_matches ((bL1.edges t).2 hd) ((bL2.edges t).2 hd)
          fun j => (h3_edges 1 t j).2 hd)
      · exact Or.inl (hpack_matches ((bL1.edges t).1 hd) ((bL2.edges t).1 hd)
          fun j => (h3_edges 1 t j).1 hd)
    right_edges := fun idx hi => by
      simp only [rightList, List.getElem_ofFn]
      let t : Fin dirsR.length := ⟨idx, by omega⟩
      cases hd : dirsR[t.1]
      · exact Or.inr (hpack_matches ((bR1.edges t).2 hd) ((bR2.edges t).2 hd)
          fun j => (h3_edges 2 t j).2 hd)
      · exact Or.inl (hpack_matches ((bR1.edges t).1 hd) ((bR2.edges t).1 hd)
          fun j => (h3_edges 2 t j).1 hd)
    center_de := by
      simp only [leftList, stemList, List.getElem_ofFn, hSlen, Nat.add_sub_cancel, Nat.sub_self]
      refine hpack_matches h1_de
        (by rw [h2_d, h2_e]; exact triCycle_step_sub Tvn.center_de Tvn.center_ef htri (-Δ))
        (fun j => by
          rw [h3_in0 1 j, h3_in0 0 j]
          exact ⟨fun _ => false, fun _ => rfl, fun _ => rfl⟩)
    center_ef := by
      simp only [rightList, stemList, List.getElem_ofFn, hSlen, Nat.add_sub_cancel, Nat.sub_self]
      refine hpack_matches h1_ef
        (by rw [h2_e, h2_f]; exact triCycle_step Tvn.center_de Tvn.center_ef htri (-Δ))
        (fun j => by
          rw [h3_in0 0 j, h3_in0 2 j]
          exact ⟨fun _ => false, fun _ => rfl, fun _ => rfl⟩)
    escape_root := by
      simp only [leftList, stemList, rightList, List.getElem_ofFn, hSlen, Nat.add_sub_cancel,
        Nat.sub_self, Nat.sub_zero]
      exact hescape_of_vn _ (Or.inl h2_u0)
    escape_left := by
      simp only [leftList, stemList, rightList, List.getElem_ofFn, hSlen, hLlen,
        Nat.add_sub_cancel, Nat.sub_self]
      exact hescape_of_vn _ (Or.inr (Or.inl h2_u1))
    escape_right := by
      simp only [leftList, stemList, rightList, List.getElem_ofFn, hSlen, hRlen,
        Nat.add_sub_cancel, Nat.sub_self]
      exact hescape_of_vn _ (Or.inr (Or.inr h2_u2))
  }
  refine Tfork.admitsForkTripath_of_exists ?_
  intro hfd
  have h1 := matchesPair_map Prod.fst hfd
  have hf1 : Prod.fst ∘ Tfork.f = bR1.inF ⟨0, by omega⟩ := by
    funext r; rw [Function.comp_apply, Tfork.f_eq_rightBranch_zero]
    simp [Tfork, rightList, rightIn, packFact]
  have hd1 : Prod.fst ∘ Tfork.d = bL1.inF ⟨0, by omega⟩ := by
    funext r; rw [Function.comp_apply, Tfork.d_eq_leftBranch_zero]
    simp [Tfork, leftList, leftIn, packFact]
  rw [hf1, hd1] at h1
  exact h1_nfd h1

end Papers.arxiv_2309_12059
