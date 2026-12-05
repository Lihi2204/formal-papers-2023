module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Optimal Message-Passing with
   Noisy Beeps", arXiv:2303.15346, https://arxiv.org/abs/2303.15346. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15346.Models
public import Mathlib.Combinatorics.SimpleGraph.Matching
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Maximal Matching Problem Specification and Algorithm `alg:bcongestMM` Definitions

This module defines the distributed maximal matching specification (`main.tex:523-528`), the edge
adjacency notation (`main.tex:603-605`), the $20\lceil\log_2 n\rceil$-bit message encoding, and the
concrete $(1 + 16\lceil\log_2 n\rceil)$-round `Broadcast CONGEST` protocol implementing Algorithm
`alg:bcongestMM` (`main.tex:552-582`) from Section 6 of Peter Davies, *"Optimal Message-Passing with
Noisy Beeps"* (`arXiv:2303.15346`).

## Main definitions

* `IsMaximalMatchingOutput`, `matchingSubgraph`: distributed maximal matching output specification
  and its induced Mathlib `SimpleGraph.Subgraph`.
* `edgeAdj`, `edgeDeg`, `IsLocalMin`: edge-adjacency relation $e \sim e'$, inclusive edge degree
  $d(e) = |\{e' \in E : e \sim e'\}|$, and strict local minimality for Luby's algorithm
  (`alg:LubyMM`, `main.tex:536-546`).
* `MMMessage`, `packMMMsg`: injective $20\lceil\log_2 n\rceil$-bit message encoding.
* `MMState`, `bcongestMMProtocol`: the concrete `Broadcast CONGEST` protocol for Algorithm
  `alg:bcongestMM` (`main.tex:552-582`).
* `activeEdgeFinset`, `edgeWeightOfRand`, `MMIterInv`: active edge set, higher-ID-sampled edge
  weights, and per-iteration global invariant.

## Main results

* `IsMaximalMatchingOutput.isMatching_subgraph`: equivalence with Mathlib's
  `SimpleGraph.Subgraph.IsMatching` and edge maximality.
* `packMMMsg_injective`: injectivity of the $20\lceil\log_2 n\rceil$-bit message encoding for all
  $n \ge 2$.
* `bcongestMM_setup_inv`: Round 0 (ID broadcast setup) establishes `MMIterInv` at iteration `0`.
-/

public section

namespace Papers.arxiv_2303_15346

open Cslib Cslib.BitString Finset

/-! ### Maximal Matching Specification (`main.tex:523-528`) -/

section MaximalMatchingSpec

/-- Distributed **Maximal Matching** output specification (`main.tex:523-528`):
each vertex outputs either `some idU` (the ID of its matched neighbor) or `none` (`Unmatched`),
satisfying symmetry on edges of `G` and maximality (no edge has both endpoints unmatched). -/
@[expose] def IsMaximalMatchingOutput {V ID : Type*} (G : SimpleGraph V) (nodeID : V → ID)
    (out : V → Option ID) : Prop :=
  (∀ v : V, ∀ idU : ID, out v = some idU →
    ∃ u : V, G.Adj v u ∧ nodeID u = idU ∧ out u = some (nodeID v)) ∧
  (∀ u v : V, G.Adj u v → ¬ (out u = none ∧ out v = none))

/-- Under an injective ID assignment, `out v = some (nodeID u)` iff `G.Adj v u` and
`out u = some (nodeID v)` (`main.tex:526`). -/
theorem IsMaximalMatchingOutput.symm_iff {V ID : Type*} {G : SimpleGraph V}
    {nodeID : V → ID} (hinj : Function.Injective nodeID) {out : V → Option ID}
    (h : IsMaximalMatchingOutput G nodeID out) (v u : V) :
    out v = some (nodeID u) ↔ G.Adj v u ∧ out u = some (nodeID v) := by
  constructor
  · intro hv
    obtain ⟨w, hadj, hid, hw⟩ := h.1 v (nodeID u) hv
    have hwu : w = u := hinj hid
    subst hwu
    exact ⟨hadj, hw⟩
  · rintro ⟨hadj, hu⟩
    obtain ⟨w, _, hid, hw⟩ := h.1 u (nodeID v) hu
    have hwv : w = v := hinj hid
    subst hwv
    exact hw

/-- Subgraph of `G` formed by the matched edges of a distributed matching output `out`. -/
def matchingSubgraph {V ID : Type*} (G : SimpleGraph V) (nodeID : V → ID)
    (out : V → Option ID) : G.Subgraph where
  verts := {v | (out v).isSome}
  Adj u v := G.Adj u v ∧ out u = some (nodeID v) ∧ out v = some (nodeID u)
  adj_sub h := h.1
  edge_vert h := by
    change (out _).isSome
    simp [h.2.1]
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩

/-- Bridge to Mathlib's `SimpleGraph.Subgraph.IsMatching`: any valid distributed maximal matching
output with injective node IDs induces a matching subgraph `M` of `G` that is maximal (every edge
of `G` touches `M.verts`). -/
theorem IsMaximalMatchingOutput.isMatching_subgraph {V ID : Type*} {G : SimpleGraph V}
    {nodeID : V → ID} (hinj : Function.Injective nodeID) {out : V → Option ID}
    (h : IsMaximalMatchingOutput G nodeID out) :
    (matchingSubgraph G nodeID out).IsMatching ∧
    ∀ u v : V, G.Adj u v →
      u ∈ (matchingSubgraph G nodeID out).verts ∨ v ∈ (matchingSubgraph G nodeID out).verts := by
  constructor
  · intro v hv
    change (out v).isSome at hv
    obtain ⟨idU, hv_eq⟩ := Option.isSome_iff_exists.mp hv
    obtain ⟨u, hadj, hid, hu⟩ := h.1 v idU hv_eq
    subst hid
    refine ⟨u, ⟨hadj, hv_eq, hu⟩, ?_⟩
    intro w ⟨_, hvw, _⟩
    rw [hv_eq] at hvw
    exact hinj (Option.some.inj hvw.symm)
  · intro u v hadj
    by_cases hu : (out u).isSome
    · exact Or.inl hu
    · by_cases hv : (out v).isSome
      · exact Or.inr hv
      · exfalso
        exact h.2 u v hadj ⟨Option.not_isSome_iff_eq_none.mp hu,
          Option.not_isSome_iff_eq_none.mp hv⟩

end MaximalMatchingSpec

/-! ### Edge Adjacency and Luby Local Minimality (`main.tex:603-605`) -/

section EdgeAdjacency

/-- Edge adjacency `e ~ e'` (`main.tex:604`): `e` and `e'` share at least one endpoint
(including `e = e'`). -/
@[expose] def edgeAdj {V : Type*} (e e' : Sym2 V) : Prop :=
  ∃ v : V, v ∈ e ∧ v ∈ e'

instance instDecidableEdgeAdj {V : Type*} [Fintype V] [DecidableEq V] :
    DecidableRel (edgeAdj (V := V)) := fun e e' ↦
  inferInstanceAs (Decidable (∃ v : V, v ∈ e ∧ v ∈ e'))

theorem edgeAdj_refl {V : Type*} (e : Sym2 V) : edgeAdj e e := by
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u v⟩

theorem edgeAdj_symm {V : Type*} {e e' : Sym2 V} (h : edgeAdj e e') : edgeAdj e' e :=
  let ⟨v, hv1, hv2⟩ := h
  ⟨v, hv2, hv1⟩

/-- Inclusive edge degree `d(e) = |{e' ∈ E : e ~ e'}|` (`main.tex:604`). -/
def edgeDeg {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) (e : Sym2 V) : ℕ :=
  (E.filter fun e' ↦ edgeAdj e e').card

theorem edgeDeg_eq {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) (e : Sym2 V) :
    edgeDeg E e = (E.filter fun e' ↦ edgeAdj e e').card := by
  rfl

/-- Edge `e ∈ E` is a strict local minimum among all `e' ∈ E` adjacent to `e` under weights `w`
(`alg:LubyMM`, `main.tex:542`). -/
@[expose] def IsLocalMin {V W : Type*} [LT W] (E : Finset (Sym2 V)) (w : Sym2 V → W)
    (e : Sym2 V) : Prop :=
  e ∈ E ∧ ∀ e' ∈ E, edgeAdj e e' → e' ≠ e → w e < w e'

theorem isLocalMin_iff {V W : Type*} [LT W] {E : Finset (Sym2 V)} {w : Sym2 V → W} {e : Sym2 V} :
    IsLocalMin E w e ↔ e ∈ E ∧ ∀ e' ∈ E, edgeAdj e e' → e' ≠ e → w e < w e' := by
  rfl

/-- Any two distinct strict local minima in `E` are vertex-disjoint (`¬ edgeAdj e₁ e₂`). -/
theorem IsLocalMin.not_edgeAdj {V W : Type*} [Preorder W] {E : Finset (Sym2 V)} {w : Sym2 V → W}
    {e₁ e₂ : Sym2 V} (h₁ : IsLocalMin E w e₁) (h₂ : IsLocalMin E w e₂) (hne : e₁ ≠ e₂) :
    ¬ edgeAdj e₁ e₂ := by
  intro hadj
  have h12 : w e₁ < w e₂ := h₁.2 e₂ h₂.1 hadj hne.symm
  have h21 : w e₂ < w e₁ := h₂.2 e₁ h₁.1 (edgeAdj_symm hadj) hne
  exact lt_asymm h12 h21

end EdgeAdjacency

/-! ### Message Encoding for Algorithm `alg:bcongestMM` (`main.tex:552-582`) -/

section MMMessageEncoding

/-- Symbolic message alphabet of Algorithm `alg:bcongestMM` (`main.tex:552-582`) for node IDs in
`Fin N` and sampled edge weights in `Fin W`. -/
inductive MMMessage (N W : ℕ) where
  | silent : MMMessage N W
  | intro : Fin N → MMMessage N W
  | propose : Fin N → Fin N → Fin W → MMMessage N W
  | reply : Fin N → Fin N → MMMessage N W
  | confirm : Fin N → Fin N → MMMessage N W
  deriving DecidableEq

/-- Number of iterations of the main loop in Algorithm `alg:bcongestMM`: `4 ⌈log₂ n⌉`
(`main.tex:624`). -/
@[expose] def mmNumIters (n : ℕ) : ℕ :=
  4 * Nat.clog 2 n

/-- Total number of `Broadcast CONGEST` rounds of Algorithm `alg:bcongestMM`:
1 setup round plus 4 subrounds per iteration (`1 + 16 ⌈log₂ n⌉`). -/
@[expose] def bcongestMMRounds (n : ℕ) : ℕ :=
  1 + 4 * mmNumIters n

theorem bcongestMMRounds_eq (n : ℕ) :
    bcongestMMRounds n = 1 + 16 * Nat.clog 2 n := by
  unfold bcongestMMRounds mmNumIters
  ring

/-- Injectively packs an `MMMessage (n ^ 4) (n ^ 9)` into a `20 * Nat.clog 2 n`-bit string. -/
def packMMMsg {n : ℕ} (m : MMMessage (n ^ 4) (n ^ 9)) : BitString (20 * Nat.clog 2 n) :=
  let zN : BitString (Nat.clog 2 (n ^ 4)) := fun _ ↦ false
  let zW : BitString (Nat.clog 2 (n ^ 9)) := fun _ ↦ false
  let encode (t0 t1 t2 : Bool) (a b : BitString (Nat.clog 2 (n ^ 4)))
      (w : BitString (Nat.clog 2 (n ^ 9))) : BitString (20 * Nat.clog 2 n) :=
    zeroExtend (Fin.cons t0 (Fin.cons t1 (Fin.cons t2 (Fin.append a (Fin.append b w)))))
  match m with
  | .silent => encode false false false zN zN zW
  | .intro idV => encode false false true (indexBits idV) zN zW
  | .propose hi lo w => encode false true false (indexBits hi) (indexBits lo) (indexBits w)
  | .reply hi lo => encode false true true (indexBits hi) (indexBits lo) zW
  | .confirm hi lo => encode true false false (indexBits hi) (indexBits lo) zW

private theorem mm_pack_len_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n ^ 4) + (Nat.clog 2 (n ^ 4) + Nat.clog 2 (n ^ 9)) + 3 ≤
      20 * Nat.clog 2 n := by
  have hℓ : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) hn
  have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
  have h4 : Nat.clog 2 (n ^ 4) ≤ 4 * Nat.clog 2 n := by
    rw [Nat.clog_le_iff_le_pow (by omega), mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hpow 4
  have h9 : Nat.clog 2 (n ^ 9) ≤ 9 * Nat.clog 2 n := by
    rw [Nat.clog_le_iff_le_pow (by omega), mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hpow 9
  omega

theorem packMMMsg_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (packMMMsg (n := n)) := by
  intro m₁ m₂ heq
  have hlen : (((Nat.clog 2 (n ^ 4) + (Nat.clog 2 (n ^ 4) + Nat.clog 2 (n ^ 9))) + 1) + 1) + 1 ≤
      20 * Nat.clog 2 n := by
    have := mm_pack_len_le hn
    omega
  have extractBody : ∀ {t0 t1 t2 u0 u1 u2 : Bool}
      {a₁ a₂ b₁ b₂ : BitString (Nat.clog 2 (n ^ 4))}
      {w₁ w₂ : BitString (Nat.clog 2 (n ^ 9))},
      zeroExtend (d' := 20 * Nat.clog 2 n)
        (Fin.cons t0 (Fin.cons t1 (Fin.cons t2 (Fin.append a₁ (Fin.append b₁ w₁))))) =
      zeroExtend (d' := 20 * Nat.clog 2 n)
        (Fin.cons u0 (Fin.cons u1 (Fin.cons u2 (Fin.append a₂ (Fin.append b₂ w₂))))) →
      t0 = u0 ∧ t1 = u1 ∧ t2 = u2 ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ w₁ = w₂ := by
    intro t0 t1 t2 u0 u1 u2 a₁ a₂ b₁ b₂ w₁ w₂ h
    have h0 := zeroExtend_injective hlen h
    have ht0 : t0 = u0 := by simpa using congrFun h0 0
    have h1 := congrArg Fin.tail h0
    simp only [Fin.tail_cons] at h1
    have ht1 : t1 = u1 := by simpa using congrFun h1 0
    have h2 := congrArg Fin.tail h1
    simp only [Fin.tail_cons] at h2
    have ht2 : t2 = u2 := by simpa using congrFun h2 0
    have h3 := congrArg Fin.tail h2
    simp only [Fin.tail_cons] at h3
    have ha : a₁ = a₂ := by
      have := congrArg fstBits h3
      simpa only [fstBits_append] using this
    have h4 := congrArg sndBits h3
    simp only [sndBits_append] at h4
    have hb : b₁ = b₂ := by
      have := congrArg fstBits h4
      simpa only [fstBits_append] using this
    have hw : w₁ = w₂ := by
      have := congrArg sndBits h4
      simpa only [sndBits_append] using this
    exact ⟨ht0, ht1, ht2, ha, hb, hw⟩
  cases m₁ <;> cases m₂ <;> dsimp only [packMMMsg] at heq <;>
    obtain ⟨h0, h1, h2, ha, hb, hw⟩ := extractBody heq <;>
    try (first | exact absurd h0 (by decide) | exact absurd h1 (by decide) |
      exact absurd h2 (by decide))
  · rfl
  · exact congrArg MMMessage.intro (indexBits_injective ha)
  · rw [indexBits_injective ha, indexBits_injective hb, indexBits_injective hw]
  · exact congrArg₂ MMMessage.reply (indexBits_injective ha) (indexBits_injective hb)
  · exact congrArg₂ MMMessage.confirm (indexBits_injective ha) (indexBits_injective hb)

end MMMessageEncoding

/-! ### Algorithm `alg:bcongestMM` Protocol Construction (`main.tex:552-582`) -/

section MMProtocol

/-- Local node state for Algorithm `alg:bcongestMM` (`main.tex:552-582`). -/
structure MMState (n : ℕ) where
  /-- Node's own unique ID in `Fin (n ^ 4)`. -/
  myID : Fin (n ^ 4)
  /-- Pre-sampled local edge-weight table: for each iteration `i` and lower-ID neighbor `idU`,
  a uniform weight in `Fin (n ^ 9)`. -/
  rand : Fin (mmNumIters n) → Fin (n ^ 4) → Fin (n ^ 9)
  /-- Whether the node is still participating in the algorithm. -/
  active : Bool
  /-- Final matching output (`none` = `Unmatched`, `some idU` = matched to `idU`). -/
  matched : Option (Fin (n ^ 4))
  /-- Set of currently active neighbor IDs (`E_v` in `main.tex:557`). -/
  nbrs : Finset (Fin (n ^ 4))
  /-- In the current iteration, the `(loID, weight)` proposed in subround 0 (if any). -/
  proposed : Option (Fin (n ^ 4) × Fin (n ^ 9))
  /-- In the current iteration, the `hiID` to which this node broadcast `Reply` in subround 1. -/
  replied : Option (Fin (n ^ 4))
  /-- Pending confirmation partner (`loID` for subround 2, or `hiID` for subround 3). -/
  confirmToSend : Option (Fin (n ^ 4))
  /-- Neighbor IDs seen in subround-2 `Confirm` messages, queued for removal at subround 3. -/
  pendingRemove : Finset (Fin (n ^ 4))

/-- Higher-ID neighbor set `H_v` (`main.tex:558`): active neighbors `idU ∈ nbrs` with
`idU < myID`. -/
def mmHigherNbrs {n : ℕ} (st : MMState n) : Finset (Fin (n ^ 4)) :=
  st.nbrs.filter fun idU ↦ idU < st.myID

theorem mem_mmHigherNbrs {n : ℕ} {st : MMState n} {idU : Fin (n ^ 4)} :
    idU ∈ mmHigherNbrs st ↔ idU ∈ st.nbrs ∧ idU < st.myID := by
  simp [mmHigherNbrs]

/-- Unique strict minimum neighbor in `H_v` for iteration `i`, if one exists (`main.tex:561`). -/
noncomputable def mmUniqueMinHigher {n : ℕ} (st : MMState n) (i : Fin (mmNumIters n)) :
    Option (Fin (n ^ 4) × Fin (n ^ 9)) := by
  classical
  exact if h : ∃ idU ∈ mmHigherNbrs st,
      ∀ idU' ∈ mmHigherNbrs st, idU' ≠ idU → st.rand i idU < st.rand i idU' then
    let idU := Classical.choose h
    some (idU, st.rand i idU)
  else
    none

/-- Deterministic choice of minimum received `Propose(hiID, myID, w)` message (breaking ties
lexicographically by `(w, hiID)` so at most one `Reply` is ever sent; `main.tex:562-565`). -/
noncomputable def mmBestIncomingPropose {n : ℕ} (myID : Fin (n ^ 4))
    (received : Multiset (BitString (20 * Nat.clog 2 n))) :
    Option (Fin (n ^ 4) × Fin (n ^ 9)) := by
  classical
  let cands : Finset (Fin (n ^ 4) × Fin (n ^ 9)) :=
    Finset.univ.filter fun p ↦ packMMMsg (n := n) (.propose p.1 myID p.2) ∈ received
  exact if h : cands.Nonempty then
    let lexCands : Finset (Fin (n ^ 9) ×ₗ Fin (n ^ 4)) :=
      cands.image fun p ↦ toLex (p.2, p.1)
    have hlex : lexCands.Nonempty := h.image _
    let m := lexCands.min' hlex
    some ((ofLex m).2, (ofLex m).1)
  else
    none

/-- Initial state of Algorithm `alg:bcongestMM` before Round 0. -/
@[expose] def mmInit {V : Type*} {n : ℕ} (_v : V) (idV : Fin (n ^ 4))
    (r : Fin (mmNumIters n) → Fin (n ^ 4) → Fin (n ^ 9)) : MMState n :=
  { myID := idV
    rand := r
    active := true
    matched := none
    nbrs := ∅
    proposed := none
    replied := none
    confirmToSend := none
    pendingRemove := ∅ }

/-- Broadcast function of Algorithm `alg:bcongestMM` (`main.tex:556-580`). -/
noncomputable def mmBroadcast {V : Type*} {n : ℕ} (_v : V) (t : Fin (bcongestMMRounds n))
    (st : MMState n) : BitString (20 * Nat.clog 2 n) :=
  if t.1 = 0 then
    packMMMsg (n := n) (.intro st.myID)
  else if !st.active then
    packMMMsg (n := n) .silent
  else
    let step := t.1 - 1
    let iterIdx := step / 4
    let sub := step % 4
    if hiter : iterIdx < mmNumIters n then
      if sub = 0 then
        match mmUniqueMinHigher st ⟨iterIdx, hiter⟩ with
        | some (loID, w) => packMMMsg (n := n) (.propose st.myID loID w)
        | none => packMMMsg (n := n) .silent
      else if sub = 1 then
        match st.replied with
        | some hiID => packMMMsg (n := n) (.reply hiID st.myID)
        | none => packMMMsg (n := n) .silent
      else if sub = 2 then
        match st.confirmToSend with
        | some targetLo => packMMMsg (n := n) (.confirm st.myID targetLo)
        | none => packMMMsg (n := n) .silent
      else
        match st.confirmToSend with
        | some hiID => packMMMsg (n := n) (.confirm hiID st.myID)
        | none => packMMMsg (n := n) .silent
    else
      packMMMsg (n := n) .silent

/-- Transition function of Algorithm `alg:bcongestMM` (`main.tex:556-580`). -/
noncomputable def mmTransition {V : Type*} {n : ℕ} (_v : V) (t : Fin (bcongestMMRounds n))
    (st : MMState n) (received : Multiset (BitString (20 * Nat.clog 2 n))) : MMState n := by
  classical
  exact if h0 : t.1 = 0 then
    let initNbrs : Finset (Fin (n ^ 4)) :=
      Finset.univ.filter fun idU ↦ packMMMsg (n := n) (.intro idU) ∈ received
    { st with
      nbrs := initNbrs
      active := decide initNbrs.Nonempty }
  else if !st.active then
    st
  else
    let step := t.1 - 1
    let iterIdx := step / 4
    let sub := step % 4
    if hiter : iterIdx < mmNumIters n then
      if sub = 0 then
        let prop := mmUniqueMinHigher st ⟨iterIdx, hiter⟩
        let rep : Option (Fin (n ^ 4)) :=
          match mmBestIncomingPropose (n := n) st.myID received with
          | some (hiID, w) =>
            match prop with
            | some (_, wSelf) => if w < wSelf then some hiID else none
            | none => some hiID
          | none => none
        { st with
          proposed := prop
          replied := rep
          confirmToSend := none
          pendingRemove := ∅ }
      else if sub = 1 then
        let confLo : Option (Fin (n ^ 4)) :=
          if st.replied.isNone then
            match st.proposed with
            | some (loID, _) =>
              if packMMMsg (n := n) (.reply st.myID loID) ∈ received then some loID else none
            | none => none
          else none
        { st with confirmToSend := confLo }
      else if sub = 2 then
        match st.confirmToSend with
        | some loID =>
          { st with
            matched := some loID
            active := false
            proposed := none
            replied := none
            confirmToSend := none
            pendingRemove := ∅ }
        | none =>
          let confHi : Option (Fin (n ^ 4)) :=
            match st.replied with
            | some hiID =>
              if packMMMsg (n := n) (.confirm hiID st.myID) ∈ received then some hiID else none
            | none => none
          let rem2 : Finset (Fin (n ^ 4)) :=
            Finset.univ.filter fun idX ↦
              idX ≠ st.myID ∧
                ∃ a b : Fin (n ^ 4),
                  (idX = a ∨ idX = b) ∧ a ≠ st.myID ∧ b ≠ st.myID ∧
                    packMMMsg (n := n) (.confirm a b) ∈ received
          { st with
            confirmToSend := confHi
            pendingRemove := rem2 }
      else
        match st.confirmToSend with
        | some hiID =>
          { st with
            matched := some hiID
            active := false
            proposed := none
            replied := none
            confirmToSend := none
            pendingRemove := ∅ }
        | none =>
          let rem3 : Finset (Fin (n ^ 4)) :=
            Finset.univ.filter fun idX ↦
              idX ≠ st.myID ∧
                ∃ a b : Fin (n ^ 4),
                  (idX = a ∨ idX = b) ∧ a ≠ st.myID ∧ b ≠ st.myID ∧
                    packMMMsg (n := n) (.confirm a b) ∈ received
          let newNbrs := st.nbrs \ (st.pendingRemove ∪ rem3)
          { st with
            nbrs := newNbrs
            active := decide newNbrs.Nonempty
            proposed := none
            replied := none
            confirmToSend := none
            pendingRemove := ∅ }
    else
      st

/-- Concrete `Broadcast CONGEST` protocol implementing Algorithm `alg:bcongestMM`
(`main.tex:552-582`) on nonempty vertex set `V` of size `n = Fintype.card V`, using
`20 ⌈log₂ n⌉`-bit messages and `1 + 16 ⌈log₂ n⌉` rounds. -/
noncomputable abbrev bcongestMMProtocol (V : Type*) [Fintype V] [Nonempty V] :
    BroadcastCongestProtocol V (20 * Nat.clog 2 (Fintype.card V))
      (fun _ ↦ Fin ((Fintype.card V) ^ 4))
      (fun _ ↦ Option (Fin ((Fintype.card V) ^ 4))) :=
  { State := fun _ ↦ MMState (Fintype.card V)
    Rand := fun _ ↦ Fin (mmNumIters (Fintype.card V)) →
      Fin ((Fintype.card V) ^ 4) → Fin ((Fintype.card V) ^ 9)
    randNonempty := fun _ ↦ ⟨fun _ _ ↦ ⟨0, pow_pos Fintype.card_pos 9⟩⟩
    rounds := bcongestMMRounds (Fintype.card V)
    init := mmInit
    broadcast := mmBroadcast
    transition := mmTransition
    output := fun _ st ↦ st.matched }

end MMProtocol

/-! ### Semantic Subround Equations, Edge Weights, and Setup Invariant -/

section MMSemanticAPI

/-- Active edge finset induced by a global state vector `st`: edges of `G` whose both endpoints are
still active. -/
def activeEdgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (st : V → MMState n) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∀ v ∈ e, (st v).active = true

theorem mem_activeEdgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {st : V → MMState n} {e : Sym2 V} :
    e ∈ activeEdgeFinset G st ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, (st v).active = true := by
  simp [activeEdgeFinset]

theorem activeEdgeFinset_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (st : V → MMState n) :
    activeEdgeFinset G st ⊆ G.edgeFinset := by
  exact Finset.filter_subset _ _

/-- Edge weight induced on `e = s(u, v)` in iteration `i` by local randomness `r`: the higher-ID
endpoint samples the weight indexed by the lower-ID endpoint's ID (`main.tex:560`). -/
def edgeWeightOfRand {V : Type*} {n : ℕ}
    (nodeID : V → Fin (n ^ 4))
    (r : V → Fin (mmNumIters n) → Fin (n ^ 4) → Fin (n ^ 9))
    (i : Fin (mmNumIters n)) (e : Sym2 V) : Fin (n ^ 9) :=
  e.lift ⟨fun u v ↦
    if nodeID v < nodeID u then r u i (nodeID v)
    else if nodeID u < nodeID v then r v i (nodeID u)
    else min (r u i (nodeID v)) (r v i (nodeID u)), by
    intro u v
    by_cases h1 : nodeID v < nodeID u
    · have h2 : ¬ nodeID u < nodeID v := not_lt_of_gt h1
      simp [h1, h2]
    · by_cases h2 : nodeID u < nodeID v
      · simp [h1, h2]
      · simp [h1, h2, min_comm]⟩

theorem edgeWeightOfRand_mk_of_lt {V : Type*} {n : ℕ}
    {nodeID : V → Fin (n ^ 4)}
    {r : V → Fin (mmNumIters n) → Fin (n ^ 4) → Fin (n ^ 9)}
    {i : Fin (mmNumIters n)} {u v : V} (h : nodeID v < nodeID u) :
    edgeWeightOfRand nodeID r i s(u, v) = r u i (nodeID v) := by
  simp [edgeWeightOfRand, h]

/-- Global invariant satisfied by Algorithm `alg:bcongestMM` at the start of iteration `k`
(`0 ≤ k ≤ mmNumIters n`, i.e., after round `1 + 4 * k`). -/
structure MMIterInv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin ((Fintype.card V) ^ 4))
    (r : V → Fin (mmNumIters (Fintype.card V)) →
      Fin ((Fintype.card V) ^ 4) → Fin ((Fintype.card V) ^ 9))
    (st : V → MMState (Fintype.card V)) : Prop where
  /-- Every node retains its input ID. -/
  myID_eq : ∀ v : V, (st v).myID = nodeID v
  /-- Every node retains its local randomness table. -/
  rand_eq : ∀ v : V, (st v).rand = r v
  /-- Matched outputs are symmetric across edges of `G` and both endpoints are inactive. -/
  matched_symm : ∀ v : V, ∀ idU : Fin ((Fintype.card V) ^ 4),
    (st v).matched = some idU →
      ∃ u : V, G.Adj v u ∧ nodeID u = idU ∧
        (st u).matched = some (nodeID v) ∧ (st v).active = false ∧ (st u).active = false
  /-- No edge of `G` has both endpoints unmatched and either endpoint inactive. -/
  unmatched_edge_active : ∀ u v : V, G.Adj u v →
    (st u).matched = none → (st v).matched = none →
      (st u).active = true ∧ (st v).active = true
  /-- Every active node's stored neighbor set equals the IDs of its currently active neighbors. -/
  nbrs_eq : ∀ v : V, (st v).active = true →
    (st v).nbrs = ((G.neighborFinset v).filter fun u ↦ (st u).active = true).image nodeID
  /-- Every active node has at least one active neighbor. -/
  active_nonempty : ∀ v : V, (st v).active = true → (st v).nbrs.Nonempty

/-- Characterization of `mmBestIncomingPropose` when returning `some (hiID, w)`. -/
theorem mmBestIncomingPropose_eq_some_iff {n : ℕ} {myID : Fin (n ^ 4)}
    {received : Multiset (BitString (20 * Nat.clog 2 n))} {hiID : Fin (n ^ 4)} {w : Fin (n ^ 9)} :
    mmBestIncomingPropose (n := n) myID received = some (hiID, w) →
      packMMMsg (n := n) (.propose hiID myID w) ∈ received ∧
      ∀ hi' w', packMMMsg (n := n) (.propose hi' myID w') ∈ received → w ≤ w' := by
  classical
  intro heq
  unfold mmBestIncomingPropose at heq
  set cands : Finset (Fin (n ^ 4) × Fin (n ^ 9)) :=
    Finset.univ.filter fun p ↦ packMMMsg (n := n) (.propose p.1 myID p.2) ∈ received
  by_cases hne : cands.Nonempty
  · rw [dite_eq_left hne] at heq
    set lexCands : Finset (Fin (n ^ 9) ×ₗ Fin (n ^ 4)) :=
      cands.image fun p ↦ toLex (p.2, p.1)
    have hlex : lexCands.Nonempty := hne.image _
    have hmin_mem : lexCands.min' hlex ∈ lexCands := Finset.min'_mem lexCands hlex
    have hpair : ((ofLex (lexCands.min' hlex)).2, (ofLex (lexCands.min' hlex)).1) = (hiID, w) :=
      Option.some.inj heq
    have hmem_cands : (hiID, w) ∈ cands := by
      rw [Finset.mem_image] at hmin_mem
      rcases hmin_mem with ⟨⟨a, b⟩, hab, hab_eq⟩
      have h1 : (a, b) = (hiID, w) := by
        have hof := congrArg ofLex hab_eq
        simp only [ofLex_toLex] at hof
        have h1' := (Prod.mk.inj hpair).1
        have h2' := (Prod.mk.inj hpair).2
        have h3' := (Prod.mk.inj hof).1
        have h4' := (Prod.mk.inj hof).2
        exact Prod.ext (h4'.trans h1') (h3'.trans h2')
      exact h1 ▸ hab
    refine ⟨(Finset.mem_filter.mp hmem_cands).2, fun hi' w' hmem' ↦ ?_⟩
    have hc' : (hi', w') ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem'⟩
    have hl' : toLex (w', hi') ∈ lexCands := Finset.mem_image.mpr ⟨(hi', w'), hc', rfl⟩
    have hle : lexCands.min' hlex ≤ toLex (w', hi') := Finset.min'_le lexCands _ hl'
    rw [Prod.Lex.le_iff] at hle
    have hw_eq : (ofLex (lexCands.min' hlex)).1 = w := (Prod.mk.inj hpair).2
    rcases hle with hlt | ⟨heq1, _⟩
    · rw [hw_eq] at hlt
      exact le_of_lt hlt
    · rw [hw_eq] at heq1
      exact le_of_eq heq1
  · rw [dite_eq_right hne] at heq
    exact absurd heq (by simp)

/-- Uniqueness criterion for `mmBestIncomingPropose`: a strictly smallest incoming weight wins. -/
theorem mmBestIncomingPropose_eq_some_of_unique_lt {n : ℕ} {myID : Fin (n ^ 4)}
    {received : Multiset (BitString (20 * Nat.clog 2 n))} {hiID : Fin (n ^ 4)} {w : Fin (n ^ 9)}
    (hmem : packMMMsg (n := n) (.propose hiID myID w) ∈ received)
    (hlt : ∀ hi' w', packMMMsg (n := n) (.propose hi' myID w') ∈ received →
      hi' ≠ hiID ∨ w' ≠ w → w < w') :
    mmBestIncomingPropose (n := n) myID received = some (hiID, w) := by
  classical
  unfold mmBestIncomingPropose
  set cands : Finset (Fin (n ^ 4) × Fin (n ^ 9)) :=
    Finset.univ.filter fun p ↦ packMMMsg (n := n) (.propose p.1 myID p.2) ∈ received
  have hc : (hiID, w) ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
  have hne : cands.Nonempty := ⟨(hiID, w), hc⟩
  rw [dite_eq_left hne]
  set lexCands : Finset (Fin (n ^ 9) ×ₗ Fin (n ^ 4)) :=
    cands.image fun p ↦ toLex (p.2, p.1)
  have hlex : lexCands.Nonempty := hne.image _
  have hmin_eq : lexCands.min' hlex = toLex (w, hiID) := by
    refine le_antisymm (Finset.min'_le lexCands _ (Finset.mem_image.mpr ⟨(hiID, w), hc, rfl⟩)) ?_
    refine Finset.le_min' lexCands _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨⟨hi', w'⟩, hc', rfl⟩
    by_cases heq : hi' = hiID ∧ w' = w
    · rcases heq with ⟨rfl, rfl⟩
      exact le_rfl
    · have hne' : hi' ≠ hiID ∨ w' ≠ w := by tauto
      have hwlt := hlt hi' w' (Finset.mem_filter.mp hc').2 hne'
      exact le_of_lt (Prod.Lex.lt_iff.mpr (Or.inl hwlt))
  dsimp only
  rw [hmin_eq]
  rfl

/-- Characterization of `mmUniqueMinHigher` returning `some (loID, w)`. -/
theorem mmUniqueMinHigher_eq_some_iff {n : ℕ} {st : MMState n} {i : Fin (mmNumIters n)}
    {loID : Fin (n ^ 4)} {w : Fin (n ^ 9)} :
    mmUniqueMinHigher st i = some (loID, w) ↔
      loID ∈ mmHigherNbrs st ∧ w = st.rand i loID ∧
      ∀ idU' ∈ mmHigherNbrs st, idU' ≠ loID → st.rand i loID < st.rand i idU' := by
  classical
  unfold mmUniqueMinHigher
  constructor
  · intro heq
    by_cases hex : ∃ idU ∈ mmHigherNbrs st,
        ∀ idU' ∈ mmHigherNbrs st, idU' ≠ idU → st.rand i idU < st.rand i idU'
    · rw [dite_eq_left hex] at heq
      have hpair := Option.some.inj heq
      have hlo : Classical.choose hex = loID := (Prod.mk.inj hpair).1
      have hw : st.rand i (Classical.choose hex) = w := (Prod.mk.inj hpair).2
      have hspec := Classical.choose_spec hex
      rw [hlo] at hspec hw
      exact ⟨hspec.1, hw.symm, hspec.2⟩
    · rw [dite_eq_right hex] at heq
      exact absurd heq (by simp)
  · rintro ⟨hmem, rfl, hlt⟩
    have hex : ∃ idU ∈ mmHigherNbrs st,
        ∀ idU' ∈ mmHigherNbrs st, idU' ≠ idU → st.rand i idU < st.rand i idU' :=
      ⟨loID, hmem, hlt⟩
    rw [dite_eq_left hex]
    have hch_eq : Classical.choose hex = loID := by
      by_contra hne
      have h1 := (Classical.choose_spec hex).2 loID hmem (Ne.symm hne)
      have h2 := hlt (Classical.choose hex) (Classical.choose_spec hex).1 hne
      exact lt_asymm h1 h2
    rw [hch_eq]

/-- Round-0 broadcast equation (`Intro`). -/
theorem mmBroadcast_zero {V : Type*} {n : ℕ} (v : V) (t : Fin (bcongestMMRounds n)) (ht : t.1 = 0)
    (st : MMState n) :
    mmBroadcast v t st = packMMMsg (n := n) (.intro st.myID) := by
  simp [mmBroadcast, ht]

/-- Subround-0 broadcast equation (`Propose`). -/
theorem mmBroadcast_sub0 {V : Type*} {n : ℕ} (v : V) {k : ℕ} (hk : k < mmNumIters n)
    (ht : 1 + 4 * k < bcongestMMRounds n) (st : MMState n) :
    mmBroadcast v ⟨1 + 4 * k, ht⟩ st =
      if st.active then
        match mmUniqueMinHigher st ⟨k, hk⟩ with
        | some (loID, w) => packMMMsg (n := n) (.propose st.myID loID w)
        | none => packMMMsg (n := n) .silent
      else packMMMsg (n := n) .silent := by
  unfold mmBroadcast
  have hne0 : ¬ (1 + 4 * k = 0) := by omega
  have hdiv : (1 + 4 * k - 1) / 4 = k := by omega
  have hmod : (1 + 4 * k - 1) % 4 = 0 := by omega
  simp only [hne0, ↓reduceIte, hdiv, hmod, hk, ↓reduceDIte]
  cases st.active
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases mmUniqueMinHigher st ⟨k, hk⟩ <;> rfl

/-- Subround-1 broadcast equation (`Reply`). -/
theorem mmBroadcast_sub1 {V : Type*} {n : ℕ} (v : V) {k : ℕ} (hk : k < mmNumIters n)
    (ht : 1 + 4 * k + 1 < bcongestMMRounds n) (st : MMState n) :
    mmBroadcast v ⟨1 + 4 * k + 1, ht⟩ st =
      if st.active then
        match st.replied with
        | some hiID => packMMMsg (n := n) (.reply hiID st.myID)
        | none => packMMMsg (n := n) .silent
      else packMMMsg (n := n) .silent := by
  unfold mmBroadcast
  have hne0 : ¬ (1 + 4 * k + 1 = 0) := by omega
  have hdiv : (1 + 4 * k + 1 - 1) / 4 = k := by omega
  have hmod : (1 + 4 * k + 1 - 1) % 4 = 1 := by omega
  simp only [hne0, ↓reduceIte, hdiv, hmod, hk, ↓reduceDIte]
  cases st.active
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases st.replied <;> rfl

/-- Subround-2 broadcast equation (`Confirm` from proposer). -/
theorem mmBroadcast_sub2 {V : Type*} {n : ℕ} (v : V) {k : ℕ} (hk : k < mmNumIters n)
    (ht : 1 + 4 * k + 2 < bcongestMMRounds n) (st : MMState n) :
    mmBroadcast v ⟨1 + 4 * k + 2, ht⟩ st =
      if st.active then
        match st.confirmToSend with
        | some loID => packMMMsg (n := n) (.confirm st.myID loID)
        | none => packMMMsg (n := n) .silent
      else packMMMsg (n := n) .silent := by
  unfold mmBroadcast
  have hne0 : ¬ (1 + 4 * k + 2 = 0) := by omega
  have hdiv : (1 + 4 * k + 2 - 1) / 4 = k := by omega
  have hmod : (1 + 4 * k + 2 - 1) % 4 = 2 := by omega
  simp only [hne0, ↓reduceIte, hdiv, hmod, hk, ↓reduceDIte]
  cases st.active
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one]
    cases st.confirmToSend <;> rfl

/-- Subround-3 broadcast equation (`Confirm` from replier). -/
theorem mmBroadcast_sub3 {V : Type*} {n : ℕ} (v : V) {k : ℕ} (hk : k < mmNumIters n)
    (ht : 1 + 4 * k + 3 < bcongestMMRounds n) (st : MMState n) :
    mmBroadcast v ⟨1 + 4 * k + 3, ht⟩ st =
      if st.active then
        match st.confirmToSend with
        | some hiID => packMMMsg (n := n) (.confirm hiID st.myID)
        | none => packMMMsg (n := n) .silent
      else packMMMsg (n := n) .silent := by
  unfold mmBroadcast
  have hne0 : ¬ (1 + 4 * k + 3 = 0) := by omega
  have hdiv : (1 + 4 * k + 3 - 1) / 4 = k := by omega
  have hmod : (1 + 4 * k + 3 - 1) % 4 = 3 := by omega
  simp only [hne0, ↓reduceIte, hdiv, hmod, hk, ↓reduceDIte]
  cases st.active
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, Nat.reduceEqDiff]
    cases st.confirmToSend <;> rfl

/-- Subround-0 transition equation (`Propose` reception and `Reply` selection). -/
theorem mmTransition_sub0 {V : Type*} {n : ℕ} (v : V) {k : ℕ} (hk : k < mmNumIters n)
    (ht : 1 + 4 * k < bcongestMMRounds n) (st : MMState n)
    (received : Multiset (BitString (20 * Nat.clog 2 n))) :
    mmTransition v ⟨1 + 4 * k, ht⟩ st received =
      if st.active then
        let prop := mmUniqueMinHigher st ⟨k, hk⟩
        let rep : Option (Fin (n ^ 4)) :=
          match mmBestIncomingPropose (n := n) st.myID received with
          | some (hiID, w) =>
            match prop with
            | some (_, wSelf) => if w < wSelf then some hiID else none
            | none => some hiID
          | none => none
        { st with proposed := prop, replied := rep, confirmToSend := none, pendingRemove := ∅ }
      else st := by
  unfold mmTransition
  have hne0 : ¬ (1 + 4 * k = 0) := by omega
  have hdiv : (1 + 4 * k - 1) / 4 = k := by omega
  have hmod : (1 + 4 * k - 1) % 4 = 0 := by omega
  simp only [hne0, ↓reduceDIte, hdiv, hmod, hk, ↓reduceIte]
  cases st.active
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases mmBestIncomingPropose (n := n) st.myID received with
    | none => rfl
    | some _ => cases mmUniqueMinHigher st ⟨k, hk⟩ <;> rfl

/-- Subround-1 transition equation (`Reply` reception). -/
theorem mmTransition_sub1 {V : Type*} {n : ℕ} (v : V) {k : ℕ} (hk : k < mmNumIters n)
    (ht : 1 + 4 * k + 1 < bcongestMMRounds n) (st : MMState n)
    (received : Multiset (BitString (20 * Nat.clog 2 n))) :
    mmTransition v ⟨1 + 4 * k + 1, ht⟩ st received =
      if st.active then
        let confLo : Option (Fin (n ^ 4)) :=
          if st.replied.isNone then
            match st.proposed with
            | some (loID, _) =>
              if packMMMsg (n := n) (.reply st.myID loID) ∈ received then some loID else none
            | none => none
          else none
        { st with confirmToSend := confLo }
      else st := by
  classical
  unfold mmTransition
  have hne0 : ¬ (1 + 4 * k + 1 = 0) := by omega
  have hdiv : (1 + 4 * k + 1 - 1) / 4 = k := by omega
  have hmod : (1 + 4 * k + 1 - 1) % 4 = 1 := by omega
  simp only [hne0, ↓reduceDIte, hdiv, hmod, hk, ↓reduceIte]
  cases st.active
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases st.proposed <;> rfl

/-- Subround-2 transition equation (proposer confirmation and replier `Confirm` detection). -/
theorem mmTransition_sub2 {V : Type*} {n : ℕ} (v : V) {k : ℕ} (hk : k < mmNumIters n)
    (ht : 1 + 4 * k + 2 < bcongestMMRounds n) (st : MMState n)
    (received : Multiset (BitString (20 * Nat.clog 2 n))) :
    mmTransition v ⟨1 + 4 * k + 2, ht⟩ st received =
      if st.active then
        match st.confirmToSend with
        | some loID =>
          { st with
            matched := some loID, active := false,
            proposed := none, replied := none, confirmToSend := none, pendingRemove := ∅ }
        | none =>
          let confHi : Option (Fin (n ^ 4)) :=
            match st.replied with
            | some hiID =>
              if packMMMsg (n := n) (.confirm hiID st.myID) ∈ received then some hiID else none
            | none => none
          let rem2 : Finset (Fin (n ^ 4)) :=
            Finset.univ.filter fun idX ↦
              idX ≠ st.myID ∧
                ∃ a b : Fin (n ^ 4),
                  (idX = a ∨ idX = b) ∧ a ≠ st.myID ∧ b ≠ st.myID ∧
                    packMMMsg (n := n) (.confirm a b) ∈ received
          { st with confirmToSend := confHi, pendingRemove := rem2 }
      else st := by
  classical
  unfold mmTransition
  have hne0 : ¬ (1 + 4 * k + 2 = 0) := by omega
  have hdiv : (1 + 4 * k + 2 - 1) / 4 = k := by omega
  have hmod : (1 + 4 * k + 2 - 1) % 4 = 2 := by omega
  simp only [hne0, ↓reduceDIte, hdiv, hmod, hk, ↓reduceIte]
  cases st.active
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one]
    cases st.confirmToSend
    · cases st.replied <;> rfl
    · rfl

/-- Subround-3 transition equation (replier confirmation and neighbor cleanup). -/
theorem mmTransition_sub3 {V : Type*} {n : ℕ} (v : V) {k : ℕ} (hk : k < mmNumIters n)
    (ht : 1 + 4 * k + 3 < bcongestMMRounds n) (st : MMState n)
    (received : Multiset (BitString (20 * Nat.clog 2 n))) :
    mmTransition v ⟨1 + 4 * k + 3, ht⟩ st received =
      if st.active then
        match st.confirmToSend with
        | some hiID =>
          { st with
            matched := some hiID, active := false,
            proposed := none, replied := none, confirmToSend := none, pendingRemove := ∅ }
        | none =>
          let rem3 : Finset (Fin (n ^ 4)) :=
            Finset.univ.filter fun idX ↦
              idX ≠ st.myID ∧
                ∃ a b : Fin (n ^ 4),
                  (idX = a ∨ idX = b) ∧ a ≠ st.myID ∧ b ≠ st.myID ∧
                    packMMMsg (n := n) (.confirm a b) ∈ received
          let newNbrs := st.nbrs \ (st.pendingRemove ∪ rem3)
          { st with
            nbrs := newNbrs, active := decide newNbrs.Nonempty,
            proposed := none, replied := none, confirmToSend := none, pendingRemove := ∅ }
      else st := by
  classical
  unfold mmTransition
  have hne0 : ¬ (1 + 4 * k + 3 = 0) := by omega
  have hdiv : (1 + 4 * k + 3 - 1) / 4 = k := by omega
  have hmod : (1 + 4 * k + 3 - 1) % 4 = 3 := by omega
  simp only [hne0, ↓reduceDIte, hdiv, hmod, hk]
  cases st.active
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, Nat.reduceEqDiff]
    cases st.confirmToSend <;> rfl

/-- Round-0 transition equation applied to `mmInit`. -/
theorem mmTransition_zero_mmInit {V : Type*} {n : ℕ} (v : V) (t : Fin (bcongestMMRounds n))
    (ht : t.1 = 0) (idV : Fin (n ^ 4))
    (r : Fin (mmNumIters n) → Fin (n ^ 4) → Fin (n ^ 9))
    (received : Multiset (BitString (20 * Nat.clog 2 n))) :
    let initNbrs : Finset (Fin (n ^ 4)) :=
      Finset.univ.filter fun idU ↦ packMMMsg (n := n) (.intro idU) ∈ received
    mmTransition v t (mmInit v idV r) received =
      { mmInit v idV r with nbrs := initNbrs, active := decide initNbrs.Nonempty } := by
  classical
  simp [mmTransition, ht]

/-- Round 0 (ID broadcast setup) establishes `MMIterInv` at iteration `k = 0`. -/
theorem bcongestMM_setup_inv {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin ((Fintype.card V) ^ 4))
    (r : ∀ v : V, (bcongestMMProtocol V).Rand v) :
    MMIterInv G nodeID r
      (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r 1
        (by change 1 ≤ 1 + 4 * mmNumIters (Fintype.card V); omega)) := by
  classical
  let n := Fintype.card V
  let P := bcongestMMProtocol V
  have h1 : 1 ≤ P.rounds := by change 1 ≤ 1 + 4 * mmNumIters n; omega
  have hst1 : ∀ v : V,
      execBroadcastCongestState G P nodeID r 1 h1 v =
        { mmInit v (nodeID v) (r v) with
          nbrs := (G.neighborFinset v).image nodeID
          active := decide ((G.neighborFinset v).image nodeID).Nonempty } := by
    intro v
    rw [execBroadcastCongestState_succ, broadcastCongestStep_apply]
    change mmTransition v ⟨0, h1⟩ (execBroadcastCongestState G P nodeID r 0 _ v) _ = _
    unfold mmTransition
    simp only [↓reduceDIte, execBroadcastCongestState_zero]
    have hrec : ∀ idU : Fin (n ^ 4),
        packMMMsg (n := n) (.intro idU) ∈
          (G.neighborFinset v).val.map (fun u ↦ P.broadcast u ⟨0, h1⟩ (mmInit u (nodeID u) (r u))) ↔
          idU ∈ (G.neighborFinset v).image nodeID := by
      intro idU
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, heq⟩
        change mmBroadcast u ⟨0, h1⟩ (mmInit u (nodeID u) (r u)) = _ at heq
        simp only [mmBroadcast, ↓reduceIte, mmInit] at heq
        have hmsg := packMMMsg_injective hn heq
        exact ⟨u, hu, MMMessage.intro.inj hmsg⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u, hu, ?_⟩
        change mmBroadcast u ⟨0, h1⟩ (mmInit u (nodeID u) (r u)) = _
        simp [mmBroadcast, mmInit]
    have hfilt : (Finset.univ.filter fun idU : Fin (n ^ 4) ↦
        packMMMsg (n := n) (.intro idU) ∈
          (G.neighborFinset v).val.map
            (fun u ↦ P.broadcast u ⟨0, h1⟩ (mmInit u (nodeID u) (r u)))) =
        (G.neighborFinset v).image nodeID := by
      ext idU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrec]
    rw [hfilt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [hst1 v]; rfl
  · intro v; rw [hst1 v]; rfl
  · intro v idU h; rw [hst1 v] at h; simp [mmInit] at h
  · intro u v hadj _ _
    rw [hst1 u, hst1 v]
    simp only [decide_eq_true_eq]
    exact ⟨⟨nodeID v, Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr hadj,
        rfl⟩⟩,
      ⟨nodeID u, Finset.mem_image.mpr ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm,
        rfl⟩⟩⟩
  · intro v hv
    rw [hst1 v]
    ext idU
    simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨u, hadj, rfl⟩
      refine ⟨u, ⟨hadj, ?_⟩, rfl⟩
      rw [hst1 u]
      simp only [decide_eq_true_eq]
      exact ⟨nodeID v, Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr
        hadj.symm, rfl⟩⟩
    · rintro ⟨u, ⟨hadj, _⟩, rfl⟩
      exact ⟨u, hadj, rfl⟩
  · intro v hv
    rw [hst1 v] at hv ⊢
    exact of_decide_eq_true hv

end MMSemanticAPI

end Papers.arxiv_2303_15346
