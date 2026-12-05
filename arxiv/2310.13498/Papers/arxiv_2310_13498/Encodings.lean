module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2310_13498.Defs

/-!
# Encodings and Complexity Problem Definitions

Multi-tape Turing machine binary/unary encodings, `ComputableInPolyTime` projection/constructor
rules, and decision problem sets for parity games, 2-D parity games, good 2-D parity games,
automaton simulation, history-determinism, token games, and HD-automaton containment
(`arXiv:2310.13498`).

## Main definitions

* `Papers.arxiv_2310_13498.encParityGame`, `Papers.arxiv_2310_13498.encTwoDimParityGame`,
  `Papers.arxiv_2310_13498.encGoodTwoDimParityGame`,
  `Papers.arxiv_2310_13498.encParityAutomaton`, `Papers.arxiv_2310_13498.encSimInstance`,
  `Papers.arxiv_2310_13498.encHDContainmentInstance`.
* Decision problems: `ParityGameWin`, `TwoDimParityGameWin`, `DisjTwoDimParityGameWin`,
  `GoodTwoDimParityGameWin`, `Simulation`, `HistoryDeterministic`, `OneTokenGameWin`,
  `TwoTokenGameWin`, `HDContainment`, `FixedIndexHDContainment`.
-/

public section

namespace Papers.arxiv_2310_13498

open Turing.MultiTapeTM

/-! ### Encodings -/

/-- Binary/unary encoding of `ParityEdge`: unary `src`, unary `dst`, binary `prio`. -/
@[expose] def encParityEdge : ParityEdge ↪ List Bool :=
  ⟨fun e ↦ encPair encUnary (encPair encUnary encNat) (e.src, (e.dst, e.prio)), by
    intro e₁ e₂ h
    have h' := (encPair encUnary (encPair encUnary encNat)).injective h
    exact ParityEdge.ext (congrArg Prod.fst h') (congrArg (fun p ↦ p.2.1) h')
      (congrArg (fun p ↦ p.2.2) h')⟩

/-- Encoding of `TwoDimEdge`: unary `src`, unary `dst`, binary `prio1`, binary `prio2`. -/
@[expose] def encTwoDimEdge : TwoDimEdge ↪ List Bool :=
  ⟨fun e ↦ encPair encUnary (encPair encUnary (encPair encNat encNat))
      (e.src, (e.dst, (e.prio1, e.prio2))), by
    intro e₁ e₂ h
    have h' := (encPair encUnary (encPair encUnary (encPair encNat encNat))).injective h
    exact TwoDimEdge.ext (congrArg Prod.fst h') (congrArg (fun p ↦ p.2.1) h')
      (congrArg (fun p ↦ p.2.2.1) h') (congrArg (fun p ↦ p.2.2.2) h')⟩

/-- Encoding of `ParityGame`: raw ownership bitstring, unary `init`, framed edge list, binary
`maxPrio`. -/
@[expose] def encParityGame : ParityGame ↪ List Bool :=
  ⟨fun G ↦ encPair encBits (encPair encUnary (encPair (encList encParityEdge) encNat))
      (G.owner, (G.init, (G.edges, G.maxPrio))), by
    intro G₁ G₂ h
    have h' :=
      (encPair encBits (encPair encUnary (encPair (encList encParityEdge) encNat))).injective h
    exact ParityGame.ext (congrArg Prod.fst h') (congrArg (fun p ↦ p.2.1) h')
      (congrArg (fun p ↦ p.2.2.1) h') (congrArg (fun p ↦ p.2.2.2) h')⟩

/-- Encoding of `TwoDimParityGame`: raw ownership bitstring, unary `init`, framed edge list,
binary `maxPrio1` and `maxPrio2`. -/
@[expose] def encTwoDimParityGame : TwoDimParityGame ↪ List Bool :=
  ⟨fun G ↦ encPair encBits (encPair encUnary
      (encPair (encList encTwoDimEdge) (encPair encNat encNat)))
      (G.owner, (G.init, (G.edges, (G.maxPrio1, G.maxPrio2)))), by
    intro G₁ G₂ h
    have h' := (encPair encBits (encPair encUnary
      (encPair (encList encTwoDimEdge) (encPair encNat encNat)))).injective h
    exact TwoDimParityGame.ext (congrArg Prod.fst h') (congrArg (fun p ↦ p.2.1) h')
      (congrArg (fun p ↦ p.2.2.1) h') (congrArg (fun p ↦ p.2.2.2.1) h')
      (congrArg (fun p ↦ p.2.2.2.2) h')⟩

/-- Encoding of `GoodTwoDimParityGame` inherited from `encTwoDimParityGame`. -/
@[expose] def encGoodTwoDimParityGame : GoodTwoDimParityGame ↪ List Bool :=
  (Function.Embedding.subtype _).trans encTwoDimParityGame

/-- Encoding of `Transition`: unary `src`, `sym`, `dst`, and binary `prio`. -/
@[expose] def encTransition : Transition ↪ List Bool :=
  ⟨fun t ↦ encPair encUnary (encPair encUnary (encPair encUnary encNat))
      (t.src, (t.sym, (t.dst, t.prio))), by
    intro t₁ t₂ h
    have h' := (encPair encUnary (encPair encUnary (encPair encUnary encNat))).injective h
    exact Transition.ext (congrArg Prod.fst h') (congrArg (fun p ↦ p.2.1) h')
      (congrArg (fun p ↦ p.2.2.1) h') (congrArg (fun p ↦ p.2.2.2) h')⟩

/-- Encoding of `ParityAutomaton`: unary `numStates`, `alphabetSize`, `init`, framed transition
list, binary `minPrio` and `maxPrio`. -/
@[expose] def encParityAutomaton : ParityAutomaton ↪ List Bool :=
  ⟨fun A ↦ encPair encUnary (encPair encUnary (encPair encUnary
      (encPair (encList encTransition) (encPair encNat encNat))))
      (A.numStates, (A.alphabetSize, (A.init, (A.trans, (A.minPrio, A.maxPrio))))), by
    intro A₁ A₂ h
    have h' := (encPair encUnary (encPair encUnary (encPair encUnary
      (encPair (encList encTransition) (encPair encNat encNat))))).injective h
    exact ParityAutomaton.ext (congrArg Prod.fst h') (congrArg (fun p ↦ p.2.1) h')
      (congrArg (fun p ↦ p.2.2.1) h') (congrArg (fun p ↦ p.2.2.2.1) h')
      (congrArg (fun p ↦ p.2.2.2.2.1) h') (congrArg (fun p ↦ p.2.2.2.2.2) h')⟩

/-- An instance `(A, B)` of the Simulation problem ("does `A` simulate `B`?"). -/
@[ext]
structure SimInstance where
  /-- The simulating automaton `A`. -/
  sim : ParityAutomaton
  /-- The simulated automaton `B`. -/
  target : ParityAutomaton
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `SimInstance` as a framed pair of encoded parity automata. -/
@[expose] def encSimInstance : SimInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encParityAutomaton encParityAutomaton (x.sim, x.target), by
    intro x₁ x₂ h
    have h' := (encPair encParityAutomaton encParityAutomaton).injective h
    exact SimInstance.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

/-- An instance `(A, B)` of `HD-automaton containment` (§5): `target` is a well-formed
nondeterministic parity automaton `A` and `sim` is a well-formed history-deterministic parity
automaton `B` over the same alphabet. -/
abbrev HDContainmentInstance : Type :=
  { x : SimInstance // x.target.WellFormed ∧ x.sim.WellFormed ∧
      x.target.alphabetSize = x.sim.alphabetSize ∧ IsHistoryDeterministic x.sim }

/-- Encoding of `HDContainmentInstance` inherited from `encSimInstance`. -/
@[expose] def encHDContainmentInstance : HDContainmentInstance ↪ List Bool :=
  (Function.Embedding.subtype _).trans encSimInstance

/-- The destination vertex of a 2-D edge is bounded by its encoding length. -/
theorem dst_le_length_encTwoDimEdge (e : TwoDimEdge) :
    e.dst ≤ (encTwoDimEdge e).length := by
  simp only [encTwoDimEdge, Function.Embedding.coeFn_mk, length_encPair, encUnary_apply,
    List.length_replicate]
  omega

/-- The vertex count of a parity game is bounded by its encoding length. -/
theorem owner_length_le_length_encParityGame (G : ParityGame) :
    G.owner.length ≤ (encParityGame G).length := by
  simp only [encParityGame, Function.Embedding.coeFn_mk, length_encPair, encBits_apply]
  omega

/-- The edge count of a parity game is bounded by its encoding length. -/
theorem edges_length_le_length_encParityGame (G : ParityGame) :
    G.edges.length ≤ (encParityGame G).length := by
  have h1 := SizedListEncoding.length_le (encA := encParityEdge) (encL := encList encParityEdge)
    G.edges
  simp only [encParityGame, Function.Embedding.coeFn_mk, length_encPair]
  omega

/-- The state count of a parity automaton is bounded by its encoding length. -/
theorem numStates_le_length_encParityAutomaton (A : ParityAutomaton) :
    A.numStates ≤ (encParityAutomaton A).length := by
  simp only [encParityAutomaton, Function.Embedding.coeFn_mk, length_encPair, encUnary_apply,
    List.length_replicate]
  omega

/-- The transition count of a parity automaton is bounded by its encoding length. -/
theorem trans_length_le_length_encParityAutomaton (A : ParityAutomaton) :
    A.trans.length ≤ (encParityAutomaton A).length := by
  have h1 := SizedListEncoding.length_le (encA := encTransition) (encL := encList encTransition)
    A.trans
  simp only [encParityAutomaton, Function.Embedding.coeFn_mk, length_encPair]
  omega

/-- The encoding length of `x.1.sim` is bounded by the encoding length of an HD containment
instance `x`. -/
theorem length_encParityAutomaton_sim_le_encHDContainmentInstance (x : HDContainmentInstance) :
    (encParityAutomaton x.1.sim).length ≤ (encHDContainmentInstance x).length := by
  change (encParityAutomaton x.1.sim).length ≤
    (encPair encParityAutomaton encParityAutomaton (x.1.sim, x.1.target)).length
  simp only [length_encPair]
  omega

/-! ### `ComputableInPolyTime` Field & Constructor Rules -/

section PolyTimeEncodings

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem poly_toTuple_parityEdge :
    ComputableInPolyTime (fun e : ParityEdge ↦ (e.src, (e.dst, e.prio)))
      encParityEdge (encPair encUnary (encPair encUnary encNat)) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Project `ParityEdge.src` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityEdge_src {f : γ → ParityEdge}
    (hf : ComputableInPolyTime f encIn encParityEdge) :
    ComputableInPolyTime (fun x ↦ (f x).src) encIn encUnary :=
  (poly_toTuple_parityEdge.comp hf).fst'

/-- Project `ParityEdge.dst` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityEdge_dst {f : γ → ParityEdge}
    (hf : ComputableInPolyTime f encIn encParityEdge) :
    ComputableInPolyTime (fun x ↦ (f x).dst) encIn encUnary :=
  (poly_toTuple_parityEdge.comp hf).snd'.fst'

/-- Project `ParityEdge.prio` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityEdge_prio {f : γ → ParityEdge}
    (hf : ComputableInPolyTime f encIn encParityEdge) :
    ComputableInPolyTime (fun x ↦ (f x).prio) encIn encNat :=
  (poly_toTuple_parityEdge.comp hf).snd'.snd'

/-- Construct `ParityEdge` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityEdge_mk {s d p : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x ↦ ParityEdge.mk (s x) (d x) (p x)) encIn encParityEdge :=
  (hs.prod (hd.prod hp)).of_enc_eq fun _ ↦ rfl

private theorem poly_toTuple_twoDimEdge :
    ComputableInPolyTime (fun e : TwoDimEdge ↦ (e.src, (e.dst, (e.prio1, e.prio2))))
      encTwoDimEdge (encPair encUnary (encPair encUnary (encPair encNat encNat))) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Project `TwoDimEdge.src` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_twoDimEdge_src {f : γ → TwoDimEdge}
    (hf : ComputableInPolyTime f encIn encTwoDimEdge) :
    ComputableInPolyTime (fun x ↦ (f x).src) encIn encUnary :=
  (poly_toTuple_twoDimEdge.comp hf).fst'

/-- Project `TwoDimEdge.dst` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_twoDimEdge_dst {f : γ → TwoDimEdge}
    (hf : ComputableInPolyTime f encIn encTwoDimEdge) :
    ComputableInPolyTime (fun x ↦ (f x).dst) encIn encUnary :=
  (poly_toTuple_twoDimEdge.comp hf).snd'.fst'

/-- Project `TwoDimEdge.prio1` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_twoDimEdge_prio1 {f : γ → TwoDimEdge}
    (hf : ComputableInPolyTime f encIn encTwoDimEdge) :
    ComputableInPolyTime (fun x ↦ (f x).prio1) encIn encNat :=
  (poly_toTuple_twoDimEdge.comp hf).snd'.snd'.fst'

/-- Project `TwoDimEdge.prio2` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_twoDimEdge_prio2 {f : γ → TwoDimEdge}
    (hf : ComputableInPolyTime f encIn encTwoDimEdge) :
    ComputableInPolyTime (fun x ↦ (f x).prio2) encIn encNat :=
  (poly_toTuple_twoDimEdge.comp hf).snd'.snd'.snd'

/-- Construct `TwoDimEdge` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_twoDimEdge_mk {s d p1 p2 : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hp1 : ComputableInPolyTime p1 encIn encNat)
    (hp2 : ComputableInPolyTime p2 encIn encNat) :
    ComputableInPolyTime (fun x ↦ TwoDimEdge.mk (s x) (d x) (p1 x) (p2 x)) encIn encTwoDimEdge :=
  (hs.prod (hd.prod (hp1.prod hp2))).of_enc_eq fun _ ↦ rfl

private theorem poly_toTuple_parityGame :
    ComputableInPolyTime (fun G : ParityGame ↦ (G.owner, (G.init, (G.edges, G.maxPrio))))
      encParityGame (encPair encBits (encPair encUnary (encPair (encList encParityEdge) encNat))) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Project `ParityGame.owner` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityGame_owner {f : γ → ParityGame}
    (hf : ComputableInPolyTime f encIn encParityGame) :
    ComputableInPolyTime (fun x ↦ (f x).owner) encIn encBits :=
  (poly_toTuple_parityGame.comp hf).fst'

/-- Project `ParityGame.init` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityGame_init {f : γ → ParityGame}
    (hf : ComputableInPolyTime f encIn encParityGame) :
    ComputableInPolyTime (fun x ↦ (f x).init) encIn encUnary :=
  (poly_toTuple_parityGame.comp hf).snd'.fst'

/-- Project `ParityGame.edges` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityGame_edges {f : γ → ParityGame}
    (hf : ComputableInPolyTime f encIn encParityGame) :
    ComputableInPolyTime (fun x ↦ (f x).edges) encIn (encList encParityEdge) :=
  (poly_toTuple_parityGame.comp hf).snd'.snd'.fst'

/-- Project `ParityGame.maxPrio` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityGame_maxPrio {f : γ → ParityGame}
    (hf : ComputableInPolyTime f encIn encParityGame) :
    ComputableInPolyTime (fun x ↦ (f x).maxPrio) encIn encNat :=
  (poly_toTuple_parityGame.comp hf).snd'.snd'.snd'

/-- Construct `ParityGame` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityGame_mk {o : γ → List Bool} {i m : γ → ℕ}
    {e : γ → List ParityEdge}
    (ho : ComputableInPolyTime o encIn encBits)
    (hi : ComputableInPolyTime i encIn encUnary)
    (he : ComputableInPolyTime e encIn (encList encParityEdge))
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun x ↦ ParityGame.mk (o x) (i x) (e x) (m x)) encIn encParityGame :=
  (ho.prod (hi.prod (he.prod hm))).of_enc_eq fun _ ↦ rfl

private theorem poly_toTuple_twoDimParityGame :
    ComputableInPolyTime
      (fun G : TwoDimParityGame ↦ (G.owner, (G.init, (G.edges, (G.maxPrio1, G.maxPrio2)))))
      encTwoDimParityGame
      (encPair encBits (encPair encUnary (encPair (encList encTwoDimEdge)
        (encPair encNat encNat)))) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Project `TwoDimParityGame.owner` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_twoDimParityGame_owner {f : γ → TwoDimParityGame}
    (hf : ComputableInPolyTime f encIn encTwoDimParityGame) :
    ComputableInPolyTime (fun x ↦ (f x).owner) encIn encBits :=
  (poly_toTuple_twoDimParityGame.comp hf).fst'

/-- Project `TwoDimParityGame.init` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_twoDimParityGame_init {f : γ → TwoDimParityGame}
    (hf : ComputableInPolyTime f encIn encTwoDimParityGame) :
    ComputableInPolyTime (fun x ↦ (f x).init) encIn encUnary :=
  (poly_toTuple_twoDimParityGame.comp hf).snd'.fst'

/-- Project `TwoDimParityGame.edges` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_twoDimParityGame_edges {f : γ → TwoDimParityGame}
    (hf : ComputableInPolyTime f encIn encTwoDimParityGame) :
    ComputableInPolyTime (fun x ↦ (f x).edges) encIn (encList encTwoDimEdge) :=
  (poly_toTuple_twoDimParityGame.comp hf).snd'.snd'.fst'

/-- Project `TwoDimParityGame.maxPrio1` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_twoDimParityGame_maxPrio1 {f : γ → TwoDimParityGame}
    (hf : ComputableInPolyTime f encIn encTwoDimParityGame) :
    ComputableInPolyTime (fun x ↦ (f x).maxPrio1) encIn encNat :=
  (poly_toTuple_twoDimParityGame.comp hf).snd'.snd'.snd'.fst'

/-- Project `TwoDimParityGame.maxPrio2` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_twoDimParityGame_maxPrio2 {f : γ → TwoDimParityGame}
    (hf : ComputableInPolyTime f encIn encTwoDimParityGame) :
    ComputableInPolyTime (fun x ↦ (f x).maxPrio2) encIn encNat :=
  (poly_toTuple_twoDimParityGame.comp hf).snd'.snd'.snd'.snd'

/-- Construct `TwoDimParityGame` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_twoDimParityGame_mk {o : γ → List Bool} {i m1 m2 : γ → ℕ}
    {e : γ → List TwoDimEdge}
    (ho : ComputableInPolyTime o encIn encBits)
    (hi : ComputableInPolyTime i encIn encUnary)
    (he : ComputableInPolyTime e encIn (encList encTwoDimEdge))
    (hm1 : ComputableInPolyTime m1 encIn encNat)
    (hm2 : ComputableInPolyTime m2 encIn encNat) :
    ComputableInPolyTime (fun x ↦ TwoDimParityGame.mk (o x) (i x) (e x) (m1 x) (m2 x))
      encIn encTwoDimParityGame :=
  (ho.prod (hi.prod (he.prod (hm1.prod hm2)))).of_enc_eq fun _ ↦ rfl

private theorem poly_toTuple_transition :
    ComputableInPolyTime (fun t : Transition ↦ (t.src, (t.sym, (t.dst, t.prio))))
      encTransition (encPair encUnary (encPair encUnary (encPair encUnary encNat))) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Project `Transition.src` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_transition_src {f : γ → Transition}
    (hf : ComputableInPolyTime f encIn encTransition) :
    ComputableInPolyTime (fun x ↦ (f x).src) encIn encUnary :=
  (poly_toTuple_transition.comp hf).fst'

/-- Project `Transition.sym` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_transition_sym {f : γ → Transition}
    (hf : ComputableInPolyTime f encIn encTransition) :
    ComputableInPolyTime (fun x ↦ (f x).sym) encIn encUnary :=
  (poly_toTuple_transition.comp hf).snd'.fst'

/-- Project `Transition.dst` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_transition_dst {f : γ → Transition}
    (hf : ComputableInPolyTime f encIn encTransition) :
    ComputableInPolyTime (fun x ↦ (f x).dst) encIn encUnary :=
  (poly_toTuple_transition.comp hf).snd'.snd'.fst'

/-- Project `Transition.prio` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_transition_prio {f : γ → Transition}
    (hf : ComputableInPolyTime f encIn encTransition) :
    ComputableInPolyTime (fun x ↦ (f x).prio) encIn encNat :=
  (poly_toTuple_transition.comp hf).snd'.snd'.snd'

/-- Construct `Transition` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_transition_mk {s a d p : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x ↦ Transition.mk (s x) (a x) (d x) (p x)) encIn encTransition :=
  (hs.prod (ha.prod (hd.prod hp))).of_enc_eq fun _ ↦ rfl

private theorem poly_toTuple_parityAutomaton :
    ComputableInPolyTime
      (fun A : ParityAutomaton ↦
        (A.numStates, (A.alphabetSize, (A.init, (A.trans, (A.minPrio, A.maxPrio))))))
      encParityAutomaton
      (encPair encUnary (encPair encUnary (encPair encUnary
        (encPair (encList encTransition) (encPair encNat encNat))))) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Project `ParityAutomaton.numStates` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityAutomaton_numStates {f : γ → ParityAutomaton}
    (hf : ComputableInPolyTime f encIn encParityAutomaton) :
    ComputableInPolyTime (fun x ↦ (f x).numStates) encIn encUnary :=
  (poly_toTuple_parityAutomaton.comp hf).fst'

/-- Project `ParityAutomaton.alphabetSize` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityAutomaton_alphabetSize {f : γ → ParityAutomaton}
    (hf : ComputableInPolyTime f encIn encParityAutomaton) :
    ComputableInPolyTime (fun x ↦ (f x).alphabetSize) encIn encUnary :=
  (poly_toTuple_parityAutomaton.comp hf).snd'.fst'

/-- Project `ParityAutomaton.init` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityAutomaton_init {f : γ → ParityAutomaton}
    (hf : ComputableInPolyTime f encIn encParityAutomaton) :
    ComputableInPolyTime (fun x ↦ (f x).init) encIn encUnary :=
  (poly_toTuple_parityAutomaton.comp hf).snd'.snd'.fst'

/-- Project `ParityAutomaton.trans` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityAutomaton_trans {f : γ → ParityAutomaton}
    (hf : ComputableInPolyTime f encIn encParityAutomaton) :
    ComputableInPolyTime (fun x ↦ (f x).trans) encIn (encList encTransition) :=
  (poly_toTuple_parityAutomaton.comp hf).snd'.snd'.snd'.fst'

/-- Project `ParityAutomaton.minPrio` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityAutomaton_minPrio {f : γ → ParityAutomaton}
    (hf : ComputableInPolyTime f encIn encParityAutomaton) :
    ComputableInPolyTime (fun x ↦ (f x).minPrio) encIn encNat :=
  (poly_toTuple_parityAutomaton.comp hf).snd'.snd'.snd'.snd'.fst'

/-- Project `ParityAutomaton.maxPrio` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityAutomaton_maxPrio {f : γ → ParityAutomaton}
    (hf : ComputableInPolyTime f encIn encParityAutomaton) :
    ComputableInPolyTime (fun x ↦ (f x).maxPrio) encIn encNat :=
  (poly_toTuple_parityAutomaton.comp hf).snd'.snd'.snd'.snd'.snd'

/-- Construct `ParityAutomaton` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parityAutomaton_mk {q a i mn mx : γ → ℕ}
    {tr : γ → List Transition}
    (hq : ComputableInPolyTime q encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (htr : ComputableInPolyTime tr encIn (encList encTransition))
    (hmn : ComputableInPolyTime mn encIn encNat)
    (hmx : ComputableInPolyTime mx encIn encNat) :
    ComputableInPolyTime
      (fun x ↦ ParityAutomaton.mk (q x) (a x) (i x) (tr x) (mn x) (mx x))
      encIn encParityAutomaton :=
  (hq.prod (ha.prod (hi.prod (htr.prod (hmn.prod hmx))))).of_enc_eq fun _ ↦ rfl

/-- Project `SimInstance.sim` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_simInstance_sim {f : γ → SimInstance}
    (hf : ComputableInPolyTime f encIn encSimInstance) :
    ComputableInPolyTime (fun x ↦ (f x).sim) encIn encParityAutomaton :=
  ((ComputableInPolyTime.of_eq (encIn := encSimInstance)
    (encOut := encPair encParityAutomaton encParityAutomaton)
    (f := fun s : SimInstance ↦ (s.sim, s.target)) fun _ ↦ rfl).comp hf).fst'

/-- Project `SimInstance.target` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_simInstance_target {f : γ → SimInstance}
    (hf : ComputableInPolyTime f encIn encSimInstance) :
    ComputableInPolyTime (fun x ↦ (f x).target) encIn encParityAutomaton :=
  ((ComputableInPolyTime.of_eq (encIn := encSimInstance)
    (encOut := encPair encParityAutomaton encParityAutomaton)
    (f := fun s : SimInstance ↦ (s.sim, s.target)) fun _ ↦ rfl).comp hf).snd'

/-- Construct `SimInstance` in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_simInstance_mk {a b : γ → ParityAutomaton}
    (ha : ComputableInPolyTime a encIn encParityAutomaton)
    (hb : ComputableInPolyTime b encIn encParityAutomaton) :
    ComputableInPolyTime (fun x ↦ SimInstance.mk (a x) (b x)) encIn encSimInstance :=
  (ha.prod hb).of_enc_eq fun _ ↦ rfl

end PolyTimeEncodings

/-! ### Decision Problem Sets (§2.3, §2.5, §2.7–§2.9, §4.1, §5) -/

/-- The decision problem **Parity game**: given a well-formed parity game `G`, does Eve win `G`? -/
@[expose] def ParityGameWin : Set ParityGame :=
  { G | G.WellFormed ∧ G.EveWins }

/-- The decision problem **2-D parity game** (§2.5): given a well-formed 2-D parity game `G`,
does Eve win `G`? -/
@[expose] def TwoDimParityGameWin : Set TwoDimParityGame :=
  { G | G.WellFormed ∧ G.EveWins }

/-- The disjunctive 2-D parity game decision problem (Remark, §2.5). -/
@[expose] def DisjTwoDimParityGameWin : Set TwoDimParityGame :=
  { G | G.WellFormed ∧ G.EveWinsDisj }

/-- The decision problem **Good 2-D parity game** (§4.1): given a well-formed good 2-D parity
game `G`, does Eve win `G`? -/
@[expose] def GoodTwoDimParityGameWin : Set GoodTwoDimParityGame :=
  { G | G.1.EveWins }

/-- The decision problem **Simulation** (§2.7): given well-formed parity automata `A` and `B`
over the same alphabet, does `A` simulate `B`? -/
@[expose] def Simulation : Set SimInstance :=
  { x | x.sim.WellFormed ∧ x.target.WellFormed ∧
      x.sim.alphabetSize = x.target.alphabetSize ∧ Simulates x.sim x.target }

/-- The decision problem **History-deterministic** (§2.8): given a well-formed parity automaton
`A`, is `A` history-deterministic? -/
@[expose] def HistoryDeterministic : Set ParityAutomaton :=
  { A | A.WellFormed ∧ IsHistoryDeterministic A }

/-- The decision problem **1-token game** (§4.2, Theorem `thm:HD-is-NP-hard`): given a well-formed
parity automaton `A`, does Eve win the 1-token game of `A`? -/
@[expose] def OneTokenGameWin : Set ParityAutomaton :=
  { A | A.WellFormed ∧ EveWinsTokenGame 1 A }

/-- The decision problem **2-token game** (§4.2, Theorem `thm:HD-is-NP-hard`): given a well-formed
parity automaton `A`, does Eve win the 2-token game of `A`? -/
@[expose] def TwoTokenGameWin : Set ParityAutomaton :=
  { A | A.WellFormed ∧ EveWinsTokenGame 2 A }

/-- The decision problem **HD-automaton containment** (§5): given a nondeterministic parity
automaton `A` and a history-deterministic parity automaton `B` over the same alphabet, is
`L(A) ⊆ L(B)`? -/
@[expose] def HDContainment : Set HDContainmentInstance :=
  { x | LanguageSubset x.1.target x.1.sim }

/-- Fixed-parity-index **HD-automaton containment** (§5, Corollary
`cor:fixed-parity-index-inc-in-polytime`): both `A` and `B` have priorities in `[0, d]`. -/
abbrev FixedIndexHDContainmentInstance (d : ℕ) : Type :=
  { x : HDContainmentInstance // x.1.target.maxPrio ≤ d ∧ x.1.sim.maxPrio ≤ d }

/-- Encoding of `FixedIndexHDContainmentInstance d`. -/
@[expose] def encFixedIndexHDContainmentInstance (d : ℕ) :
    FixedIndexHDContainmentInstance d ↪ List Bool :=
  (Function.Embedding.subtype _).trans encHDContainmentInstance

/-- Decision problem for fixed-parity-index HD-automaton containment. -/
@[expose] def FixedIndexHDContainment (d : ℕ) : Set (FixedIndexHDContainmentInstance d) :=
  { x | LanguageSubset x.1.1.target x.1.1.sim }

/-- Membership characterization for `ParityGameWin`. -/
theorem mem_parityGameWin_iff {G : ParityGame} :
    G ∈ ParityGameWin ↔ G.WellFormed ∧ G.EveWins := Iff.rfl

/-- Membership characterization for `TwoDimParityGameWin`. -/
theorem mem_twoDimParityGameWin_iff {G : TwoDimParityGame} :
    G ∈ TwoDimParityGameWin ↔ G.WellFormed ∧ G.EveWins := Iff.rfl

/-- Membership characterization for `DisjTwoDimParityGameWin`. -/
theorem mem_disjTwoDimParityGameWin_iff {G : TwoDimParityGame} :
    G ∈ DisjTwoDimParityGameWin ↔ G.WellFormed ∧ G.EveWinsDisj := Iff.rfl

/-- Membership characterization for `GoodTwoDimParityGameWin`. -/
@[simp] theorem mem_goodTwoDimParityGameWin_iff {G : GoodTwoDimParityGame} :
    G ∈ GoodTwoDimParityGameWin ↔ G.1.EveWins := Iff.rfl

/-- Membership characterization for `Simulation`. -/
theorem mem_simulation_iff {x : SimInstance} :
    x ∈ Simulation ↔
      x.sim.WellFormed ∧ x.target.WellFormed ∧
        x.sim.alphabetSize = x.target.alphabetSize ∧ Simulates x.sim x.target := Iff.rfl

/-- Membership characterization for `HistoryDeterministic`. -/
theorem mem_historyDeterministic_iff {A : ParityAutomaton} :
    A ∈ HistoryDeterministic ↔ A.WellFormed ∧ IsHistoryDeterministic A := Iff.rfl

/-- Membership characterization for `OneTokenGameWin`. -/
theorem mem_oneTokenGameWin_iff {A : ParityAutomaton} :
    A ∈ OneTokenGameWin ↔ A.WellFormed ∧ EveWinsTokenGame 1 A := Iff.rfl

/-- Membership characterization for `TwoTokenGameWin`. -/
theorem mem_twoTokenGameWin_iff {A : ParityAutomaton} :
    A ∈ TwoTokenGameWin ↔ A.WellFormed ∧ EveWinsTokenGame 2 A := Iff.rfl

/-- Membership characterization for `HDContainment`. -/
@[simp] theorem mem_hdContainment_iff {x : HDContainmentInstance} :
    x ∈ HDContainment ↔ LanguageSubset x.1.target x.1.sim := Iff.rfl

/-- Membership characterization for `FixedIndexHDContainment`. -/
@[simp] theorem mem_fixedIndexHDContainment_iff {d : ℕ}
    {x : FixedIndexHDContainmentInstance d} :
    x ∈ FixedIndexHDContainment d ↔ LanguageSubset x.1.1.target x.1.1.sim := Iff.rfl

end Papers.arxiv_2310_13498
