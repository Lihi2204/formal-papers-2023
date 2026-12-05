module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.Basic
public import Papers.arxiv_2309_02749.CFGDefs
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List

/-!
# Effective Finite Automata and Context-Free Grammar Emptiness

Primitive-codable encodings (`FinENFA`, `FinDFA`, `FinCFG`) together with effective, primitive
recursive constructions for subset determinization (`finENFAToDFA`), DFA complementation
(`finDFACompl`, `finDFAComplNonempty`), and CFG non-emptiness (`finCFGNonempty`), shared by the
decidability theorems in Sections 3 and 4 of Victor Mitrana and Mihaela Păun, *"On the Degree of
Extension of Some Models Defining Non-Regular Languages"* (`arXiv:2309.02749`).

## Main definitions

* `Papers.arxiv_2309_02749.FinENFA`, `FinDFA`, `FinCFG`: `Primcodable` finite encodings of
  `εNFA`, `DFA`, and `ContextFreeGrammar`.
* `Papers.arxiv_2309_02749.finENFAToDFA`: effective subset construction `FinENFA → FinDFA`.
* `Papers.arxiv_2309_02749.finDFACompl`, `finDFAComplNonempty`: effective DFA complementation.
* `Papers.arxiv_2309_02749.finCFGNonempty`: effective CFG non-emptiness test.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Finite `εNFA`, `DFA`, and `CFG` encodings (`Primcodable`) -/

/-- Primitive-codable finite `εNFA` over alphabet `Fin numAlpha` and states `Fin numStates`. -/
@[ext] structure FinENFA where
  /-- Number of states. -/
  numStates : ℕ
  /-- Size of the input alphabet. -/
  numAlpha : ℕ
  /-- Start state indices. -/
  starts : List ℕ
  /-- Accepting state indices. -/
  accepts : List ℕ
  /-- `ε`-transition pairs `(p, q)`. -/
  epsEdges : List (ℕ × ℕ)
  /-- Labeled transitions `(p, a, q)`. -/
  charEdges : List (ℕ × ℕ × ℕ)

/-- Primitive-codable finite `DFA` over alphabet `Fin numAlpha` and states `Fin (numStates + 1)`. -/
@[ext] structure FinDFA where
  /-- One less than the number of states (so `Fin (numStates + 1)` is nonempty). -/
  numStates : ℕ
  /-- Size of the input alphabet. -/
  numAlpha : ℕ
  /-- Start state index (taken modulo `numStates + 1`). -/
  start : ℕ
  /-- Accepting state indices. -/
  accepts : List ℕ
  /-- Transition list `(q, a, q')`. -/
  trans : List (ℕ × ℕ × ℕ)

/-- Primitive-codable finite CFG over terminals `Fin numT` and nonterminals `Fin (numNT + 1)`.
Symbols are encoded as `(false, a)` for terminal `a` and `(true, A)` for nonterminal `A`. -/
@[ext] structure FinCFG where
  /-- One less than the number of nonterminals (so `Fin (numNT + 1)` is nonempty). -/
  numNT : ℕ
  /-- Size of the terminal alphabet. -/
  numT : ℕ
  /-- Initial nonterminal index (taken modulo `numNT + 1`). -/
  initial : ℕ
  /-- Rule list `(lhs, rhs)`. -/
  rules : List (ℕ × List (Bool × ℕ))

/-- Equivalence between `FinENFA` and its nested tuple representation. -/
@[expose] def FinENFA.equivTuple :
    FinENFA ≃ ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) where
  toFun E := (E.numStates, E.numAlpha, E.starts, E.accepts, E.epsEdges, E.charEdges)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableFinENFA : Primcodable FinENFA :=
  Primcodable.ofEquiv _ FinENFA.equivTuple

/-- Forward tuple projection of `FinENFA.equivTuple`. -/
theorem FinENFA.equivTuple_apply (E : FinENFA) :
    FinENFA.equivTuple E =
      (E.numStates, E.numAlpha, E.starts, E.accepts, E.epsEdges, E.charEdges) := rfl

/-- Inverse tuple constructor of `FinENFA.equivTuple`. -/
theorem FinENFA.equivTuple_symm_apply
    (t : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) :
    FinENFA.equivTuple.symm t = ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩ := rfl

/-- Equivalence between `FinDFA` and its nested tuple representation. -/
@[expose] def FinDFA.equivTuple :
    FinDFA ≃ ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ) where
  toFun D := (D.numStates, D.numAlpha, D.start, D.accepts, D.trans)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableFinDFA : Primcodable FinDFA :=
  Primcodable.ofEquiv _ FinDFA.equivTuple

/-- Forward tuple projection of `FinDFA.equivTuple`. -/
theorem FinDFA.equivTuple_apply (D : FinDFA) :
    FinDFA.equivTuple D = (D.numStates, D.numAlpha, D.start, D.accepts, D.trans) := rfl

/-- Inverse tuple constructor of `FinDFA.equivTuple`. -/
theorem FinDFA.equivTuple_symm_apply (t : ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ)) :
    FinDFA.equivTuple.symm t = ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩ := rfl

/-- Equivalence between `FinCFG` and its nested tuple representation. -/
@[expose] def FinCFG.equivTuple :
    FinCFG ≃ ℕ × ℕ × ℕ × List (ℕ × List (Bool × ℕ)) where
  toFun G := (G.numNT, G.numT, G.initial, G.rules)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableFinCFG : Primcodable FinCFG :=
  Primcodable.ofEquiv _ FinCFG.equivTuple

/-- Forward tuple projection of `FinCFG.equivTuple`. -/
theorem FinCFG.equivTuple_apply (G : FinCFG) :
    FinCFG.equivTuple G = (G.numNT, G.numT, G.initial, G.rules) := rfl

/-- Inverse tuple constructor of `FinCFG.equivTuple`. -/
theorem FinCFG.equivTuple_symm_apply (t : ℕ × ℕ × ℕ × List (ℕ × List (Bool × ℕ))) :
    FinCFG.equivTuple.symm t = ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ := rfl

/-- Semantic `εNFA` associated with a `FinENFA`. -/
@[expose] def FinENFA.toENFA (E : FinENFA) : εNFA (Fin E.numAlpha) (Fin E.numStates) where
  start := { q | q.val ∈ E.starts }
  accept := { q | q.val ∈ E.accepts }
  step q oa := match oa with
    | none => { q' | (q.val, q'.val) ∈ E.epsEdges }
    | some a => { q' | (q.val, a.val, q'.val) ∈ E.charEdges }

/-- Start states of `E.toENFA`. -/
theorem FinENFA.toENFA_start (E : FinENFA) : E.toENFA.start = { q | q.val ∈ E.starts } := rfl

/-- Accepting states of `E.toENFA`. -/
theorem FinENFA.toENFA_accept (E : FinENFA) : E.toENFA.accept = { q | q.val ∈ E.accepts } := rfl

/-- Epsilon transitions of `E.toENFA`. -/
theorem FinENFA.toENFA_step_none (E : FinENFA) (q : Fin E.numStates) :
    E.toENFA.step q none = { q' | (q.val, q'.val) ∈ E.epsEdges } := rfl

/-- Character transitions of `E.toENFA`. -/
theorem FinENFA.toENFA_step_some (E : FinENFA) (q : Fin E.numStates) (a : Fin E.numAlpha) :
    E.toENFA.step q (some a) = { q' | (q.val, a.val, q'.val) ∈ E.charEdges } := rfl

/-- Membership in epsilon transitions of `E.toENFA`. -/
theorem FinENFA.mem_toENFA_step_none (E : FinENFA) (q q' : Fin E.numStates) :
    q' ∈ E.toENFA.step q none ↔ (q.val, q'.val) ∈ E.epsEdges := Iff.rfl

/-- Membership in character transitions of `E.toENFA`. -/
theorem FinENFA.mem_toENFA_step_some (E : FinENFA) (q q' : Fin E.numStates) (a : Fin E.numAlpha) :
    q' ∈ E.toENFA.step q (some a) ↔ (q.val, a.val, q'.val) ∈ E.charEdges := Iff.rfl

/-- Raw transition lookup for a `FinDFA` transition list, defaulting to `0` if absent. -/
def dfaLookupRaw (numStates : ℕ) (trans : List (ℕ × ℕ × ℕ)) (q a : ℕ) : ℕ :=
  ((trans.filter fun t ↦
      decide (t.1 = q ∧ t.2.1 = a ∧ t.2.2 < numStates + 1)).head?.map (·.2.2)).getD 0

/-- Deterministic transition lookup for `FinDFA`, defaulting to `0` if absent. -/
@[expose] def FinDFA.lookupStep (D : FinDFA) (q a : ℕ) : ℕ :=
  dfaLookupRaw D.numStates D.trans q a

/-- Raw-lookup formula for `FinDFA.lookupStep`. -/
theorem FinDFA.lookupStep_eq (D : FinDFA) (q a : ℕ) :
    D.lookupStep q a = dfaLookupRaw D.numStates D.trans q a := rfl

/-- `FinDFA.lookupStep` always returns a valid state `< D.numStates + 1`. -/
theorem FinDFA.lookupStep_lt (D : FinDFA) (q a : ℕ) : D.lookupStep q a < D.numStates + 1 := by
  unfold FinDFA.lookupStep dfaLookupRaw
  cases h : (D.trans.filter fun t ↦ decide (t.1 = q ∧ t.2.1 = a ∧ t.2.2 < D.numStates + 1)) with
  | nil => simp
  | cons t ts =>
    have hmem : t ∈ D.trans.filter fun t ↦
        decide (t.1 = q ∧ t.2.1 = a ∧ t.2.2 < D.numStates + 1) := by
      rw [h]; exact List.mem_cons_self
    have hf := (List.mem_filter.mp hmem).2
    simp only [decide_eq_true_eq] at hf
    simpa using hf.2.2

/-- Semantic `DFA` associated with a `FinDFA`. -/
@[expose] def FinDFA.toDFA (D : FinDFA) : DFA (Fin D.numAlpha) (Fin (D.numStates + 1)) where
  start := ⟨D.start % (D.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  accept := { q | q.val ∈ D.accepts }
  step q a := ⟨D.lookupStep q.val a.val, D.lookupStep_lt q.val a.val⟩

/-- Initial state of `D.toDFA`. -/
theorem FinDFA.toDFA_start (D : FinDFA) :
    D.toDFA.start = ⟨D.start % (D.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := rfl

/-- Accepting states of `D.toDFA`. -/
theorem FinDFA.toDFA_accept (D : FinDFA) : D.toDFA.accept = { q | q.val ∈ D.accepts } := rfl

/-- Transition function of `D.toDFA`. -/
theorem FinDFA.toDFA_step (D : FinDFA) (q : Fin (D.numStates + 1)) (a : Fin D.numAlpha) :
    D.toDFA.step q a = ⟨D.lookupStep q.val a.val, D.lookupStep_lt q.val a.val⟩ := rfl

/-- Validity check for a raw symbol `(b, x)` in a `FinCFG` with `numT` terminals and `numNT + 1`
nonterminals. -/
@[expose] def FinCFG.validSym (numT numNT : ℕ) (s : Bool × ℕ) : Bool :=
  if s.1 then decide (s.2 < numNT + 1) else decide (s.2 < numT)

/-- Conditional formula for `FinCFG.validSym`. -/
theorem FinCFG.validSym_eq (numT numNT : ℕ) (s : Bool × ℕ) :
    FinCFG.validSym numT numNT s =
      if s.1 then decide (s.2 < numNT + 1) else decide (s.2 < numT) := rfl

/-- Validity check for a raw rule `(lhs, rhs)` in a `FinCFG`. -/
@[expose] def FinCFG.validRule (numT numNT : ℕ) (r : ℕ × List (Bool × ℕ)) : Bool :=
  decide (r.1 < numNT + 1) && r.2.all (FinCFG.validSym numT numNT)

/-- Conjunction formula for `FinCFG.validRule`. -/
theorem FinCFG.validRule_eq (numT numNT : ℕ) (r : ℕ × List (Bool × ℕ)) :
    FinCFG.validRule numT numNT r =
      (decide (r.1 < numNT + 1) && r.2.all (FinCFG.validSym numT numNT)) := rfl

/-- Decode a raw symbol into `Symbol (Fin numT) (Fin (numNT + 1))` when valid. -/
def FinCFG.decodeSym (numT numNT : ℕ) (s : Bool × ℕ) :
    Option (Symbol (Fin numT) (Fin (numNT + 1))) :=
  if s.1 then
    if h : s.2 < numNT + 1 then some (Symbol.nonterminal ⟨s.2, h⟩) else none
  else
    if h : s.2 < numT then some (Symbol.terminal ⟨s.2, h⟩) else none

/-- Decode a raw rule into a `ContextFreeRule (Fin numT) (Fin (numNT + 1))` when valid. -/
def FinCFG.decodeRule (numT numNT : ℕ) (r : ℕ × List (Bool × ℕ)) :
    Option (ContextFreeRule (Fin numT) (Fin (numNT + 1))) :=
  if h : r.1 < numNT + 1 then
    match r.2.mapM (FinCFG.decodeSym numT numNT) with
    | some out => some ⟨⟨r.1, h⟩, out⟩
    | none => none
  else none

/-- Encode a semantic symbol back into `(Bool × ℕ)`. -/
@[expose] def FinCFG.encodeSym {numT numNT : ℕ} :
    Symbol (Fin numT) (Fin (numNT + 1)) → Bool × ℕ
  | .terminal a => (false, a.val)
  | .nonterminal A => (true, A.val)

/-- Encoding of a terminal symbol. -/
theorem FinCFG.encodeSym_terminal {numT numNT : ℕ} (a : Fin numT) :
    FinCFG.encodeSym (numNT := numNT) (.terminal a) = (false, a.val) := rfl

/-- Encoding of a nonterminal symbol. -/
theorem FinCFG.encodeSym_nonterminal {numT numNT : ℕ} (A : Fin (numNT + 1)) :
    FinCFG.encodeSym (numT := numT) (.nonterminal A) = (true, A.val) := rfl

/-- Encode a semantic rule back into `(ℕ × List (Bool × ℕ))`. -/
@[expose] def FinCFG.encodeRule {numT numNT : ℕ}
    (r : ContextFreeRule (Fin numT) (Fin (numNT + 1))) : ℕ × List (Bool × ℕ) :=
  (r.input.val, r.output.map FinCFG.encodeSym)

/-- Pair formula for `FinCFG.encodeRule`. -/
theorem FinCFG.encodeRule_eq {numT numNT : ℕ}
    (r : ContextFreeRule (Fin numT) (Fin (numNT + 1))) :
    FinCFG.encodeRule r = (r.input.val, r.output.map FinCFG.encodeSym) := rfl

private lemma decodeSym_encodeSym {numT numNT : ℕ} (s : Symbol (Fin numT) (Fin (numNT + 1))) :
    FinCFG.decodeSym numT numNT (FinCFG.encodeSym s) = some s := by
  cases s with
  | terminal a => simp [FinCFG.decodeSym, FinCFG.encodeSym, a.isLt]
  | nonterminal A => simp [FinCFG.decodeSym, FinCFG.encodeSym, A.isLt]

private lemma decodeSym_eq_some_iff {numT numNT : ℕ} (p : Bool × ℕ)
    (s : Symbol (Fin numT) (Fin (numNT + 1))) :
    FinCFG.decodeSym numT numNT p = some s ↔ p = FinCFG.encodeSym s := by
  constructor
  · intro h
    cases p with
    | mk b x =>
      cases b with
      | false =>
        simp only [FinCFG.decodeSym, Bool.false_eq_true, ↓reduceIte] at h
        split_ifs at h with hx
        cases h; rfl
      | true =>
        simp only [FinCFG.decodeSym, ↓reduceIte] at h
        split_ifs at h with hx
        cases h; rfl
  · rintro rfl; exact decodeSym_encodeSym s

private lemma mapM_decodeSym_eq_some_iff {numT numNT : ℕ} (l : List (Bool × ℕ))
    (out : List (Symbol (Fin numT) (Fin (numNT + 1)))) :
    l.mapM (FinCFG.decodeSym numT numNT) = some out ↔ l = out.map FinCFG.encodeSym := by
  induction l generalizing out with
  | nil => cases out <;> simp
  | cons p ps ih =>
    rw [List.mapM_cons]
    cases hp : FinCFG.decodeSym numT numNT p with
    | none =>
      dsimp only [bind, Option.bind]
      simp only [reduceCtorEq, false_iff]
      intro h
      cases out with
      | nil => simp at h
      | cons s os =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [h.1, decodeSym_encodeSym] at hp; cases hp
    | some s =>
      dsimp only [bind, Option.bind]
      cases hps : ps.mapM (FinCFG.decodeSym numT numNT) with
      | none =>
        dsimp only [Option.bind]
        simp only [reduceCtorEq, false_iff]
        intro h
        cases out with
        | nil => simp at h
        | cons s' os =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [(ih os).mpr h.2] at hps; cases hps
      | some os =>
        dsimp only [Option.bind]
        simp only [pure, Option.some.injEq]
        have hp' := (decodeSym_eq_some_iff p s).mp hp
        have hps' := (ih os).mp hps
        constructor
        · rintro rfl; simp [hp', hps']
        · intro h
          cases out with
          | nil => simp at h
          | cons s' os' =>
            simp only [List.map_cons, List.cons.injEq] at h
            have hs : s = s' := by
              have := (decodeSym_eq_some_iff p s').mpr h.1
              rw [hp] at this; exact Option.some.inj this
            have hos : os = os' := by
              have := (ih os').mpr h.2
              rw [hps] at this; exact Option.some.inj this
            rw [hs, hos]

/-- Rule finset of `FinCFG.toCFG G`. -/
def FinCFG.ruleFinset (G : FinCFG) :
    Finset (ContextFreeRule (Fin G.numT) (Fin (G.numNT + 1))) :=
  (G.rules.filterMap (FinCFG.decodeRule G.numT G.numNT)).toFinset

/-- Semantic `ContextFreeGrammar` associated with a `FinCFG`. -/
@[expose] def FinCFG.toCFG (G : FinCFG) : ContextFreeGrammar (Fin G.numT) where
  NT := Fin (G.numNT + 1)
  initial := ⟨G.initial % (G.numNT + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  rules := G.ruleFinset

/-- Initial nonterminal of `G.toCFG`. -/
theorem FinCFG.toCFG_initial (G : FinCFG) :
    G.toCFG.initial = ⟨G.initial % (G.numNT + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := rfl

/-- Encoding of a nonterminal symbol of `G.toCFG`. -/
theorem FinCFG.encodeSym_nonterminal_toCFG (G : FinCFG) (A : G.toCFG.NT) :
    FinCFG.encodeSym (numT := G.numT) (numNT := G.numNT) (.nonterminal A) = (true, A.val) := rfl

/-- Pair formula for `FinCFG.encodeRule` on a rule of `G.toCFG`. -/
theorem FinCFG.encodeRule_toCFG (G : FinCFG)
    (r : ContextFreeRule (Fin G.numT) G.toCFG.NT) :
    FinCFG.encodeRule (numT := G.numT) (numNT := G.numNT) r =
      (r.input.val, r.output.map (FinCFG.encodeSym (numT := G.numT) (numNT := G.numNT))) := rfl

/-- Characterization of rules in `G.toCFG`. -/
theorem FinCFG.mem_toCFG_rules_iff (G : FinCFG)
    (r : ContextFreeRule (Fin G.numT) (Fin (G.numNT + 1))) :
    r ∈ G.toCFG.rules ↔ FinCFG.encodeRule r ∈ G.rules := by
  change r ∈ G.ruleFinset ↔ _
  unfold FinCFG.ruleFinset
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨lhs, rhs⟩, hmem, hdec⟩
    unfold FinCFG.decodeRule at hdec
    dsimp only at hdec
    split_ifs at hdec with hlhs
    cases hm : rhs.mapM (FinCFG.decodeSym G.numT G.numNT) with
    | none => rw [hm] at hdec; cases hdec
    | some out =>
      rw [hm] at hdec; simp only [Option.some.injEq] at hdec
      have hrhs := (mapM_decodeSym_eq_some_iff rhs out).mp hm
      subst hdec; simpa [FinCFG.encodeRule, hrhs] using hmem
  · intro hmem
    refine ⟨FinCFG.encodeRule r, hmem, ?_⟩
    unfold FinCFG.decodeRule FinCFG.encodeRule
    dsimp only
    simp only [r.input.isLt, ↓reduceDIte, (mapM_decodeSym_eq_some_iff _ r.output).mpr rfl]

/-- Characterization of `FinCFG.validRule`: true iff the raw rule encodes a semantic rule. -/
theorem FinCFG.validRule_iff_exists_decode {numT numNT : ℕ} (r : ℕ × List (Bool × ℕ)) :
    FinCFG.validRule numT numNT r = true ↔
      ∃ r' : ContextFreeRule (Fin numT) (Fin (numNT + 1)), r = FinCFG.encodeRule r' := by
  have hsym_iff : ∀ p : Bool × ℕ,
      FinCFG.validSym numT numNT p = true ↔ (FinCFG.decodeSym numT numNT p).isSome := by
    rintro ⟨b, x⟩; cases b <;> simp [FinCFG.validSym, FinCFG.decodeSym]
  constructor
  · intro h
    simp only [FinCFG.validRule, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    have hlist : ∀ l : List (Bool × ℕ), (∀ p ∈ l, FinCFG.validSym numT numNT p = true) →
        ∃ out : List (Symbol (Fin numT) (Fin (numNT + 1))), l = out.map FinCFG.encodeSym := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons p ps ih =>
        have hp := (hsym_iff p).mp (hl p List.mem_cons_self)
        rcases Option.isSome_iff_exists.mp hp with ⟨s, hs⟩
        rcases ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) with ⟨os, hos⟩
        exact ⟨s :: os, by rw [List.map_cons, (decodeSym_eq_some_iff p s).mp hs, hos]⟩
    rcases hlist r.2 h.2 with ⟨out, hout⟩
    refine ⟨⟨⟨r.1, h.1⟩, out⟩, ?_⟩
    exact Prod.ext rfl hout
  · rintro ⟨r', rfl⟩
    simp only [FinCFG.validRule, FinCFG.encodeRule, Bool.and_eq_true, List.all_eq_true,
      List.mem_map]
    refine ⟨decide_eq_true r'.input.isLt, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    cases s with
    | terminal a => simp [FinCFG.validSym, FinCFG.encodeSym, a.isLt]
    | nonterminal A => simp [FinCFG.validSym, FinCFG.encodeSym, A.isLt]

/-! ### Reusable `Primrec` helpers on raw `ℕ` / `List` tuples -/

/-- Natural-number list membership is primitive recursive. -/
theorem primrecRel_mem_nat : PrimrecRel (fun (x : ℕ) (L : List ℕ) ↦ x ∈ L) :=
  ((PrimrecRel.exists_mem_list
    (PrimrecRel.comp Primrec.eq Primrec.fst Primrec.snd)).comp
      Primrec.snd Primrec.fst).of_eq fun ⟨x, L⟩ ↦ by simp

/-- `dfaLookupRaw` is primitive recursive. -/
theorem primrec_dfaLookupRaw :
    Primrec (fun p : (ℕ × List (ℕ × ℕ × ℕ)) × ℕ × ℕ ↦
      dfaLookupRaw p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hrel : PrimrecRel (fun (t : ℕ × ℕ × ℕ) (p : (ℕ × List (ℕ × ℕ × ℕ)) × ℕ × ℕ) ↦
      t.1 = p.2.1 ∧ t.2.1 = p.2.2 ∧ t.2.2 < p.1.1 + 1) :=
    (PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).and
    ((PrimrecRel.comp Primrec.eq (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).and
     (PrimrecRel.comp Primrec.nat_lt (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))))
  have hfilt := (PrimrecRel.listFilter hrel).comp (Primrec.snd.comp Primrec.fst) Primrec.id
  have hhd : Primrec (List.head? : List (ℕ × ℕ × ℕ) → Option (ℕ × ℕ × ℕ)) :=
    (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0)).of_eq fun l ↦ by cases l <;> rfl
  exact Primrec.option_getD.comp
    ((Primrec.option_map₁ (Primrec.snd.comp Primrec.snd)).comp (hhd.comp hfilt)) (Primrec.const 0)

/-! ### Bitmask encoding helper and subset construction `finENFAToDFA` -/

private def maskOfList (n : ℕ) (L : List ℕ) : ℕ :=
  Finset.equivBitIndices.symm (L.filter fun q ↦ decide (q < n)).toFinset

private lemma maskOfList_lt (n : ℕ) (L : List ℕ) : maskOfList n L < 2 ^ n := by
  unfold maskOfList
  set m := Finset.equivBitIndices.symm (L.filter fun q ↦ decide (q < n)).toFinset
  have hsub : Finset.equivBitIndices m ⊆ Finset.range n := by
    intro q hq
    rw [Equiv.apply_symm_apply, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hq
    exact Finset.mem_range.mpr hq.2
  have hsum : m = ∑ q ∈ Finset.equivBitIndices m, 2 ^ q := by
    conv_lhs => rw [← Finset.equivBitIndices.symm_apply_apply m]
    rw [Finset.equivBitIndices_symm_apply]
  rw [hsum]
  have hle : ∑ q ∈ Finset.equivBitIndices m, 2 ^ q ≤ ∑ q ∈ Finset.range n, 2 ^ q :=
    Finset.sum_le_sum_of_subset hsub
  have hgeom : ∀ k : ℕ, ∑ q ∈ Finset.range k, 2 ^ q + 1 = 2 ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have hg := hgeom n
  omega

private lemma testBit_maskOfList (n : ℕ) (L : List ℕ) (q : ℕ) :
    (maskOfList n L).testBit q = true ↔ q < n ∧ q ∈ L := by
  unfold maskOfList
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, ← Finset.equivBitIndices_apply,
    Equiv.apply_symm_apply, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_comm]

private lemma primrec_maskOfList : Primrec₂ maskOfList := by
  have hrel : PrimrecRel (fun (q : ℕ) (p : ℕ × List ℕ) ↦ q < p.1) :=
    PrimrecRel.comp Primrec.nat_lt Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hfilt : Primrec (fun p : ℕ × List ℕ ↦ p.2.filter fun q ↦ decide (q < p.1)) :=
    (PrimrecRel.listFilter hrel).comp Primrec.snd Primrec.id
  exact (Primrec.equivBitIndices_symm_toFinset.comp hfilt).to₂

private def enfaEpsValidRaw (numStates : ℕ) (epsEdges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  epsEdges.filter fun e ↦ decide (e.1 < numStates ∧ e.2 < numStates)

private def enfaStepMaskRaw (numStates : ℕ) (epsEdges : List (ℕ × ℕ))
    (charEdges : List (ℕ × ℕ × ℕ)) (m a : ℕ) : ℕ :=
  let next := (charEdges.filter fun e ↦
    decide (e.1 < numStates ∧ m.testBit e.1 = true ∧ e.2.1 = a ∧ e.2.2 < numStates)).map
      (fun e ↦ e.2.2)
  maskOfList numStates (listReachable (enfaEpsValidRaw numStates epsEdges) next numStates)

/-- Start state bitmask for `finENFAToDFA E`. -/
def finENFAToDFAStart (E : FinENFA) : ℕ :=
  maskOfList E.numStates
    (listReachable (enfaEpsValidRaw E.numStates E.epsEdges)
      (E.starts.filter fun q ↦ decide (q < E.numStates)) E.numStates)

/-- Accepting state bitmasks for `finENFAToDFA E`. -/
def finENFAToDFAAccepts (E : FinENFA) : List ℕ :=
  (List.range (2 ^ E.numStates)).filter fun m ↦
    E.accepts.any fun q ↦ decide (q < E.numStates ∧ m.testBit q = true)

/-- Transition list for `finENFAToDFA E`. -/
def finENFAToDFATrans (E : FinENFA) : List (ℕ × ℕ × ℕ) :=
  (List.range (2 ^ E.numStates)).flatMap fun m ↦
    (List.range E.numAlpha).map fun a ↦
      (m, a, enfaStepMaskRaw E.numStates E.epsEdges E.charEdges m a)

/-- Effective subset construction converting a `FinENFA` into an equivalent `FinDFA`. -/
abbrev finENFAToDFA (E : FinENFA) : FinDFA where
  numStates := 2 ^ E.numStates
  numAlpha := E.numAlpha
  start := finENFAToDFAStart E
  accepts := finENFAToDFAAccepts E
  trans := finENFAToDFATrans E

private lemma finENFAToDFA_lookupStep (E : FinENFA) {m a : ℕ}
    (hm : m < 2 ^ E.numStates) (ha : a < E.numAlpha) :
    (finENFAToDFA E).lookupStep m a = enfaStepMaskRaw E.numStates E.epsEdges E.charEdges m a := by
  unfold FinDFA.lookupStep dfaLookupRaw
  have hlt : enfaStepMaskRaw E.numStates E.epsEdges E.charEdges m a < 2 ^ E.numStates + 1 :=
    Nat.lt_succ_of_lt (maskOfList_lt E.numStates _)
  have hmem : (m, a, enfaStepMaskRaw E.numStates E.epsEdges E.charEdges m a) ∈
      (finENFAToDFATrans E).filter fun t ↦
        decide (t.1 = m ∧ t.2.1 = a ∧ t.2.2 < 2 ^ E.numStates + 1) := by
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true ⟨rfl, rfl, hlt⟩⟩
    simp only [finENFAToDFATrans, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨m, hm, a, ha, rfl⟩
  cases h : ((finENFAToDFATrans E).filter fun t ↦
      decide (t.1 = m ∧ t.2.1 = a ∧ t.2.2 < 2 ^ E.numStates + 1)) with
  | nil => rw [h] at hmem; cases hmem
  | cons t ts =>
    have ht : t ∈ (finENFAToDFATrans E).filter fun t ↦
        decide (t.1 = m ∧ t.2.1 = a ∧ t.2.2 < 2 ^ E.numStates + 1) := by
      rw [h]; exact List.mem_cons_self
    rw [List.mem_filter, decide_eq_true_eq] at ht
    simp only [finENFAToDFATrans, List.mem_flatMap, List.mem_range, List.mem_map] at ht
    rcases ht with ⟨⟨m', _, a', _, rfl⟩, h1, h2, _⟩
    dsimp only at h1 h2; subst h1; subst h2; rfl

private lemma mem_enfaEpsValidRaw_iff (E : FinENFA) (u v : ℕ) :
    (u, v) ∈ enfaEpsValidRaw E.numStates E.epsEdges ↔
      ∃ (hu : u < E.numStates) (hv : v < E.numStates),
        ⟨v, hv⟩ ∈ E.toENFA.step ⟨u, hu⟩ none := by
  simp only [enfaEpsValidRaw, List.mem_filter, decide_eq_true_eq, FinENFA.toENFA]
  constructor
  · rintro ⟨hmem, hu, hv⟩; exact ⟨hu, hv, hmem⟩
  · rintro ⟨hu, hv, hmem⟩; exact ⟨hmem, hu, hv⟩

private lemma enfa_eps_path_iff (E : FinENFA) (p q : Fin E.numStates) :
    Relation.ReflTransGen (fun u v ↦ (u, v) ∈ enfaEpsValidRaw E.numStates E.epsEdges) p.val q.val ↔
      ∃ xs : List (Option (Fin E.numAlpha)), xs.reduceOption = [] ∧ E.toENFA.IsPath p q xs := by
  constructor
  · intro h
    have hlift : ∀ v,
        Relation.ReflTransGen (fun x y ↦ (x, y) ∈ enfaEpsValidRaw E.numStates E.epsEdges) p.val v →
        ∀ hv : v < E.numStates, ∃ xs : List (Option (Fin E.numAlpha)),
          xs.reduceOption = [] ∧ E.toENFA.IsPath p ⟨v, hv⟩ xs := by
      intro v hv_rt
      induction hv_rt with
      | refl => intro _; exact ⟨[], rfl, .nil _⟩
      | @tail b c _ hbc ih =>
        intro hc
        rcases (mem_enfaEpsValidRaw_iff E b c).mp hbc with ⟨hb, _, hstep⟩
        rcases ih hb with ⟨xs, hred, hp⟩
        refine ⟨xs ++ [none], by simp [List.reduceOption_append, hred], ?_⟩
        rw [εNFA.isPath_append]
        exact ⟨⟨b, hb⟩, hp, (εNFA.isPath_singleton ..).mpr hstep⟩
    exact hlift q.val h q.isLt
  · rintro ⟨xs, hred, hp⟩
    induction hp with
    | nil _ => exact Relation.ReflTransGen.refl
    | cons s₂ s₁ s₃ oa rest hstep hrest ih =>
      cases oa with
      | some a => simp [List.reduceOption_cons_of_some] at hred
      | none =>
        rw [List.reduceOption_cons_of_none] at hred
        have hedge : (s₁.val, s₂.val) ∈ enfaEpsValidRaw E.numStates E.epsEdges :=
          (mem_enfaEpsValidRaw_iff E s₁.val s₂.val).mpr ⟨s₁.isLt, s₂.isLt, hstep⟩
        exact Relation.ReflTransGen.head hedge (ih hred)

/-- `finENFAToDFA E` accepts the exact same language as `E.toENFA`. -/
theorem finENFAToDFA_accepts (E : FinENFA) :
    (finENFAToDFA E).toDFA.accepts = E.toENFA.accepts := by
  have heps_bd : ∀ e ∈ enfaEpsValidRaw E.numStates E.epsEdges,
      e.1 < E.numStates ∧ e.2 < E.numStates := by
    intro e he; simp only [enfaEpsValidRaw, List.mem_filter, decide_eq_true_eq] at he; exact he.2
  have hsplit_path : ∀ (ys : List (Option (Fin E.numAlpha))) (p₁ p₂ : Fin E.numStates)
      (u : List (Fin E.numAlpha)) (a : Fin E.numAlpha),
      ys.reduceOption = u ++ [a] → E.toENFA.IsPath p₁ p₂ ys →
      ∃ (s₁ s₂ : Fin E.numStates) (ys₁ ys₂ : List (Option (Fin E.numAlpha))),
        ys₁.reduceOption = u ∧ ys₂.reduceOption = [] ∧
        E.toENFA.IsPath p₁ s₁ ys₁ ∧ s₂ ∈ E.toENFA.step s₁ (some a) ∧
        E.toENFA.IsPath s₂ p₂ ys₂ := by
    intro ys
    induction ys with
    | nil => intro _ _ _ _ h; simp at h
    | cons o rest ihy =>
      intro p₁ p₂ u a hred_y hpy
      cases hpy with
      | cons p' _ _ _ _ hstep hrest =>
        cases o with
        | none =>
          rw [List.reduceOption_cons_of_none] at hred_y
          rcases ihy p' p₂ u a hred_y hrest with ⟨s₁, s₂, ys₁, ys₂, hr₁, hr₂, h1, hst, h2⟩
          exact ⟨s₁, s₂, none :: ys₁, ys₂, by simpa, hr₂, .cons p' _ _ _ _ hstep h1, hst, h2⟩
        | some b =>
          rw [List.reduceOption_cons_of_some] at hred_y
          cases u with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hred_y
            rcases hred_y with ⟨rfl, hnil⟩
            exact ⟨p₁, p', [], rest, rfl, hnil, .nil _, hstep, hrest⟩
          | cons c u' =>
            simp only [List.cons_append, List.cons.injEq] at hred_y
            rcases hred_y with ⟨rfl, hrest_red⟩
            rcases ihy p' p₂ u' a hrest_red hrest with ⟨s₁, s₂, ys₁, ys₂, hr₁, hr₂, h1, hst, h2⟩
            exact ⟨s₁, s₂, some b :: ys₁, ys₂, by simp [hr₁], hr₂,
              .cons p' _ _ _ _ hstep h1, hst, h2⟩
  have hinv : ∀ w : List (Fin E.numAlpha),
      ((finENFAToDFA E).toDFA.eval w).val < 2 ^ E.numStates ∧
      ∀ q : Fin E.numStates,
        ((finENFAToDFA E).toDFA.eval w).val.testBit q.val = true ↔
          ∃ q₀ ∈ E.toENFA.start, ∃ xs : List (Option (Fin E.numAlpha)),
            xs.reduceOption = w ∧ E.toENFA.IsPath q₀ q xs := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      have hstart_lt : finENFAToDFAStart E < 2 ^ E.numStates := maskOfList_lt E.numStates _
      have heval : ((finENFAToDFA E).toDFA.eval []).val = finENFAToDFAStart E := by
        change finENFAToDFAStart E % (2 ^ E.numStates + 1) = finENFAToDFAStart E
        exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hstart_lt)
      rw [heval]
      refine ⟨hstart_lt, fun q ↦ ?_⟩
      simp only [finENFAToDFAStart, testBit_maskOfList]
      constructor
      · rintro ⟨_, hreach⟩
        rcases mem_listReachable_imp_reflTransGen _ _ _ _ hreach with ⟨s, hs, hrt⟩
        rw [List.mem_filter, decide_eq_true_eq] at hs
        rcases (enfa_eps_path_iff E ⟨s, hs.2⟩ q).mp hrt with ⟨xs, hred, hp⟩
        exact ⟨⟨s, hs.2⟩, hs.1, xs, hred, hp⟩
      · rintro ⟨q₀, hq₀, xs, hred, hp⟩
        refine ⟨q.isLt, mem_listReachable_bound (enfaEpsValidRaw E.numStates E.epsEdges) _
          E.numStates
          (fun s hs ↦ by simp only [List.mem_filter, decide_eq_true_eq] at hs; exact hs.2)
          heps_bd (List.mem_filter.mpr ⟨hq₀, decide_eq_true q₀.isLt⟩)
          ((enfa_eps_path_iff E q₀ q).mpr ⟨xs, hred, hp⟩)⟩
    | append_singleton u a ih =>
      rcases ih with ⟨hu_lt, hu_iff⟩
      set m := ((finENFAToDFA E).toDFA.eval u).val
      have heval : ((finENFAToDFA E).toDFA.eval (u ++ [a])).val =
          enfaStepMaskRaw E.numStates E.epsEdges E.charEdges m a.val := by
        rw [DFA.eval_append_singleton]
        change (finENFAToDFA E).lookupStep m a.val = _
        exact finENFAToDFA_lookupStep E hu_lt a.isLt
      rw [heval]
      refine ⟨maskOfList_lt E.numStates _, fun q ↦ ?_⟩
      simp only [enfaStepMaskRaw, testBit_maskOfList]
      constructor
      · rintro ⟨_, hreach⟩
        rcases mem_listReachable_imp_reflTransGen _ _ _ _ hreach with ⟨s, hs, hrt⟩
        rw [List.mem_map] at hs
        rcases hs with ⟨⟨p, b, s'⟩, hflt, rfl⟩
        rw [List.mem_filter, decide_eq_true_eq] at hflt
        rcases hflt with ⟨hchar, hp_lt, hbit, hba, hs_lt⟩
        rcases (hu_iff ⟨p, hp_lt⟩).mp hbit with ⟨q₀, hq₀, xs₁, hred₁, hp₁⟩
        rcases (enfa_eps_path_iff E ⟨s', hs_lt⟩ q).mp hrt with ⟨xs₂, hred₂, hp₂⟩
        refine ⟨q₀, hq₀, xs₁ ++ [some a] ++ xs₂, ?_, ?_⟩
        · simp [List.reduceOption_append, hred₁, hred₂]
        · rw [εNFA.isPath_append]
          refine ⟨⟨s', hs_lt⟩, ?_, hp₂⟩
          rw [εNFA.isPath_append]
          refine ⟨⟨p, hp_lt⟩, hp₁, (εNFA.isPath_singleton ..).mpr ?_⟩
          simpa [FinENFA.toENFA, ← hba] using hchar
      · rintro ⟨q₀, hq₀, xs, hred, hp⟩
        rcases hsplit_path xs q₀ q u a hred hp with
          ⟨s₁, s₂, xs₁, xs₂, hred₁, hred₂, hp₁, hstep, hp₂⟩
        have hs1_bit : m.testBit s₁.val = true := (hu_iff s₁).mpr ⟨q₀, hq₀, xs₁, hred₁, hp₁⟩
        have hs2_mem : s₂.val ∈ (E.charEdges.filter fun e ↦
            decide (e.1 < E.numStates ∧ m.testBit e.1 = true ∧ e.2.1 = a.val ∧
              e.2.2 < E.numStates)).map (fun e ↦ e.2.2) := by
          rw [List.mem_map]
          exact ⟨(s₁.val, a.val, s₂.val),
            List.mem_filter.mpr ⟨hstep, decide_eq_true ⟨s₁.isLt, hs1_bit, rfl, s₂.isLt⟩⟩, rfl⟩
        refine ⟨q.isLt, mem_listReachable_bound (enfaEpsValidRaw E.numStates E.epsEdges) _
          E.numStates
          (fun x hx ↦ by
            rw [List.mem_map] at hx
            rcases hx with ⟨e, he, rfl⟩
            rw [List.mem_filter, decide_eq_true_eq] at he; exact he.2.2.2.2)
          heps_bd hs2_mem ((enfa_eps_path_iff E s₂ q).mpr ⟨xs₂, hred₂, hp₂⟩)⟩
  ext w
  rw [DFA.mem_accepts, εNFA.mem_accepts_iff_exists_path]
  rcases hinv w with ⟨hw_lt, hw_iff⟩
  change ((finENFAToDFA E).toDFA.eval w).val ∈ finENFAToDFAAccepts E ↔ _
  simp only [finENFAToDFAAccepts, List.mem_filter, List.mem_range, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, q, hq_acc, hq_lt, hbit⟩
    rcases (hw_iff ⟨q, hq_lt⟩).mp hbit with ⟨q₀, hq₀, xs, hred, hp⟩
    exact ⟨q₀, ⟨q, hq_lt⟩, xs, hq₀, hq_acc, hred, hp⟩
  · rintro ⟨q₀, q, xs, hq₀, hq_acc, hred, hp⟩
    exact ⟨hw_lt, q.val, hq_acc, q.isLt, (hw_iff q).mpr ⟨q₀, hq₀, xs, hred, hp⟩⟩

private abbrev RawENFA := ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)
private abbrev RawDFA := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ)

private lemma primrec_enfaEpsValidRaw : Primrec₂ enfaEpsValidRaw := by
  have hrel : PrimrecRel (fun (e : ℕ × ℕ) (n : ℕ) ↦ e.1 < n ∧ e.2 < n) :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.fst.comp Primrec.fst) Primrec.snd).and
      (PrimrecRel.comp Primrec.nat_lt (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact ((PrimrecRel.listFilter hrel).comp Primrec.snd Primrec.fst).to₂

private lemma primrec_enfaStepMaskRaw :
    Primrec (fun p : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦
      enfaStepMaskRaw p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) := by
  have hn : Primrec (fun p : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have heps : Primrec (fun p : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ p.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hch : Primrec (fun p : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ p.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hm : Primrec (fun p : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have ha : Primrec (fun p : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ ↦ p.2) :=
    Primrec.snd
  have hrel : PrimrecRel
      (fun (e : ℕ × ℕ × ℕ) (p : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ) ↦
        e.1 < p.1.1.1 ∧ p.1.2.testBit e.1 = true ∧ e.2.1 = p.2 ∧ e.2.2 < p.1.1.1) :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.fst.comp Primrec.fst) (hn.comp Primrec.snd)).and
    ((Primrec.eq.comp (Primrec.nat_testBit.comp (hm.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst)) (Primrec.const true)).and
    ((PrimrecRel.comp Primrec.eq (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (ha.comp Primrec.snd)).and
     (PrimrecRel.comp Primrec.nat_lt (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (hn.comp Primrec.snd))))
  have hnext := Primrec.list_map ((PrimrecRel.listFilter hrel).comp hch Primrec.id)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).to₂
  exact primrec_maskOfList.comp hn
    (primrec_listReachable.comp (((primrec_enfaEpsValidRaw.comp hn heps).pair hnext).pair hn))

/-- `finENFAToDFA` is primitive recursive. -/
theorem primrec_finENFAToDFA : Primrec finENFAToDFA := by
  have hraw : Primrec (fun t : RawENFA ↦
      FinDFA.equivTuple (finENFAToDFA (FinENFA.equivTuple.symm t))) := by
    have hn : Primrec (fun t : RawENFA ↦ t.1) := Primrec.fst
    have ha : Primrec (fun t : RawENFA ↦ t.2.1) := Primrec.fst.comp Primrec.snd
    have hst : Primrec (fun t : RawENFA ↦ t.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hacc : Primrec (fun t : RawENFA ↦ t.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have heps : Primrec (fun t : RawENFA ↦ t.2.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hch : Primrec (fun t : RawENFA ↦ t.2.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hpow : Primrec (fun t : RawENFA ↦ 2 ^ t.1) := Primrec.nat_pow.comp (Primrec.const 2) hn
    have hstFilt := (PrimrecRel.listFilter
      (PrimrecRel.comp Primrec.nat_lt Primrec.fst Primrec.snd)).comp hst hn
    have hstart := primrec_maskOfList.comp hn
      (primrec_listReachable.comp (((primrec_enfaEpsValidRaw.comp hn heps).pair hstFilt).pair hn))
    have haccList : Primrec (fun t : RawENFA ↦
        (List.range (2 ^ t.1)).filter fun m ↦
          t.2.2.2.1.any fun q ↦ decide (q < t.1 ∧ m.testBit q = true)) := by
      have hrel : PrimrecRel (fun (q : ℕ) (p : (ℕ × List ℕ) × ℕ) ↦
          q < p.1.1 ∧ p.2.testBit q = true) :=
        (PrimrecRel.comp Primrec.nat_lt Primrec.fst
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).and
          (Primrec.eq.comp (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
            (Primrec.const true))
      have hex : PrimrecRel (fun (m : ℕ) (p : ℕ × List ℕ) ↦
          ∃ q ∈ p.2, q < p.1 ∧ m.testBit q = true) :=
        (PrimrecRel.exists_mem_list hrel).comp (Primrec.snd.comp Primrec.snd)
          (Primrec.snd.pair Primrec.fst)
      refine ((PrimrecRel.listFilter hex).comp
        (Primrec.list_range.comp hpow) (hn.pair hacc)).of_eq ?_
      intro t; congr 1; funext m
      by_cases h : ∃ q ∈ t.2.2.2.1, q < t.1 ∧ m.testBit q = true
      · rw [decide_eq_true h, eq_comm, List.any_eq_true]
        rcases h with ⟨q, hq, hlt, hb⟩; exact ⟨q, hq, decide_eq_true ⟨hlt, hb⟩⟩
      · rw [decide_eq_false h, eq_comm, Bool.eq_false_iff]
        intro h'; rw [List.any_eq_true] at h'
        rcases h' with ⟨q, hq, hq'⟩; rw [decide_eq_true_eq] at hq'; exact h ⟨q, hq, hq'⟩
    have htrans : Primrec (fun t : RawENFA ↦
        (List.range (2 ^ t.1)).flatMap fun m ↦
          (List.range t.2.1).map fun a ↦
            (m, a, enfaStepMaskRaw t.1 t.2.2.2.2.1 t.2.2.2.2.2 m a)) := by
      have hctx : Primrec (fun t : RawENFA ↦ (t.1, t.2.2.2.2.1, t.2.2.2.2.2)) :=
        hn.pair (heps.pair hch)
      have hinner : Primrec₂ (fun (p : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ) (a : ℕ) ↦
          (p.2, a, enfaStepMaskRaw p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2 a)) :=
        ((Primrec.snd.comp Primrec.fst).pair
          (Primrec.snd.pair (primrec_enfaStepMaskRaw.comp
            (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
              (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))).to₂
      have hrow : Primrec₂ (fun (c : (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) × ℕ) (m : ℕ) ↦
          (List.range c.2).map fun a ↦ (m, a, enfaStepMaskRaw c.1.1 c.1.2.1 c.1.2.2 m a)) :=
        (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) hinner).to₂
      exact Primrec.list_flatMap (Primrec.list_range.comp hpow)
        (hrow.comp ((hctx.pair ha).comp Primrec.fst) Primrec.snd).to₂
    exact hpow.pair (ha.pair (hstart.pair (haccList.pair htrans)))
  exact ((Primrec.of_equiv_symm (e := FinDFA.equivTuple)).comp
    (hraw.comp (Primrec.of_equiv (e := FinENFA.equivTuple)))).of_eq fun E ↦ by
      simp [FinENFA.equivTuple, FinDFA.equivTuple]

/-! ### Effective DFA complementation (`finDFACompl`, `finDFAComplNonempty`) -/

/-- Accepting states of `finDFACompl D`. -/
def finDFAComplAccepts (D : FinDFA) : List ℕ :=
  (List.range (D.numStates + 1)).filter fun q ↦ decide (q ∉ D.accepts)

/-- Effective complement of a `FinDFA` (`D.toDFA.acceptsᶜ`). -/
abbrev finDFACompl (D : FinDFA) : FinDFA where
  numStates := D.numStates
  numAlpha := D.numAlpha
  start := D.start
  accepts := finDFAComplAccepts D
  trans := D.trans

/-- `finDFACompl D` accepts the complement language `D.toDFA.acceptsᶜ`. -/
theorem finDFACompl_accepts (D : FinDFA) :
    (finDFACompl D).toDFA.accepts = D.toDFA.acceptsᶜ := by
  ext w
  rw [DFA.mem_accepts]
  change _ ↔ w ∉ D.toDFA.accepts
  rw [DFA.mem_accepts]
  have heval : (finDFACompl D).toDFA.eval w = D.toDFA.eval w := by
    have haux : ∀ q, (finDFACompl D).toDFA.evalFrom q w = D.toDFA.evalFrom q w := by
      induction w with
      | nil => intro q; rfl
      | cons a ws ih =>
        intro q; rw [DFA.evalFrom_cons, DFA.evalFrom_cons]; exact ih _
    exact haux _
  rw [heval]
  change (D.toDFA.eval w).val ∈ finDFAComplAccepts D ↔ (D.toDFA.eval w).val ∉ D.accepts
  simp [finDFAComplAccepts, (D.toDFA.eval w).isLt]

/-- `finDFACompl` is primitive recursive. -/
theorem primrec_finDFACompl : Primrec finDFACompl := by
  have hraw : Primrec (fun t : RawDFA ↦
      FinDFA.equivTuple (finDFACompl (FinDFA.equivTuple.symm t))) := by
    have hn : Primrec (fun t : RawDFA ↦ t.1) := Primrec.fst
    have ha : Primrec (fun t : RawDFA ↦ t.2.1) := Primrec.fst.comp Primrec.snd
    have hst : Primrec (fun t : RawDFA ↦ t.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hacc : Primrec (fun t : RawDFA ↦ t.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have htr : Primrec (fun t : RawDFA ↦ t.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hnewacc := (PrimrecRel.listFilter (primrecRel_mem_nat.not)).comp
      (Primrec.list_range.comp (Primrec.succ.comp hn)) hacc
    exact hn.pair (ha.pair (hst.pair (hnewacc.pair htr)))
  exact ((Primrec.of_equiv_symm (e := FinDFA.equivTuple)).comp
    (hraw.comp (Primrec.of_equiv (e := FinDFA.equivTuple)))).of_eq fun D ↦ by
      simp [FinDFA.equivTuple]

/-- Accepting states of `finDFAComplNonempty D`. -/
def finDFAComplNonemptyAccepts (D : FinDFA) : List ℕ :=
  ((List.range (D.numStates + 1)).filter fun q ↦ decide (q ∉ D.accepts)).map fun q ↦ 2 * q + 1

/-- Transitions of `finDFAComplNonempty D`. -/
def finDFAComplNonemptyTrans (D : FinDFA) : List (ℕ × ℕ × ℕ) :=
  (List.range (2 * (D.numStates + 1))).flatMap fun s ↦
    (List.range D.numAlpha).map fun a ↦ (s, a, 2 * dfaLookupRaw D.numStates D.trans (s / 2) a + 1)

/-- Effective DFA accepting `D.toDFA.acceptsᶜ ⊓ { w | w ≠ [] }`. -/
abbrev finDFAComplNonempty (D : FinDFA) : FinDFA where
  numStates := 2 * (D.numStates + 1)
  numAlpha := D.numAlpha
  start := 2 * (D.start % (D.numStates + 1))
  accepts := finDFAComplNonemptyAccepts D
  trans := finDFAComplNonemptyTrans D

private lemma finDFAComplNonempty_lookupStep (D : FinDFA) {s a : ℕ}
    (hs : s < 2 * (D.numStates + 1)) (ha : a < D.numAlpha) :
    (finDFAComplNonempty D).lookupStep s a = 2 * D.lookupStep (s / 2) a + 1 := by
  unfold FinDFA.lookupStep dfaLookupRaw
  have hlt : 2 * dfaLookupRaw D.numStates D.trans (s / 2) a + 1 < 2 * (D.numStates + 1) + 1 := by
    have := D.lookupStep_lt (s / 2) a; unfold FinDFA.lookupStep at this; omega
  have hmem : (s, a, 2 * dfaLookupRaw D.numStates D.trans (s / 2) a + 1) ∈
      (finDFAComplNonemptyTrans D).filter fun t ↦
        decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2 < 2 * (D.numStates + 1) + 1) := by
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true ⟨rfl, rfl, hlt⟩⟩
    simp only [finDFAComplNonemptyTrans, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨s, hs, a, ha, rfl⟩
  cases h : ((finDFAComplNonemptyTrans D).filter fun t ↦
      decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2 < 2 * (D.numStates + 1) + 1)) with
  | nil => rw [h] at hmem; cases hmem
  | cons t ts =>
    have ht : t ∈ (finDFAComplNonemptyTrans D).filter fun t ↦
        decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2 < 2 * (D.numStates + 1) + 1) := by
      rw [h]; exact List.mem_cons_self
    rw [List.mem_filter, decide_eq_true_eq] at ht
    simp only [finDFAComplNonemptyTrans, List.mem_flatMap, List.mem_range, List.mem_map] at ht
    rcases ht with ⟨⟨s', _, a', _, rfl⟩, h1, h2, _⟩
    dsimp only at h1 h2; subst h1; subst h2; rfl

/-- `finDFAComplNonempty D` accepts `D.toDFA.acceptsᶜ ⊓ { w | w ≠ [] }`. -/
theorem finDFAComplNonempty_accepts (D : FinDFA) :
    (finDFAComplNonempty D).toDFA.accepts = D.toDFA.acceptsᶜ ⊓ { w | w ≠ [] } := by
  have heval : ∀ w : List (Fin D.numAlpha),
      ((finDFAComplNonempty D).toDFA.eval w).val =
        2 * (D.toDFA.eval w).val + (if w = [] then 0 else 1) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      have hmod : D.start % (D.numStates + 1) < D.numStates + 1 :=
        Nat.mod_lt D.start (Nat.succ_pos D.numStates)
      have hlt : 2 * (D.start % (D.numStates + 1)) < 2 * (D.numStates + 1) + 1 := by omega
      change (2 * (D.start % (D.numStates + 1))) % (2 * (D.numStates + 1) + 1) =
        2 * (D.start % (D.numStates + 1)) + 0
      rw [Nat.mod_eq_of_lt hlt]; omega
    | append_singleton u a ih =>
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton]
      have hlt : ((finDFAComplNonempty D).toDFA.eval u).val < 2 * (D.numStates + 1) := by
        rw [ih]; have := (D.toDFA.eval u).isLt; split_ifs <;> omega
      have hdiv : ((finDFAComplNonempty D).toDFA.eval u).val / 2 = (D.toDFA.eval u).val := by
        rw [ih]; split_ifs <;> omega
      change (finDFAComplNonempty D).lookupStep _ a.val = _
      rw [finDFAComplNonempty_lookupStep D hlt a.isLt, hdiv]
      simp [FinDFA.toDFA]
  ext w
  rw [DFA.mem_accepts]
  change ((finDFAComplNonempty D).toDFA.eval w).val ∈ finDFAComplNonemptyAccepts D ↔
    w ∉ D.toDFA.accepts ∧ w ≠ []
  rw [heval w, DFA.mem_accepts]
  change _ ↔ (D.toDFA.eval w).val ∉ D.accepts ∧ w ≠ []
  simp only [finDFAComplNonemptyAccepts, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  by_cases hw : w = []
  · simp only [hw, ↓reduceIte, ne_eq, not_true_eq_false, and_false, iff_false, not_exists, not_and]
    intro q _ h; omega
  · simp only [hw, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨q, ⟨_, hq⟩, heq⟩
      have : q = (D.toDFA.eval w).val := by omega
      rwa [← this]
    · intro hnot
      exact ⟨(D.toDFA.eval w).val, ⟨(D.toDFA.eval w).isLt, hnot⟩, rfl⟩

/-- `finDFAComplNonempty` is primitive recursive. -/
theorem primrec_finDFAComplNonempty : Primrec finDFAComplNonempty := by
  have hraw : Primrec (fun t : RawDFA ↦
      FinDFA.equivTuple (finDFAComplNonempty (FinDFA.equivTuple.symm t))) := by
    have hn : Primrec (fun t : RawDFA ↦ t.1) := Primrec.fst
    have ha : Primrec (fun t : RawDFA ↦ t.2.1) := Primrec.fst.comp Primrec.snd
    have hst : Primrec (fun t : RawDFA ↦ t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hacc : Primrec (fun t : RawDFA ↦ t.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have htr : Primrec (fun t : RawDFA ↦ t.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hnum := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hn)
    have hstart := Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_mod.comp hst (Primrec.succ.comp hn))
    have hnewacc := Primrec.list_map
      ((PrimrecRel.listFilter (primrecRel_mem_nat.not)).comp
        (Primrec.list_range.comp (Primrec.succ.comp hn)) hacc)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
    have hinner : Primrec₂ (fun (p : ((ℕ × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ) (a : ℕ) ↦
        (p.2, a, 2 * dfaLookupRaw p.1.1.1 p.1.1.2 (p.2 / 2) a + 1)) := by
      have hlk : Primrec (fun q : (((ℕ × List (ℕ × ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦
          dfaLookupRaw q.1.1.1.1 q.1.1.1.2 (q.1.2 / 2) q.2) :=
        primrec_dfaLookupRaw.comp
          ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
            ((Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 2)).pair
              Primrec.snd))
      exact ((Primrec.snd.comp Primrec.fst).pair
        (Primrec.snd.pair (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hlk)))).to₂
    have hrow : Primrec₂ (fun (c : (ℕ × List (ℕ × ℕ × ℕ)) × ℕ) (s : ℕ) ↦
        (List.range c.2).map fun a ↦ (s, a, 2 * dfaLookupRaw c.1.1 c.1.2 (s / 2) a + 1)) :=
      (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) hinner).to₂
    have htrans := Primrec.list_flatMap (Primrec.list_range.comp hnum)
      (hrow.comp (((hn.pair htr).pair ha).comp Primrec.fst) Primrec.snd).to₂
    exact hnum.pair (ha.pair (hstart.pair (hnewacc.pair htrans)))
  exact ((Primrec.of_equiv_symm (e := FinDFA.equivTuple)).comp
    (hraw.comp (Primrec.of_equiv (e := FinDFA.equivTuple)))).of_eq fun D ↦ by
      simp [FinDFA.equivTuple]

/-! ### Effective CFG non-emptiness (`finCFGNonempty`) -/

private def finCFGGenStep (numT numNT : ℕ) (rules : List (ℕ × List (Bool × ℕ)))
    (gen : List ℕ) : List ℕ :=
  gen ++ (rules.filter fun r ↦
    decide (r.1 < numNT + 1) &&
    r.2.all fun s ↦ if s.1 then decide (s.2 < numNT + 1 ∧ s.2 ∈ gen) else decide (s.2 < numT)).map
      Prod.fst

private def finCFGGenIter (numT numNT : ℕ) (rules : List (ℕ × List (Bool × ℕ))) : ℕ → List ℕ
  | 0 => []
  | k + 1 => finCFGGenStep numT numNT rules (finCFGGenIter numT numNT rules k)

/-- Effective Boolean non-emptiness test for a `FinCFG`. -/
def finCFGNonempty (G : FinCFG) : Bool :=
  decide ((G.initial % (G.numNT + 1)) ∈ finCFGGenIter G.numT G.numNT G.rules (G.numNT + 1))

private lemma mem_finCFGGenIter_mono (numT numNT : ℕ) (rules : List (ℕ × List (Bool × ℕ)))
    {k₁ k₂ x : ℕ} (hle : k₁ ≤ k₂) (hx : x ∈ finCFGGenIter numT numNT rules k₁) :
    x ∈ finCFGGenIter numT numNT rules k₂ := by
  induction hle with
  | refl => exact hx
  | step _ ih => exact List.mem_append_left _ ih

private lemma finCFGGenIter_lt (G : FinCFG) (k : ℕ) :
    ∀ x ∈ finCFGGenIter G.numT G.numNT G.rules k, x < G.numNT + 1 := by
  induction k with
  | zero => intro x hx; cases hx
  | succ k ih =>
    intro x hx
    simp only [finCFGGenIter, finCFGGenStep, List.mem_append, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx | ⟨r, ⟨_, hlt, _⟩, rfl⟩
    · exact ih x hx
    · exact hlt

private lemma finCFGGenIter_sound (G : FinCFG) (k : ℕ) :
    ∀ A : Fin (G.numNT + 1), A.val ∈ finCFGGenIter G.numT G.numNT G.rules k →
      ∃ w : List (Fin G.numT), G.toCFG.Derives [Symbol.nonterminal A] (w.map Symbol.terminal) := by
  induction k with
  | zero => intro A h; cases h
  | succ k ih =>
    intro A h
    simp only [finCFGGenIter, finCFGGenStep, List.mem_append, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with h | ⟨r, ⟨hr_mem, hlt, hall⟩, hA⟩
    · exact ih A h
    · have hvalid : FinCFG.validRule G.numT G.numNT r = true := by
        simp only [FinCFG.validRule, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨hlt, fun s hs ↦ ?_⟩
        have h1 := hall s hs
        cases hb : s.1
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
          simp [FinCFG.validSym, hb, h1]
        · simp only [hb, ↓reduceIte, decide_eq_true_eq] at h1
          simp [FinCFG.validSym, hb, h1.1]
      rcases (FinCFG.validRule_iff_exists_decode r).mp hvalid with ⟨r', rfl⟩
      have hr'_mem : r' ∈ G.toCFG.rules := (G.mem_toCFG_rules_iff r').mpr hr_mem
      have hA_eq : r'.input = A := Fin.ext hA
      have hlist : ∀ l : List (Symbol (Fin G.numT) (Fin (G.numNT + 1))),
          (∀ s ∈ l, match s with
            | .terminal _ => True
            | .nonterminal B => B.val ∈ finCFGGenIter G.numT G.numNT G.rules k) →
          ∃ w : List (Fin G.numT), G.toCFG.Derives l (w.map Symbol.terminal) := by
        intro l hl
        induction l with
        | nil => exact ⟨[], Relation.ReflTransGen.refl⟩
        | cons s rest ihr =>
          rcases ihr (fun s' hs' ↦ hl s' (List.mem_cons_of_mem _ hs')) with ⟨wr, hwr⟩
          cases s with
          | terminal a =>
            refine ⟨a :: wr, ?_⟩
            exact hwr.append_left [Symbol.terminal a]
          | nonterminal B =>
            rcases ih B (hl (.nonterminal B) List.mem_cons_self) with ⟨wb, hwb⟩
            refine ⟨wb ++ wr, ?_⟩
            have h1 := hwb.append_right rest
            have h2 := hwr.append_left (wb.map Symbol.terminal)
            rw [List.map_append]
            exact h1.trans h2
      rcases hlist r'.output (fun s hs ↦ by
        have h1 := hall (FinCFG.encodeSym s) (List.mem_map_of_mem hs)
        cases s with
        | terminal _ => trivial
        | nonterminal B =>
          simp only [FinCFG.encodeSym, ↓reduceIte] at h1
          exact (of_decide_eq_true h1).2) with ⟨w, hw⟩
      refine ⟨w, Relation.ReflTransGen.head ⟨r', hr'_mem, ?_⟩ hw⟩
      rw [← hA_eq]
      exact ContextFreeRule.Rewrites.input_output

private lemma finCFGGenIter_complete (G : FinCFG) :
    ∀ {s : Symbol (Fin G.numT) (Fin (G.numNT + 1))},
      ParseTree G.toCFG s →
      match s with
      | .terminal _ => True
      | .nonterminal A => A.val ∈ finCFGGenIter G.numT G.numNT G.rules (G.numNT + 1) := by
  classical
  let N := G.numNT + 1
  let S : ℕ → Finset ℕ := fun k ↦ (finCFGGenIter G.numT G.numNT G.rules k).toFinset
  have hS_sub : ∀ k, S k ⊆ Finset.range N := by
    intro k x hx; rw [Finset.mem_range]
    exact finCFGGenIter_lt G k x (List.mem_toFinset.mp hx)
  have hS_mono : ∀ k, S k ⊆ S (k + 1) := by
    intro k x hx
    exact List.mem_toFinset.mpr
      (mem_finCFGGenIter_mono G.numT G.numNT G.rules (Nat.le_succ k) (List.mem_toFinset.mp hx))
  have hex_fix : ∃ k ≤ N, S (k + 1) = S k := by
    by_contra hno
    push Not at hno
    have hcard : ∀ k ≤ N + 1, k ≤ (S k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt_sub : S k ⊂ S (k + 1) :=
          lt_of_le_of_ne (hS_mono k) (Ne.symm (hno k (by omega)))
        have hlt_card := Finset.card_lt_card hlt_sub
        have := ih (by omega)
        omega
    have h1 := hcard (N + 1) le_rfl
    have h2 : (S (N + 1)).card ≤ (Finset.range N).card := Finset.card_le_card (hS_sub (N + 1))
    rw [Finset.card_range] at h2; omega
  rcases hex_fix with ⟨k₀, hk₀, hfix⟩
  have hclosed : ∀ r ∈ G.toCFG.rules,
      (∀ B : Fin N, Symbol.nonterminal B ∈ r.output → B.val ∈ S k₀) → r.input.val ∈ S k₀ := by
    intro r hr hB
    rw [← hfix, List.mem_toFinset]
    simp only [finCFGGenIter, finCFGGenStep, List.mem_append, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    right
    refine ⟨FinCFG.encodeRule r, ⟨(G.mem_toCFG_rules_iff r).mp hr, r.input.isLt, ?_⟩, rfl⟩
    intro p hp
    rcases List.mem_map.mp hp with ⟨s, hs, rfl⟩
    cases s with
    | terminal a => simp [FinCFG.encodeSym, a.isLt]
    | nonterminal B =>
      simp only [FinCFG.encodeSym, ↓reduceIte]
      exact decide_eq_true ⟨B.isLt, List.mem_toFinset.mp (hB B hs)⟩
  have htree : ∀ (sz : ℕ),
      (∀ {s : Symbol (Fin G.numT) (Fin N)} (t : ParseTree G.toCFG s), t.size ≤ sz →
        match s with
        | .terminal _ => True
        | .nonterminal A => A.val ∈ S k₀) ∧
      (∀ {ss : List (Symbol (Fin G.numT) (Fin N))} (f : ParseForest G.toCFG ss), f.size ≤ sz →
        ∀ B, Symbol.nonterminal B ∈ ss → B.val ∈ S k₀) := by
    intro sz; induction sz with
    | zero =>
      refine ⟨fun t hs ↦ ?_, fun f hs ↦ ?_⟩
      · match t with | .leaf _ | .node _ _ _ => simp at hs
      · match f with
        | .nil => intro _ h; cases h
        | .cons _ _ => simp at hs
    | succ sz' ih =>
      refine ⟨fun t hs ↦ ?_, fun f hs ↦ ?_⟩
      · match t with
        | .leaf _ => trivial
        | .node r hr ch =>
          simp only [ParseTree.size_node] at hs
          exact hclosed r hr (ih.2 ch (by omega))
      · match f with
        | .nil => intro _ h; cases h
        | .cons h tl =>
          simp only [ParseForest.size_cons] at hs
          intro B hB
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact ih.1 h (by omega)
          · exact ih.2 tl (by omega) B hB'
  intro s t
  have h1 := (htree t.size).1 t le_rfl
  cases s with
  | terminal _ => trivial
  | nonterminal A =>
    exact mem_finCFGGenIter_mono G.numT G.numNT G.rules hk₀ (List.mem_toFinset.mp h1)

/-- `finCFGNonempty G = true` iff `G.toCFG.language` is nonempty. -/
theorem finCFGNonempty_eq_true_iff (G : FinCFG) :
    finCFGNonempty G = true ↔ G.toCFG.language.Nonempty := by
  unfold finCFGNonempty
  rw [decide_eq_true_eq]
  constructor
  · intro h
    rcases finCFGGenIter_sound G (G.numNT + 1) G.toCFG.initial h with ⟨w, hw⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    rcases derives_iff_exists_cfgDeriv.mp hw with ⟨k, hd⟩
    rcases cfgDeriv_iff_exists_parseTree.mp hd with ⟨t, _, _⟩
    exact finCFGGenIter_complete G t

private abbrev RawCFG := ℕ × ℕ × ℕ × List (ℕ × List (Bool × ℕ))

private lemma primrec_finCFGGenStep :
    Primrec (fun p : ((ℕ × ℕ) × List (ℕ × List (Bool × ℕ))) × List ℕ ↦
      finCFGGenStep p.1.1.2 p.1.1.1 p.1.2 p.2) := by
  have hsym : PrimrecRel (fun (s : Bool × ℕ) (q : (ℕ × ℕ) × List ℕ) ↦
      (if s.1 then decide (s.2 < q.1.1 + 1 ∧ s.2 ∈ q.2) else decide (s.2 < q.1.2)) = true) := by
    have hT : PrimrecPred (fun u : (Bool × ℕ) × ((ℕ × ℕ) × List ℕ) ↦
        u.1.2 < u.2.1.1 + 1 ∧ u.1.2 ∈ u.2.2) :=
      (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))).and
      (primrecRel_mem_nat.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    have hF : PrimrecPred (fun u : (Bool × ℕ) × ((ℕ × ℕ) × List ℕ) ↦ u.1.2 < u.2.1.2) :=
      Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    have hb : Primrec (fun u : (Bool × ℕ) × ((ℕ × ℕ) × List ℕ) ↦
        if u.1.1 then decide (u.1.2 < u.2.1.1 + 1 ∧ u.1.2 ∈ u.2.2)
        else decide (u.1.2 < u.2.1.2)) :=
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const true))
        hT.decide hF.decide).of_eq fun u ↦ by cases u.1.1 <;> rfl
    exact Primrec.eq.comp hb (Primrec.const true)
  have hrule : PrimrecRel (fun (r : ℕ × List (Bool × ℕ)) (q : (ℕ × ℕ) × List ℕ) ↦
      r.1 < q.1.1 + 1 ∧
      ∀ s ∈ r.2, (if s.1 then decide (s.2 < q.1.1 + 1 ∧ s.2 ∈ q.2)
        else decide (s.2 < q.1.2)) = true) :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.fst.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))).and
    ((PrimrecRel.forall_mem_list hsym).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hfilt := (PrimrecRel.listFilter hrule).comp
    (Primrec.snd.comp Primrec.fst) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hmap := Primrec.list_map hfilt (Primrec.fst.comp Primrec.snd).to₂
  refine (Primrec.list_append.comp Primrec.snd hmap).of_eq fun p ↦ ?_
  unfold finCFGGenStep
  congr 1; congr 1; congr 1; funext r
  by_cases h1 : r.1 < p.1.1.1 + 1 ∧
      ∀ s ∈ r.2, (if s.1 then decide (s.2 < p.1.1.1 + 1 ∧ s.2 ∈ p.2)
        else decide (s.2 < p.1.1.2)) = true
  · rw [decide_eq_true h1, eq_comm, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact h1
  · rw [decide_eq_false h1, eq_comm, Bool.eq_false_iff]
    intro hb; rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb; exact h1 hb

/-- `finCFGNonempty` is primitive recursive. -/
theorem primrec_finCFGNonempty : Primrec finCFGNonempty := by
  have hraw : Primrec (fun t : RawCFG ↦
      decide ((t.2.2.1 % (t.1 + 1)) ∈ finCFGGenIter t.2.1 t.1 t.2.2.2 (t.1 + 1))) := by
    have hnt : Primrec (fun t : RawCFG ↦ t.1) := Primrec.fst
    have ht : Primrec (fun t : RawCFG ↦ t.2.1) := Primrec.fst.comp Primrec.snd
    have hinit : Primrec (fun t : RawCFG ↦ t.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hrules : Primrec (fun t : RawCFG ↦ t.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hctx : Primrec (fun t : RawCFG ↦ ((t.1, t.2.1), t.2.2.2)) := (hnt.pair ht).pair hrules
    have hiter : Primrec (fun t : RawCFG ↦ finCFGGenIter t.2.1 t.1 t.2.2.2 (t.1 + 1)) := by
      have hrec := Primrec.nat_rec' (Primrec.succ.comp hnt) (Primrec.const ([] : List ℕ))
        (primrec_finCFGGenStep.comp
          ((hctx.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))).to₂
      refine hrec.of_eq fun t ↦ ?_
      have hstep : ∀ k : ℕ,
          Nat.rec ([] : List ℕ) (fun _ IH ↦ finCFGGenStep t.2.1 t.1 t.2.2.2 IH) k =
            finCFGGenIter t.2.1 t.1 t.2.2.2 k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp only [finCFGGenIter, ← ih]
      exact hstep (t.1 + 1)
    exact (primrecRel_mem_nat.comp
      (Primrec.nat_mod.comp hinit (Primrec.succ.comp hnt)) hiter).decide
  exact (hraw.comp (Primrec.of_equiv (e := FinCFG.equivTuple))).of_eq fun G ↦ rfl

end Papers.arxiv_2309_02749
