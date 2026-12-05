module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.Automata.ParityGames
public import Papers.arxiv_2307_05076.Automata.PolyTimeHelpers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Explicit-Stack Iterative Zielonka Parity Game Solver in Polynomial Time

Defines the flat executable representation `RawParityGame` with binary encoding
`encRawParityGame`, implements an explicit-stack iterative version of Zielonka's algorithm
`solveParityGameRaw` running in `≤ 3 * (V + 1)^D` steps (where `V` is the number of vertices and
`D` is the number of distinct priorities), proves exact agreement with `ParityGame.zielonkaWin0`,
and establishes `ComputableInPolyTime` in the game encoding and unary step budget.

## Main definitions

* `Papers.arxiv_2307_05076.RawParityGame`: flat executable representation of a parity game.
* `Papers.arxiv_2307_05076.encRawParityGame`: canonical binary encoding of `RawParityGame`.
* `Papers.arxiv_2307_05076.solveParityGameRaw`: iterative Zielonka parity game solver.

## Main results

* `Papers.arxiv_2307_05076.solveParityGameRaw_eq`: agreement with `ParityGame.zielonkaWin0`
  whenever the step budget is at least `3 * (V + 1)^D`.
* `Papers.arxiv_2307_05076.computableInPolyTime_solveParityGameRaw`: polynomial-time
  computability of `solveParityGameRaw`.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Flat Executable Parity Game Representation -/

/-- Flat executable representation of a finite parity game on `numVerts` vertices. -/
@[ext]
structure RawParityGame where
  /-- Number of arena vertices. -/
  numVerts : ℕ
  /-- Vertex ownership bitvector (`false` = Player 0, `true` = Player 1). -/
  owner : List Bool
  /-- Vertex priority table. -/
  prio : List ℕ
  /-- Adjacency matrix indexed `[u][v]`. -/
  edge : List (List Bool)

/-- Convert a `RawParityGame` to a flat nested tuple for encoding. -/
def RawParityGame.toRep (R : RawParityGame) :
    ℕ × List Bool × List ℕ × List (List Bool) :=
  (R.numVerts, R.owner, R.prio, R.edge)

theorem RawParityGame.toRep_eq (R : RawParityGame) :
    R.toRep = (R.numVerts, R.owner, R.prio, R.edge) := by
  rfl

/-- Reconstruct a `RawParityGame` from its tuple representation. -/
def RawParityGame.ofRep (p : ℕ × List Bool × List ℕ × List (List Bool)) : RawParityGame :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

/-- Canonical encoding of `RawParityGame` with unary vertex count and priorities. -/
def encRawParityGame : RawParityGame ↪ List Bool :=
  ⟨fun R =>
      encPair encUnary (encPair encBits (encPair (encList encUnary) (encList encBits))) R.toRep,
    fun R₁ R₂ h => by
      have h1 := (encPair encUnary
        (encPair encBits (encPair (encList encUnary) (encList encBits)))).injective h
      rcases R₁ with ⟨n₁, o₁, p₁, e₁⟩
      rcases R₂ with ⟨n₂, o₂, p₂, e₂⟩
      simp only [RawParityGame.toRep, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
      rfl⟩

theorem computableInPolyTime_rawPG_toRep :
    ComputableInPolyTime RawParityGame.toRep encRawParityGame
      (encPair encUnary (encPair encBits (encPair (encList encUnary) (encList encBits)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Build a `RawParityGame` in polynomial time from its flat tuple representation. -/
theorem computableInPolyTime_rawPG_ofRep {α : Type} {encIn : α ↪ List Bool}
    {f : α → RawParityGame}
    (hf : ComputableInPolyTime (fun x => (f x).toRep) encIn
      (encPair encUnary (encPair encBits (encPair (encList encUnary) (encList encBits))))) :
    ComputableInPolyTime f encIn encRawParityGame := by
  have hof : ComputableInPolyTime RawParityGame.ofRep
      (encPair encUnary (encPair encBits (encPair (encList encUnary) (encList encBits))))
      encRawParityGame :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact computableInPolyTime_congr (hof.comp hf) fun _ => rfl

/-- Semantic `ParityGame` denoted by a `RawParityGame`. -/
abbrev RawParityGame.toParityGame (R : RawParityGame) : ParityGame where
  numVerts := R.numVerts
  owner u := R.owner.getD u.val false
  prio u := R.prio.getD u.val 0
  edge u v := (R.edge.getD u.val []).getD v.val false

/-! ### Bitvector Vertex-Set Operations -/

/-- Interpret a bitvector `S` as a subset of `Fin V`. -/
def bvToFinset (V : ℕ) (S : List Bool) : Finset (Fin V) :=
  Finset.univ.filter fun u => S.getD u.val false = true

theorem mem_bvToFinset_iff (V : ℕ) (S : List Bool) (u : Fin V) :
    u ∈ bvToFinset V S ↔ S.getD u.val false = true := by
  unfold bvToFinset
  simp

/-- Convert a `Finset (Fin V)` to its canonical length-`V` bitvector. -/
def finsetToBv (V : ℕ) (A : Finset (Fin V)) : List Bool :=
  (List.range V).map fun u => decide (∃ h : u < V, ⟨u, h⟩ ∈ A)

theorem finsetToBv_length (V : ℕ) (A : Finset (Fin V)) :
    (finsetToBv V A).length = V := by
  simp [finsetToBv]

theorem finsetToBv_getD (V : ℕ) (A : Finset (Fin V)) (u : Fin V) :
    (finsetToBv V A).getD u.val false = decide (u ∈ A) := by
  simp only [finsetToBv, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range u.isLt, Option.map_some, Option.getD_some]
  congr 1
  exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨u.isLt, h⟩⟩

theorem bvToFinset_finsetToBv (V : ℕ) (A : Finset (Fin V)) :
    bvToFinset V (finsetToBv V A) = A := by
  ext u
  rw [bvToFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, finsetToBv_getD, decide_eq_true_eq]

theorem finsetToBv_bvToFinset (V : ℕ) {S : List Bool} (hS : S.length = V) :
    finsetToBv V (bvToFinset V S) = S := by
  apply List.ext_getElem
  · simp [finsetToBv, hS]
  · intro i hi _
    have hiV : i < V := by simpa [finsetToBv] using hi
    have hiS : i < S.length := hS ▸ hiV
    simp [finsetToBv, bvToFinset, hiV, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hiS]

/-- Full bitvector of length `V`. -/
def bvAll (V : ℕ) : List Bool := (List.range V).map fun _ => true

/-- Empty bitvector of length `V`. -/
def bvEmpty (V : ℕ) : List Bool := (List.range V).map fun _ => false

/-- Bitvector intersection on `V` vertices. -/
def bvInter (V : ℕ) (S T : List Bool) : List Bool :=
  (List.range V).map fun u => S.getD u false && T.getD u false

/-- Bitvector union on `V` vertices. -/
def bvUnion (V : ℕ) (S T : List Bool) : List Bool :=
  (List.range V).map fun u => S.getD u false || T.getD u false

/-- Bitvector set difference on `V` vertices. -/
def bvDiff (V : ℕ) (S T : List Bool) : List Bool :=
  (List.range V).map fun u => S.getD u false && !(T.getD u false)

/-- Bitvector nonemptiness test on `V` vertices. -/
def bvNonempty (V : ℕ) (S : List Bool) : Bool :=
  (List.range V).any fun u => S.getD u false

theorem bvAll_length (V : ℕ) : (bvAll V).length = V := by simp [bvAll]
theorem bvAll_getD (V : ℕ) {u : ℕ} (hu : u < V) : (bvAll V).getD u false = true := by
  simp [bvAll, List.getD_eq_getElem?_getD, hu]
theorem bvEmpty_length (V : ℕ) : (bvEmpty V).length = V := by simp [bvEmpty]
theorem bvInter_length (V : ℕ) (S T : List Bool) : (bvInter V S T).length = V := by simp [bvInter]
theorem bvUnion_length (V : ℕ) (S T : List Bool) : (bvUnion V S T).length = V := by simp [bvUnion]
theorem bvDiff_length (V : ℕ) (S T : List Bool) : (bvDiff V S T).length = V := by simp [bvDiff]

theorem bvToFinset_bvAll (V : ℕ) : bvToFinset V (bvAll V) = Finset.univ := by
  ext u; simp [bvToFinset, bvAll, List.getD_eq_getElem?_getD]

theorem bvToFinset_bvEmpty (V : ℕ) : bvToFinset V (bvEmpty V) = ∅ := by
  ext u; simp [bvToFinset, bvEmpty, List.getD_eq_getElem?_getD]

theorem bvEmpty_eq_finsetToBv (V : ℕ) : bvEmpty V = finsetToBv V ∅ := by
  rw [← bvToFinset_bvEmpty V, finsetToBv_bvToFinset V (bvEmpty_length V)]

theorem bvToFinset_bvInter (V : ℕ) (S T : List Bool) :
    bvToFinset V (bvInter V S T) = bvToFinset V S ∩ bvToFinset V T := by
  ext u; simp [bvToFinset, bvInter, List.getD_eq_getElem?_getD]

theorem bvToFinset_bvUnion (V : ℕ) (S T : List Bool) :
    bvToFinset V (bvUnion V S T) = bvToFinset V S ∪ bvToFinset V T := by
  ext u; simp [bvToFinset, bvUnion, List.getD_eq_getElem?_getD]

theorem bvToFinset_bvDiff (V : ℕ) (S T : List Bool) :
    bvToFinset V (bvDiff V S T) = bvToFinset V S \ bvToFinset V T := by
  ext u; simp [bvToFinset, bvDiff, List.getD_eq_getElem?_getD]

theorem bvNonempty_eq_true_iff (V : ℕ) (S : List Bool) :
    bvNonempty V S = true ↔ (bvToFinset V S).Nonempty := by
  unfold bvNonempty bvToFinset
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u, hu, hS⟩
    exact ⟨⟨u, List.mem_range.mp hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
  · rintro ⟨u, hu⟩
    exact ⟨u.val, List.mem_range.mpr u.isLt, (Finset.mem_filter.mp hu).2⟩

/-! ### Executable Minimum Priority and Attractor -/

/-- Executable minimum priority on bitvector vertex set `A`. -/
def rawMinPrio (R : RawParityGame) (A : List Bool) : ℕ :=
  let u0 := ((List.range R.numVerts).find? fun u => A.getD u false).getD 0
  let d0 := R.prio.getD u0 0
  (List.range R.numVerts).foldl
    (fun acc u => if A.getD u false then min acc (R.prio.getD u 0) else acc) d0

theorem rawMinPrio_eq (R : RawParityGame) (A : List Bool)
    (hne : (bvToFinset R.numVerts A).Nonempty) :
    rawMinPrio R A = R.toParityGame.minPrio (bvToFinset R.numVerts A) hne := by
  let S := bvToFinset R.numVerts A
  have hexRange : ∃ u ∈ List.range R.numVerts, A.getD u false = true := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨u.val, List.mem_range.mpr u.isLt, (Finset.mem_filter.mp hu).2⟩
  have hfindSome : ((List.range R.numVerts).find? fun u => A.getD u false).isSome = true :=
    List.find?_isSome.mpr hexRange
  obtain ⟨u0, hu0⟩ := Option.isSome_iff_exists.mp hfindSome
  have hu0Mem : u0 ∈ List.range R.numVerts := List.mem_of_find?_eq_some hu0
  have hu0A : A.getD u0 false = true := List.find?_some (p := fun u => A.getD u false) hu0
  have hu0S : (⟨u0, List.mem_range.mp hu0Mem⟩ : Fin R.numVerts) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0A⟩
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      (∀ u ∈ l, u < R.numVerts) →
      (∃ v ∈ S, R.toParityGame.prio v = acc) →
      let res := l.foldl
        (fun a u => if A.getD u false then min a (R.prio.getD u 0) else a) acc
      (∃ v ∈ S, R.toParityGame.prio v = res) ∧
      res ≤ acc ∧
      ∀ u ∈ l, A.getD u false = true → res ≤ R.prio.getD u 0 := by
    intro l
    induction l with
    | nil =>
      intro acc _ hex
      exact ⟨hex, le_rfl, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro acc hlt hex
      simp only [List.foldl_cons]
      let acc' := if A.getD x false then min acc (R.prio.getD x 0) else acc
      have hxLt : x < R.numVerts := hlt x (List.mem_cons_self ..)
      have hex' : ∃ v ∈ S, R.toParityGame.prio v = acc' := by
        by_cases hxA : A.getD x false = true
        · simp only [acc', hxA, ↓reduceIte]
          rcases min_cases acc (R.prio.getD x 0) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hex
          · rw [hm]
            exact ⟨⟨x, hxLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩, rfl⟩
        · simp only [acc', hxA]; exact hex
      have hres := ih acc' (fun u hu => hlt u (List.mem_cons_of_mem x hu)) hex'
      refine ⟨hres.1, hres.2.1.trans (by dsimp only [acc']; split_ifs <;> simp), fun u hu huA => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hmem
      · have hle : acc' ≤ R.prio.getD u 0 := by
          simp only [acc', huA, ↓reduceIte, Nat.min_le_right]
        exact hres.2.1.trans hle
      · exact hres.2.2 u hmem huA
  have hspec := hfold (List.range R.numVerts) (R.prio.getD u0 0)
    (fun u hu => List.mem_range.mp hu) ⟨⟨u0, List.mem_range.mp hu0Mem⟩, hu0S, rfl⟩
  have heqRaw : rawMinPrio R A =
      (List.range R.numVerts).foldl
        (fun a u => if A.getD u false then min a (R.prio.getD u 0) else a)
        (R.prio.getD u0 0) := by
    unfold rawMinPrio
    rw [hu0]
    rfl
  rw [heqRaw]
  exact (R.toParityGame.minPrio_eq_of S hne hspec.1 fun u hu =>
    hspec.2.2 u.val (List.mem_range.mpr u.isLt) (Finset.mem_filter.mp hu).2).symm

/-- Executable one-step `p`-attractor on bitvectors. -/
def rawAttrStep (R : RawParityGame) (p : Bool) (A S : List Bool) : List Bool :=
  (List.range R.numVerts).map fun u =>
    S.getD u false ||
    (A.getD u false &&
      if R.owner.getD u false == p then
        (List.range R.numVerts).any fun v =>
          S.getD v false && (R.edge.getD u []).getD v false
      else
        (List.range R.numVerts).all fun v =>
          !(A.getD v false && (R.edge.getD u []).getD v false) || S.getD v false)

/-- Executable full `p`-attractor on bitvectors. -/
def rawAttr (R : RawParityGame) (p : Bool) (A S : List Bool) : List Bool :=
  (rawAttrStep R p A)^[R.numVerts] (bvInter R.numVerts S A)

theorem rawAttrStep_length (R : RawParityGame) (p : Bool) (A S : List Bool) :
    (rawAttrStep R p A S).length = R.numVerts := by
  simp [rawAttrStep]

theorem rawAttr_length (R : RawParityGame) (p : Bool) (A S : List Bool) :
    (rawAttr R p A S).length = R.numVerts := by
  unfold rawAttr
  cases hV : R.numVerts with
  | zero => simp [bvInter]
  | succ k =>
    rw [Function.iterate_succ_apply']
    simpa [hV] using rawAttrStep_length R p A _

theorem bvToFinset_rawAttrStep (R : RawParityGame) (p : Bool) (A S : List Bool) :
    bvToFinset R.numVerts (rawAttrStep R p A S) =
      R.toParityGame.attrStep p (bvToFinset R.numVerts A) (bvToFinset R.numVerts S) := by
  ext u
  rw [ParityGame.mem_attrStep_iff]
  simp only [bvToFinset, rawAttrStep, Finset.mem_filter, Finset.mem_univ,
    true_and, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range u.isLt, Option.map_some, Option.getD_some, Bool.or_eq_true,
    Bool.and_eq_true, RawParityGame.toParityGame]
  apply or_congr_right
  apply and_congr_right
  intro _
  by_cases ho : R.owner[u.val]?.getD false = p
  · simp only [ho, beq_self_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
    constructor
    · rintro ⟨v, hv, hS, he⟩
      exact ⟨⟨v, hv⟩, by simpa [List.getD_eq_getElem?_getD] using hS, he⟩
    · rintro ⟨v, hS, he⟩
      exact ⟨v.val, v.isLt, by simpa [List.getD_eq_getElem?_getD] using hS, he⟩
  · have hne : (R.owner[u.val]?.getD false == p) = false := beq_false_of_ne ho
    simp only [ho, hne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
    constructor
    · intro h v hvA he
      rcases h v.val v.isLt with (hnotA | hnotE) | hS
      · rw [hvA] at hnotA; cases hnotA
      · rw [he] at hnotE; cases hnotE
      · exact hS
    · intro h v hv
      by_cases hvA : A[v]?.getD false = true
      · by_cases he : (R.edge[u.val]?.getD [])[v]?.getD false = true
        · right; exact h ⟨v, hv⟩ hvA he
        · left; right; exact Bool.eq_false_iff.mpr he
      · left; left; exact Bool.eq_false_iff.mpr hvA

theorem bvToFinset_rawAttr (R : RawParityGame) (p : Bool) (A S : List Bool) :
    bvToFinset R.numVerts (rawAttr R p A S) =
      R.toParityGame.attr p (bvToFinset R.numVerts A) (bvToFinset R.numVerts S) := by
  have hiter : ∀ k, bvToFinset R.numVerts ((rawAttrStep R p A)^[k] (bvInter R.numVerts S A)) =
      R.toParityGame.attrIter p (bvToFinset R.numVerts A) (bvToFinset R.numVerts S) k := by
    intro k; induction k with
    | zero =>
      rw [Function.iterate_zero_apply, ParityGame.attrIter_zero]
      exact bvToFinset_bvInter R.numVerts S A
    | succ k ih =>
      rw [Function.iterate_succ_apply', ParityGame.attrIter_succ, bvToFinset_rawAttrStep, ih]
  rw [ParityGame.attr_eq_attrIter]
  exact hiter R.numVerts

/-! ### Explicit-Stack Iterative Zielonka Solver -/

/-- A stack frame in the iterative Zielonka machine: `((tag, p), (bv1, bv2))`.
* `tag = 0`: pending call on arena `bv1`.
* `tag = 1`: resume after first recursive call on `A' = bv2`, with parent `A = bv1`, owner `p`.
* `tag = 2`: resume after second recursive call on `A''`, with `B = bv1`, owner `p`. -/
abbrev ZFrame := (ℕ × Bool) × (List Bool × List Bool)

/-- Machine state `(stack, result)` of the iterative Zielonka solver. -/
abbrev ZState := List ZFrame × List Bool

/-- Stack frame initiating a recursive Zielonka call on sub-arena bitvector `A`. -/
def zCallFrame (A : List Bool) : ZFrame := ((0, false), (A, []))
/-- Stack frame resuming after the first recursive Zielonka call on `A'` inside `A`. -/
def zAfter1Frame (A : List Bool) (p : Bool) (A' : List Bool) : ZFrame := ((1, p), (A, A'))
/-- Stack frame resuming after the second recursive Zielonka call with attractor `B`. -/
def zAfter2Frame (B : List Bool) (p : Bool) : ZFrame := ((2, p), (B, []))

/-- One step of the explicit-stack iterative Zielonka machine. -/
def zielonkaStep (R : RawParityGame) (st : ZState) : ZState :=
  let V := R.numVerts
  if st.1.isEmpty then st
  else
    let fr := st.1.headD ((0, false), ([], []))
    let rest := st.1.tail
    let tag := fr.1.1
    let p := fr.1.2
    let bv1 := fr.2.1
    let bv2 := fr.2.2
    if tag == 0 then
      if bvNonempty V bv1 then
        if st.1.length ≤ V then
          let d := rawMinPrio R bv1
          let p0 := (d % 2 == 1)
          let U := (List.range V).map fun u => bv1.getD u false && (R.prio.getD u 0 == d)
          let attrU := rawAttr R p0 bv1 U
          let A' := bvDiff V bv1 attrU
          (zCallFrame A' :: zAfter1Frame bv1 p0 A' :: rest, st.2)
        else ([], bvEmpty V)
      else (rest, bvEmpty V)
    else if tag == 1 then
      let Wopp' := if p then st.2 else bvDiff V bv2 st.2
      if bvNonempty V Wopp' then
        if st.1.length ≤ V then
          let B := rawAttr R (!p) bv1 Wopp'
          let A'' := bvDiff V bv1 B
          (zCallFrame A'' :: zAfter2Frame B p :: rest, st.2)
        else ([], bvEmpty V)
      else
        (rest, if p then bvEmpty V else bv1)
    else
      (rest, if p then bvUnion V st.2 bv1 else st.2)

/-- Iterative Zielonka solver executed for `steps` transitions, returning Player 0's winning
region on `Finset.univ` as a length-`R.numVerts` bitvector. -/
def solveParityGameRaw (R : RawParityGame) (steps : ℕ) : List Bool :=
  ((zielonkaStep R)^[steps] ([zCallFrame (bvAll R.numVerts)], bvEmpty R.numVerts)).2

/-! ### Correctness and Exact Step Bound -/

private theorem pow_add_one_ge (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) :
    n ^ d + n ^ (d - 1) + 1 ≤ (n + 1) ^ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction m with
  | zero =>
    simp only [Nat.add_zero, show 2 - 1 = 1 by rfl, pow_one]
    nlinarith
  | succ m ih =>
    have h1 : n ^ (2 + m) + n ^ (2 + m - 1) + 1 ≤ (n + 1) ^ (2 + m) := ih (by omega)
    have hpow1 : (n + 1) ^ (2 + (m + 1)) = (n + 1) * (n + 1) ^ (2 + m) := by
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, pow_succ']
    have hpow2 : n ^ (2 + (m + 1)) = n * n ^ (2 + m) := by
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, pow_succ']
    have hsub : 2 + (m + 1) - 1 = 2 + m := by omega
    rw [hpow1, hpow2, hsub]
    have hpos : 0 ≤ n ^ (2 + m - 1) := Nat.zero_le _
    nlinarith

private theorem zielonkaStep_nil (R : RawParityGame) (res : List Bool) (k : ℕ) :
    (zielonkaStep R)^[k] ([], res) = ([], res) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [zielonkaStep]

private theorem zielonkaStep_run_call (R : RawParityGame) :
    ∀ n (A : List Bool) (rest : List ZFrame) (r0 : List Bool),
      A.length = R.numVerts →
      (bvToFinset R.numVerts A).card = n →
      rest.length + n ≤ R.numVerts →
      ∃ t ≤ 3 * (n + 1) ^ ((bvToFinset R.numVerts A).image R.toParityGame.prio).card,
        (zielonkaStep R)^[t] (zCallFrame A :: rest, r0) =
          (rest,
            finsetToBv R.numVerts (R.toParityGame.zielonkaWin0 (bvToFinset R.numVerts A))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A rest r0 hAlen hcard hstack
    let AS := bvToFinset R.numVerts A
    let D := (AS.image R.toParityGame.prio).card
    by_cases hAne : AS.Nonempty
    · have hneBool : bvNonempty R.numVerts A = true :=
        (bvNonempty_eq_true_iff R.numVerts A).mpr hAne
      have hnPos : 1 ≤ n := by
        rw [← hcard]; exact Finset.card_pos.mpr hAne
      have hStackLe : (((0, false), A, []) :: rest).length ≤ R.numVerts := by simp; omega
      let d := rawMinPrio R A
      have hdEq : d = R.toParityGame.minPrio AS hAne := rawMinPrio_eq R A hAne
      let p0 := (d % 2 == 1)
      have hp0Eq : p0 = decide (R.toParityGame.minPrio AS hAne % 2 = 1) := by
        dsimp only [p0]; rw [hdEq]
        by_cases h : R.toParityGame.minPrio AS hAne % 2 = 1 <;> simp [h]
      let U := (List.range R.numVerts).map fun u => A.getD u false && (R.prio.getD u 0 == d)
      have hUS : bvToFinset R.numVerts U =
          AS.filter fun u => R.toParityGame.prio u = R.toParityGame.minPrio AS hAne := by
        ext u
        simp [U, bvToFinset, AS, RawParityGame.toParityGame, hdEq, List.getD_eq_getElem?_getD]
      let attrU := rawAttr R p0 A U
      have hattrU : bvToFinset R.numVerts attrU =
          R.toParityGame.attr p0 AS
            (AS.filter fun u => R.toParityGame.prio u = R.toParityGame.minPrio AS hAne) := by
        rw [bvToFinset_rawAttr, hUS]
      let A' := bvDiff R.numVerts A attrU
      have hA'S : bvToFinset R.numVerts A' =
          AS \ R.toParityGame.attr p0 AS
            (AS.filter fun u => R.toParityGame.prio u = R.toParityGame.minPrio AS hAne) := by
        rw [bvToFinset_bvDiff, hattrU]
      have hstep1 : zielonkaStep R (zCallFrame A :: rest, r0) =
          (zCallFrame A' :: zAfter1Frame A p0 A' :: rest, r0) := by
        unfold zielonkaStep
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons, zCallFrame, beq_self_eq_true, hneBool, hStackLe]
        rfl
      have hUne : (AS.filter fun u =>
          R.toParityGame.prio u = R.toParityGame.minPrio AS hAne).Nonempty := by
        obtain ⟨u, hu, hdu⟩ := R.toParityGame.exists_eq_minPrio AS hAne
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hdu⟩⟩
      have hA'Lt : (bvToFinset R.numVerts A').card < n := by
        rw [← hcard, hA'S]
        obtain ⟨u, hu⟩ := hUne
        have huA : u ∈ AS := (Finset.mem_filter.mp hu).1
        have huAttr : u ∈ R.toParityGame.attr p0 AS
            (AS.filter fun u => R.toParityGame.prio u = R.toParityGame.minPrio AS hAne) :=
          R.toParityGame.subset_attr p0 (Finset.filter_subset _ AS) hu
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq => by
            have : u ∈ AS \ R.toParityGame.attr p0 AS
                (AS.filter fun u => R.toParityGame.prio u = R.toParityGame.minPrio AS hAne) := by
              rw [heq]; exact huA
            exact (Finset.mem_sdiff.mp this).2 huAttr⟩)
      have hD'Lt : ((bvToFinset R.numVerts A').image R.toParityGame.prio).card < D := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.image_subset_image (by rw [hA'S]; exact Finset.sdiff_subset), fun heq => ?_⟩
        obtain ⟨u, hu, hdu⟩ := R.toParityGame.exists_eq_minPrio AS hAne
        have hmemD : R.toParityGame.minPrio AS hAne ∈ AS.image R.toParityGame.prio :=
          Finset.mem_image.mpr ⟨u, hu, hdu⟩
        rw [← heq] at hmemD
        obtain ⟨v, hvA', hdv⟩ := Finset.mem_image.mp hmemD
        rw [hA'S, Finset.mem_sdiff] at hvA'
        have hvU : v ∈ AS.filter fun u => R.toParityGame.prio u = R.toParityGame.minPrio AS hAne :=
          Finset.mem_filter.mpr ⟨hvA'.1, hdv⟩
        exact hvA'.2 (R.toParityGame.subset_attr p0 (Finset.filter_subset _ AS) hvU)
      have hDPos : 1 ≤ D := by
        have := Finset.card_pos.mpr (hAne.image R.toParityGame.prio); omega
      obtain ⟨t₁, ht₁Le, ht₁⟩ := ih (bvToFinset R.numVerts A').card hA'Lt A'
        (zAfter1Frame A p0 A' :: rest) r0 (bvDiff_length R.numVerts A attrU) rfl (by simp; omega)
      let res1 := finsetToBv R.numVerts (R.toParityGame.zielonkaWin0 (bvToFinset R.numVerts A'))
      let Wopp' := if p0 then res1 else bvDiff R.numVerts A' res1
      have hWopp'S : bvToFinset R.numVerts Wopp' =
          R.toParityGame.zielonkaWin (!p0) (bvToFinset R.numVerts A') := by
        cases hp : p0
        · simp only [Wopp', hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          rw [bvToFinset_bvDiff, ParityGame.zielonkaWin_true]
          simp only [res1, bvToFinset_finsetToBv]
        · simp only [Wopp', hp, ↓reduceIte, Bool.not_true]
          rw [ParityGame.zielonkaWin_false]
          simp only [res1, bvToFinset_finsetToBv]
      have hUnfold := R.toParityGame.zielonkaWin0_nonempty hAne
      dsimp only at hUnfold
      rw [← hp0Eq, ← hA'S] at hUnfold
      by_cases hWoppNe : (bvToFinset R.numVerts Wopp').Nonempty
      · have hWoppBool : bvNonempty R.numVerts Wopp' = true :=
          (bvNonempty_eq_true_iff R.numVerts Wopp').mpr hWoppNe
        have hWoppNeEmpty : R.toParityGame.zielonkaWin (!p0) (bvToFinset R.numVerts A') ≠ ∅ := by
          rw [← hWopp'S]; exact Finset.nonempty_iff_ne_empty.mp hWoppNe
        have hStackLe2 : (((1, p0), A, A') :: rest).length ≤ R.numVerts := by simp; omega
        let B := rawAttr R (!p0) A Wopp'
        have hBS : bvToFinset R.numVerts B =
            R.toParityGame.attr (!p0) AS
              (R.toParityGame.zielonkaWin (!p0) (bvToFinset R.numVerts A')) := by
          rw [bvToFinset_rawAttr, hWopp'S]
        let A'' := bvDiff R.numVerts A B
        have hA''S : bvToFinset R.numVerts A'' =
            AS \ R.toParityGame.attr (!p0) AS
              (R.toParityGame.zielonkaWin (!p0) (bvToFinset R.numVerts A')) := by
          rw [bvToFinset_bvDiff, hBS]
        have hstep2 : zielonkaStep R (zAfter1Frame A p0 A' :: rest, res1) =
            (zCallFrame A'' :: zAfter2Frame B p0 :: rest, res1) := by
          dsimp only [zielonkaStep, List.isEmpty, List.headD, List.tail, zAfter1Frame]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero, beq_iff_eq, beq_self_eq_true,
            hStackLe2]
          dsimp only [Wopp'] at hWoppBool
          simp only [hWoppBool, ↓reduceIte]
          rfl
        have hWoppSubAS : R.toParityGame.zielonkaWin (!p0) (bvToFinset R.numVerts A') ⊆ AS := by
          refine (R.toParityGame.zielonkaWin_subset (!p0) _).trans ?_
          rw [hA'S]; exact Finset.sdiff_subset
        have hA''Lt : (bvToFinset R.numVerts A'').card < n := by
          rw [← hcard, hA''S]
          obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hWoppNeEmpty
          have huA : u ∈ AS := hWoppSubAS hu
          have huB : u ∈ R.toParityGame.attr (!p0) AS
              (R.toParityGame.zielonkaWin (!p0) (bvToFinset R.numVerts A')) :=
            R.toParityGame.subset_attr (!p0) hWoppSubAS hu
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.sdiff_subset, fun heq => by
              have : u ∈ AS \ R.toParityGame.attr (!p0) AS
                  (R.toParityGame.zielonkaWin (!p0) (bvToFinset R.numVerts A')) := by
                rw [heq]; exact huA
              exact (Finset.mem_sdiff.mp this).2 huB⟩)
        have hD''Le : ((bvToFinset R.numVerts A'').image R.toParityGame.prio).card ≤ D :=
          Finset.card_le_card (Finset.image_subset_image (by rw [hA''S]; exact Finset.sdiff_subset))
        obtain ⟨t₂, ht₂Le, ht₂⟩ := ih (bvToFinset R.numVerts A'').card hA''Lt A''
          (zAfter2Frame B p0 :: rest) res1 (bvDiff_length R.numVerts A B) rfl (by simp; omega)
        let res2 := finsetToBv R.numVerts (R.toParityGame.zielonkaWin0 (bvToFinset R.numVerts A''))
        have hstep3 : zielonkaStep R (zAfter2Frame B p0 :: rest, res2) =
            (rest, if p0 then bvUnion R.numVerts res2 B else res2) := by
          unfold zielonkaStep
          simp [zAfter2Frame]
        have hResEq : (if p0 then bvUnion R.numVerts res2 B else res2) =
            finsetToBv R.numVerts (R.toParityGame.zielonkaWin0 AS) := by
          simp only [hWoppNeEmpty, ↓reduceIte] at hUnfold
          rw [hUnfold]
          cases hp : p0
          · simp only [hp, Bool.false_eq_true, ↓reduceIte, res2, hA''S]
          · simp only [↓reduceIte]
            rw [← finsetToBv_bvToFinset R.numVerts (bvUnion_length R.numVerts res2 B),
              bvToFinset_bvUnion, bvToFinset_finsetToBv, hBS, hA''S, hp]
        have hDGe2 : 2 ≤ D := by
          by_contra hlt2
          have hD1 : D = 1 := by omega
          have hD'0 : ((bvToFinset R.numVerts A').image R.toParityGame.prio).card = 0 := by omega
          have hA'Empty : bvToFinset R.numVerts A' = ∅ := by
            by_contra hne'
            have := Finset.card_pos.mpr
              ((Finset.nonempty_iff_ne_empty.mpr hne').image R.toParityGame.prio)
            omega
          have hW0 : R.toParityGame.zielonkaWin (!p0) (bvToFinset R.numVerts A') = ∅ :=
            Finset.subset_empty.mp (hA'Empty ▸ R.toParityGame.zielonkaWin_subset (!p0) _)
          exact hWoppNeEmpty hW0
        have ht₁Bnd : t₁ ≤ 3 * n ^ (D - 1) := by
          calc t₁ ≤ 3 * ((bvToFinset R.numVerts A').card + 1) ^
                ((bvToFinset R.numVerts A').image R.toParityGame.prio).card := ht₁Le
            _ ≤ 3 * n ^ (D - 1) := by
              apply Nat.mul_le_mul_left
              calc ((bvToFinset R.numVerts A').card + 1) ^
                    ((bvToFinset R.numVerts A').image R.toParityGame.prio).card
                  ≤ n ^ ((bvToFinset R.numVerts A').image R.toParityGame.prio).card :=
                    Nat.pow_le_pow_left (by omega) _
                _ ≤ n ^ (D - 1) := Nat.pow_le_pow_right hnPos (by omega)
        have ht₂Bnd : t₂ ≤ 3 * n ^ D := by
          calc t₂ ≤ 3 * ((bvToFinset R.numVerts A'').card + 1) ^
                ((bvToFinset R.numVerts A'').image R.toParityGame.prio).card := ht₂Le
            _ ≤ 3 * n ^ D := by
              apply Nat.mul_le_mul_left
              calc ((bvToFinset R.numVerts A'').card + 1) ^
                    ((bvToFinset R.numVerts A'').image R.toParityGame.prio).card
                  ≤ n ^ ((bvToFinset R.numVerts A'').image R.toParityGame.prio).card :=
                    Nat.pow_le_pow_left (by omega) _
                _ ≤ n ^ D := Nat.pow_le_pow_right hnPos hD''Le
        have htotLe : 1 + t₁ + 1 + t₂ + 1 ≤ 3 * (n + 1) ^ D := by
          have hpow := pow_add_one_ge n D hnPos hDGe2
          omega
        refine ⟨1 + t₁ + 1 + t₂ + 1, htotLe, ?_⟩
        rw [show 1 + t₁ + 1 + t₂ + 1 = 1 + (t₂ + (1 + (t₁ + 1))) by omega]
        rw [Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply, Function.iterate_add_apply]
        simp only [Function.iterate_one]
        rw [hstep1, ht₁, hstep2, ht₂, hstep3, hResEq]
      · have hWoppBool : bvNonempty R.numVerts Wopp' = false :=
          Bool.eq_false_iff.mpr (fun h => hWoppNe ((bvNonempty_eq_true_iff R.numVerts Wopp').mp h))
        have hWoppEmpty : R.toParityGame.zielonkaWin (!p0) (bvToFinset R.numVerts A') = ∅ := by
          rw [← hWopp'S]; exact Finset.not_nonempty_iff_eq_empty.mp hWoppNe
        have hstep2 : zielonkaStep R (zAfter1Frame A p0 A' :: rest, res1) =
            (rest, if p0 then bvEmpty R.numVerts else A) := by
          dsimp only [zielonkaStep, List.isEmpty, List.headD, List.tail, zAfter1Frame]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero, beq_iff_eq, beq_self_eq_true]
          dsimp only [Wopp'] at hWoppBool
          simp only [hWoppBool, Bool.false_eq_true, ↓reduceIte]
        have hResEq : (if p0 then bvEmpty R.numVerts else A) =
            finsetToBv R.numVerts (R.toParityGame.zielonkaWin0 AS) := by
          simp only [hWoppEmpty, ↓reduceIte] at hUnfold
          rw [hUnfold]
          cases hp : p0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (finsetToBv_bvToFinset R.numVerts hAlen).symm
          · simp only [↓reduceIte]
            exact bvEmpty_eq_finsetToBv R.numVerts
        have ht₁Bnd : t₁ ≤ 3 * n ^ (D - 1) := by
          calc t₁ ≤ 3 * ((bvToFinset R.numVerts A').card + 1) ^
                ((bvToFinset R.numVerts A').image R.toParityGame.prio).card := ht₁Le
            _ ≤ 3 * n ^ (D - 1) := by
              apply Nat.mul_le_mul_left
              calc ((bvToFinset R.numVerts A').card + 1) ^
                    ((bvToFinset R.numVerts A').image R.toParityGame.prio).card
                  ≤ n ^ ((bvToFinset R.numVerts A').image R.toParityGame.prio).card :=
                    Nat.pow_le_pow_left (by omega) _
                _ ≤ n ^ (D - 1) := Nat.pow_le_pow_right hnPos (by omega)
        have hpowGe : 2 * n ^ (D - 1) ≤ (n + 1) ^ D := by
          have h1 : (n + 1) ^ D = (n + 1) * (n + 1) ^ (D - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hDPos]
            rw [pow_succ']
          rw [h1]
          have h2 : n ^ (D - 1) ≤ (n + 1) ^ (D - 1) := Nat.pow_le_pow_left (by omega) _
          have h3 : 2 ≤ n + 1 := by omega
          exact Nat.mul_le_mul h3 h2
        have htotLe : 1 + t₁ + 1 ≤ 3 * (n + 1) ^ D := by
          have hpos : 1 ≤ n ^ (D - 1) := Nat.one_le_pow _ _ hnPos
          omega
        refine ⟨1 + t₁ + 1, htotLe, ?_⟩
        rw [show 1 + t₁ + 1 = 1 + (t₁ + 1) by omega]
        rw [Function.iterate_add_apply, Function.iterate_add_apply]
        simp only [Function.iterate_one]
        rw [hstep1, ht₁, hstep2, hResEq]
    · have hEmptyAS : AS = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
      have hneBool : bvNonempty R.numVerts A = false :=
        Bool.eq_false_iff.mpr (fun h => hAne ((bvNonempty_eq_true_iff R.numVerts A).mp h))
      have hz0 : R.toParityGame.zielonkaWin0 AS = ∅ := by
        rw [hEmptyAS]
        exact Finset.subset_empty.mp (R.toParityGame.zielonkaWin0_subset ∅)
      have h1le : 1 ≤ 3 * (n + 1) ^ D := by
        have hpow : 1 ≤ (n + 1) ^ D := Nat.one_le_pow _ _ (by omega)
        omega
      refine ⟨1, h1le, ?_⟩
      simp only [Function.iterate_one, zielonkaStep, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, List.headD_cons, List.tail_cons, zCallFrame, beq_self_eq_true, hneBool]
      rw [hz0, bvEmpty_eq_finsetToBv R.numVerts]

/-- Exact correctness of `solveParityGameRaw`: whenever `steps ≥ 3 * (V + 1)^D`, where `D` bounds
the number of distinct priorities in `R.toParityGame`, `solveParityGameRaw R steps` outputs the
bitvector of Player 0's winning region `zielonkaWin0 Finset.univ`. -/
theorem solveParityGameRaw_eq (R : RawParityGame) {D steps : ℕ}
    (hD : ((Finset.univ : Finset (Fin R.numVerts)).image R.toParityGame.prio).card ≤ D)
    (hsteps : 3 * (R.numVerts + 1) ^ D ≤ steps) :
    solveParityGameRaw R steps =
      finsetToBv R.numVerts (R.toParityGame.zielonkaWin0 Finset.univ) := by
  have hcard : (bvToFinset R.numVerts (bvAll R.numVerts)).card = R.numVerts := by
    rw [bvToFinset_bvAll]; simp
  obtain ⟨t, htLe, ht⟩ := zielonkaStep_run_call R R.numVerts (bvAll R.numVerts) []
    (bvEmpty R.numVerts) (bvAll_length R.numVerts) hcard (by simp)
  rw [bvToFinset_bvAll] at ht htLe
  have htLeSteps : t ≤ steps := by
    have hpow : (R.numVerts + 1) ^
        ((Finset.univ : Finset (Fin R.numVerts)).image R.toParityGame.prio).card ≤
        (R.numVerts + 1) ^ D :=
      Nat.pow_le_pow_right (by omega) hD
    omega
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le htLeSteps
  unfold solveParityGameRaw
  rw [Nat.add_comm, Function.iterate_add_apply, ht, zielonkaStep_nil]

/-- Pointwise membership characterization of `solveParityGameRaw`. -/
theorem solveParityGameRaw_getD_eq (R : RawParityGame) {D steps : ℕ}
    (hD : ((Finset.univ : Finset (Fin R.numVerts)).image R.toParityGame.prio).card ≤ D)
    (hsteps : 3 * (R.numVerts + 1) ^ D ≤ steps) (u : Fin R.numVerts) :
    (solveParityGameRaw R steps).getD u.val false =
      decide (u ∈ R.toParityGame.zielonkaWin0 Finset.univ) := by
  rw [solveParityGameRaw_eq R hD hsteps, finsetToBv_getD]

/-! ### Polynomial-Time Computability of `solveParityGameRaw` -/

private abbrev eZFrame : ZFrame ↪ List Bool :=
  encPair (encPair encUnary encBool) (encPair encBits encBits)

private abbrev eZState : ZState ↪ List Bool :=
  encPair (encList eZFrame) encBits

private theorem computableInPolyTime_bvConst (b : Bool) :
    ComputableInPolyTime (fun V : ℕ => (List.range V).map fun _ => b) encUnary encBits := by
  have hcell : ComputableInPolyTime (fun _ : Unit × ℕ => b)
      (encPair encUnit encUnary) encBool := ComputableInPolyTime.const b
  have hmap := ComputableInPolyTime.mapWith (encB := encBool) hcell
    (ComputableInPolyTime.const ()) ComputableInPolyTime.range
  exact (bits_encList_polyTime encBool).2.comp hmap

theorem computableInPolyTime_bvAll :
    ComputableInPolyTime bvAll encUnary encBits :=
  computableInPolyTime_bvConst true

private theorem computableInPolyTime_bvOp (op : Bool → Bool → Bool)
    (hop : ComputableInPolyTime (fun p : Bool × Bool => op p.1 p.2)
      (encPair encBool encBool) encBool) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (List.range p.1).map fun u => op (p.2.1.getD u false) (p.2.2.getD u false))
      (encPair encUnary (encPair encBits encBits)) encBits := by
  let ePar := encPair encBits encBits
  have hV := ComputableInPolyTime.fst encUnary ePar
  have hST := ComputableInPolyTime.snd encUnary ePar
  have hcell : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => op (q.1.1.getD q.2 false) (q.1.2.getD q.2 false))
      (encPair ePar encUnary) encBool := by
    have hp := ComputableInPolyTime.fst ePar encUnary
    have hu := ComputableInPolyTime.snd ePar encUnary
    have hS := (ComputableInPolyTime.fst encBits encBits).comp hp
    have hT := (ComputableInPolyTime.snd encBits encBits).comp hp
    exact hop.comp
      ((ComputableInPolyTime.bitsGetDWithInput hS hu false).prod
        (ComputableInPolyTime.bitsGetDWithInput hT hu false))
  have hmap := ComputableInPolyTime.mapWith (encB := encBool) hcell hST
    (ComputableInPolyTime.range.comp hV)
  exact (bits_encList_polyTime encBool).2.comp hmap

private theorem computableInPolyTime_bvInter :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => bvInter p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits :=
  computableInPolyTime_bvOp (· && ·)
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.fst encBool encBool) (ComputableInPolyTime.snd encBool encBool))

private theorem computableInPolyTime_bvUnion :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => bvUnion p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits :=
  computableInPolyTime_bvOp (· || ·)
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.fst encBool encBool) (ComputableInPolyTime.snd encBool encBool))

private theorem computableInPolyTime_bvDiff :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => bvDiff p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits :=
  computableInPolyTime_bvOp (fun a b => a && !b)
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.fst encBool encBool)
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encBool encBool)))

private theorem computableInPolyTime_bvNonempty :
    ComputableInPolyTime (fun p : ℕ × List Bool => bvNonempty p.1 p.2)
      (encPair encUnary encBits) encBool :=
  computableInPolyTime_anyRange (pred := fun (S : List Bool) u => S.getD u false)
    (ComputableInPolyTime.snd encUnary encBits)
    (ComputableInPolyTime.fst encUnary encBits)
    (ComputableInPolyTime.bitsGetDWithInput
      (ComputableInPolyTime.fst encBits encUnary)
      (ComputableInPolyTime.snd encBits encUnary) false)

private theorem computableInPolyTime_rawMinPrio :
    ComputableInPolyTime (fun p : RawParityGame × List Bool => rawMinPrio p.1 p.2)
      (encPair encRawParityGame encBits) encUnary := by
  have hR := ComputableInPolyTime.fst encRawParityGame encBits
  have hA := ComputableInPolyTime.snd encRawParityGame encBits
  have hRep := computableInPolyTime_rawPG_toRep.comp hR
  let eTail := encPair encBits (encPair (encList encUnary) (encList encBits))
  have hV := (ComputableInPolyTime.fst encUnary eTail).comp hRep
  have hT1 := (ComputableInPolyTime.snd encUnary eTail).comp hRep
  have hT2 := (ComputableInPolyTime.snd encBits
    (encPair (encList encUnary) (encList encBits))).comp hT1
  have hPrio := (ComputableInPolyTime.fst (encList encUnary) (encList encBits)).comp hT2
  have hu0 := computableInPolyTime_findRange (pred := fun (A : List Bool) u => A.getD u false)
    hA hV (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.bitsGetDWithInput
      (ComputableInPolyTime.fst encBits encUnary)
      (ComputableInPolyTime.snd encBits encUnary) false)
  have hd0 := ComputableInPolyTime.listGetDWithInput hPrio hu0 0
  let ePar := encPair (encList encUnary) encBits
  have hstep : ComputableInPolyTime
      (fun q : ((List ℕ × List Bool) × ℕ) × ℕ =>
        if q.1.1.2.getD q.2 false then min q.1.2 (q.1.1.1.getD q.2 0) else q.1.2)
      (encPair (encPair ePar encUnary) encUnary) encUnary := by
    have hpa := ComputableInPolyTime.fst (encPair ePar encUnary) encUnary
    have hu := ComputableInPolyTime.snd (encPair ePar encUnary) encUnary
    have hp := (ComputableInPolyTime.fst ePar encUnary).comp hpa
    have hacc := (ComputableInPolyTime.snd ePar encUnary).comp hpa
    have hpr := (ComputableInPolyTime.fst (encList encUnary) encBits).comp hp
    have ha := (ComputableInPolyTime.snd (encList encUnary) encBits).comp hp
    exact ComputableInPolyTime.ite (encMid := encUnary)
      (ComputableInPolyTime.bitsGetDWithInput ha hu false)
      (computableInPolyTime_unary_min' hacc
        (ComputableInPolyTime.listGetDWithInput hpr hu 0))
      hacc
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encUnary) (encB := encUnary)
    (step := fun (par : List ℕ × List Bool) acc u =>
      if par.2.getD u false then min acc (par.1.getD u 0) else acc)
    (hPrio.prod hA) (ComputableInPolyTime.range.comp hV) hd0 hstep (PolyBounded.const 0)
    (fun _ acc _ _ => by
      simp only [encUnary_apply, List.length_replicate, Nat.add_zero]
      split_ifs
      · exact Nat.min_le_left _ _
      · exact le_rfl)
  exact computableInPolyTime_congr hfold fun _ => rfl

private theorem computableInPolyTime_rawAttrStep :
    ComputableInPolyTime
      (fun q : (RawParityGame × Bool × List Bool) × List Bool =>
        rawAttrStep q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encRawParityGame (encPair encBool encBits)) encBits) encBits := by
  let ePar := encPair encRawParityGame (encPair encBool encBits)
  let eIn := encPair ePar encBits
  have hPar := ComputableInPolyTime.fst ePar encBits
  have hS := ComputableInPolyTime.snd ePar encBits
  have hR := (ComputableInPolyTime.fst encRawParityGame (encPair encBool encBits)).comp hPar
  have hPA := (ComputableInPolyTime.snd encRawParityGame (encPair encBool encBits)).comp hPar
  have hP := (ComputableInPolyTime.fst encBool encBits).comp hPA
  have hA := (ComputableInPolyTime.snd encBool encBits).comp hPA
  let eTail := encPair encBits (encPair (encList encUnary) (encList encBits))
  have hRep := computableInPolyTime_rawPG_toRep.comp hR
  have hV := (ComputableInPolyTime.fst encUnary eTail).comp hRep
  have hCell : ComputableInPolyTime
      (fun z : ((RawParityGame × Bool × List Bool) × List Bool) × ℕ =>
        let R := z.1.1.1
        let p := z.1.1.2.1
        let A := z.1.1.2.2
        let S := z.1.2
        let u := z.2
        S.getD u false ||
        (A.getD u false &&
          if R.owner.getD u false == p then
            (List.range R.numVerts).any fun v =>
              S.getD v false && (R.edge.getD u []).getD v false
          else
            (List.range R.numVerts).all fun v =>
              !(A.getD v false && (R.edge.getD u []).getD v false) || S.getD v false))
      (encPair eIn encUnary) encBool := by
    have hz1 := ComputableInPolyTime.fst eIn encUnary
    have hu := ComputableInPolyTime.snd eIn encUnary
    have hzPar := (ComputableInPolyTime.fst ePar encBits).comp hz1
    have hzS := (ComputableInPolyTime.snd ePar encBits).comp hz1
    have hzR := (ComputableInPolyTime.fst encRawParityGame (encPair encBool encBits)).comp hzPar
    have hzPA := (ComputableInPolyTime.snd encRawParityGame (encPair encBool encBits)).comp hzPar
    have hzP := (ComputableInPolyTime.fst encBool encBits).comp hzPA
    have hzA := (ComputableInPolyTime.snd encBool encBits).comp hzPA
    have hzRep := computableInPolyTime_rawPG_toRep.comp hzR
    have hzV := (ComputableInPolyTime.fst encUnary eTail).comp hzRep
    have hzT1 := (ComputableInPolyTime.snd encUnary eTail).comp hzRep
    have hzOwn := (ComputableInPolyTime.fst encBits
      (encPair (encList encUnary) (encList encBits))).comp hzT1
    have hzT2 := (ComputableInPolyTime.snd encBits
      (encPair (encList encUnary) (encList encBits))).comp hzT1
    have hzEdge := (ComputableInPolyTime.snd (encList encUnary) (encList encBits)).comp hzT2
    have hRow := ComputableInPolyTime.listGetDWithInput hzEdge hu []
    have hAny := computableInPolyTime_anyRange
      (pred := fun (par : List Bool × List Bool) v =>
        par.1.getD v false && par.2.getD v false)
      (hzS.prod hRow) hzV
      (by
        have qp := ComputableInPolyTime.fst (encPair encBits encBits) encUnary
        have qv := ComputableInPolyTime.snd (encPair encBits encBits) encUnary
        exact ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bitsGetDWithInput
            ((ComputableInPolyTime.fst encBits encBits).comp qp) qv false)
          (ComputableInPolyTime.bitsGetDWithInput
            ((ComputableInPolyTime.snd encBits encBits).comp qp) qv false))
    have hAll := computableInPolyTime_allRange
      (pred := fun (par : List Bool × List Bool × List Bool) v =>
        !(par.1.getD v false && par.2.1.getD v false) || par.2.2.getD v false)
      (hzA.prod (hRow.prod hzS)) hzV
      (by
        let e3 := encPair encBits (encPair encBits encBits)
        have qp := ComputableInPolyTime.fst e3 encUnary
        have qv := ComputableInPolyTime.snd e3 encUnary
        have qA := (ComputableInPolyTime.fst encBits (encPair encBits encBits)).comp qp
        have qRS := (ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp qp
        have qRow := (ComputableInPolyTime.fst encBits encBits).comp qRS
        have qS := (ComputableInPolyTime.snd encBits encBits).comp qRS
        exact ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.bool_not.comp
            (ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.bitsGetDWithInput qA qv false)
              (ComputableInPolyTime.bitsGetDWithInput qRow qv false)))
          (ComputableInPolyTime.bitsGetDWithInput qS qv false))
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bitsGetDWithInput hzS hu false)
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bitsGetDWithInput hzA hu false)
        (ComputableInPolyTime.ite (encMid := encBool)
          (computableInPolyTime_bool_beq
            (ComputableInPolyTime.bitsGetDWithInput hzOwn hu false) hzP)
          hAny hAll))
  have hmap := ComputableInPolyTime.mapWith (encB := encBool) hCell
    (ComputableInPolyTime.id' (encIn := eIn)) (ComputableInPolyTime.range.comp hV)
  exact computableInPolyTime_congr ((bits_encList_polyTime encBool).2.comp hmap) fun _ => rfl

private theorem computableInPolyTime_rawAttr :
    ComputableInPolyTime
      (fun q : RawParityGame × Bool × List Bool × List Bool =>
        rawAttr q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encRawParityGame (encPair encBool (encPair encBits encBits))) encBits := by
  let eIn := encPair encRawParityGame (encPair encBool (encPair encBits encBits))
  have hR := ComputableInPolyTime.fst encRawParityGame
    (encPair encBool (encPair encBits encBits))
  have hRest := ComputableInPolyTime.snd encRawParityGame
    (encPair encBool (encPair encBits encBits))
  have hP := (ComputableInPolyTime.fst encBool (encPair encBits encBits)).comp hRest
  have hAS := (ComputableInPolyTime.snd encBool (encPair encBits encBits)).comp hRest
  have hA := (ComputableInPolyTime.fst encBits encBits).comp hAS
  have hS := (ComputableInPolyTime.snd encBits encBits).comp hAS
  let eTail := encPair encBits (encPair (encList encUnary) (encList encBits))
  have hV := (ComputableInPolyTime.fst encUnary eTail).comp
    (computableInPolyTime_rawPG_toRep.comp hR)
  have hInit := computableInPolyTime_bvInter.comp (hV.prod (hS.prod hA))
  have hiter := ComputableInPolyTime.iterateWith_spec
    (step := fun (par : RawParityGame × Bool × List Bool) st =>
      rawAttrStep par.1 par.2.1 par.2.2 st)
    (hR.prod (hP.prod hA)) hV hInit computableInPolyTime_rawAttrStep
    (fun q _ st => st.length = q.1.numVerts)
    (fun q => bvInter_length q.1.numVerts q.2.2.2 q.2.2.1)
    (fun q _ _ _ _ => rawAttrStep_length q.1 q.2.1 q.2.2.1 _)
    (size := fun q => (eIn q).length)
    PolyBounded.self
    (fun q _ st _ hst => by
      simp only [encBits_apply, hst]
      simp only [eIn, length_encPair, encRawParityGame, Function.Embedding.coeFn_mk,
        RawParityGame.toRep, encUnary_apply, List.length_replicate]
      omega)
  exact computableInPolyTime_congr hiter.1 fun _ => rfl

private theorem computableInPolyTime_zielonkaStep :
    ComputableInPolyTime (fun p : RawParityGame × ZState => zielonkaStep p.1 p.2)
      (encPair encRawParityGame eZState) eZState := by
  let eIn := encPair encRawParityGame eZState
  have hR := ComputableInPolyTime.fst encRawParityGame eZState
  have hSt := ComputableInPolyTime.snd encRawParityGame eZState
  have hStk := (ComputableInPolyTime.fst (encList eZFrame) encBits).comp hSt
  have hRes := (ComputableInPolyTime.snd (encList eZFrame) encBits).comp hSt
  let eTail := encPair encBits (encPair (encList encUnary) (encList encBits))
  have hRep := computableInPolyTime_rawPG_toRep.comp hR
  have hV := (ComputableInPolyTime.fst encUnary eTail).comp hRep
  have hT1 := (ComputableInPolyTime.snd encUnary eTail).comp hRep
  have hT2 := (ComputableInPolyTime.snd encBits
    (encPair (encList encUnary) (encList encBits))).comp hT1
  have hPrio := (ComputableInPolyTime.fst (encList encUnary) (encList encBits)).comp hT2
  have hEmpty := (ComputableInPolyTime.listIsEmpty' eZFrame).comp hStk
  have hFr := ComputableInPolyTime.listHeadDWithInput hStk
    (ComputableInPolyTime.const ((0, false), ([], [])))
  have hRest := (ComputableInPolyTime.listTail eZFrame).comp hStk
  have hFr1 := (ComputableInPolyTime.fst (encPair encUnary encBool)
    (encPair encBits encBits)).comp hFr
  have hFr2 := (ComputableInPolyTime.snd (encPair encUnary encBool)
    (encPair encBits encBits)).comp hFr
  have hTag := (ComputableInPolyTime.fst encUnary encBool).comp hFr1
  have hP := (ComputableInPolyTime.snd encUnary encBool).comp hFr1
  have hBv1 := (ComputableInPolyTime.fst encBits encBits).comp hFr2
  have hBv2 := (ComputableInPolyTime.snd encBits encBits).comp hFr2
  have hStkLen := (ComputableInPolyTime.length_list eZFrame).comp hStk
  have hStkLeV := ComputableInPolyTime.unary_le' hStkLen hV
  have hBvEmpty := (computableInPolyTime_bvConst false).comp hV
  -- Branch tag == 0:
  have hD := computableInPolyTime_rawMinPrio.comp (hR.prod hBv1)
  have hP0 := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.unary_mod' hD (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const 1)
  have hUCell : ComputableInPolyTime
      (fun q : (List Bool × List ℕ × ℕ) × ℕ =>
        q.1.1.getD q.2 false && (q.1.2.1.getD q.2 0 == q.1.2.2))
      (encPair (encPair encBits (encPair (encList encUnary) encUnary)) encUnary) encBool := by
    let eU := encPair encBits (encPair (encList encUnary) encUnary)
    have qp := ComputableInPolyTime.fst eU encUnary
    have qu := ComputableInPolyTime.snd eU encUnary
    have qA := (ComputableInPolyTime.fst encBits (encPair (encList encUnary) encUnary)).comp qp
    have qPD := (ComputableInPolyTime.snd encBits (encPair (encList encUnary) encUnary)).comp qp
    have qPr := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp qPD
    have qD := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp qPD
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bitsGetDWithInput qA qu false)
      (ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.listGetDWithInput qPr qu 0) qD)
  have hU := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith (encB := encBool) hUCell
      (hBv1.prod (hPrio.prod hD)) (ComputableInPolyTime.range.comp hV))
  have hAttrU := computableInPolyTime_rawAttr.comp (hR.prod (hP0.prod (hBv1.prod hU)))
  have hA' := computableInPolyTime_bvDiff.comp (hV.prod (hBv1.prod hAttrU))
  have hPush0 := (ComputableInPolyTime.cons eZFrame).comp
    ((((ComputableInPolyTime.const (encOut := encUnary) 0).prod
        (ComputableInPolyTime.const (encOut := encBool) false)).prod
        (hA'.prod (ComputableInPolyTime.const (encOut := encBits) []))).prod
      ((ComputableInPolyTime.cons eZFrame).comp
        ((((ComputableInPolyTime.const (encOut := encUnary) 1).prod hP0).prod
          (hBv1.prod hA')).prod hRest)))
  have hBranch0 := ComputableInPolyTime.ite (encMid := eZState)
    (computableInPolyTime_bvNonempty.comp (hV.prod hBv1))
    (ComputableInPolyTime.ite (encMid := eZState) hStkLeV
      (hPush0.prod hRes)
      ((ComputableInPolyTime.const (encOut := encList eZFrame) ([] : List ZFrame)).prod hBvEmpty))
    (hRest.prod hBvEmpty)
  -- Branch tag == 1:
  have hWopp := ComputableInPolyTime.ite (encMid := encBits) hP hRes
    (computableInPolyTime_bvDiff.comp (hV.prod (hBv2.prod hRes)))
  have hNotP := ComputableInPolyTime.bool_not.comp hP
  have hB := computableInPolyTime_rawAttr.comp (hR.prod (hNotP.prod (hBv1.prod hWopp)))
  have hA'' := computableInPolyTime_bvDiff.comp (hV.prod (hBv1.prod hB))
  have hPush1 := (ComputableInPolyTime.cons eZFrame).comp
    ((((ComputableInPolyTime.const (encOut := encUnary) 0).prod
        (ComputableInPolyTime.const (encOut := encBool) false)).prod
        (hA''.prod (ComputableInPolyTime.const (encOut := encBits) []))).prod
      ((ComputableInPolyTime.cons eZFrame).comp
        ((((ComputableInPolyTime.const (encOut := encUnary) 2).prod hP).prod
          (hB.prod (ComputableInPolyTime.const (encOut := encBits) []))).prod hRest)))
  have hBranch1 := ComputableInPolyTime.ite (encMid := eZState)
    (computableInPolyTime_bvNonempty.comp (hV.prod hWopp))
    (ComputableInPolyTime.ite (encMid := eZState) hStkLeV
      (hPush1.prod hRes)
      ((ComputableInPolyTime.const (encOut := encList eZFrame) ([] : List ZFrame)).prod hBvEmpty))
    (hRest.prod (ComputableInPolyTime.ite (encMid := encBits) hP hBvEmpty hBv1))
  -- Branch tag == 2:
  have hBranch2 := hRest.prod
    (ComputableInPolyTime.ite (encMid := encBits) hP
      (computableInPolyTime_bvUnion.comp (hV.prod (hRes.prod hBv1))) hRes)
  have hAll := ComputableInPolyTime.ite (encMid := eZState) hEmpty hSt
    (ComputableInPolyTime.ite (encMid := eZState)
      (ComputableInPolyTime.unary_beq hTag (ComputableInPolyTime.const 0))
      hBranch0
      (ComputableInPolyTime.ite (encMid := eZState)
        (ComputableInPolyTime.unary_beq hTag (ComputableInPolyTime.const 1))
        hBranch1 hBranch2))
  exact computableInPolyTime_congr hAll fun ⟨R, st⟩ => by
    unfold zielonkaStep zCallFrame zAfter1Frame zAfter2Frame bvEmpty
    dsimp only [Function.comp_apply, RawParityGame.toRep]
    by_cases hE : st.1.isEmpty = true
    · simp only [hE, ↓reduceIte]
    · simp only [hE, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : ((st.1.headD ((0, false), [], [])).1.1 == 0) = true
      · simp only [h0, ↓reduceIte]
        by_cases hne : bvNonempty R.numVerts (st.1.headD ((0, false), [], [])).2.1 = true
        · simp only [hne, ↓reduceIte]
          by_cases hle : st.1.length ≤ R.numVerts <;> simp only [hle, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte]
        · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : ((st.1.headD ((0, false), [], [])).1.1 == 1) = true
        · simp only [h1, ↓reduceIte]
          by_cases hne : bvNonempty R.numVerts
              (if (st.1.headD ((0, false), [], [])).1.2 = true then st.2
               else bvDiff R.numVerts (st.1.headD ((0, false), [], [])).2.2 st.2) = true
          · simp only [hne, ↓reduceIte]
            by_cases hle : st.1.length ≤ R.numVerts <;> simp only [hle, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte]
          · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]

/-- Polynomial-time computability of `solveParityGameRaw` in `(R, steps)` (unary `steps`). -/
theorem computableInPolyTime_solveParityGameRaw :
    ComputableInPolyTime (fun p : RawParityGame × ℕ => solveParityGameRaw p.1 p.2)
      (encPair encRawParityGame encUnary) encBits := by
  let eIn := encPair encRawParityGame encUnary
  have hR := ComputableInPolyTime.fst encRawParityGame encUnary
  have hSteps := ComputableInPolyTime.snd encRawParityGame encUnary
  let eTail := encPair encBits (encPair (encList encUnary) (encList encBits))
  have hV := (ComputableInPolyTime.fst encUnary eTail).comp
    (computableInPolyTime_rawPG_toRep.comp hR)
  have hInit : ComputableInPolyTime
      (fun p : RawParityGame × ℕ =>
        ([zCallFrame (bvAll p.1.numVerts)], bvEmpty p.1.numVerts))
      eIn eZState := by
    have hFr0 : ComputableInPolyTime
        (fun p : RawParityGame × ℕ => zCallFrame (bvAll p.1.numVerts)) eIn eZFrame :=
      (((ComputableInPolyTime.const (encOut := encUnary) 0).prod
        (ComputableInPolyTime.const (encOut := encBool) false)).prod
        (((computableInPolyTime_bvConst true).comp hV).prod
          (ComputableInPolyTime.const (encOut := encBits) [])))
    exact ((ComputableInPolyTime.cons eZFrame).comp
      (hFr0.prod (ComputableInPolyTime.const (encOut := encList eZFrame) ([] : List ZFrame)))).prod
      ((computableInPolyTime_bvConst false).comp hV)
  let Inv : (RawParityGame × ℕ) → ℕ → ZState → Prop := fun p _ st =>
    st.1.length ≤ p.1.numVerts + 1 ∧
    st.2.length ≤ p.1.numVerts ∧
    ∀ fr ∈ st.1, fr.1.1 ≤ 2 ∧ fr.2.1.length ≤ p.1.numVerts ∧ fr.2.2.length ≤ p.1.numVerts
  have hInvInit : ∀ p, Inv p 0 ([zCallFrame (bvAll p.1.numVerts)], bvEmpty p.1.numVerts) := by
    intro ⟨R, _⟩
    refine ⟨by simp, by simp [bvEmpty], fun fr hfr => ?_⟩
    simp only [List.mem_singleton] at hfr
    subst hfr
    simp [zCallFrame, bvAll]
  have hInvStep : ∀ p k st, k < p.2 → Inv p k st → Inv p (k + 1) (zielonkaStep p.1 st) := by
    intro ⟨R, steps⟩ _ ⟨stk, res⟩ _ ⟨hLen, hRes, hFrs⟩
    cases stk with
    | nil =>
      simpa [zielonkaStep] using ⟨hLen, hRes, hFrs⟩
    | cons fr rest =>
      have hfrInv := hFrs fr (List.mem_cons_self ..)
      have hrestInv : ∀ f ∈ rest, f.1.1 ≤ 2 ∧ f.2.1.length ≤ R.numVerts ∧
          f.2.2.length ≤ R.numVerts := fun f hf => hFrs f (List.mem_cons_of_mem fr hf)
      dsimp only [Inv, zielonkaStep, List.isEmpty, List.headD, List.tail]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : (fr.1.1 == 0) = true
      · simp only [h0, ↓reduceIte]
        by_cases hne0 : bvNonempty R.numVerts fr.2.1 = true
        · simp only [hne0, ↓reduceIte]
          by_cases hle0 : (fr :: rest).length ≤ R.numVerts
          · simp only [hle0, ↓reduceIte]
            refine ⟨by simp at hle0 ⊢; omega, hRes, fun f hf => ?_⟩
            rcases List.mem_cons.mp hf with rfl | hf1
            · simp [zCallFrame, bvDiff]
            · rcases List.mem_cons.mp hf1 with rfl | hf2
              · exact ⟨by simp [zAfter1Frame], hfrInv.2.1, by simp [zAfter1Frame, bvDiff]⟩
              · exact hrestInv f hf2
          · simp only [hle0, ↓reduceIte]
            exact ⟨by simp, by simp [bvEmpty], fun _ h => by cases h⟩
        · simp only [hne0, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by simp at hLen ⊢; omega, by simp [bvEmpty], hrestInv⟩
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : (fr.1.1 == 1) = true
        · simp only [h1, ↓reduceIte]
          let Wopp' := if fr.1.2 = true then res else bvDiff R.numVerts fr.2.2 res
          by_cases hne1 : bvNonempty R.numVerts Wopp' = true
          · dsimp only [Wopp'] at hne1
            simp only [hne1, ↓reduceIte]
            by_cases hle1 : (fr :: rest).length ≤ R.numVerts
            · simp only [hle1, ↓reduceIte]
              refine ⟨by simp at hle1 ⊢; omega, hRes, fun f hf => ?_⟩
              rcases List.mem_cons.mp hf with rfl | hf1
              · simp [zCallFrame, bvDiff]
              · rcases List.mem_cons.mp hf1 with rfl | hf2
                · simp [zAfter2Frame, rawAttr_length]
                · exact hrestInv f hf2
            · simp only [hle1, ↓reduceIte]
              exact ⟨by simp, by simp [bvEmpty], fun _ h => by cases h⟩
          · dsimp only [Wopp'] at hne1
            simp only [hne1, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simp at hLen ⊢; omega, ?_, hrestInv⟩
            by_cases hp : fr.1.2 = true
            · simp [hp, bvEmpty]
            · simp [hp, hfrInv.2.1]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by simp at hLen ⊢; omega, ?_, hrestInv⟩
          by_cases hp : fr.1.2 = true
          · simp [hp, bvUnion]
          · simp [hp, hRes]
  have hiter := ComputableInPolyTime.iterateWith_spec
    (step := fun R st => zielonkaStep R st)
    hR hSteps hInit computableInPolyTime_zielonkaStep
    Inv hInvInit hInvStep
    (size := fun p =>
      let S := (eIn p).length
      2 * ((S + 1) * (2 * (14 + 3 * S) + 1)) + 1 + S)
    (PolyBounded.of_forall_le 200 2 fun p => by
      dsimp only; set S := (eIn p).length; nlinarith [sq_nonneg S])
    (fun p _ st _ hst => by
      obtain ⟨hLen, hRes, hFrs⟩ := hst
      set S := (eIn p).length
      have hVLeS : p.1.numVerts ≤ S := by
        simp only [S, eIn, length_encPair, encRawParityGame, Function.Embedding.coeFn_mk,
          RawParityGame.toRep, encUnary_apply, List.length_replicate]
        omega
      have hFrameBnd : ∀ fr ∈ st.1, (eZFrame fr).length ≤ 14 + 3 * S := by
        intro fr hfr
        obtain ⟨htag, hb1, hb2⟩ := hFrs fr hfr
        simp only [eZFrame, length_encPair, encUnary_apply, List.length_replicate,
          encBool_apply, List.length_singleton, encBits_apply]
        omega
      have hStkBnd : (encList eZFrame st.1).length ≤ (S + 1) * (2 * (14 + 3 * S) + 1) := by
        have h1 := length_encList_le eZFrame st.1 (b := 14 + 3 * S) hFrameBnd
        exact h1.trans (Nat.mul_le_mul_right _ (hLen.trans (by omega)))
      simp only [eZState, length_encPair, encBits_apply]
      omega)
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.snd (encList eZFrame) encBits).comp hiter.1) fun _ => rfl

end

end Papers.arxiv_2307_05076
