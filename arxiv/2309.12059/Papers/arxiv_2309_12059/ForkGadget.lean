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
public import Papers.arxiv_2309_12059.ForkGadgetBase
public import Papers.arxiv_2309_12059.Complexity
import Papers.arxiv_2309_12059.TripathRefresh
public import CslibFrontier.Computability.Complexity.NatCodec
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup

/-!
# Fork-tripath 3-SAT-3 gadget database `D[φ]` (Section 9)

This module defines the gadget database `forkDB` (`D[φ]`, `main.tex:988-1013`) and establishes its
structural properties: tag/codec injectivity, block-slot uniqueness, literal-occurrence leaf
sharing, dummy-fact isolation, and single-copy solution confinement.

## Main definitions

* `forkDB`: construction of `D[φ]` from a nice fork-tripath `T` and a 3-SAT-3 formula `φ`.

## Main results

* `cross_copy_same_occ`: every `q`-solution in `D[φ]` stays within a single literal occurrence copy
  and projects to an enforced edge of `T`.
* `keyEq_copy_iff`: exact primary-key equivalence classification between copied facts of `D[φ]`.
-/

public section

namespace Papers.arxiv_2309_12059

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL

/-! ### Codec, literal occurrence indexing, and `forkDB` construction -/

/-- Bijective `ℕ`-codec for 5-tuples tagging domain elements in the fork gadget. -/
@[expose] def forkCodec : NatCodec (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  NatCodec.nat.pair (NatCodec.nat.pair (NatCodec.nat.pair (NatCodec.nat.pair .nat)))

private theorem forkCodec_injective : Function.Injective forkCodec :=
  forkCodec.injective

/-- A literal occurrence `(clauseIdx, litIdx), lit` in a CNF formula. -/
abbrev LitOcc := (ℕ × ℕ) × Literal ℕ

/-- Enumerates all literal occurrences in `φ` with their `(clause, position)` indices. -/
@[expose] def allLitOccs (φ : CNF ℕ) : List LitOcc :=
  φ.zipIdx.flatMap fun p => p.1.zipIdx.map fun q => ((p.2, q.2), q.1)

/-- Positions of all occurrences of variable `v` with opposite polarity `!pol`. -/
@[expose] def oppOccs (occs : List LitOcc) (v : ℕ) (pol : Bool) : List (ℕ × ℕ) :=
  (occs.filter fun o => (o.2.1 == v) && (o.2.2 == !pol)).map Prod.fst

/-- Count of strictly earlier occurrences of `(v, pol)` in `occs` before `(ci, li)`. -/
@[expose] def sameBeforeCount (occs : List LitOcc) (ci li v : ℕ) (pol : Bool) : ℕ :=
  occs.countP fun o =>
    (o.2.1 == v) && (o.2.2 == pol) &&
      (decide (o.1.1 < ci) || ((o.1.1 == ci) && decide (o.1.2 < li)))

/-- Canonically orders a pair of opposite-polarity occurrences with the positive one first. -/
@[expose] def orientPair (ci₁ li₁ ci₂ li₂ : ℕ) (pol : Bool) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if pol then ((ci₁, li₁), (ci₂, li₂)) else ((ci₂, li₂), (ci₁, li₁))

/-- Whether `occ`'s `c₁` terminal is shared with an opposite-polarity occurrence. -/
@[expose] def c₁IsShared (occs : List LitOcc) (occ : LitOcc) : Bool :=
  let opps := oppOccs occs occ.2.1 occ.2.2
  let sidx := sameBeforeCount occs occ.1.1 occ.1.2 occ.2.1 occ.2.2
  decide (0 < opps.length) && (sidx == 0)

/-- Encoded domain constant assigned to `c₁` in the copy of `T` for `occ`. -/
@[expose] def c₁Code (occs : List LitOcc) (occ : LitOcc) : ℕ :=
  let opps := oppOccs occs occ.2.1 occ.2.2
  let sidx := sameBeforeCount occs occ.1.1 occ.1.2 occ.2.1 occ.2.2
  if decide (0 < opps.length) && (sidx == 0) then
    let o0 := opps.getD 0 (0, 0)
    let p := orientPair occ.1.1 occ.1.2 o0.1 o0.2 occ.2.2
    forkCodec (3, p.1.1, p.1.2, p.2.1, p.2.2)
  else
    forkCodec (2, occ.1.1, occ.1.2, 0, 0)

/-- Whether `occ`'s `c₂` terminal is shared with an opposite-polarity occurrence. -/
@[expose] def c₂IsShared (occs : List LitOcc) (occ : LitOcc) : Bool :=
  let opps := oppOccs occs occ.2.1 occ.2.2
  let sidx := sameBeforeCount occs occ.1.1 occ.1.2 occ.2.1 occ.2.2
  decide (1 < opps.length) || (decide (0 < opps.length) && (sidx == 1))

/-- Encoded domain constant assigned to `c₂` in the copy of `T` for `occ`. -/
@[expose] def c₂Code (occs : List LitOcc) (occ : LitOcc) : ℕ :=
  let opps := oppOccs occs occ.2.1 occ.2.2
  let sidx := sameBeforeCount occs occ.1.1 occ.1.2 occ.2.1 occ.2.2
  if decide (1 < opps.length) then
    let o1 := opps.getD 1 (0, 0)
    let p := orientPair occ.1.1 occ.1.2 o1.1 o1.2 occ.2.2
    forkCodec (5, p.1.1, p.1.2, p.2.1, p.2.2)
  else if decide (0 < opps.length) && (sidx == 1) then
    let o0 := opps.getD 0 (0, 0)
    let p := orientPair occ.1.1 occ.1.2 o0.1 o0.2 occ.2.2
    forkCodec (5, p.1.1, p.1.2, p.2.1, p.2.2)
  else
    forkCodec (4, occ.1.1, occ.1.2, 0, 0)

/-- Variable renaming applied to `T` to build the copy associated with literal occurrence `occ`. -/
@[expose] def copySubst (x y z c₀ c₁ c₂ : ℕ) (occs : List LitOcc) (occ : LitOcc) (w : ℕ) : ℕ :=
  if w == x then forkCodec (6, occ.1.1, occ.1.2, 0, 0)
  else if w == y then forkCodec (6, occ.1.1, occ.1.2, 1, 0)
  else if w == z then forkCodec (6, occ.1.1, occ.1.2, 2, 0)
  else if w == c₀ then forkCodec (1, occ.1.1, 0, 0, 0)
  else if w == c₁ then c₁Code occs occ
  else if w == c₂ then c₂Code occs occ
  else forkCodec (0, w, 0, 0, 0)

/-- Dummy partner fact sharing `u`'s key with fresh non-key constants (tag `7`). -/
@[expose] def dummyFact (S : Schema) (side ci li : ℕ) (u : Fact ℕ S.arity) : Fact ℕ S.arity :=
  fun pos => if pos.1 < S.keyArity then u pos else forkCodec (7, side, ci, li, pos.1)

/-- Decidable check that `φ` is a valid non-empty 3-SAT(3) instance. -/
@[expose] def isValid3SAT3 (φ : CNF ℕ) : Bool :=
  (φ.all fun c => decide (c.length ≤ 3)) &&
    (φ.vars.all fun v => decide (φ.vars.count v ≤ 3)) &&
    !(φ.any List.isEmpty)

/-- List of all facts appearing in `T`'s stem, left branch, and right branch. -/
@[expose] def tripathAllFacts {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q) :
    List (Fact ℕ S.arity) :=
  T.stemFacts ++ Tripath.branchFacts T.leftBranch ++ Tripath.branchFacts T.rightBranch

/-- Facts generated for literal occurrence `occ`, including unshared terminal dummy partners. -/
@[expose] def occFacts {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (x y z c₀ c₁ c₂ : ℕ) (occs : List LitOcc) (occ : LitOcc) : List (Fact ℕ S.arity) :=
  let σ := copySubst x y z c₀ c₁ c₂ occs occ
  let main := (tripathAllFacts T).map fun a => fun i => σ (a i)
  let d1 := if !(c₁IsShared occs occ) then
    [dummyFact S 0 occ.1.1 occ.1.2 (fun i => σ (T.u₁ i))] else []
  let d2 := if !(c₂IsShared occs occ) then
    [dummyFact S 1 occ.1.1 occ.1.2 (fun i => σ (T.u₂ i))] else []
  main ++ d1 ++ d2

/-- The database `D[φ]` of `Section 9` (`main.tex:988-1013`), guarded on invalid 3-SAT-3 inputs by
the constant certain-yes database `[T.d, T.e]`. -/
@[expose] def forkDB {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (x y z c₀ c₁ c₂ : ℕ) (φ : CNF ℕ) : List (Fact ℕ S.arity) :=
  if isValid3SAT3 φ then
    let occs := allLitOccs φ
    occs.flatMap (occFacts T x y z c₀ c₁ c₂ occs)
  else
    [T.d, T.e]

/-- Pointwise evaluation of `dummyFact`. -/
theorem dummyFact_apply (S : Schema) (side ci li : ℕ) (u : Fact ℕ S.arity) (pos : Fin S.arity) :
    dummyFact S side ci li u pos =
      if pos.1 < S.keyArity then u pos else forkCodec (7, side, ci, li, pos.1) := rfl

/-- On key positions, `dummyFact` agrees with `u`. -/
theorem dummyFact_apply_of_lt (S : Schema) (side ci li : ℕ) (u : Fact ℕ S.arity)
    {pos : Fin S.arity} (h : pos.1 < S.keyArity) :
    dummyFact S side ci li u pos = u pos := by
  simp [dummyFact, h]

/-- On non-key positions, `dummyFact` uses the fresh tag-`7` constant. -/
theorem dummyFact_apply_of_ge (S : Schema) (side ci li : ℕ) (u : Fact ℕ S.arity)
    {pos : Fin S.arity} (h : S.keyArity ≤ pos.1) :
    dummyFact S side ci li u pos = forkCodec (7, side, ci, li, pos.1) := by
  simp [dummyFact, show ¬(pos.1 < S.keyArity) by omega]

/-- Characterization of valid 3-SAT(3) CNF formulas recognized by `isValid3SAT3`. -/
theorem isValid3SAT3_eq_true_iff {φ : CNF ℕ} :
    isValid3SAT3 φ = true ↔
      (∀ c ∈ φ, c.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 3) ∧ φ.any List.isEmpty = false := by
  simp only [isValid3SAT3, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', and_assoc]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun v => ?_, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, fun v _ => h2 v, h3⟩⟩
  by_cases hv : v ∈ φ.vars
  · exact h2 v hv
  · simp [List.count_eq_zero.2 hv]

/-- `forkDB` on a valid 3-SAT(3) formula flattens `occFacts` over `allLitOccs φ`. -/
theorem forkDB_of_valid {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (x y z c₀ c₁ c₂ : ℕ) {φ : CNF ℕ} (h : isValid3SAT3 φ = true) :
    forkDB T x y z c₀ c₁ c₂ φ =
      (allLitOccs φ).flatMap (occFacts T x y z c₀ c₁ c₂ (allLitOccs φ)) := by
  simp [forkDB, h]

/-- `forkDB` on an invalid 3-SAT(3) formula returns the constant certain-yes database
`[T.d, T.e]`. -/
theorem forkDB_of_invalid {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q)
    (x y z c₀ c₁ c₂ : ℕ) {φ : CNF ℕ} (h : isValid3SAT3 φ = false) :
    forkDB T x y z c₀ c₁ c₂ φ = [T.d, T.e] := by
  simp [forkDB, h]

/-! ### Literal occurrence indexing and sharing invariants -/

/-! ### Properties of `allLitOccs`, `oppOccs`, `sameBeforeCount`, `copySubst`, and `forkProj` -/

private theorem mem_zipIdx_zero_iff {α : Type*} {l : List α} {x : α} {i : ℕ} :
    (x, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, hget⟩
    have hkl : k < l.length := by simpa using hk
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hget
    rcases hget with ⟨rfl, rfl⟩
    exact ⟨hkl, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨i, by simpa using h, by simp⟩

theorem mem_allLitOccs_iff {φ : CNF ℕ} {o : LitOcc} :
    o ∈ allLitOccs φ ↔
      ∃ (hc : o.1.1 < φ.length) (hl : o.1.2 < (φ[o.1.1]'hc).length),
        (φ[o.1.1]'hc)[o.1.2]'hl = o.2 := by
  unfold allLitOccs
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨c, ci⟩, hmem1, ⟨lit, li⟩, hmem2, rfl⟩
    rcases mem_zipIdx_zero_iff.mp hmem1 with ⟨hc, rfl⟩
    rcases mem_zipIdx_zero_iff.mp hmem2 with ⟨hl, rfl⟩
    exact ⟨hc, hl, rfl⟩
  · rintro ⟨hc, hl, heq⟩
    refine ⟨⟨φ[o.1.1]'hc, o.1.1⟩, mem_zipIdx_zero_iff.mpr ⟨hc, rfl⟩,
      ⟨(φ[o.1.1]'hc)[o.1.2]'hl, o.1.2⟩, mem_zipIdx_zero_iff.mpr ⟨hl, rfl⟩,
      Prod.ext rfl heq⟩

theorem allLitOccs_eq_of_fst_eq {φ : CNF ℕ} {o₁ o₂ : LitOcc}
    (h1 : o₁ ∈ allLitOccs φ) (h2 : o₂ ∈ allLitOccs φ) (hf : o₁.1 = o₂.1) : o₁ = o₂ := by
  rcases mem_allLitOccs_iff.mp h1 with ⟨hc1, hl1, he1⟩
  rcases mem_allLitOccs_iff.mp h2 with ⟨hc2, hl2, he2⟩
  apply Prod.ext hf
  rw [← he1, ← he2]
  rcases o₁ with ⟨⟨c1, l1⟩, lit1⟩; rcases o₂ with ⟨⟨c2, l2⟩, lit2⟩
  simp only [Prod.mk.injEq] at hf; rcases hf with ⟨rfl, rfl⟩; rfl

private theorem allLitOccs_pairwise_lt {φ : CNF ℕ} :
    (allLitOccs φ).Pairwise fun o₁ o₂ =>
      o₁.1.1 < o₂.1.1 ∨ (o₁.1.1 = o₂.1.1 ∧ o₁.1.2 < o₂.1.2) := by
  unfold allLitOccs
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro p _
    rw [List.pairwise_map]
    have hp : (p.1.zipIdx).Pairwise fun a b => a.2 < b.2 := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij
      simp only [List.getElem_zipIdx]; omega
    exact hp.imp fun h => Or.inr ⟨rfl, h⟩
  · have hφ : (φ.zipIdx).Pairwise fun a b => a.2 < b.2 := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij
      simp only [List.getElem_zipIdx]; omega
    refine hφ.imp fun h => ?_
    intro x hx y hy
    rcases List.mem_map.mp hx with ⟨a, -, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, -, rfl⟩
    exact Or.inl h

private theorem count_vars_eq_countP_allLitOccs (φ : CNF ℕ) (v : ℕ) :
    φ.vars.count v = (allLitOccs φ).countP fun o => o.2.1 == v := by
  have h1 : (allLitOccs φ).map (fun o => o.2.1) = φ.vars := by
    unfold allLitOccs CNF.vars
    rw [List.map_flatMap]
    have hzip : ∀ (l : List (Literal ℕ)) (n : ℕ), (l.zipIdx n).map Prod.fst = l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a tl ih => intro n; simp [List.zipIdx_cons, ih]
    have hinner : ∀ p : Clause ℕ × ℕ,
        List.map (fun o : LitOcc => o.2.1) (List.map (fun q => ((p.2, q.2), q.1)) p.1.zipIdx) =
          p.1.map Prod.fst := by
      intro p; rw [List.map_map]
      have hcomp : List.map (Prod.fst (β := Bool)) (List.map Prod.fst (p.1.zipIdx 0)) =
          List.map (fun q => q.1.1) p.1.zipIdx := by rw [List.map_map]; rfl
      change List.map (fun q => q.1.1) p.1.zipIdx = p.1.map Prod.fst
      rw [← hcomp, hzip p.1 0]
    simp only [hinner]
    have hflat : ∀ (l : List (Clause ℕ)) (n : ℕ),
        (l.zipIdx n).flatMap (fun p => p.1.map Prod.fst) = l.flatMap (fun c => c.map Prod.fst) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons c tl ih => intro n; simp [List.zipIdx_cons, ih]
    rw [hflat φ 0, List.map_flatten, List.flatMap_def]
  rw [← h1, List.count_eq_countP, List.countP_map]; rfl

private theorem sameBeforeCount_lt_of_pairwise {L : List LitOcc}
    {v : ℕ} {pol : Bool} {o : LitOcc}
    (hfilt : (L.filter fun x => (x.2.1 == v) && (x.2.2 == pol)) = [o]) :
    sameBeforeCount L o.1.1 o.1.2 v pol = 0 := by
  unfold sameBeforeCount
  rw [List.countP_eq_zero]
  intro x hx hpred
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  have hx_f : x ∈ L.filter fun y => (y.2.1 == v) && (y.2.2 == pol) :=
    List.mem_filter.mpr ⟨hx, by simp [hpred.1.1, hpred.1.2]⟩
  rw [hfilt, List.mem_singleton] at hx_f; subst hx_f
  rcases hpred.2 with h | ⟨_, h⟩ <;> omega

private theorem sameBeforeCount_pair_of_pairwise {L : List LitOcc}
    (hpw : L.Pairwise fun o₁ o₂ => o₁.1.1 < o₂.1.1 ∨ (o₁.1.1 = o₂.1.1 ∧ o₁.1.2 < o₂.1.2))
    {v : ℕ} {pol : Bool} {o₀ o₁ : LitOcc}
    (hfilt : (L.filter fun x => (x.2.1 == v) && (x.2.2 == pol)) = [o₀, o₁]) :
    sameBeforeCount L o₀.1.1 o₀.1.2 v pol = 0 ∧
    sameBeforeCount L o₁.1.1 o₁.1.2 v pol = 1 := by
  have hpw_f := hpw.filter (fun x => (x.2.1 == v) && (x.2.2 == pol))
  rw [hfilt] at hpw_f
  have hlt01 : o₀.1.1 < o₁.1.1 ∨ (o₀.1.1 = o₁.1.1 ∧ o₀.1.2 < o₁.1.2) := by simpa using hpw_f
  have hcnt_eq : ∀ ci li,
      sameBeforeCount L ci li v pol =
        (L.filter fun x => (x.2.1 == v) && (x.2.2 == pol)).countP
          (fun o => decide (o.1.1 < ci) || ((o.1.1 == ci) && decide (o.1.2 < li))) := by
    intro ci li; unfold sameBeforeCount
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.filter_filter]
    congr 1; apply List.filter_congr; intro x _; simp [Bool.and_comm, Bool.and_assoc]
  rw [hcnt_eq, hcnt_eq, hfilt]
  constructor
  · simp only [List.countP_cons, List.countP_nil]
    have h1 : (decide (o₁.1.1 < o₀.1.1) || ((o₁.1.1 == o₀.1.1) && decide (o₁.1.2 < o₀.1.2))) =
        false := by
      rcases hlt01 with h | ⟨he, h⟩
      · have h1a : ¬(o₁.1.1 < o₀.1.1) := by omega
        have h1b : (o₁.1.1 == o₀.1.1) = false := beq_false_of_ne (by omega)
        simp [h1a, h1b]
      · have h1a : ¬(o₁.1.1 < o₀.1.1) := by omega
        have h1b : ¬(o₁.1.2 < o₀.1.2) := by omega
        simp [h1a, h1b]
    simp [h1]
  · simp only [List.countP_cons, List.countP_nil]
    have h0 : (decide (o₀.1.1 < o₁.1.1) || ((o₀.1.1 == o₁.1.1) && decide (o₀.1.2 < o₁.1.2))) =
        true := by
      rcases hlt01 with h | ⟨he, h⟩
      · simp [h]
      · simp [he, h]
    simp [h0]

private theorem countP_split_pol (L : List LitOcc) (v : ℕ) (pol : Bool) :
    (L.filter fun o => (o.2.1 == v) && (o.2.2 == pol)).length +
      (L.filter fun o => (o.2.1 == v) && (o.2.2 == !pol)).length =
      L.countP (fun o => o.2.1 == v) := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  cases pol <;>
  · induction L with
    | nil => simp
    | cons a tl ih =>
      cases hv : (a.2.1 == v) <;> cases hb : a.2.2 <;>
        simp only [List.countP_cons, hv, hb] at ih ⊢ <;> simp at ih ⊢ <;> omega

theorem shared_leaf_of_opposite {φ : CNF ℕ}
    (hcnt : ∀ v, φ.vars.count v ≤ 3) {oP oN : LitOcc}
    (hP : oP ∈ allLitOccs φ) (hN : oN ∈ allLitOccs φ) {v : ℕ}
    (hP_lit : oP.2 = (v, true)) (hN_lit : oN.2 = (v, false)) :
    (c₁IsShared (allLitOccs φ) oP = true ∧ c₁IsShared (allLitOccs φ) oN = true ∧
      c₁Code (allLitOccs φ) oP = c₁Code (allLitOccs φ) oN) ∨
    (c₂IsShared (allLitOccs φ) oP = true ∧ c₂IsShared (allLitOccs φ) oN = true ∧
      c₂Code (allLitOccs φ) oP = c₂Code (allLitOccs φ) oN) := by
  let occs := allLitOccs φ
  let P := occs.filter fun o => (o.2.1 == v) && (o.2.2 == true)
  let N := occs.filter fun o => (o.2.1 == v) && (o.2.2 == false)
  have hPN_len : P.length + N.length ≤ 3 := by
    have hsum : P.length + N.length = occs.countP (fun o => o.2.1 == v) :=
      countP_split_pol occs v true
    rw [hsum, ← count_vars_eq_countP_allLitOccs]; exact hcnt v
  have hoP_mem : oP ∈ P := List.mem_filter.mpr ⟨hP, by simp [hP_lit]⟩
  have hoN_mem : oN ∈ N := List.mem_filter.mpr ⟨hN, by simp [hN_lit]⟩
  have hP_pos : 1 ≤ P.length := List.length_pos_of_mem hoP_mem
  have hN_pos : 1 ≤ N.length := List.length_pos_of_mem hoN_mem
  have hoppP : oppOccs (allLitOccs φ) v true = N.map Prod.fst := rfl
  have hoppN : oppOccs (allLitOccs φ) v false = P.map Prod.fst := rfl
  have hpw := allLitOccs_pairwise_lt (φ := φ)
  generalize hP_eq : P = Pl
  generalize hN_eq : N = Nl
  match Pl, Nl with
  | [p0], [n0] =>
    have hp : oP = p0 := by simpa [hP_eq] using hoP_mem
    have hn : oN = n0 := by simpa [hN_eq] using hoN_mem
    rcases hp with rfl; rcases hn with rfl
    have hsP : sameBeforeCount (allLitOccs φ) oP.1.1 oP.1.2 v true = 0 :=
      sameBeforeCount_lt_of_pairwise hP_eq
    have hsN : sameBeforeCount (allLitOccs φ) oN.1.1 oN.1.2 v false = 0 :=
      sameBeforeCount_lt_of_pairwise hN_eq
    have h1 : oppOccs (allLitOccs φ) v true = [oN.1] := by rw [hoppP, hN_eq]; rfl
    have h2 : oppOccs (allLitOccs φ) v false = [oP.1] := by rw [hoppN, hP_eq]; rfl
    left
    unfold c₁IsShared c₁Code; dsimp only
    simp [hP_lit, hN_lit, h1, h2, hsP, hsN, orientPair]
  | [p0], [n0, n1] =>
    have hp : oP = p0 := by simpa [hP_eq] using hoP_mem
    rcases hp with rfl
    have hsP : sameBeforeCount (allLitOccs φ) oP.1.1 oP.1.2 v true = 0 :=
      sameBeforeCount_lt_of_pairwise hP_eq
    have hNs := sameBeforeCount_pair_of_pairwise hpw hN_eq
    have hsN0 : sameBeforeCount (allLitOccs φ) n0.1.1 n0.1.2 v false = 0 := hNs.1
    have hsN1 : sameBeforeCount (allLitOccs φ) n1.1.1 n1.1.2 v false = 1 := hNs.2
    have h1 : oppOccs (allLitOccs φ) v true = [n0.1, n1.1] := by rw [hoppP, hN_eq]; rfl
    have h2 : oppOccs (allLitOccs φ) v false = [oP.1] := by rw [hoppN, hP_eq]; rfl
    have hn : oN = n0 ∨ oN = n1 := by simpa [hN_eq] using hoN_mem
    rcases hn with rfl | rfl
    · left
      unfold c₁IsShared c₁Code; dsimp only
      simp [hP_lit, hN_lit, h1, h2, hsP, hsN0, orientPair]
    · right
      unfold c₂IsShared c₂Code; dsimp only
      simp [hP_lit, hN_lit, h1, h2, hsP, hsN1, orientPair]
  | [p0, p1], [n0] =>
    have hn : oN = n0 := by simpa [hN_eq] using hoN_mem
    rcases hn with rfl
    have hPs := sameBeforeCount_pair_of_pairwise hpw hP_eq
    have hsP0 : sameBeforeCount (allLitOccs φ) p0.1.1 p0.1.2 v true = 0 := hPs.1
    have hsP1 : sameBeforeCount (allLitOccs φ) p1.1.1 p1.1.2 v true = 1 := hPs.2
    have hsN : sameBeforeCount (allLitOccs φ) oN.1.1 oN.1.2 v false = 0 :=
      sameBeforeCount_lt_of_pairwise hN_eq
    have h1 : oppOccs (allLitOccs φ) v true = [oN.1] := by rw [hoppP, hN_eq]; rfl
    have h2 : oppOccs (allLitOccs φ) v false = [p0.1, p1.1] := by rw [hoppN, hP_eq]; rfl
    have hp : oP = p0 ∨ oP = p1 := by simpa [hP_eq] using hoP_mem
    rcases hp with rfl | rfl
    · left
      unfold c₁IsShared c₁Code; dsimp only
      simp [hP_lit, hN_lit, h1, h2, hsP0, hsN, orientPair]
    · right
      unfold c₂IsShared c₂Code; dsimp only
      simp [hP_lit, hN_lit, h1, h2, hsP1, hsN, orientPair]
  | [], _ => rw [hP_eq] at hP_pos; simp at hP_pos
  | _, [] => rw [hN_eq] at hN_pos; simp at hN_pos
  | _ :: _ :: _, _ :: _ :: _ => rw [hP_eq, hN_eq] at hPN_len; simp at hPN_len; omega
  | _ :: _ :: _ :: _, _ :: _ => rw [hP_eq, hN_eq] at hPN_len; simp at hPN_len; omega
  | _ :: _, _ :: _ :: _ :: _ => rw [hP_eq, hN_eq] at hPN_len; simp at hPN_len; omega

theorem c₁Code_spec {φ : CNF ℕ} {o₁ o₂ : LitOcc}
    (h1 : o₁ ∈ allLitOccs φ) (h2 : o₂ ∈ allLitOccs φ)
    (heq : c₁Code (allLitOccs φ) o₁ = c₁Code (allLitOccs φ) o₂) (hne : o₁ ≠ o₂) :
    c₁IsShared (allLitOccs φ) o₁ = true ∧ c₁IsShared (allLitOccs φ) o₂ = true ∧
    o₁.2.1 = o₂.2.1 ∧ o₁.2.2 = !o₂.2.2 := by
  let occs := allLitOccs φ
  unfold c₁Code at heq
  dsimp only at heq
  split_ifs at heq with hs1 hs2 hs2
  · have htup := forkCodec_injective heq
    have hpos1 : 0 < (oppOccs occs o₁.2.1 o₁.2.2).length := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1; exact hs1.1
    have hmem1 : (oppOccs occs o₁.2.1 o₁.2.2).getD 0 (0, 0) ∈ oppOccs occs o₁.2.1 o₁.2.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos1]
      exact List.getElem_mem hpos1
    rcases List.mem_map.mp hmem1 with ⟨op1, hop1_f, hop1_eq⟩
    rw [List.mem_filter] at hop1_f
    rcases hop1_f with ⟨hop1_in, hop1_lit⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hop1_lit
    by_cases hpol : o₁.2.2 = o₂.2.2
    · exfalso
      cases hb : o₁.2.2
      · have hb2 : o₂.2.2 = false := hpol.symm.trans hb
        simp only [orientPair, hb, hb2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at htup
        exact hne (allLitOccs_eq_of_fst_eq h1 h2 (Prod.ext htup.2.2.2.1 htup.2.2.2.2))
      · have hb2 : o₂.2.2 = true := hpol.symm.trans hb
        simp only [orientPair, hb, hb2, ↓reduceIte, Prod.mk.injEq] at htup
        exact hne (allLitOccs_eq_of_fst_eq h1 h2 (Prod.ext htup.2.1 htup.2.2.1))
    · have hopp_pol : o₁.2.2 = !o₂.2.2 := by cases h1b : o₁.2.2 <;> cases h2b : o₂.2.2 <;> simp_all
      have ho2_eq : o₂ = op1 := by
        cases hb : o₁.2.2 <;> cases hb2 : o₂.2.2
        · exact absurd (hb.trans hb2.symm) hpol
        · simp only [orientPair, hb, hb2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at htup
          apply allLitOccs_eq_of_fst_eq h2 hop1_in
          rw [hop1_eq]; simp only [occs, hb]; exact Prod.ext htup.2.1.symm htup.2.2.1.symm
        · simp only [orientPair, hb, hb2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at htup
          apply allLitOccs_eq_of_fst_eq h2 hop1_in
          rw [hop1_eq]; simp only [occs, hb]; exact Prod.ext htup.2.2.2.1.symm htup.2.2.2.2.symm
        · exact absurd (hb.trans hb2.symm) hpol
      subst ho2_eq
      exact ⟨hs1, hs2, hop1_lit.1.symm, hopp_pol⟩
  · have htup := forkCodec_injective heq; simp at htup
  · have htup := forkCodec_injective heq; simp at htup
  · have htup := forkCodec_injective heq; simp only [Prod.mk.injEq] at htup
    exact absurd (allLitOccs_eq_of_fst_eq h1 h2 (Prod.ext htup.2.1 htup.2.2.1)) hne

theorem c₂Code_spec {φ : CNF ℕ} {o₁ o₂ : LitOcc}
    (h1 : o₁ ∈ allLitOccs φ) (h2 : o₂ ∈ allLitOccs φ)
    (heq : c₂Code (allLitOccs φ) o₁ = c₂Code (allLitOccs φ) o₂) (hne : o₁ ≠ o₂) :
    c₂IsShared (allLitOccs φ) o₁ = true ∧ c₂IsShared (allLitOccs φ) o₂ = true ∧
    o₁.2.1 = o₂.2.1 ∧ o₁.2.2 = !o₂.2.2 := by
  let occs := allLitOccs φ
  have hcode_shared : ∀ o : LitOcc, o ∈ occs → c₂IsShared occs o = true →
      ∃ op ∈ occs, op.2.1 = o.2.1 ∧ op.2.2 = !o.2.2 ∧
        let p := orientPair o.1.1 o.1.2 op.1.1 op.1.2 o.2.2
        c₂Code occs o = forkCodec (5, p.1.1, p.1.2, p.2.1, p.2.2) := by
    intro o _ hsh; unfold c₂IsShared at hsh; dsimp only at hsh; unfold c₂Code; dsimp only
    by_cases hgt1 : 1 < (oppOccs occs o.2.1 o.2.2).length
    · have hmem : (oppOccs occs o.2.1 o.2.2).getD 1 (0, 0) ∈ oppOccs occs o.2.1 o.2.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgt1]
        exact List.getElem_mem hgt1
      rcases List.mem_map.mp hmem with ⟨op, hop_f, hop_eq⟩
      rw [List.mem_filter] at hop_f; simp only [Bool.and_eq_true, beq_iff_eq] at hop_f
      refine ⟨op, hop_f.1, hop_f.2.1, hop_f.2.2, ?_⟩
      simp only [hgt1, decide_true, ↓reduceIte, ← hop_eq]
    · have hcond : (decide (0 < (oppOccs occs o.2.1 o.2.2).length) &&
          (sameBeforeCount occs o.1.1 o.1.2 o.2.1 o.2.2 == 1)) = true := by
        rw [decide_eq_false hgt1, Bool.false_or] at hsh; exact hsh
      have hpos : 0 < (oppOccs occs o.2.1 o.2.2).length := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
      have hmem : (oppOccs occs o.2.1 o.2.2).getD 0 (0, 0) ∈ oppOccs occs o.2.1 o.2.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos]
        exact List.getElem_mem hpos
      rcases List.mem_map.mp hmem with ⟨op, hop_f, hop_eq⟩
      rw [List.mem_filter] at hop_f; simp only [Bool.and_eq_true, beq_iff_eq] at hop_f
      refine ⟨op, hop_f.1, hop_f.2.1, hop_f.2.2, ?_⟩
      simp only [decide_eq_false hgt1, Bool.false_eq_true, ↓reduceIte, hcond, ← hop_eq]
  have hcode_unshared : ∀ o : LitOcc, c₂IsShared occs o = false →
      c₂Code occs o = forkCodec (4, o.1.1, o.1.2, 0, 0) := by
    intro o hun; unfold c₂IsShared at hun; dsimp only at hun
    simp only [Bool.or_eq_false_iff] at hun
    unfold c₂Code; dsimp only; simp [hun.1, hun.2]
  cases hs1 : c₂IsShared occs o₁ <;> cases hs2 : c₂IsShared occs o₂
  · rw [hcode_unshared o₁ hs1, hcode_unshared o₂ hs2] at heq
    have htup := forkCodec_injective heq; simp only [Prod.mk.injEq] at htup
    exact absurd (allLitOccs_eq_of_fst_eq h1 h2 (Prod.ext htup.2.1 htup.2.2.1)) hne
  · rcases hcode_shared o₂ h2 hs2 with ⟨_, -, -, -, h2eq⟩
    rw [hcode_unshared o₁ hs1, h2eq] at heq; have htup := forkCodec_injective heq; simp at htup
  · rcases hcode_shared o₁ h1 hs1 with ⟨_, -, -, -, h1eq⟩
    rw [h1eq, hcode_unshared o₂ hs2] at heq; have htup := forkCodec_injective heq; simp at htup
  · rcases hcode_shared o₁ h1 hs1 with ⟨op1, hop1_in, hop1_v, hop1_pol, h1eq⟩
    rcases hcode_shared o₂ h2 hs2 with ⟨_, -, -, -, h2eq⟩
    rw [h1eq, h2eq] at heq; have htup := forkCodec_injective heq
    by_cases hpol : o₁.2.2 = o₂.2.2
    · exfalso
      cases hb : o₁.2.2
      · have hb2 : o₂.2.2 = false := hpol.symm.trans hb
        simp only [orientPair, hb, hb2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at htup
        exact hne (allLitOccs_eq_of_fst_eq h1 h2 (Prod.ext htup.2.2.2.1 htup.2.2.2.2))
      · have hb2 : o₂.2.2 = true := hpol.symm.trans hb
        simp only [orientPair, hb, hb2, ↓reduceIte, Prod.mk.injEq] at htup
        exact hne (allLitOccs_eq_of_fst_eq h1 h2 (Prod.ext htup.2.1 htup.2.2.1))
    · have hopp_pol : o₁.2.2 = !o₂.2.2 := by cases h1b : o₁.2.2 <;> cases h2b : o₂.2.2 <;> simp_all
      have ho2_eq : o₂ = op1 := by
        cases hb : o₁.2.2 <;> cases hb2 : o₂.2.2
        · exact absurd (hb.trans hb2.symm) hpol
        · simp only [orientPair, hb, hb2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at htup
          exact allLitOccs_eq_of_fst_eq h2 hop1_in (Prod.ext htup.2.1.symm htup.2.2.1.symm)
        · simp only [orientPair, hb, hb2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at htup
          exact allLitOccs_eq_of_fst_eq h2 hop1_in (Prod.ext htup.2.2.2.1.symm htup.2.2.2.2.symm)
        · exact absurd (hb.trans hb2.symm) hpol
      subst ho2_eq; exact ⟨rfl, rfl, hop1_v.symm, hopp_pol⟩

/-- Partner existence for any shared `c₁` or `c₂` occurrence under `φ.vars.count v ≤ 3`. -/
theorem exists_partner_of_c₁IsShared {φ : CNF ℕ} {o : LitOcc}
    (hcnt : ∀ v, φ.vars.count v ≤ 3) (ho : o ∈ allLitOccs φ)
    (hsh : c₁IsShared (allLitOccs φ) o = true) :
    ∃ op ∈ allLitOccs φ, op.2.1 = o.2.1 ∧ op.2.2 = !o.2.2 ∧
      c₁Code (allLitOccs φ) op = c₁Code (allLitOccs φ) o := by
  let occs := allLitOccs φ
  let P := occs.filter fun x => (x.2.1 == o.2.1) && (x.2.2 == o.2.2)
  let N := occs.filter fun x => (x.2.1 == o.2.1) && (x.2.2 == !o.2.2)
  have hPN_len : P.length + N.length ≤ 3 := by
    have hsum : P.length + N.length = occs.countP (fun x => x.2.1 == o.2.1) :=
      countP_split_pol occs o.2.1 o.2.2
    rw [hsum, ← count_vars_eq_countP_allLitOccs]; exact hcnt o.2.1
  have ho_P : o ∈ P := List.mem_filter.mpr ⟨ho, by simp⟩
  have hP_pos : 1 ≤ P.length := List.length_pos_of_mem ho_P
  have hN_pos : 1 ≤ N.length := by
    unfold c₁IsShared at hsh
    simp only [oppOccs, List.length_map, Bool.and_eq_true, decide_eq_true_eq] at hsh
    exact hsh.1
  have hpw := allLitOccs_pairwise_lt (φ := φ)
  have hopp_self : oppOccs (allLitOccs φ) o.2.1 o.2.2 = N.map Prod.fst := rfl
  generalize hP_eq : P = Pl
  generalize hN_eq : N = Nl
  match Pl, Nl with
  | [p0], [n0] =>
    have hp : o = p0 := by simpa [hP_eq] using ho_P
    rcases hp with rfl
    have hn0_m := List.mem_filter.mp (by rw [hN_eq]; simp : n0 ∈ N)
    simp only [Bool.and_eq_true, beq_iff_eq] at hn0_m
    have hsP : sameBeforeCount (allLitOccs φ) o.1.1 o.1.2 o.2.1 o.2.2 = 0 :=
      sameBeforeCount_lt_of_pairwise hP_eq
    have hsN : sameBeforeCount (allLitOccs φ) n0.1.1 n0.1.2 n0.2.1 n0.2.2 = 0 := by
      have h := sameBeforeCount_lt_of_pairwise hN_eq; rw [hn0_m.2.1, hn0_m.2.2]; exact h
    have hoppP : oppOccs (allLitOccs φ) o.2.1 o.2.2 = [n0.1] := by rw [hopp_self, hN_eq]; rfl
    have hoppN : oppOccs (allLitOccs φ) n0.2.1 n0.2.2 = [o.1] := by
      have hnot : (!n0.2.2) = o.2.2 := by rw [hn0_m.2.2, Bool.not_not]
      change (occs.filter fun x => (x.2.1 == n0.2.1) && (x.2.2 == !n0.2.2)).map Prod.fst = [o.1]
      simp only [hn0_m.2.1, hnot]; change P.map Prod.fst = [o.1]; rw [hP_eq]; rfl
    refine ⟨n0, hn0_m.1, hn0_m.2.1, hn0_m.2.2, ?_⟩
    unfold c₁Code; dsimp only
    simp only [hoppP, hoppN, hsP, hsN, List.length_cons, List.length_nil, Nat.zero_lt_succ,
      decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.getD_cons_zero]
    cases hb : o.2.2 <;> simp [orientPair, hn0_m.2.2, hb]
  | [p0], [n0, n1] =>
    have hp : o = p0 := by simpa [hP_eq] using ho_P
    rcases hp with rfl
    have hn0_m := List.mem_filter.mp (by rw [hN_eq]; simp : n0 ∈ N)
    simp only [Bool.and_eq_true, beq_iff_eq] at hn0_m
    have hsP : sameBeforeCount (allLitOccs φ) o.1.1 o.1.2 o.2.1 o.2.2 = 0 :=
      sameBeforeCount_lt_of_pairwise hP_eq
    have hNs := sameBeforeCount_pair_of_pairwise hpw hN_eq
    have hsN0 : sameBeforeCount (allLitOccs φ) n0.1.1 n0.1.2 n0.2.1 n0.2.2 = 0 := by
      rw [hn0_m.2.1, hn0_m.2.2]; exact hNs.1
    have hoppP : oppOccs (allLitOccs φ) o.2.1 o.2.2 = [n0.1, n1.1] := by rw [hopp_self, hN_eq]; rfl
    have hoppN : oppOccs (allLitOccs φ) n0.2.1 n0.2.2 = [o.1] := by
      have hnot : (!n0.2.2) = o.2.2 := by rw [hn0_m.2.2, Bool.not_not]
      change (occs.filter fun x => (x.2.1 == n0.2.1) && (x.2.2 == !n0.2.2)).map Prod.fst = [o.1]
      simp only [hn0_m.2.1, hnot]; change P.map Prod.fst = [o.1]; rw [hP_eq]; rfl
    refine ⟨n0, hn0_m.1, hn0_m.2.1, hn0_m.2.2, ?_⟩
    unfold c₁Code; dsimp only
    simp only [hoppP, hoppN, hsP, hsN0, List.length_cons, List.length_nil, Nat.zero_lt_succ,
      decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.getD_cons_zero]
    cases hb : o.2.2 <;> simp [orientPair, hn0_m.2.2, hb]
  | [p0, p1], [n0] =>
    have hn0_m := List.mem_filter.mp (by rw [hN_eq]; simp : n0 ∈ N)
    simp only [Bool.and_eq_true, beq_iff_eq] at hn0_m
    have hPs := sameBeforeCount_pair_of_pairwise hpw hP_eq
    have hsP0 : sameBeforeCount (allLitOccs φ) p0.1.1 p0.1.2 o.2.1 o.2.2 = 0 := hPs.1
    have hsP1 : sameBeforeCount (allLitOccs φ) p1.1.1 p1.1.2 o.2.1 o.2.2 = 1 := hPs.2
    have hsN : sameBeforeCount (allLitOccs φ) n0.1.1 n0.1.2 n0.2.1 n0.2.2 = 0 := by
      have h := sameBeforeCount_lt_of_pairwise hN_eq; rw [hn0_m.2.1, hn0_m.2.2]; exact h
    have hoppP : oppOccs (allLitOccs φ) o.2.1 o.2.2 = [n0.1] := by rw [hopp_self, hN_eq]; rfl
    have hoppN : oppOccs (allLitOccs φ) n0.2.1 n0.2.2 = [p0.1, p1.1] := by
      have hnot : (!n0.2.2) = o.2.2 := by rw [hn0_m.2.2, Bool.not_not]
      change (occs.filter fun x => (x.2.1 == n0.2.1) && (x.2.2 == !n0.2.2)).map Prod.fst =
        [p0.1, p1.1]
      simp only [hn0_m.2.1, hnot]; change P.map Prod.fst = [p0.1, p1.1]; rw [hP_eq]; rfl
    have ho_cases : o = p0 ∨ o = p1 := by simpa [hP_eq] using ho_P
    rcases ho_cases with rfl | rfl
    · refine ⟨n0, hn0_m.1, hn0_m.2.1, hn0_m.2.2, ?_⟩
      unfold c₁Code; dsimp only
      simp only [hoppP, hoppN, hsP0, hsN, List.length_cons, List.length_nil, Nat.zero_lt_succ,
        decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.getD_cons_zero]
      cases hb : o.2.2 <;> simp [orientPair, hn0_m.2.2, hb]
    · exfalso; unfold c₁IsShared at hsh; dsimp only at hsh; simp [hoppP, hsP1] at hsh
  | [], _ => rw [hP_eq] at hP_pos; simp at hP_pos
  | _, [] => rw [hN_eq] at hN_pos; simp at hN_pos
  | _ :: _ :: _, _ :: _ :: _ => rw [hP_eq, hN_eq] at hPN_len; simp at hPN_len; omega
  | _ :: _ :: _ :: _, _ :: _ => rw [hP_eq, hN_eq] at hPN_len; simp at hPN_len; omega
  | _ :: _, _ :: _ :: _ :: _ => rw [hP_eq, hN_eq] at hPN_len; simp at hPN_len; omega

theorem exists_partner_of_c₂IsShared {φ : CNF ℕ} {o : LitOcc}
    (hcnt : ∀ v, φ.vars.count v ≤ 3) (ho : o ∈ allLitOccs φ)
    (hsh : c₂IsShared (allLitOccs φ) o = true) :
    ∃ op ∈ allLitOccs φ, op.2.1 = o.2.1 ∧ op.2.2 = !o.2.2 ∧
      c₂Code (allLitOccs φ) op = c₂Code (allLitOccs φ) o := by
  let occs := allLitOccs φ
  let P := occs.filter fun x => (x.2.1 == o.2.1) && (x.2.2 == o.2.2)
  let N := occs.filter fun x => (x.2.1 == o.2.1) && (x.2.2 == !o.2.2)
  have hPN_len : P.length + N.length ≤ 3 := by
    have hsum : P.length + N.length = occs.countP (fun x => x.2.1 == o.2.1) :=
      countP_split_pol occs o.2.1 o.2.2
    rw [hsum, ← count_vars_eq_countP_allLitOccs]; exact hcnt o.2.1
  have ho_P : o ∈ P := List.mem_filter.mpr ⟨ho, by simp⟩
  have hP_pos : 1 ≤ P.length := List.length_pos_of_mem ho_P
  have hN_pos : 1 ≤ N.length := by
    unfold c₂IsShared at hsh; dsimp only at hsh
    simp only [oppOccs, List.length_map, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hsh
    change 1 ≤ ((allLitOccs φ).filter fun x => (x.2.1 == o.2.1) && (x.2.2 == !o.2.2)).length
    rcases hsh with h | ⟨h, -⟩ <;> omega
  have hpw := allLitOccs_pairwise_lt (φ := φ)
  have hopp_self : oppOccs (allLitOccs φ) o.2.1 o.2.2 = N.map Prod.fst := rfl
  generalize hP_eq : P = Pl
  generalize hN_eq : N = Nl
  match Pl, Nl with
  | [p0], [n0, n1] =>
    have hp : o = p0 := by simpa [hP_eq] using ho_P
    rcases hp with rfl
    have hn1_m := List.mem_filter.mp (by rw [hN_eq]; simp : n1 ∈ N)
    simp only [Bool.and_eq_true, beq_iff_eq] at hn1_m
    have hNs := sameBeforeCount_pair_of_pairwise hpw hN_eq
    have hsN1 : sameBeforeCount (allLitOccs φ) n1.1.1 n1.1.2 n1.2.1 n1.2.2 = 1 := by
      rw [hn1_m.2.1, hn1_m.2.2]; exact hNs.2
    have hoppP : oppOccs (allLitOccs φ) o.2.1 o.2.2 = [n0.1, n1.1] := by rw [hopp_self, hN_eq]; rfl
    have hoppN : oppOccs (allLitOccs φ) n1.2.1 n1.2.2 = [o.1] := by
      have hnot : (!n1.2.2) = o.2.2 := by rw [hn1_m.2.2, Bool.not_not]
      change (occs.filter fun x => (x.2.1 == n1.2.1) && (x.2.2 == !n1.2.2)).map Prod.fst = [o.1]
      simp only [hn1_m.2.1, hnot]; change P.map Prod.fst = [o.1]; rw [hP_eq]; rfl
    refine ⟨n1, hn1_m.1, hn1_m.2.1, hn1_m.2.2, ?_⟩
    unfold c₂Code; dsimp only
    simp only [hoppP, hoppN, hsN1, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.lt_irrefl, decide_false, Nat.zero_lt_succ, decide_true, beq_self_eq_true,
      Bool.and_self, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
      show (1 : ℕ) < 2 by omega]
    cases hb : o.2.2 <;> simp [orientPair, hn1_m.2.2, hb]
  | [p0, p1], [n0] =>
    have hn0_m := List.mem_filter.mp (by rw [hN_eq]; simp : n0 ∈ N)
    simp only [Bool.and_eq_true, beq_iff_eq] at hn0_m
    have hPs := sameBeforeCount_pair_of_pairwise hpw hP_eq
    have hsP0 : sameBeforeCount (allLitOccs φ) p0.1.1 p0.1.2 o.2.1 o.2.2 = 0 := hPs.1
    have hsP1 : sameBeforeCount (allLitOccs φ) p1.1.1 p1.1.2 o.2.1 o.2.2 = 1 := hPs.2
    have hoppP : oppOccs (allLitOccs φ) o.2.1 o.2.2 = [n0.1] := by rw [hopp_self, hN_eq]; rfl
    have hoppN : oppOccs (allLitOccs φ) n0.2.1 n0.2.2 = [p0.1, p1.1] := by
      have hnot : (!n0.2.2) = o.2.2 := by rw [hn0_m.2.2, Bool.not_not]
      change (occs.filter fun x => (x.2.1 == n0.2.1) && (x.2.2 == !n0.2.2)).map Prod.fst =
        [p0.1, p1.1]
      simp only [hn0_m.2.1, hnot]; change P.map Prod.fst = [p0.1, p1.1]; rw [hP_eq]; rfl
    have ho_cases : o = p0 ∨ o = p1 := by simpa [hP_eq] using ho_P
    rcases ho_cases with rfl | rfl
    · exfalso; unfold c₂IsShared at hsh; dsimp only at hsh; simp [hoppP, hsP0] at hsh
    · refine ⟨n0, hn0_m.1, hn0_m.2.1, hn0_m.2.2, ?_⟩
      unfold c₂Code; dsimp only
      simp only [hoppP, hoppN, hsP1, List.length_cons, List.length_nil, Nat.reduceAdd,
        Nat.lt_irrefl, decide_false, Nat.zero_lt_succ, decide_true, beq_self_eq_true,
        Bool.and_self, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        show (1 : ℕ) < 2 by omega]
      cases hb : o.2.2 <;> simp [orientPair, hn0_m.2.2, hb]
  | [p0], [n0] =>
    exfalso
    have hp : o = p0 := by simpa [hP_eq] using ho_P
    rcases hp with rfl
    have hsP : sameBeforeCount (allLitOccs φ) o.1.1 o.1.2 o.2.1 o.2.2 = 0 :=
      sameBeforeCount_lt_of_pairwise hP_eq
    have hoppP : oppOccs (allLitOccs φ) o.2.1 o.2.2 = [n0.1] := by rw [hopp_self, hN_eq]; rfl
    unfold c₂IsShared at hsh; dsimp only at hsh; simp [hoppP, hsP] at hsh
  | [], _ => rw [hP_eq] at hP_pos; simp at hP_pos
  | _, [] => rw [hN_eq] at hN_pos; simp at hN_pos
  | _ :: _ :: _, _ :: _ :: _ => rw [hP_eq, hN_eq] at hPN_len; simp at hPN_len; omega
  | _ :: _ :: _ :: _, _ :: _ => rw [hP_eq, hN_eq] at hPN_len; simp at hPN_len; omega
  | _ :: _, _ :: _ :: _ :: _ => rw [hP_eq, hN_eq] at hPN_len; simp at hPN_len; omega

private def forkTag (n : ℕ) : ℕ :=
  match forkCodec.decode? n with
  | some (t, _, _, _, _) => t
  | none => 99

private theorem forkTag_codec (t a b c d : ℕ) : forkTag (forkCodec (t, a, b, c, d)) = t := by
  simp [forkTag, forkCodec.decode?_apply]

private theorem forkTag_c₁Code (occs : List LitOcc) (occ : LitOcc) :
    forkTag (c₁Code occs occ) = 2 ∨ forkTag (c₁Code occs occ) = 3 := by
  unfold c₁Code; dsimp only; split_ifs
  · right; exact forkTag_codec _ _ _ _ _
  · left; exact forkTag_codec _ _ _ _ _

private theorem forkTag_c₂Code (occs : List LitOcc) (occ : LitOcc) :
    forkTag (c₂Code occs occ) = 4 ∨ forkTag (c₂Code occs occ) = 5 := by
  unfold c₂Code; dsimp only; split_ifs
  · right; exact forkTag_codec _ _ _ _ _
  · right; exact forkTag_codec _ _ _ _ _
  · left; exact forkTag_codec _ _ _ _ _

private theorem forkTag_copySubst_lt_seven (x y z c₀ c₁ c₂ : ℕ) (occs : List LitOcc)
    (occ : LitOcc) (w : ℕ) : forkTag (copySubst x y z c₀ c₁ c₂ occs occ w) < 7 := by
  unfold copySubst
  split_ifs
  · simp [forkTag_codec]
  · simp [forkTag_codec]
  · simp [forkTag_codec]
  · simp [forkTag_codec]
  · rcases forkTag_c₁Code occs occ with h | h <;> omega
  · rcases forkTag_c₂Code occs occ with h | h <;> omega
  · simp [forkTag_codec]

private def forkProj (x y z c₀ c₁ c₂ : ℕ) (n : ℕ) : ℕ :=
  match forkCodec.decode? n with
  | some (0, w, _, _, _) => w
  | some (1, _, _, _, _) => c₀
  | some (2, _, _, _, _) => c₁
  | some (3, _, _, _, _) => c₁
  | some (4, _, _, _, _) => c₂
  | some (5, _, _, _, _) => c₂
  | some (6, _, _, k, _) => if k == 0 then x else if k == 1 then y else z
  | _ => 0

private theorem forkProj_copySubst (x y z c₀ c₁ c₂ : ℕ) (occs : List LitOcc) (occ : LitOcc)
    (w : ℕ) :
    forkProj x y z c₀ c₁ c₂ (copySubst x y z c₀ c₁ c₂ occs occ w) = w := by
  unfold copySubst
  split_ifs with hx hy hz h0 h1 h2
  · simp only [beq_iff_eq] at hx; subst hx; simp [forkProj, forkCodec.decode?_apply]
  · simp only [beq_iff_eq] at hy; subst hy; simp [forkProj, forkCodec.decode?_apply]
  · simp only [beq_iff_eq] at hz; subst hz; simp [forkProj, forkCodec.decode?_apply]
  · simp only [beq_iff_eq] at h0; subst h0; simp [forkProj, forkCodec.decode?_apply]
  · simp only [beq_iff_eq] at h1; subst h1
    unfold c₁Code; dsimp only; split_ifs <;> simp [forkProj, forkCodec.decode?_apply]
  · simp only [beq_iff_eq] at h2; subst h2
    unfold c₂Code; dsimp only; split_ifs <;> simp [forkProj, forkCodec.decode?_apply]
  · simp [forkProj, forkCodec.decode?_apply]

theorem copySubst_injective (x y z c₀ c₁ c₂ : ℕ) (occs : List LitOcc) (occ : LitOcc) :
    Function.Injective (copySubst x y z c₀ c₁ c₂ occs occ) := by
  intro w₁ w₂ h
  have := congrArg (forkProj x y z c₀ c₁ c₂) h
  simpa [forkProj_copySubst] using this

private theorem copySubst_eq_tag6_imp {x y z c₀ c₁ c₂ ci₁ li₁ k : ℕ}
    {occs : List LitOcc} {occ₂ : LitOcc} {w : ℕ}
    (h : copySubst x y z c₀ c₁ c₂ occs occ₂ w = forkCodec (6, ci₁, li₁, k, 0)) :
    occ₂.1 = (ci₁, li₁) := by
  unfold copySubst at h
  split_ifs at h
  · have ht := forkCodec_injective h; simp only [Prod.mk.injEq] at ht
    exact Prod.ext ht.2.1 ht.2.2.1
  · have ht := forkCodec_injective h; simp only [Prod.mk.injEq] at ht
    exact Prod.ext ht.2.1 ht.2.2.1
  · have ht := forkCodec_injective h; simp only [Prod.mk.injEq] at ht
    exact Prod.ext ht.2.1 ht.2.2.1
  · have ht := forkCodec_injective h; simp at ht
  · have htag := congrArg forkTag h; rw [forkTag_codec] at htag
    rcases forkTag_c₁Code occs occ₂ with h2 | h3 <;> omega
  · have htag := congrArg forkTag h; rw [forkTag_codec] at htag
    rcases forkTag_c₂Code occs occ₂ with h4 | h5 <;> omega
  · have ht := forkCodec_injective h; simp at ht

/-! ### Solution, dummy-fact, and block-key characterization of `forkDB` -/

private theorem key_forkTag_lt_seven {S : Schema} {q : Query S} {T : Tripath (α := ℕ) q}
    {x y z c₀ c₁ c₂ : ℕ} {φ : CNF ℕ} (hvalid : isValid3SAT3 φ = true)
    {a : Fact ℕ S.arity} (ha : a ∈ (forkDB T x y z c₀ c₁ c₂ φ).toFinset)
    {w : ℕ} (hw : w ∈ key S a) : forkTag w < 7 := by
  simp only [forkDB, hvalid, ↓reduceIte, List.mem_toFinset, List.mem_flatMap] at ha
  rcases ha with ⟨occ, -, ha_occ⟩
  unfold occFacts at ha_occ
  simp only [List.mem_append, List.mem_map] at ha_occ
  rcases Finset.mem_image.mp hw with ⟨i, -, rfl⟩
  rcases ha_occ with (⟨a₀, -, rfl⟩ | h1) | h2
  · exact forkTag_copySubst_lt_seven _ _ _ _ _ _ _ _ _
  · split_ifs at h1 with hs
    · simp only [List.mem_singleton] at h1; subst h1
      simp only [bkey_apply, dummyFact, i.2, ↓reduceIte]
      exact forkTag_copySubst_lt_seven _ _ _ _ _ _ _ _ _
    · simp at h1
  · split_ifs at h2 with hs
    · simp only [List.mem_singleton] at h2; subst h2
      simp only [bkey_apply, dummyFact, i.2, ↓reduceIte]
      exact forkTag_copySubst_lt_seven _ _ _ _ _ _ _ _ _
    · simp at h2

theorem dummyFact_no_sol_left {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    {T : Tripath (α := ℕ) q} {x y z c₀ c₁ c₂ : ℕ} {φ : CNF ℕ} (hvalid : isValid3SAT3 φ = true)
    {side ci li : ℕ} {u b : Fact ℕ S.arity} (hb : b ∈ (forkDB T x y z c₀ c₁ c₂ φ).toFinset) :
    ¬MatchesPair q (dummyFact S side ci li u) b := by
  intro hsol
  obtain ⟨vB, hvB_kB, hvB_nkA⟩ := exists_keyB_not_keyA htwd
  rcases Finset.mem_image.mp (htwd.2.2.2 hvB_kB) with ⟨j, -, hj⟩
  have hj_ge : S.keyArity ≤ j.1 := by
    by_contra hlt; exact hvB_nkA (Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, hj⟩)
  rcases Finset.mem_image.mp hvB_kB with ⟨i, -, hi⟩
  simp only [bkey_apply] at hi
  rcases hsol with ⟨μ, hμA, hμB⟩
  have hmem : dummyFact S side ci li u j ∈ key S b :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
      simp only [bkey_apply]; rw [← hμB, hi, ← hj, hμA]⟩
  have hlt := key_forkTag_lt_seven hvalid hb hmem
  have hdj : dummyFact S side ci li u j = forkCodec (7, side, ci, li, j.1) := by
    simp [dummyFact, show ¬(j.1 < S.keyArity) by omega]
  rw [hdj, forkTag_codec] at hlt; omega

theorem dummyFact_no_sol_right {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    {T : Tripath (α := ℕ) q} {x y z c₀ c₁ c₂ : ℕ} {φ : CNF ℕ} (hvalid : isValid3SAT3 φ = true)
    {side ci li : ℕ} {u a : Fact ℕ S.arity} (ha : a ∈ (forkDB T x y z c₀ c₁ c₂ φ).toFinset) :
    ¬MatchesPair q a (dummyFact S side ci li u) := by
  intro hsol
  obtain ⟨vA, hvA_kA, hvA_nkB⟩ := exists_keyA_not_keyB htwd
  rcases Finset.mem_image.mp (htwd.2.2.1 hvA_kA) with ⟨j, -, hj⟩
  have hj_ge : S.keyArity ≤ j.1 := by
    by_contra hlt; exact hvA_nkB (Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, hj⟩)
  rcases Finset.mem_image.mp hvA_kA with ⟨i, -, hi⟩
  simp only [bkey_apply] at hi
  rcases hsol with ⟨μ, hμA, hμB⟩
  have hmem : dummyFact S side ci li u j ∈ key S a :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
      simp only [bkey_apply]; rw [← hμA, hi, ← hj, hμB]⟩
  have hlt := key_forkTag_lt_seven hvalid ha hmem
  have hdj : dummyFact S side ci li u j = forkCodec (7, side, ci, li, j.1) := by
    simp [dummyFact, show ¬(j.1 < S.keyArity) by omega]
  rw [hdj, forkTag_codec] at hlt; omega

theorem cross_copy_same_occ {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    {T : Tripath (α := ℕ) q} (hfork : T.IsForkTripath)
    {x y z c₀ c₁ c₂ : ℕ}
    (hx_d : x ∈ key S T.d) (hz_f : z ∈ key S T.f)
    (hx0 : x ∉ key S T.u₀) (hx1 : x ∉ key S T.u₁) (hx2 : x ∉ key S T.u₂)
    (hy0 : y ∉ key S T.u₀) (hy1 : y ∉ key S T.u₁) (hy2 : y ∉ key S T.u₂)
    (hz0 : z ∉ key S T.u₀) (hz1 : z ∉ key S T.u₁) (hz2 : z ∉ key S T.u₂)
    (hsn : T.SolutionNice)
    (hcond3 : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → a ≠ T.u₁ → a ≠ T.u₂ →
      x ∈ key S a ∨ y ∈ key S a ∨ z ∈ key S a)
    (hc0 : c₀ ∈ key S T.u₀) (hc0_u : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → c₀ ∉ key S a)
    (hc1 : c₁ ∈ key S T.u₁) (hc1_u : ∀ a ∈ T.toDatabase, a ≠ T.u₁ → c₁ ∉ key S a)
    (hc2 : c₂ ∈ key S T.u₂)
    {φ : CNF ℕ} {o₁ o₂ : LitOcc} (ho1 : o₁ ∈ allLitOccs φ) (ho2 : o₂ ∈ allLitOccs φ)
    {a b : Fact ℕ S.arity} (ha : a ∈ T.toDatabase) (hb : b ∈ T.toDatabase)
    (hsol : MatchesPair q
      (copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o₁ ∘ a)
      (copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o₂ ∘ b)) :
    o₁ = o₂ ∧ (a, b) ∈ T.enforcedPairs := by
  have hstruct := tripath_keys_distinct_of_nice T hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
    hc0 hc0_u hc1 hc1_u hc2
  have hproj : MatchesPair q a b := by
    have hm := matchesPair_map (forkProj x y z c₀ c₁ c₂) hsol
    have h1 : forkProj x y z c₀ c₁ c₂ ∘ (copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o₁ ∘ a) = a := by
      funext i; exact forkProj_copySubst _ _ _ _ _ _ _ _ _
    have h2 : forkProj x y z c₀ c₁ c₂ ∘ (copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o₂ ∘ b) = b := by
      funext i; exact forkProj_copySubst _ _ _ _ _ _ _ _ _
    rwa [h1, h2] at hm
  have henf : (a, b) ∈ T.enforcedPairs := by
    rcases hsn a ha b hb hproj with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd hproj hfork
    · exact absurd hproj (not_matchesPair_d_f htwd T)
  have hnt := enforcedPair_has_nonterminal T hstruct.1 hstruct.2.1 henf
  have htag6 : ∀ (o : LitOcc) (u : Fact ℕ S.arity), u ∈ T.toDatabase →
      u ≠ T.u₀ → u ≠ T.u₁ → u ≠ T.u₂ →
      ∃ k, forkCodec (6, o.1.1, o.1.2, k, 0) ∈
        key S (copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o ∘ u) := by
    intro o u hu hu0 hu1 hu2
    rcases hcond3 u hu hu0 hu1 hu2 with hxm | hym | hzm
    · exact ⟨0, by rw [key_map]; exact Finset.mem_image.mpr ⟨x, hxm, by simp [copySubst]⟩⟩
    · by_cases hyx : y = x
      · exact ⟨0, by rw [key_map]; exact Finset.mem_image.mpr ⟨y, hym, by simp [copySubst, hyx]⟩⟩
      · exact ⟨1, by rw [key_map]; exact Finset.mem_image.mpr ⟨y, hym, by simp [copySubst, hyx]⟩⟩
    · by_cases hzx : z = x
      · exact ⟨0, by rw [key_map]; exact Finset.mem_image.mpr ⟨z, hzm, by simp [copySubst, hzx]⟩⟩
      · by_cases hzy : z = y
        · have hyx : y ≠ x := hzy ▸ hzx
          exact ⟨1, by
            rw [key_map]; exact Finset.mem_image.mpr ⟨z, hzm, by simp [copySubst, hzy, hyx]⟩⟩
        · exact ⟨2, by
            rw [key_map]; exact Finset.mem_image.mpr ⟨z, hzm, by simp [copySubst, hzx, hzy]⟩⟩
  have hfsteq : o₁.1 = o₂.1 := by
    rcases hnt with ⟨ha0, ha1, ha2⟩ | ⟨hb0, hb1, hb2⟩
    · rcases htag6 o₁ a ha ha0 ha1 ha2 with ⟨k, hk⟩
      obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inl hsol).symm hk
      exact (copySubst_eq_tag6_imp hj).symm
    · rcases htag6 o₂ b hb hb0 hb1 hb2 with ⟨k, hk⟩
      obtain ⟨j, hj⟩ := exists_pos_eq_of_matchesUnord_mem_key htwd (Or.inl hsol) hk
      exact copySubst_eq_tag6_imp hj
  exact ⟨allLitOccs_eq_of_fst_eq ho1 ho2 hfsteq, henf⟩

theorem bkey_copy_u₀_eq {S : Schema} {q : Query S} {T : Tripath (α := ℕ) q}
    {x y z c₀ c₁ c₂ : ℕ}
    (hx0 : x ∉ key S T.u₀) (hy0 : y ∉ key S T.u₀) (hz0 : z ∉ key S T.u₀)
    (hc1_u : ∀ a ∈ T.toDatabase, a ≠ T.u₁ → c₁ ∉ key S a)
    (hc2_u : ∀ a ∈ T.toDatabase, a ≠ T.u₂ → c₂ ∉ key S a)
    (hu01 : T.u₀ ≠ T.u₁) (hu02 : T.u₀ ≠ T.u₂)
    (occs : List LitOcc) {o₁ o₂ : LitOcc} (hci : o₁.1.1 = o₂.1.1) :
    KeyEq S (copySubst x y z c₀ c₁ c₂ occs o₁ ∘ T.u₀)
      (copySubst x y z c₀ c₁ c₂ occs o₂ ∘ T.u₀) := by
  funext i
  have hm : T.u₀ ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S T.u₀ :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  simp only [bkey_apply, Function.comp_apply, copySubst, beq_iff_eq,
    show T.u₀ ⟨i.1, _⟩ ≠ x from fun h => hx0 (h ▸ hm),
    show T.u₀ ⟨i.1, _⟩ ≠ y from fun h => hy0 (h ▸ hm),
    show T.u₀ ⟨i.1, _⟩ ≠ z from fun h => hz0 (h ▸ hm),
    show T.u₀ ⟨i.1, _⟩ ≠ c₁ from fun h => hc1_u T.u₀ T.u₀_mem_toDatabase hu01 (h ▸ hm),
    show T.u₀ ⟨i.1, _⟩ ≠ c₂ from fun h => hc2_u T.u₀ T.u₀_mem_toDatabase hu02 (h ▸ hm),
    ↓reduceIte, hci]

theorem bkey_copy_u₁_eq {S : Schema} {q : Query S} {T : Tripath (α := ℕ) q}
    {x y z c₀ c₁ c₂ : ℕ}
    (hx1 : x ∉ key S T.u₁) (hy1 : y ∉ key S T.u₁) (hz1 : z ∉ key S T.u₁)
    (hc0_u : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → c₀ ∉ key S a)
    (hc2_u : ∀ a ∈ T.toDatabase, a ≠ T.u₂ → c₂ ∉ key S a)
    (hu10 : T.u₁ ≠ T.u₀) (hu12 : T.u₁ ≠ T.u₂)
    (occs : List LitOcc) {o₁ o₂ : LitOcc} (hc1eq : c₁Code occs o₁ = c₁Code occs o₂) :
    KeyEq S (copySubst x y z c₀ c₁ c₂ occs o₁ ∘ T.u₁)
      (copySubst x y z c₀ c₁ c₂ occs o₂ ∘ T.u₁) := by
  funext i
  have hm : T.u₁ ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S T.u₁ :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  simp only [bkey_apply, Function.comp_apply, copySubst, beq_iff_eq,
    show T.u₁ ⟨i.1, _⟩ ≠ x from fun h => hx1 (h ▸ hm),
    show T.u₁ ⟨i.1, _⟩ ≠ y from fun h => hy1 (h ▸ hm),
    show T.u₁ ⟨i.1, _⟩ ≠ z from fun h => hz1 (h ▸ hm),
    show T.u₁ ⟨i.1, _⟩ ≠ c₀ from fun h => hc0_u T.u₁ T.u₁_mem_toDatabase hu10 (h ▸ hm),
    show T.u₁ ⟨i.1, _⟩ ≠ c₂ from fun h => hc2_u T.u₁ T.u₁_mem_toDatabase hu12 (h ▸ hm),
    ↓reduceIte, hc1eq]

theorem bkey_copy_u₂_eq {S : Schema} {q : Query S} {T : Tripath (α := ℕ) q}
    {x y z c₀ c₁ c₂ : ℕ}
    (hx2 : x ∉ key S T.u₂) (hy2 : y ∉ key S T.u₂) (hz2 : z ∉ key S T.u₂)
    (hc0_u : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → c₀ ∉ key S a)
    (hc1_u : ∀ a ∈ T.toDatabase, a ≠ T.u₁ → c₁ ∉ key S a)
    (hu20 : T.u₂ ≠ T.u₀) (hu21 : T.u₂ ≠ T.u₁)
    (occs : List LitOcc) {o₁ o₂ : LitOcc} (hc2eq : c₂Code occs o₁ = c₂Code occs o₂) :
    KeyEq S (copySubst x y z c₀ c₁ c₂ occs o₁ ∘ T.u₂)
      (copySubst x y z c₀ c₁ c₂ occs o₂ ∘ T.u₂) := by
  funext i
  have hm : T.u₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S T.u₂ :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  simp only [bkey_apply, Function.comp_apply, copySubst, beq_iff_eq,
    show T.u₂ ⟨i.1, _⟩ ≠ x from fun h => hx2 (h ▸ hm),
    show T.u₂ ⟨i.1, _⟩ ≠ y from fun h => hy2 (h ▸ hm),
    show T.u₂ ⟨i.1, _⟩ ≠ z from fun h => hz2 (h ▸ hm),
    show T.u₂ ⟨i.1, _⟩ ≠ c₀ from fun h => hc0_u T.u₂ T.u₂_mem_toDatabase hu20 (h ▸ hm),
    show T.u₂ ⟨i.1, _⟩ ≠ c₁ from fun h => hc1_u T.u₂ T.u₂_mem_toDatabase hu21 (h ▸ hm),
    ↓reduceIte, hc2eq]

theorem bkey_dummyFact_eq (S : Schema) (side ci li : ℕ) (u : Fact ℕ S.arity) :
    KeyEq S (dummyFact S side ci li u) u := by
  funext i; simp [bkey_apply, dummyFact, i.2]

theorem keyEq_copy_iff {S : Schema} {q : Query S} {T : Tripath (α := ℕ) q}
    {x y z c₀ c₁ c₂ : ℕ}
    (hx_d : x ∈ key S T.d) (hz_f : z ∈ key S T.f)
    (hx0 : x ∉ key S T.u₀) (hx1 : x ∉ key S T.u₁) (hx2 : x ∉ key S T.u₂)
    (hy0 : y ∉ key S T.u₀) (hy1 : y ∉ key S T.u₁) (hy2 : y ∉ key S T.u₂)
    (hz0 : z ∉ key S T.u₀) (hz1 : z ∉ key S T.u₁) (hz2 : z ∉ key S T.u₂)
    (hcond3 : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → a ≠ T.u₁ → a ≠ T.u₂ →
      x ∈ key S a ∨ y ∈ key S a ∨ z ∈ key S a)
    (hc0 : c₀ ∈ key S T.u₀) (hc0_u : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → c₀ ∉ key S a)
    (hc1 : c₁ ∈ key S T.u₁) (hc1_u : ∀ a ∈ T.toDatabase, a ≠ T.u₁ → c₁ ∉ key S a)
    (hc2 : c₂ ∈ key S T.u₂) (hc2_u : ∀ a ∈ T.toDatabase, a ≠ T.u₂ → c₂ ∉ key S a)
    {φ : CNF ℕ} {o₁ o₂ : LitOcc} (ho1 : o₁ ∈ allLitOccs φ) (ho2 : o₂ ∈ allLitOccs φ)
    {a b : Fact ℕ S.arity} (ha : a ∈ T.toDatabase) (hb : b ∈ T.toDatabase)
    (hkeq : KeyEq S (copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o₁ ∘ a)
      (copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o₂ ∘ b)) :
    KeyEq S a b ∧
      ((a = T.u₀ ∧ b = T.u₀ ∧ o₁.1.1 = o₂.1.1) ∨
       (a = T.u₁ ∧ b = T.u₁ ∧ c₁Code (allLitOccs φ) o₁ = c₁Code (allLitOccs φ) o₂) ∨
       (a = T.u₂ ∧ b = T.u₂ ∧ c₂Code (allLitOccs φ) o₁ = c₂Code (allLitOccs φ) o₂) ∨
       o₁ = o₂) := by
  have hstruct := tripath_keys_distinct_of_nice T hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
    hc0 hc0_u hc1 hc1_u hc2
  rcases hstruct with ⟨-, -, -, -, -, hc0x, hc0y, hc0z, hc1x, hc1y, hc1z, hc2x, hc2y, hc2z,
    hc01, hc02, hc12⟩
  have hproj : KeyEq S a b := by
    funext i
    have hi := congrArg (forkProj x y z c₀ c₁ c₂) (congrFun hkeq i)
    simpa [bkey_apply, forkProj_copySubst] using hi
  refine ⟨hproj, ?_⟩
  by_cases ha0 : a = T.u₀
  · subst ha0
    have hb0 : b = T.u₀ := by
      by_contra hne; exact hc0_u b hb hne (key_eq_of_keyEq hproj ▸ hc0)
    subst hb0; left; refine ⟨rfl, rfl, ?_⟩
    rcases Finset.mem_image.mp hc0 with ⟨i, -, hi⟩
    simp only [bkey_apply] at hi
    have he := congrFun hkeq i
    simp only [bkey_apply, Function.comp_apply, hi, copySubst, beq_iff_eq,
      hc0x, hc0y, hc0z, ↓reduceIte] at he
    have ht := forkCodec_injective he; simp only [Prod.mk.injEq] at ht; exact ht.2.1
  · by_cases ha1 : a = T.u₁
    · subst ha1
      have hb1 : b = T.u₁ := by
        by_contra hne; exact hc1_u b hb hne (key_eq_of_keyEq hproj ▸ hc1)
      subst hb1; right; left; refine ⟨rfl, rfl, ?_⟩
      rcases Finset.mem_image.mp hc1 with ⟨i, -, hi⟩
      simp only [bkey_apply] at hi
      have he := congrFun hkeq i
      simp only [bkey_apply, Function.comp_apply, hi, copySubst, beq_iff_eq,
        hc1x, hc1y, hc1z, hc01.symm, ↓reduceIte] at he
      exact he
    · by_cases ha2 : a = T.u₂
      · subst ha2
        have hb2 : b = T.u₂ := by
          by_contra hne; exact hc2_u b hb hne (key_eq_of_keyEq hproj ▸ hc2)
        subst hb2; right; right; left; refine ⟨rfl, rfl, ?_⟩
        rcases Finset.mem_image.mp hc2 with ⟨i, -, hi⟩
        simp only [bkey_apply] at hi
        have he := congrFun hkeq i
        simp only [bkey_apply, Function.comp_apply, hi, copySubst, beq_iff_eq,
          hc2x, hc2y, hc2z, hc02.symm, hc12.symm, ↓reduceIte] at he
        exact he
      · right; right; right
        have hfsteq : o₁.1 = o₂.1 := by
          rcases hcond3 a ha ha0 ha1 ha2 with hxm | hym | hzm
          · rcases Finset.mem_image.mp hxm with ⟨i, -, hi⟩
            simp only [bkey_apply] at hi
            have he := congrFun hkeq i
            simp only [bkey_apply, Function.comp_apply] at he
            have hlhs : copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o₁
                (a ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) =
                forkCodec (6, o₁.1.1, o₁.1.2, 0, 0) := by rw [hi]; simp [copySubst]
            rw [hlhs] at he
            exact (copySubst_eq_tag6_imp he.symm).symm
          · rcases Finset.mem_image.mp hym with ⟨i, -, hi⟩
            simp only [bkey_apply] at hi
            have he := congrFun hkeq i
            simp only [bkey_apply, Function.comp_apply] at he
            by_cases hyx : y = x
            · have hlhs : copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o₁
                  (a ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) =
                  forkCodec (6, o₁.1.1, o₁.1.2, 0, 0) := by rw [hi]; simp [copySubst, hyx]
              rw [hlhs] at he
              exact (copySubst_eq_tag6_imp he.symm).symm
            · have hlhs : copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o₁
                  (a ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) =
                  forkCodec (6, o₁.1.1, o₁.1.2, 1, 0) := by rw [hi]; simp [copySubst, hyx]
              rw [hlhs] at he
              exact (copySubst_eq_tag6_imp he.symm).symm
          · rcases Finset.mem_image.mp hzm with ⟨i, -, hi⟩
            simp only [bkey_apply] at hi
            have he := congrFun hkeq i
            simp only [bkey_apply, Function.comp_apply] at he
            by_cases hzx : z = x
            · have hlhs : copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o₁
                  (a ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) =
                  forkCodec (6, o₁.1.1, o₁.1.2, 0, 0) := by rw [hi]; simp [copySubst, hzx]
              rw [hlhs] at he
              exact (copySubst_eq_tag6_imp he.symm).symm
            · by_cases hzy : z = y
              · have hyx : y ≠ x := hzy ▸ hzx
                have hlhs : copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o₁
                    (a ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) =
                    forkCodec (6, o₁.1.1, o₁.1.2, 1, 0) := by rw [hi]; simp [copySubst, hzy, hyx]
                rw [hlhs] at he; exact (copySubst_eq_tag6_imp he.symm).symm
              · have hlhs : copySubst x y z c₀ c₁ c₂ (allLitOccs φ) o₁
                    (a ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) =
                    forkCodec (6, o₁.1.1, o₁.1.2, 2, 0) := by rw [hi]; simp [copySubst, hzx, hzy]
                rw [hlhs] at he; exact (copySubst_eq_tag6_imp he.symm).symm
        exact allLitOccs_eq_of_fst_eq ho1 ho2 hfsteq

/-! ### `tripathAllFacts`, `occFacts`, and polynomial-time computability of `forkDB` -/

theorem mem_toDatabase_iff_tripathAllFacts {S : Schema} {q : Query S}
    {T : Tripath (α := ℕ) q} {a : Fact ℕ S.arity} :
    a ∈ T.toDatabase ↔ a ∈ tripathAllFacts T := by
  simp [Tripath.toDatabase_eq_toFinset, tripathAllFacts]

/-- Exact characterization of facts produced by `occFacts` for a literal occurrence `occ`. -/
theorem mem_occFacts_iff {S : Schema} {q : Query S} {T : Tripath (α := ℕ) q}
    {x y z c₀ c₁ c₂ : ℕ} {occs : List LitOcc} {occ : LitOcc} {a : Fact ℕ S.arity} :
    a ∈ occFacts T x y z c₀ c₁ c₂ occs occ ↔
      (∃ a₀ ∈ T.toDatabase, a = copySubst x y z c₀ c₁ c₂ occs occ ∘ a₀) ∨
      (c₁IsShared occs occ = false ∧
        a = dummyFact S 0 occ.1.1 occ.1.2 (copySubst x y z c₀ c₁ c₂ occs occ ∘ T.u₁)) ∨
      (c₂IsShared occs occ = false ∧
        a = dummyFact S 1 occ.1.1 occ.1.2 (copySubst x y z c₀ c₁ c₂ occs occ ∘ T.u₂)) := by
  simp only [occFacts, List.mem_append, List.mem_map, ← mem_toDatabase_iff_tripathAllFacts]
  constructor
  · rintro ((⟨a₀, ha₀, rfl⟩ | h1) | h2)
    · exact Or.inl ⟨a₀, ha₀, rfl⟩
    · split_ifs at h1 with hs
      · simp only [List.mem_singleton] at h1; simp only [Bool.not_eq_true'] at hs
        exact Or.inr (Or.inl ⟨hs, h1⟩)
      · simp at h1
    · split_ifs at h2 with hs
      · simp only [List.mem_singleton] at h2; simp only [Bool.not_eq_true'] at hs
        exact Or.inr (Or.inr ⟨hs, h2⟩)
      · simp at h2
  · rintro (⟨a₀, ha₀, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩)
    · exact Or.inl (Or.inl ⟨a₀, ha₀, rfl⟩)
    · exact Or.inl (Or.inr (by simp [hs]; rfl))
    · exact Or.inr (by simp [hs]; rfl)

private noncomputable abbrev encLitOcc : LitOcc ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encNat encBool)

private theorem computableInPolyTime_forkCodec_u5 :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => forkCodec p)
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      encNat := by
  unfold forkCodec; fun_prop

private theorem computableInPolyTime_allLitOccs :
    ComputableInPolyTime allLitOccs encCNF (encList encLitOcc) := by
  unfold allLitOccs
  have hinner : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ => p.1.zipIdx.map fun q => ((p.2, q.2), q.1))
      (encPair (encList (encPair encNat encBool)) encUnary) (encList encLitOcc) := by
    refine ComputableInPolyTime.mapWithInput
      (encIn := encPair (encList (encPair encNat encBool)) encUnary)
      (encA := encPair (encPair encNat encBool) encUnary) (encB := encLitOcc)
      ((ComputableInPolyTime.zipIdx (encPair encNat encBool)).comp (ComputableInPolyTime.fst _ _))
      ?_
    fun_prop
  have hflat : ComputableInPolyTime
      (fun l : List (Clause ℕ × ℕ) => l.flatMap fun p => p.1.zipIdx.map fun q => ((p.2, q.2), q.1))
      (encList (encPair (encList (encPair encNat encBool)) encUnary)) (encList encLitOcc) := by
    simpa [List.flatMap_def, Function.comp_def] using
      (ComputableInPolyTime.flatten encLitOcc).comp (ComputableInPolyTime.map hinner)
  exact hflat.comp (ComputableInPolyTime.zipIdx (encList (encPair encNat encBool)))

private theorem computableInPolyTime_oppOccs :
    ComputableInPolyTime
      (fun x : List LitOcc × LitOcc => oppOccs x.1 x.2.2.1 x.2.2.2)
      (encPair (encList encLitOcc) encLitOcc)
      (encList (encPair encUnary encUnary)) := by
  unfold oppOccs
  have hfilt : ComputableInPolyTime
      (fun x : List LitOcc × LitOcc =>
        x.1.filter fun o => (o.2.1 == x.2.2.1) && (o.2.2 == !x.2.2.2))
      (encPair (encList encLitOcc) encLitOcc) (encList encLitOcc) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.fst _ _) ?_
    fun_prop
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst (encPair encUnary encUnary)
    (encPair encNat encBool))).comp hfilt

private theorem computableInPolyTime_sameBeforeCount :
    ComputableInPolyTime
      (fun x : List LitOcc × LitOcc =>
        sameBeforeCount x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
      (encPair (encList encLitOcc) encLitOcc) encUnary := by
  unfold sameBeforeCount
  refine ComputableInPolyTime.countPWithInput (ComputableInPolyTime.fst _ _) ?_
  fun_prop

private theorem computableInPolyTime_c₁IsShared :
    ComputableInPolyTime (fun x : List LitOcc × LitOcc => c₁IsShared x.1 x.2)
      (encPair (encList encLitOcc) encLitOcc) encBool := by
  have hopp := computableInPolyTime_oppOccs
  have hsbc := computableInPolyTime_sameBeforeCount
  unfold c₁IsShared; dsimp only; fun_prop

private theorem computableInPolyTime_c₂IsShared :
    ComputableInPolyTime (fun x : List LitOcc × LitOcc => c₂IsShared x.1 x.2)
      (encPair (encList encLitOcc) encLitOcc) encBool := by
  have hopp := computableInPolyTime_oppOccs
  have hsbc := computableInPolyTime_sameBeforeCount
  unfold c₂IsShared; dsimp only; fun_prop

private theorem computableInPolyTime_c₁Code :
    ComputableInPolyTime (fun x : List LitOcc × LitOcc => c₁Code x.1 x.2)
      (encPair (encList encLitOcc) encLitOcc) encNat := by
  have hopp := computableInPolyTime_oppOccs
  have hsbc := computableInPolyTime_sameBeforeCount
  have hcod := computableInPolyTime_forkCodec_u5
  have hget0 : ComputableInPolyTime
      (fun x : List LitOcc × LitOcc => (oppOccs x.1 x.2.2.1 x.2.2.2).getD 0 (0, 0))
      (encPair (encList encLitOcc) encLitOcc) (encPair encUnary encUnary) :=
    ComputableInPolyTime.listGetDWithInput hopp (ComputableInPolyTime.const 0) (0, 0)
  have hsh : ComputableInPolyTime
      (fun x : List LitOcc × LitOcc =>
        let p := orientPair x.2.1.1 x.2.1.2
          ((oppOccs x.1 x.2.2.1 x.2.2.2).getD 0 (0, 0)).1
          ((oppOccs x.1 x.2.2.1 x.2.2.2).getD 0 (0, 0)).2 x.2.2.2
        forkCodec (3, p.1.1, p.1.2, p.2.1, p.2.2))
      (encPair (encList encLitOcc) encLitOcc) encNat := by
    refine hcod.comp ?_; dsimp only [orientPair]; fun_prop
  have hfr : ComputableInPolyTime
      (fun x : List LitOcc × LitOcc => forkCodec (2, x.2.1.1, x.2.1.2, 0, 0))
      (encPair (encList encLitOcc) encLitOcc) encNat :=
    hcod.comp (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun x : List LitOcc × LitOcc =>
        decide (0 < (oppOccs x.1 x.2.2.1 x.2.2.2).length) &&
          (sameBeforeCount x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 == 0))
      (encPair (encList encLitOcc) encLitOcc) encBool := computableInPolyTime_c₁IsShared
  unfold c₁Code; dsimp only
  exact ComputableInPolyTime.ite hcond hsh hfr

private theorem computableInPolyTime_c₂Code :
    ComputableInPolyTime (fun x : List LitOcc × LitOcc => c₂Code x.1 x.2)
      (encPair (encList encLitOcc) encLitOcc) encNat := by
  have hopp := computableInPolyTime_oppOccs
  have hsbc := computableInPolyTime_sameBeforeCount
  have hcod := computableInPolyTime_forkCodec_u5
  have hget0 : ComputableInPolyTime
      (fun x : List LitOcc × LitOcc => (oppOccs x.1 x.2.2.1 x.2.2.2).getD 0 (0, 0))
      (encPair (encList encLitOcc) encLitOcc) (encPair encUnary encUnary) :=
    ComputableInPolyTime.listGetDWithInput hopp (ComputableInPolyTime.const 0) (0, 0)
  have hget1 : ComputableInPolyTime
      (fun x : List LitOcc × LitOcc => (oppOccs x.1 x.2.2.1 x.2.2.2).getD 1 (0, 0))
      (encPair (encList encLitOcc) encLitOcc) (encPair encUnary encUnary) :=
    ComputableInPolyTime.listGetDWithInput hopp (ComputableInPolyTime.const 1) (0, 0)
  have hsh1 : ComputableInPolyTime
      (fun x : List LitOcc × LitOcc =>
        let p := orientPair x.2.1.1 x.2.1.2
          ((oppOccs x.1 x.2.2.1 x.2.2.2).getD 1 (0, 0)).1
          ((oppOccs x.1 x.2.2.1 x.2.2.2).getD 1 (0, 0)).2 x.2.2.2
        forkCodec (5, p.1.1, p.1.2, p.2.1, p.2.2))
      (encPair (encList encLitOcc) encLitOcc) encNat := by
    refine hcod.comp ?_; dsimp only [orientPair]; fun_prop
  have hsh0 : ComputableInPolyTime
      (fun x : List LitOcc × LitOcc =>
        let p := orientPair x.2.1.1 x.2.1.2
          ((oppOccs x.1 x.2.2.1 x.2.2.2).getD 0 (0, 0)).1
          ((oppOccs x.1 x.2.2.1 x.2.2.2).getD 0 (0, 0)).2 x.2.2.2
        forkCodec (5, p.1.1, p.1.2, p.2.1, p.2.2))
      (encPair (encList encLitOcc) encLitOcc) encNat := by
    refine hcod.comp ?_; dsimp only [orientPair]; fun_prop
  have hfr : ComputableInPolyTime
      (fun x : List LitOcc × LitOcc => forkCodec (4, x.2.1.1, x.2.1.2, 0, 0))
      (encPair (encList encLitOcc) encLitOcc) encNat :=
    hcod.comp (by fun_prop)
  have hc1 : ComputableInPolyTime
      (fun x : List LitOcc × LitOcc => decide (1 < (oppOccs x.1 x.2.2.1 x.2.2.2).length))
      (encPair (encList encLitOcc) encLitOcc) encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun x : List LitOcc × LitOcc =>
        decide (0 < (oppOccs x.1 x.2.2.1 x.2.2.2).length) &&
          (sameBeforeCount x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 == 1))
      (encPair (encList encLitOcc) encLitOcc) encBool := by fun_prop
  unfold c₂Code; dsimp only
  exact ComputableInPolyTime.ite hc1 hsh1 (ComputableInPolyTime.ite hc2 hsh0 hfr)

private theorem computableInPolyTime_copySubst_const (x y z c₀ c₁ c₂ w : ℕ) :
    ComputableInPolyTime
      (fun p : List LitOcc × LitOcc => copySubst x y z c₀ c₁ c₂ p.1 p.2 w)
      (encPair (encList encLitOcc) encLitOcc) encNat := by
  have hc1 := computableInPolyTime_c₁Code
  have hc2 := computableInPolyTime_c₂Code
  have hcod := computableInPolyTime_forkCodec_u5
  unfold copySubst
  split_ifs
  · exact hcod.comp (by fun_prop)
  · exact hcod.comp (by fun_prop)
  · exact hcod.comp (by fun_prop)
  · exact hcod.comp (by fun_prop)
  · exact hc1
  · exact hc2
  · exact ComputableInPolyTime.const _

private theorem computableInPolyTime_occFacts {S : Schema} {q : Query S}
    (T : Tripath (α := ℕ) q) (x y z c₀ c₁ c₂ : ℕ) :
    ComputableInPolyTime
      (fun p : List LitOcc × LitOcc => occFacts T x y z c₀ c₁ c₂ p.1 p.2)
      (encPair (encList encLitOcc) encLitOcc) (encDB S.arity) := by
  have hmain : ComputableInPolyTime
      (fun p : List LitOcc × LitOcc =>
        (tripathAllFacts T).map fun a => fun i => copySubst x y z c₀ c₁ c₂ p.1 p.2 (a i))
      (encPair (encList encLitOcc) encLitOcc) (encDB S.arity) :=
    ComputableInPolyTime.mapConst (tripathAllFacts T) fun a _ =>
      ComputableInPolyTime.pi fun i => computableInPolyTime_copySubst_const x y z c₀ c₁ c₂ (a i)
  have hcod := computableInPolyTime_forkCodec_u5
  have hd1_fact : ComputableInPolyTime
      (fun p : List LitOcc × LitOcc =>
        dummyFact S 0 p.2.1.1 p.2.1.2 (fun i => copySubst x y z c₀ c₁ c₂ p.1 p.2 (T.u₁ i)))
      (encPair (encList encLitOcc) encLitOcc) (encFact S.arity) := by
    refine ComputableInPolyTime.pi fun pos => ?_
    unfold dummyFact; dsimp only
    split_ifs
    · exact computableInPolyTime_copySubst_const x y z c₀ c₁ c₂ (T.u₁ pos)
    · exact hcod.comp (by fun_prop)
  have hd2_fact : ComputableInPolyTime
      (fun p : List LitOcc × LitOcc =>
        dummyFact S 1 p.2.1.1 p.2.1.2 (fun i => copySubst x y z c₀ c₁ c₂ p.1 p.2 (T.u₂ i)))
      (encPair (encList encLitOcc) encLitOcc) (encFact S.arity) := by
    refine ComputableInPolyTime.pi fun pos => ?_
    unfold dummyFact; dsimp only
    split_ifs
    · exact computableInPolyTime_copySubst_const x y z c₀ c₁ c₂ (T.u₂ pos)
    · exact hcod.comp (by fun_prop)
  have hsh1 := computableInPolyTime_c₁IsShared
  have hsh2 := computableInPolyTime_c₂IsShared
  unfold occFacts; dsimp only; fun_prop

/-- The fork-gadget database construction `forkDB` is polynomial-time computable. -/
theorem computableInPolyTime_forkDB {S : Schema} {q : Query S}
    (T : Tripath (α := ℕ) q) (x y z c₀ c₁ c₂ : ℕ) :
    ComputableInPolyTime (forkDB T x y z c₀ c₁ c₂) encCNF (encDB S.arity) := by
  have hid : ComputableInPolyTime (fun φ : CNF ℕ => φ) encCNF encCNF :=
    ComputableInPolyTime.id'
  have h1 : ComputableInPolyTime (fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ 3))
      encCNF encBool :=
    ComputableInPolyTime.allWith
      (encP := encBool) (encA := encList (encPair encNat encBool))
      (test := fun p : Bool × Clause ℕ => decide (p.2.length ≤ 3))
      (par := fun _ : CNF ℕ => true) (list := fun φ : CNF ℕ => φ)
      (by fun_prop) (ComputableInPolyTime.const true) hid
  have hvars : ComputableInPolyTime (CNF.vars (V := ℕ)) encCNF (encList encNat) :=
    CNF.computableInPolyTime_vars encNat
  have h2 : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.vars.all fun v => decide (φ.vars.count v ≤ 3))
      encCNF encBool := by
    have hcnt : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.count p.2)
        (encPair (encList encNat) encNat) encUnary :=
      ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _)
    have hle : ComputableInPolyTime (fun p : List ℕ × ℕ => decide (p.1.count p.2 ≤ 3))
        (encPair (encList encNat) encNat) encBool := by fun_prop
    exact ComputableInPolyTime.allWith hle hvars hvars
  have h3 : ComputableInPolyTime (fun φ : CNF ℕ => !(φ.any List.isEmpty)) encCNF encBool := by
    have htest : ComputableInPolyTime (fun p : Bool × Clause ℕ => p.2.isEmpty)
        (encPair encBool (encList (encPair encNat encBool))) encBool := by
      have heq : (fun p : Bool × Clause ℕ => p.2.isEmpty) =
          (fun p : Bool × Clause ℕ => p.2.length == 0) := by
        funext p; cases p.2 <;> rfl
      rw [heq]; fun_prop
    have hany : ComputableInPolyTime (fun φ : CNF ℕ => φ.any List.isEmpty) encCNF encBool :=
      ComputableInPolyTime.anyWith htest (ComputableInPolyTime.const true) hid
    exact ComputableInPolyTime.bool_not.comp hany
  have hvalid : ComputableInPolyTime isValid3SAT3 encCNF encBool := by
    unfold isValid3SAT3
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3
  have hoccs := computableInPolyTime_allLitOccs
  have hflat : ComputableInPolyTime
      (fun φ : CNF ℕ => (allLitOccs φ).flatMap (occFacts T x y z c₀ c₁ c₂ (allLitOccs φ)))
      encCNF (encDB S.arity) :=
    ComputableInPolyTime.flatMapWith
      (computableInPolyTime_occFacts T x y z c₀ c₁ c₂) hoccs hoccs
  have hconst : ComputableInPolyTime
      (fun _ : CNF ℕ => [T.d, T.e]) encCNF (encDB S.arity) :=
    ComputableInPolyTime.const _
  unfold forkDB; dsimp only
  exact ComputableInPolyTime.ite hvalid hflat hconst

end Papers.arxiv_2309_12059
