module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.ConstantDepth
public import Papers.arxiv_2302_13764.TreeCircuits

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Guarded Functional Recursion Syntax and Semantics (`Definitions 4.6, 4.8, 4.9`)

This module defines bounded aggregation (`topTwo`, `Definition 4.8`), guarded recursion coordinates
(`RecCoord`), dynamic auxiliary arity lists (`DynAux`), recursive body terms (`GFRBodyTerm`),
general `GFR^i` and `GFR^i_bound` formulae (`GFRFormula`, `GFRSentence`), well-founded recursive
semantics (`gfrRecVal`, `gfrRecVal_eq`), the language class `GFRClass`, and the base embedding
`foRingExt_subset_gfrClass` (`arxiv_ringcircs.tex:1120-1217`).
-/

namespace Papers.arxiv_2302_13764

open Cslib Cslib.Circuits PaperLib.OrderedRingCircuit

public section

universe u

/-! ## Bounded Aggregation (`topTwo`), Guarded Coordinates, and Auxiliary Signatures -/

/-- Aggregator species appearing in guarded aggregations (`Definition 4.6`). -/
inductive AggKind : Type where
  | sum
  | prod
  | max
  deriving DecidableEq

/-- The subset of `S` consisting of the at most two `<`-largest elements of `S`
(`Definition 4.8`, `arxiv_ringcircs.tex:1196-1207`). -/
def topTwo {α : Type*} [LinearOrder α] (S : Finset α) : Finset α :=
  S.filter fun x => (S.filter fun y => x < y).card ≤ 1

theorem topTwo_subset {α : Type*} [LinearOrder α] (S : Finset α) : topTwo S ⊆ S :=
  Finset.filter_subset _ S

theorem card_topTwo_le_two {α : Type*} [LinearOrder α] (S : Finset α) :
    (topTwo S).card ≤ 2 := by
  by_cases h0 : S.Nonempty
  · let m₁ := S.max' h0
    have hm₁ : m₁ ∈ S := Finset.max'_mem S h0
    by_cases h1 : (S.erase m₁).Nonempty
    · let m₂ := (S.erase m₁).max' h1
      have hm₂E : m₂ ∈ S.erase m₁ := Finset.max'_mem (S.erase m₁) h1
      have hm₂ : m₂ ∈ S := Finset.mem_of_mem_erase hm₂E
      have hm₂Ne : m₂ ≠ m₁ := Finset.ne_of_mem_erase hm₂E
      have hsub : topTwo S ⊆ ({m₁, m₂} : Finset α) := by
        intro x hx
        simp only [topTwo, Finset.mem_filter] at hx
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hlt₁ : x < m₁ := lt_of_le_of_ne (Finset.le_max' S x hx.1) hnot.1
        have hlt₂ : x < m₂ := lt_of_le_of_ne
          (Finset.le_max' (S.erase m₁) x (Finset.mem_erase.mpr ⟨hnot.1, hx.1⟩)) hnot.2
        have hpair : ({m₁, m₂} : Finset α) ⊆ S.filter fun y => x < y := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hm₁, hlt₁⟩
          · exact Finset.mem_filter.mpr ⟨hm₂, hlt₂⟩
        have hcard : 2 ≤ (S.filter fun y => x < y).card := by
          calc 2 = ({m₁, m₂} : Finset α).card := (Finset.card_pair hm₂Ne.symm).symm
            _ ≤ (S.filter fun y => x < y).card := Finset.card_le_card hpair
        omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : topTwo S ⊆ {m₁} := by
        intro x hx
        have hxS : x ∈ S := topTwo_subset S hx
        by_contra hne
        exact h1 ⟨x, Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hxS⟩⟩
      exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h0]
    simp [topTwo]

theorem topTwo_eq_self_of_card_le_two {α : Type*} [LinearOrder α] (S : Finset α)
    (h : S.card ≤ 2) : topTwo S = S := by
  ext x
  simp only [topTwo, Finset.mem_filter, and_iff_left_iff_imp]
  intro hx
  have hsub : (S.filter fun y => x < y) ⊆ S.erase x := by
    intro y hy
    simp only [Finset.mem_filter] at hy
    exact Finset.mem_erase.mpr ⟨ne_of_gt hy.2, hy.1⟩
  have hcard : (S.filter fun y => x < y).card ≤ (S.erase x).card := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at hcard
  omega

/-- Guarded recursion coordinates `(\bar y_1, …, \bar y_i, \bar y_{i+1})` over skeleton `Fin n`:
`i` halving blocks of length `c` plus an unrestricted tail block of length `kExtra`. -/
abbrev RecCoord (n i c kExtra : ℕ) : Type :=
  (Fin i → Fin c → Fin n) × (Fin kExtra → Fin n)

/-- Flatten a `RecCoord` to a single tuple of length `i * c + kExtra`. -/
def recCoordToTuple {n i c kExtra : ℕ} (y : RecCoord n i c kExtra) :
    Fin (i * c + kExtra) → Fin n :=
  Fin.append (fun p : Fin (i * c) => y.1 (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) y.2

theorem recCoordToTuple_right {n i c kExtra : ℕ} (y : RecCoord n i c kExtra) (r : Fin kExtra) :
    recCoordToTuple y (Fin.natAdd (i * c) r) = y.2 r := by
  simp [recCoordToTuple]

/-- Unflatten a tuple of length `i * c + kExtra` back to a `RecCoord`. -/
def tupleToRecCoord {n i c kExtra : ℕ} (t : Fin (i * c + kExtra) → Fin n) :
    RecCoord n i c kExtra :=
  (fun j d => t (Fin.castAdd kExtra (finProdFinEquiv (j, d))),
   fun r => t (Fin.natAdd (i * c) r))

/-- Canonical equivalence between `RecCoord n i c kExtra` and `Fin (i * c + kExtra) → Fin n`. -/
def recCoordEquivTuple (n i c kExtra : ℕ) :
    RecCoord n i c kExtra ≃ (Fin (i * c + kExtra) → Fin n) where
  toFun := recCoordToTuple
  invFun := tupleToRecCoord
  left_inv y := by
    rcases y with ⟨y₁, y₂⟩
    apply Prod.ext
    · funext j d
      simp only [recCoordToTuple, tupleToRecCoord, Fin.append_left]
      rw [Equiv.symm_apply_apply finProdFinEquiv (j, d)]
    · funext r
      simp [recCoordToTuple, tupleToRecCoord]
  right_inv t := by
    funext p
    induction p using Fin.addCases with
    | left p' =>
      simp only [recCoordToTuple, tupleToRecCoord, Fin.append_left]
      congr 1
      exact congrArg (Fin.castAdd kExtra) (Equiv.apply_symm_apply finProdFinEquiv p')
    | right r =>
      simp [recCoordToTuple, tupleToRecCoord]

theorem tupleToRecCoord_recCoordToTuple {n i c kExtra : ℕ} (y : RecCoord n i c kExtra) :
    tupleToRecCoord (recCoordToTuple y) = y :=
  (recCoordEquivTuple n i c kExtra).left_inv y

theorem recCoordToTuple_injective (n i c kExtra : ℕ) :
    Function.Injective (recCoordToTuple (n := n) (i := i) (c := c) (kExtra := kExtra)) :=
  (recCoordEquivTuple n i c kExtra).injective

private theorem recCoordToTuple_val_injective (n i c kExtra : ℕ) :
    Function.Injective (fun y : RecCoord n i c kExtra => tupleVal (recCoordToTuple y)) := by
  intro y₁ y₂ h
  by_cases hn : 0 < n
  · exact (recCoordEquivTuple n i c kExtra).injective (tupleVal_injective hn h)
  · have hn0 : n = 0 := by omega
    subst hn0
    apply (recCoordEquivTuple 0 i c kExtra).injective
    funext p
    exact (recCoordToTuple y₁ p).elim0

/-- Base-`n` lexicographic linear order on `RecCoord n i c kExtra` via `tupleVal`. -/
@[instance_reducible]
noncomputable def recCoordLinearOrder (n i c kExtra : ℕ) : LinearOrder (RecCoord n i c kExtra) :=
  LinearOrder.lift' (fun y => tupleVal (recCoordToTuple y))
    (recCoordToTuple_val_injective n i c kExtra)

/-- Strict lexicographic halving guard on `RecCoord` (`Definition 4.6` + Case-1 zero guard). -/
def recCoordGuard {n i c kExtra : ℕ} (y z : RecCoord n i c kExtra) : Prop :=
  strictLexHalfRel (fun j => tupleVal (y.1 j)) (fun j => tupleVal (z.1 j))

theorem recCoordGuard_iff {n i c kExtra : ℕ} {y z : RecCoord n i c kExtra} :
    recCoordGuard y z ↔
      strictLexHalfRel (fun j => tupleVal (y.1 j)) (fun j => tupleVal (z.1 j)) := by
  rfl

theorem tupleVal_le_pow {n c : ℕ} (t : Fin c → Fin n) : tupleVal t ≤ n ^ c := by
  by_cases hn : n = 0
  · subst hn
    cases c with
    | zero => simp [tupleVal_zero]
    | succ c => exact (t 0).elim0
  · exact le_of_lt (tupleVal_lt (Nat.pos_of_ne_zero hn) t)

/-- Well-foundedness of `recCoordGuard` for all `n : ℕ` (including `n = 0`). -/
theorem recCoordGuard_wf (n i c kExtra : ℕ) :
    WellFounded (fun z y : RecCoord n i c kExtra => recCoordGuard y z) := by
  refine Subrelation.wf ?_
    (InvImage.wf (fun y : RecCoord n i c kExtra => gfrRank (n ^ c) (fun j => tupleVal (y.1 j)))
      Nat.lt_wfRel.wf)
  intro z y hrel
  exact gfrRank_lt_of_strictLexHalfRel (n ^ c) (fun j => tupleVal_le_pow (y.1 j))
    (fun j => tupleVal_le_pow (z.1 j)) hrel

/-- Metafinite signature with no skeleton functions, no skeleton relations, and no input weight
functions — used for input-independent `GFR` guard formulae `ξ` (`arxiv_ringcircs.tex:1138`). -/
abbrev emptyWeightSig : MetafiniteSig where
  skelFun _ := Empty
  skelRel _ := Empty
  weightFun _ := Empty

/-- Input-independent ranked `R`-structure on skeleton `Fin n` over `emptyWeightSig`. -/
abbrev emptyWeightStructure (R : Type u) (n : ℕ) : RankedRStructure R emptyWeightSig where
  Carrier := Fin n
  interpSkelFun f := nomatch f
  interpSkelRel P := nomatch P
  interpWeight X := nomatch X

/-- Dynamic auxiliary signature parameterized by a list `ars : List ℕ` of bound function arities. -/
abbrev DynAux (ars : List ℕ) (k : ℕ) : Type :=
  { j : Fin ars.length // ars[j] = k }

/-- Disjoint sum of static (`Arb R`) and dynamically bound (`GFR`) auxiliary signatures. -/
abbrev SumAux (L_static : ℕ → Type) (ars : List ℕ) : ℕ → Type :=
  fun k => L_static k ⊕ DynAux ars k

/-- Combine static and dynamic auxiliary interpretations on `A`. -/
def sumAuxInterp {R : Type u} {A : Type} {L_static : ℕ → Type} {ars : List ℕ}
    (auxS : AuxInterp R A L_static) (auxD : AuxInterp R A (DynAux ars)) :
    AuxInterp R A (SumAux L_static ars) :=
  fun {_} g args =>
    match g with
    | .inl s => auxS s args
    | .inr d => auxD d args

@[simp]
theorem sumAuxInterp_inl {R : Type u} {A : Type} {L_static : ℕ → Type} {ars : List ℕ}
    (auxS : AuxInterp R A L_static) (auxD : AuxInterp R A (DynAux ars))
    {k : ℕ} (s : L_static k) (args : Fin k → A) :
    sumAuxInterp auxS auxD (.inl s) args = auxS s args := by
  rfl

@[simp]
theorem sumAuxInterp_inr {R : Type u} {A : Type} {L_static : ℕ → Type} {ars : List ℕ}
    (auxS : AuxInterp R A L_static) (auxD : AuxInterp R A (DynAux ars))
    {k : ℕ} (d : DynAux ars k) (args : Fin k → A) :
    sumAuxInterp auxS auxD (.inr d) args = auxD d args := by
  rfl

/-- Prepend a newly bound `ar`-ary function `f` to a dynamic auxiliary interpretation. -/
def consDynInterp {R : Type u} {A : Type} {ar : ℕ} {ars : List ℕ}
    (f : (Fin ar → A) → R) (auxD : AuxInterp R A (DynAux ars)) :
    AuxInterp R A (DynAux (ar :: ars)) :=
  fun {_} ⟨j, hj⟩ args =>
    Fin.cases (motive := fun j : Fin (ars.length + 1) => (ar :: ars)[j] = _ → R)
      (fun h0 => f (args ∘ Fin.cast h0))
      (fun j' hj' => auxD ⟨j', hj'⟩ args)
      j hj

@[simp]
theorem consDynInterp_zero {R : Type u} {A : Type} {ar k : ℕ} {ars : List ℕ}
    (f : (Fin ar → A) → R) (auxD : AuxInterp R A (DynAux ars))
    (h0 : (ar :: ars)[(0 : Fin (ars.length + 1))] = k) (args : Fin k → A) :
    consDynInterp f auxD ⟨0, h0⟩ args = f (args ∘ Fin.cast h0) := by
  rfl

@[simp]
theorem consDynInterp_succ {R : Type u} {A : Type} {ar k : ℕ} {ars : List ℕ}
    (f : (Fin ar → A) → R) (auxD : AuxInterp R A (DynAux ars))
    (j : Fin ars.length) (hj : (ar :: ars)[j.succ] = k) (args : Fin k → A) :
    consDynInterp f auxD ⟨j.succ, hj⟩ args = auxD ⟨j, hj⟩ args := by
  rfl

/-! ## `GFR^i` and `GFR^i_bound` Syntax and Semantics (`Definitions 4.6, 4.8, 4.9`) -/

/-- Flat environment helper assembling `(x : Fin kFix → Fin n)`, `y : RecCoord`, and `m` guarded
coordinates `zs : Fin m → RecCoord` into a single tuple of length
`kFix + (m + 1) * (i * c + kExtra)`. -/
def bodyEnv {n kFix i c kExtra : ℕ} (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) :
    ∀ {m : ℕ}, (Fin m → RecCoord n i c kExtra) → Fin (kFix + (m + 1) * (i * c + kExtra)) → Fin n
  | 0, _ => Fin.append x (recCoordToTuple y) ∘ Fin.cast (by ring)
  | m + 1, zs =>
    (Fin.append (bodyEnv x y (Fin.init zs)) (recCoordToTuple (zs (Fin.last m)))) ∘
      Fin.cast (by ring)

theorem bodyEnv_zero {n kFix i c kExtra : ℕ} (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra)
    (zs : Fin 0 → RecCoord n i c kExtra) :
    bodyEnv x y zs = Fin.append x (recCoordToTuple y) ∘ Fin.cast (by ring) := by
  rfl

theorem bodyEnv_succ {n kFix i c kExtra m : ℕ} (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra)
    (zs : Fin (m + 1) → RecCoord n i c kExtra) :
    bodyEnv x y zs =
      (Fin.append (bodyEnv x y (Fin.init zs)) (recCoordToTuple (zs (Fin.last m)))) ∘
        Fin.cast (by ring) := by
  rfl

/-- Recursive body term `t(\bar x, \bar y_1, …, \bar y_{i+1}, f)` inside a `GFR^i` or
`GFR^i_bound` binding (`Definition 4.6`), indexed by `m`, the number of currently active guarded
aggregation variables `z^{(0)}, …, z^{(m-1)}`. Every recursive call `.recCall idx` refers to an
already-guarded coordinate `z^{(idx)}` and cannot appear inside unguarded aggregators or
quantifiers. -/
inductive GFRBodyTerm (R : Type u) (L_static : ℕ → Type) (ars : List ℕ) (flags : TermFlags)
    (i : ℕ) (bounded : Bool) (kFix c kExtra : ℕ) : ℕ → Type u where
  /-- Any `f`-free `FO_R + SUM + PROD` number term over `(circuitSig, L_static ⊕ DynAux ars)`. -/
  | base {m : ℕ}
      (t : NumTerm R circuitSig (SumAux L_static ars) flags (kFix + (m + 1) * (i * c + kExtra))) :
      GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m
  /-- Recursive call `f(\bar x, z^{(idx)})` to an active guarded coordinate. -/
  | recCall {m : ℕ} (idx : Fin m) :
      GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m
  | add {m : ℕ}
      (t₁ t₂ : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m) :
      GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m
  | mul {m : ℕ}
      (t₁ t₂ : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m) :
      GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m
  | sign {m : ℕ}
      (t : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m) :
      GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m
  | cmpLt {m : ℕ} (h : flags.hasCmp = true)
      (t₁ t₂ : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m) :
      GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m
  /-- Guarded aggregation `A_z . (recCoordGuard y z ∧ ξ(x, y, zs, z)) body` (unbounded when
  `bounded = false`, restricted to `topTwo` when `bounded = true`). The guard formula `ξ` uses
  `emptyWeightSig` and static `L_static` symbols only (no `f_element`, no dynamic symbols). -/
  | guardedAgg {m : ℕ} (agg : AggKind)
      (ξ : FOFormula R emptyWeightSig L_static flags (kFix + (m + 2) * (i * c + kExtra)))
      (body : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra (m + 1)) :
      GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m

/-- Evaluate an aggregator `agg ∈ {sum, prod, max}` over a `Finset S`. -/
noncomputable def evalAgg {R : Type u} [CommRing R] [LinearOrder R] {α : Type*}
    (agg : AggKind) (S : Finset α) (f : α → R) : R :=
  match agg with
  | .sum => ∑ a ∈ S, f a
  | .prod => ∏ a ∈ S, f a
  | .max => if h : S.Nonempty then (S.image f).max' (h.image f) else 0

@[simp]
theorem evalAgg_sum {R : Type u} [CommRing R] [LinearOrder R] {α : Type*}
    (S : Finset α) (f : α → R) : evalAgg .sum S f = ∑ a ∈ S, f a := by rfl

@[simp]
theorem evalAgg_prod {R : Type u} [CommRing R] [LinearOrder R] {α : Type*}
    (S : Finset α) (f : α → R) : evalAgg .prod S f = ∏ a ∈ S, f a := by rfl

theorem evalAgg_max {R : Type u} [CommRing R] [LinearOrder R] {α : Type*}
    (S : Finset α) (f : α → R) :
    evalAgg .max S f = if h : S.Nonempty then (S.image f).max' (h.image f) else 0 := by rfl

/-- Active guarded set of coordinates `z` for a `guardedAgg` node (compile-time constant
depending only on `(n, auxS, x, y, zs)` and independent of the circuit input
`input : Fin n → R`). -/
noncomputable def activeGuardSet {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {flags : TermFlags} {n i c kFix kExtra m : ℕ}
    (bounded : Bool) (auxS : AuxInterp R (Fin n) L_static)
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) (zs : Fin m → RecCoord n i c kExtra)
    (ξ : FOFormula R emptyWeightSig L_static flags (kFix + (m + 2) * (i * c + kExtra))) :
    Finset (RecCoord n i c kExtra) := by
  classical
  let _ := recCoordLinearOrder n i c kExtra
  let S : Finset (RecCoord n i c kExtra) := Finset.univ.filter fun z =>
    recCoordGuard y z ∧ ξ.Realize (emptyWeightStructure R n) auxS (bodyEnv x y (Fin.snoc zs z))
  exact if bounded then topTwo S else S

theorem activeGuardSet_eq {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {flags : TermFlags} {n i c kFix kExtra m : ℕ}
    (bounded : Bool) (auxS : AuxInterp R (Fin n) L_static)
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) (zs : Fin m → RecCoord n i c kExtra)
    (ξ : FOFormula R emptyWeightSig L_static flags (kFix + (m + 2) * (i * c + kExtra)))
    {S : Finset (RecCoord n i c kExtra)}
    (hS : ∀ z, z ∈ S ↔
      recCoordGuard y z ∧
        ξ.Realize (emptyWeightStructure R n) auxS (bodyEnv x y (Fin.snoc zs z))) :
    activeGuardSet bounded auxS x y zs ξ =
      if bounded then @topTwo _ (recCoordLinearOrder n i c kExtra) S else S := by
  classical
  let _ := recCoordLinearOrder n i c kExtra
  have hfilter : (Finset.univ.filter fun z =>
      recCoordGuard y z ∧
        ξ.Realize (emptyWeightStructure R n) auxS (bodyEnv x y (Fin.snoc zs z))) = S := by
    ext z; simp [hS z]
  unfold activeGuardSet
  rw [hfilter]

theorem card_activeGuardSet_bounded {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {flags : TermFlags} {n i c kFix kExtra m : ℕ}
    (auxS : AuxInterp R (Fin n) L_static)
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) (zs : Fin m → RecCoord n i c kExtra)
    (ξ : FOFormula R emptyWeightSig L_static flags (kFix + (m + 2) * (i * c + kExtra))) :
    (activeGuardSet true auxS x y zs ξ).card ≤ 2 := by
  classical
  let _ := recCoordLinearOrder n i c kExtra
  unfold activeGuardSet
  exact card_topTwo_le_two _

theorem mem_activeGuardSet_guard {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {flags : TermFlags} {n i c kFix kExtra m : ℕ}
    {bounded : Bool} {auxS : AuxInterp R (Fin n) L_static}
    {x : Fin kFix → Fin n} {y : RecCoord n i c kExtra} {zs : Fin m → RecCoord n i c kExtra}
    {ξ : FOFormula R emptyWeightSig L_static flags (kFix + (m + 2) * (i * c + kExtra))}
    {z : RecCoord n i c kExtra}
    (hz : z ∈ activeGuardSet bounded auxS x y zs ξ) :
    recCoordGuard y z := by
  classical
  let _ := recCoordLinearOrder n i c kExtra
  unfold activeGuardSet at hz
  cases bounded
  · simp only [Bool.false_eq_true, ↓reduceIte] at hz
    exact (Finset.mem_filter.mp hz).2.1
  · simp only [↓reduceIte] at hz
    have hmem := topTwo_subset _ hz
    exact (Finset.mem_filter.mp hmem).2.1

/-- Evaluate a `GFRBodyTerm` given a table `recTable : RecCoord n i c kExtra → R` for `f(x, ·)`. -/
noncomputable def GFRBodyTerm.eval {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {ars : List ℕ} {flags : TermFlags} {i : ℕ} {bounded : Bool}
    {kFix c kExtra n : ℕ}
    (input : Fin n → R) (auxS : AuxInterp R (Fin n) L_static)
    (auxD : AuxInterp R (Fin n) (DynAux ars))
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra)
    (recTable : RecCoord n i c kExtra → R) :
    ∀ {m : ℕ}, (Fin m → RecCoord n i c kExtra) →
      GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m → R
  | _, zs, .base t => t.eval (circuitStructure input) (sumAuxInterp auxS auxD) (bodyEnv x y zs)
  | _, zs, .recCall idx => recTable (zs idx)
  | _, zs, .add t₁ t₂ => t₁.eval input auxS auxD x y recTable zs +
      t₂.eval input auxS auxD x y recTable zs
  | _, zs, .mul t₁ t₂ => t₁.eval input auxS auxD x y recTable zs *
      t₂.eval input auxS auxD x y recTable zs
  | _, zs, .sign t => signFromOrder R (t.eval input auxS auxD x y recTable zs)
  | _, zs, .cmpLt _ t₁ t₂ =>
    @ite R (t₁.eval input auxS auxD x y recTable zs < t₂.eval input auxS auxD x y recTable zs)
      (Classical.propDecidable _) 1 0
  | _, zs, .guardedAgg agg ξ body =>
    let S := activeGuardSet bounded auxS x y zs ξ
    evalAgg agg S fun z => body.eval input auxS auxD x y recTable (Fin.snoc zs z)

section GFRBodyEvalSimps

variable {R : Type u} [CommRing R] [LinearOrder R] {L_static : ℕ → Type} {ars : List ℕ}
  {flags : TermFlags} {i : ℕ} {bounded : Bool} {kFix c kExtra n m : ℕ}
  (input : Fin n → R) (auxS : AuxInterp R (Fin n) L_static)
  (auxD : AuxInterp R (Fin n) (DynAux ars))
  (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra)
  (recTable : RecCoord n i c kExtra → R) (zs : Fin m → RecCoord n i c kExtra)

@[simp] theorem GFRBodyTerm.eval_base
    (t : NumTerm R circuitSig (SumAux L_static ars) flags (kFix + (m + 1) * (i * c + kExtra))) :
    (GFRBodyTerm.base (i := i) (bounded := bounded) t).eval input auxS auxD x y recTable zs =
      t.eval (circuitStructure input) (sumAuxInterp auxS auxD) (bodyEnv x y zs) := by rfl

@[simp] theorem GFRBodyTerm.eval_recCall (idx : Fin m) :
    (GFRBodyTerm.recCall (R := R) (L_static := L_static) (ars := ars) (flags := flags)
      (i := i) (bounded := bounded) (kFix := kFix) (c := c) (kExtra := kExtra) idx).eval
      input auxS auxD x y recTable zs = recTable (zs idx) := by rfl

@[simp] theorem GFRBodyTerm.eval_add
    (t₁ t₂ : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m) :
    (GFRBodyTerm.add t₁ t₂).eval input auxS auxD x y recTable zs =
      t₁.eval input auxS auxD x y recTable zs + t₂.eval input auxS auxD x y recTable zs := by rfl

@[simp] theorem GFRBodyTerm.eval_mul
    (t₁ t₂ : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m) :
    (GFRBodyTerm.mul t₁ t₂).eval input auxS auxD x y recTable zs =
      t₁.eval input auxS auxD x y recTable zs * t₂.eval input auxS auxD x y recTable zs := by rfl

@[simp] theorem GFRBodyTerm.eval_sign
    (t : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m) :
    (GFRBodyTerm.sign t).eval input auxS auxD x y recTable zs =
      signFromOrder R (t.eval input auxS auxD x y recTable zs) := by rfl

@[simp] theorem GFRBodyTerm.eval_cmpLt (h : flags.hasCmp = true)
    (t₁ t₂ : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m) :
    (GFRBodyTerm.cmpLt h t₁ t₂).eval input auxS auxD x y recTable zs =
      @ite R (t₁.eval input auxS auxD x y recTable zs < t₂.eval input auxS auxD x y recTable zs)
        (Classical.propDecidable _) 1 0 := by rfl

@[simp] theorem GFRBodyTerm.eval_guardedAgg (agg : AggKind)
    (ξ : FOFormula R emptyWeightSig L_static flags (kFix + (m + 2) * (i * c + kExtra)))
    (body : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra (m + 1)) :
    (GFRBodyTerm.guardedAgg agg ξ body).eval input auxS auxD x y recTable zs =
      evalAgg agg (activeGuardSet bounded auxS x y zs ξ)
        (fun z => body.eval input auxS auxD x y recTable (Fin.snoc zs z)) := by rfl

end GFRBodyEvalSimps

/-- `GFRBodyTerm.eval` depends on `recTable` only at coordinates `z` strictly guarded below `y`. -/
theorem GFRBodyTerm.eval_congr_table {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {ars : List ℕ} {flags : TermFlags} {i : ℕ} {bounded : Bool}
    {kFix c kExtra n : ℕ}
    (input : Fin n → R) (auxS : AuxInterp R (Fin n) L_static)
    (auxD : AuxInterp R (Fin n) (DynAux ars))
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra)
    {tab₁ tab₂ : RecCoord n i c kExtra → R}
    (htab : ∀ z, recCoordGuard y z → tab₁ z = tab₂ z) :
    ∀ {m : ℕ} (zs : Fin m → RecCoord n i c kExtra),
      (∀ idx, recCoordGuard y (zs idx)) →
      ∀ (t : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m),
        t.eval input auxS auxD x y tab₁ zs = t.eval input auxS auxD x y tab₂ zs
  | _, _, _, .base _ => rfl
  | _, zs, hzs, .recCall idx => htab (zs idx) (hzs idx)
  | _, zs, hzs, .add t₁ t₂ => by
    simp only [GFRBodyTerm.eval_add,
      GFRBodyTerm.eval_congr_table input auxS auxD x y htab zs hzs t₁,
      GFRBodyTerm.eval_congr_table input auxS auxD x y htab zs hzs t₂]
  | _, zs, hzs, .mul t₁ t₂ => by
    simp only [GFRBodyTerm.eval_mul,
      GFRBodyTerm.eval_congr_table input auxS auxD x y htab zs hzs t₁,
      GFRBodyTerm.eval_congr_table input auxS auxD x y htab zs hzs t₂]
  | _, zs, hzs, .sign t => by
    simp only [GFRBodyTerm.eval_sign,
      GFRBodyTerm.eval_congr_table input auxS auxD x y htab zs hzs t]
  | _, zs, hzs, .cmpLt _ t₁ t₂ => by
    simp only [GFRBodyTerm.eval_cmpLt,
      GFRBodyTerm.eval_congr_table input auxS auxD x y htab zs hzs t₁,
      GFRBodyTerm.eval_congr_table input auxS auxD x y htab zs hzs t₂]
    split_ifs <;> rfl
  | _, zs, hzs, .guardedAgg agg ξ body => by
    simp only [GFRBodyTerm.eval_guardedAgg]
    have hEq : ∀ z ∈ activeGuardSet bounded auxS x y zs ξ,
        body.eval input auxS auxD x y tab₁ (Fin.snoc zs z) =
        body.eval input auxS auxD x y tab₂ (Fin.snoc zs z) := by
      intro z hz
      apply GFRBodyTerm.eval_congr_table input auxS auxD x y htab (Fin.snoc zs z)
      intro idx
      refine Fin.lastCases ?_ (fun j => ?_) idx
      · simpa using mem_activeGuardSet_guard hz
      · simpa using hzs j
    cases agg
    · exact Finset.sum_congr rfl hEq
    · exact Finset.prod_congr rfl hEq
    · dsimp only [evalAgg]
      split_ifs with hne
      · have himg : (activeGuardSet bounded auxS x y zs ξ).image
            (fun z => body.eval input auxS auxD x y tab₁ (Fin.snoc zs z)) =
            (activeGuardSet bounded auxS x y zs ξ).image
            (fun z => body.eval input auxS auxD x y tab₂ (Fin.snoc zs z)) :=
          Finset.image_congr hEq
        congr 1
      · rfl

/-- Unique well-founded solution `f(\bar x, \bar y)` of
`[f(\bar x, \bar y) ≡ body(\bar x, \bar y, f)]` (`Definition 4.6`,
`arxiv_ringcircs.tex:1148-1158`). -/
noncomputable def gfrRecVal {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {ars : List ℕ} {flags : TermFlags} {i : ℕ} {bounded : Bool}
    {kFix c kExtra n : ℕ}
    (body : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra 0)
    (input : Fin n → R) (auxS : AuxInterp R (Fin n) L_static)
    (auxD : AuxInterp R (Fin n) (DynAux ars))
    (x : Fin kFix → Fin n) : RecCoord n i c kExtra → R := by
  classical
  exact (recCoordGuard_wf n i c kExtra).fix fun y ih =>
    body.eval input auxS auxD x y (fun z => if h : recCoordGuard y z then ih z h else 0) Fin.elim0

/-- Fixed-point equation `f(x, y) = body(x, y, f)` (`arxiv_ringcircs.tex:1155`). -/
theorem gfrRecVal_eq {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {ars : List ℕ} {flags : TermFlags} {i : ℕ} {bounded : Bool}
    {kFix c kExtra n : ℕ}
    (body : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra 0)
    (input : Fin n → R) (auxS : AuxInterp R (Fin n) L_static)
    (auxD : AuxInterp R (Fin n) (DynAux ars))
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) :
    gfrRecVal body input auxS auxD x y =
      body.eval input auxS auxD x y (gfrRecVal body input auxS auxD x) Fin.elim0 := by
  classical
  conv_lhs => rw [gfrRecVal, WellFounded.fix_eq]
  refine GFRBodyTerm.eval_congr_table input auxS auxD x y ?_ Fin.elim0 (fun idx => idx.elim0) body
  intro z hz
  simp only [hz, ↓reduceDIte]
  rfl

/-- Flat-argument form of `gfrRecVal` matching `DynAux ((kFix + (i * c + kExtra)) :: ars)`. -/
noncomputable def gfrRecFun {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {ars : List ℕ} {flags : TermFlags} {i : ℕ} {bounded : Bool}
    {kFix c kExtra n : ℕ}
    (body : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra 0)
    (input : Fin n → R) (auxS : AuxInterp R (Fin n) L_static)
    (auxD : AuxInterp R (Fin n) (DynAux ars)) :
    (Fin (kFix + (i * c + kExtra)) → Fin n) → R :=
  fun args =>
    gfrRecVal body input auxS auxD
      (fun j => args (Fin.castAdd (i * c + kExtra) j))
      (tupleToRecCoord (fun j => args (Fin.natAdd kFix j)))

theorem gfrRecFun_apply {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {ars : List ℕ} {flags : TermFlags} {i : ℕ} {bounded : Bool}
    {kFix c kExtra n : ℕ}
    (body : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra 0)
    (input : Fin n → R) (auxS : AuxInterp R (Fin n) L_static)
    (auxD : AuxInterp R (Fin n) (DynAux ars))
    (args : Fin (kFix + (i * c + kExtra)) → Fin n) :
    gfrRecFun body input auxS auxD args =
      gfrRecVal body input auxS auxD
        (fun j => args (Fin.castAdd (i * c + kExtra) j))
        (tupleToRecCoord (fun j => args (Fin.natAdd kFix j))) := by
  rfl

/-- Formula in `FO_R[F] + ... + GFR^i` (`bounded = false`) or `GFR^i_bound` (`bounded = true`),
allowing arbitrary sequences of chained/nested recursion bindings (`Definition 4.6`,
`arxiv_ringcircs.tex:1141-1158`). -/
inductive GFRFormula (R : Type u) (L_static : ℕ → Type) (flags : TermFlags)
    (i : ℕ) (bounded : Bool) : List ℕ → ℕ → Type u where
  | fo {ars : List ℕ} {v : ℕ}
      (φ : FOFormula R circuitSig (SumAux L_static ars) flags v) :
      GFRFormula R L_static flags i bounded ars v
  | recBind {ars : List ℕ} {v : ℕ} (kFix c kExtra : ℕ)
      (body : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra 0)
      (rest : GFRFormula R L_static flags i bounded ((kFix + (i * c + kExtra)) :: ars) v) :
      GFRFormula R L_static flags i bounded ars v

/-- Closed `GFR` sentence with no initially bound dynamic symbols (`ars = []`) and no free
variables (`v = 0`). -/
abbrev GFRSentence (R : Type u) (L_static : ℕ → Type) (flags : TermFlags)
    (i : ℕ) (bounded : Bool) : Type u :=
  GFRFormula R L_static flags i bounded [] 0

/-- Semantics of `GFRFormula` (`Definition 4.6`, `arxiv_ringcircs.tex:1148-1158`). -/
noncomputable def GFRFormula.Realize {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {flags : TermFlags} {i : ℕ} {bounded : Bool} {n : ℕ}
    (input : Fin n → R) (auxS : AuxInterp R (Fin n) L_static) :
    ∀ {ars : List ℕ} {v : ℕ},
      AuxInterp R (Fin n) (DynAux ars) → (Fin v → Fin n) →
      GFRFormula R L_static flags i bounded ars v → Prop
  | _, _, auxD, env, .fo φ =>
    φ.Realize (circuitStructure input) (sumAuxInterp auxS auxD) env
  | _, _, auxD, env, .recBind _ _ _ body rest =>
    rest.Realize input auxS
      (consDynInterp (gfrRecFun body input auxS auxD) auxD) env

@[simp]
theorem GFRFormula.realize_fo {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {flags : TermFlags} {i : ℕ} {bounded : Bool} {n : ℕ}
    (input : Fin n → R) (auxS : AuxInterp R (Fin n) L_static)
    {ars : List ℕ} {v : ℕ} (auxD : AuxInterp R (Fin n) (DynAux ars)) (env : Fin v → Fin n)
    (φ : FOFormula R circuitSig (SumAux L_static ars) flags v) :
    (GFRFormula.fo (i := i) (bounded := bounded) φ).Realize input auxS auxD env ↔
      φ.Realize (circuitStructure input) (sumAuxInterp auxS auxD) env := by
  rfl

@[simp]
theorem GFRFormula.realize_recBind {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {flags : TermFlags} {i : ℕ} {bounded : Bool} {n : ℕ}
    (input : Fin n → R) (auxS : AuxInterp R (Fin n) L_static)
    {ars : List ℕ} {v : ℕ} (auxD : AuxInterp R (Fin n) (DynAux ars)) (env : Fin v → Fin n)
    (kFix c kExtra : ℕ)
    (body : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra 0)
    (rest : GFRFormula R L_static flags i bounded ((kFix + (i * c + kExtra)) :: ars) v) :
    (GFRFormula.recBind kFix c kExtra body rest).Realize input auxS auxD env ↔
      rest.Realize input auxS
        (consDynInterp (gfrRecFun body input auxS auxD) auxD) env := by
  rfl

/-- Language class `FO_R[F] + ... + GFR^i` (`bounded = false`) or `GFR^i_bound` (`bounded = true`)
over an auxiliary function family `F : Set (FinFunc R)` (`Definition 4.6`, `Definition 4.9`,
`Theorem 4.18`). -/
def GFRClass (R : Type u) [CommRing R] [LinearOrder R]
    (F : Set (FinFunc R)) (flags : TermFlags) (i : ℕ) (bounded : Bool) : Set (Language R) :=
  { S : Language R |
    ∃ (L_a : ℕ → Type) (_ : ∀ k, Fintype (L_a k)) (m : ℕ),
      (∀ k ≥ m, IsEmpty (L_a k)) ∧
      ∃ φ : GFRSentence R L_a flags i bounded,
        ∀ n : ℕ, ∃ (idx : Fin n → R) (interp : ∀ {k}, L_a k → (Fin k → R) → R),
          (∀ {k} (g : L_a k), (⟨k, interp g⟩ : FinFunc R) ∈ F) ∧
          ∀ x : Fin n → R,
            List.ofFn x ∈ S ↔
              φ.Realize x (fun {_} g args => interp g (fun j => idx (args j)))
                (fun {_} (d : DynAux [] _) => d.1.elim0) Fin.elim0 }

theorem mem_gfrClass_iff {R : Type u} [CommRing R] [LinearOrder R]
    {F : Set (FinFunc R)} {flags : TermFlags} {i : ℕ} {bounded : Bool} {S : Language R} :
    S ∈ GFRClass R F flags i bounded ↔
      ∃ (L_a : ℕ → Type) (_ : ∀ k, Fintype (L_a k)) (m : ℕ),
        (∀ k ≥ m, IsEmpty (L_a k)) ∧
        ∃ φ : GFRSentence R L_a flags i bounded,
          ∀ n : ℕ, ∃ (idx : Fin n → R) (interp : ∀ {k}, L_a k → (Fin k → R) → R),
            (∀ {k} (g : L_a k), (⟨k, interp g⟩ : FinFunc R) ∈ F) ∧
            ∀ x : Fin n → R,
              List.ofFn x ∈ S ↔
                φ.Realize x (fun {_} g args => interp g (fun j => idx (args j)))
                  (fun {_} (d : DynAux [] _) => d.1.elim0) Fin.elim0 := by
  rfl

/-! ## Embedding `FORingExt` into `GFRClass` -/

private def liftNumTermStatic {R : Type u} {L_a : ℕ → Type} {flags : TermFlags} :
    ∀ {v : ℕ}, NumTerm R circuitSig L_a flags v →
      NumTerm R circuitSig (SumAux L_a []) flags v
  | _, .const c => .const c
  | _, .weightApp X args => .weightApp X args
  | _, .auxApp g args => .auxApp (.inl g) args
  | _, .add t₁ t₂ => .add (liftNumTermStatic t₁) (liftNumTermStatic t₂)
  | _, .mul t₁ t₂ => .mul (liftNumTermStatic t₁) (liftNumTermStatic t₂)
  | _, .sign t => .sign (liftNumTermStatic t)
  | _, .cmpLt h t₁ t₂ => .cmpLt h (liftNumTermStatic t₁) (liftNumTermStatic t₂)
  | _, .sum h k body => .sum h k (liftNumTermStatic body)
  | _, .prod h k body => .prod h k (liftNumTermStatic body)
  | _, .max h k body => .max h k (liftNumTermStatic body)

private theorem eval_liftNumTermStatic {R : Type u} [CommRing R] [LinearOrder R]
    {L_a : ℕ → Type} {flags : TermFlags} {n : ℕ}
    (x : Fin n → R) (auxS : AuxInterp R (Fin n) L_a) (auxD : AuxInterp R (Fin n) (DynAux [])) :
    ∀ {v : ℕ} (t : NumTerm R circuitSig L_a flags v) (env : Fin v → Fin n),
      (liftNumTermStatic t).eval (circuitStructure x) (sumAuxInterp auxS auxD) env =
        t.eval (circuitStructure x) auxS env
  | _, .const _, _ => by simp [liftNumTermStatic]
  | _, .weightApp _ _, _ => by simp [liftNumTermStatic]
  | _, .auxApp _ _, _ => by simp [liftNumTermStatic]
  | _, .add t₁ t₂, env => by
    simp only [liftNumTermStatic, NumTerm.eval_add,
      eval_liftNumTermStatic x auxS auxD t₁ env, eval_liftNumTermStatic x auxS auxD t₂ env]
  | _, .mul t₁ t₂, env => by
    simp only [liftNumTermStatic, NumTerm.eval_mul,
      eval_liftNumTermStatic x auxS auxD t₁ env, eval_liftNumTermStatic x auxS auxD t₂ env]
  | _, .sign t, env => by
    simp only [liftNumTermStatic, NumTerm.eval_sign, eval_liftNumTermStatic x auxS auxD t env]
  | _, .cmpLt _ t₁ t₂, env => by
    simp only [liftNumTermStatic, NumTerm.eval_cmpLt,
      eval_liftNumTermStatic x auxS auxD t₁ env, eval_liftNumTermStatic x auxS auxD t₂ env]
    split_ifs <;> rfl
  | _, .sum _ _ body, env => by
    simp only [liftNumTermStatic, NumTerm.eval_sum]
    exact Finset.sum_congr rfl fun tup _ =>
      eval_liftNumTermStatic x auxS auxD body (Fin.append env tup)
  | _, .prod _ _ body, env => by
    simp only [liftNumTermStatic, NumTerm.eval_prod]
    exact Finset.prod_congr rfl fun tup _ =>
      eval_liftNumTermStatic x auxS auxD body (Fin.append env tup)
  | _, .max _ _ body, env => by
    simp only [liftNumTermStatic, NumTerm.eval_max]
    congr 1
    funext tup
    exact eval_liftNumTermStatic x auxS auxD body (Fin.append env tup)

private def liftFormulaStatic {R : Type u} {L_a : ℕ → Type} {flags : TermFlags} :
    ∀ {v : ℕ}, FOFormula R circuitSig L_a flags v →
      FOFormula R circuitSig (SumAux L_a []) flags v
  | _, .idxEq h₁ h₂ => .idxEq h₁ h₂
  | _, .idxLt h₁ h₂ => .idxLt h₁ h₂
  | _, .relApp P _ => nomatch P
  | _, .numEq t₁ t₂ => .numEq (liftNumTermStatic t₁) (liftNumTermStatic t₂)
  | _, .numLt t₁ t₂ => .numLt (liftNumTermStatic t₁) (liftNumTermStatic t₂)
  | _, .not φ => .not (liftFormulaStatic φ)
  | _, .and φ ψ => .and (liftFormulaStatic φ) (liftFormulaStatic ψ)
  | _, .or φ ψ => .or (liftFormulaStatic φ) (liftFormulaStatic ψ)
  | _, .imp φ ψ => .imp (liftFormulaStatic φ) (liftFormulaStatic ψ)
  | _, .iff φ ψ => .iff (liftFormulaStatic φ) (liftFormulaStatic ψ)
  | _, .ex φ => .ex (liftFormulaStatic φ)
  | _, .all φ => .all (liftFormulaStatic φ)

private theorem realize_liftFormulaStatic {R : Type u} [CommRing R] [LinearOrder R]
    {L_a : ℕ → Type} {flags : TermFlags} {n : ℕ}
    (x : Fin n → R) (auxS : AuxInterp R (Fin n) L_a) (auxD : AuxInterp R (Fin n) (DynAux [])) :
    ∀ {v : ℕ} (φ : FOFormula R circuitSig L_a flags v) (env : Fin v → Fin n),
      (liftFormulaStatic φ).Realize (circuitStructure x) (sumAuxInterp auxS auxD) env ↔
        φ.Realize (circuitStructure x) auxS env
  | _, .idxEq _ _, _ => by simp [liftFormulaStatic]
  | _, .idxLt _ _, _ => by simp [liftFormulaStatic]
  | _, .relApp P _, _ => nomatch P
  | _, .numEq t₁ t₂, env => by
    simp only [liftFormulaStatic, FOFormula.realize_numEq,
      eval_liftNumTermStatic x auxS auxD t₁ env, eval_liftNumTermStatic x auxS auxD t₂ env]
  | _, .numLt t₁ t₂, env => by
    simp only [liftFormulaStatic, FOFormula.realize_numLt,
      eval_liftNumTermStatic x auxS auxD t₁ env, eval_liftNumTermStatic x auxS auxD t₂ env]
  | _, .not φ, env => by
    simp only [liftFormulaStatic, FOFormula.realize_not,
      realize_liftFormulaStatic x auxS auxD φ env]
  | _, .and φ ψ, env => by
    simp only [liftFormulaStatic, FOFormula.realize_and,
      realize_liftFormulaStatic x auxS auxD φ env, realize_liftFormulaStatic x auxS auxD ψ env]
  | _, .or φ ψ, env => by
    simp only [liftFormulaStatic, FOFormula.realize_or,
      realize_liftFormulaStatic x auxS auxD φ env, realize_liftFormulaStatic x auxS auxD ψ env]
  | _, .imp φ ψ, env => by
    simp only [liftFormulaStatic, FOFormula.realize_imp,
      realize_liftFormulaStatic x auxS auxD φ env, realize_liftFormulaStatic x auxS auxD ψ env]
  | _, .iff φ ψ, env => by
    simp only [liftFormulaStatic, FOFormula.realize_iff,
      realize_liftFormulaStatic x auxS auxD φ env, realize_liftFormulaStatic x auxS auxD ψ env]
  | _, .ex φ, env => by
    simp only [liftFormulaStatic, FOFormula.realize_ex]
    exact exists_congr fun a => realize_liftFormulaStatic x auxS auxD φ (Fin.snoc env a)
  | _, .all φ, env => by
    simp only [liftFormulaStatic, FOFormula.realize_all]
    exact forall_congr' fun a => realize_liftFormulaStatic x auxS auxD φ (Fin.snoc env a)

/-- Base logic `FO_R[F] + ...` embeds into `GFRClass` with zero recursion bindings. -/
theorem foRingExt_subset_gfrClass {R : Type u} [CommRing R] [LinearOrder R]
    (F : Set (FinFunc R)) (flags : TermFlags) (i : ℕ) (bounded : Bool) :
    FORingExt R F flags ⊆ GFRClass R F flags i bounded := by
  intro S hS
  rw [mem_foringExt_iff] at hS
  obtain ⟨L_a, hfin, m, hm, φ, hφ⟩ := hS
  rw [mem_gfrClass_iff]
  refine ⟨L_a, hfin, m, hm, GFRFormula.fo (liftFormulaStatic φ), fun n => ?_⟩
  obtain ⟨idx, interp, hF, hdec⟩ := hφ n
  refine ⟨idx, interp, hF, fun x => ?_⟩
  rw [hdec x, GFRFormula.realize_fo]
  exact (realize_liftFormulaStatic x _ _ φ Fin.elim0).symm

end

end Papers.arxiv_2302_13764
