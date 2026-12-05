module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Vilmin, Pierre Faure--Giovagnoli,
   Jean-Marc Petit, Vasile-Marian Scuturici, "Functional Dependencies with Predicates: What
   Makes the $g_3$-error Easy to Compute?", arXiv:2306.09006, https://arxiv.org/abs/2306.09006.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2306_09006.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.List.SelectDistinct
import Mathlib.Data.List.GetD

/-!
# Encoded Error Validation Problem with Predicates (EVPP) and NP Membership

Computational formulation of the Error Validation Problem with Predicates (`EVPP`) from
Sections 3–6 and Appendix A (`main.tex:919-929`) of `arXiv:2306.09006`, using canonical
`CslibFrontier` Turing-machine complexity classes (`Cslib.Complexity.P`, `Cslib.Complexity.NP`,
`Cslib.Complexity.NPComplete`) and binary encodings.

## Main definitions

* `Papers.arxiv_2306_09006.FinPredicate`, `encFinPredicate`: finite binary predicate on a finite
  domain of natural numbers, with polynomial-time checkers for reflexivity, symmetry, transitivity,
  antisymmetry, totality, partial orders, total orders, and equality.
* `Papers.arxiv_2306_09006.EVPPInstance`, `encEVPPInstance`: encoded instance
  `(R, Φ, r, X → A, k)` with binary encoding via `enc_structure` and `Turing.MultiTapeTM.encRat`.
* `Papers.arxiv_2306_09006.EVPPInstance.WellFormed`, `toPreds`, `toRelation`, `toFD`: exact
  semantic lifting of an encoded instance to the abstract database objects of `Defs.lean`.
* `Papers.arxiv_2306_09006.EVPP` and its predicate-property restrictions `EVPP_symTra`,
  `EVPP_symRef`, `EVPP_traRefAsym`, `EVPP_orderedFD`, `EVPP_lhsTraRhsTotal`, `EVPP_totalOrder`,
  and `EVP_equality`.

## Main results

* `Papers.arxiv_2306_09006.EVPP_mem_NP`: general `EVPP` belongs to `NP`
  (Appendix A, `main.tex:919-929`).
* `Papers.arxiv_2306_09006.EVPP_symRef_mem_NP`, `EVPP_traRefAsym_mem_NP`,
  `EVPP_orderedFD_mem_NP`: `NP` membership for the restricted predicate classes.
-/

public section

namespace Papers.arxiv_2306_09006

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Finite predicates and polynomial-time property checkers -/

/-- A binary predicate on a finite domain of natural numbers, given by its domain list and list of
ordered pairs where the predicate evaluates to `true`. -/
@[ext]
structure FinPredicate where
  /-- Declared elements of the attribute domain `dom(A)` (mathematical domain is `dom.toFinset`). -/
  dom : List ℕ
  /-- Ordered pairs `(x, y)` on which the predicate evaluates to `true`. -/
  pairs : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `FinPredicate` via framed lists of binary naturals and pairs. -/
enc_structure encFinPredicate : FinPredicate where
  dom : (encList encNat),
  pairs : (encList (encPair encNat encNat))

namespace FinPredicate

/-- Propositional relation represented by `p`. -/
def Rel (p : FinPredicate) (x y : ℕ) : Prop :=
  (x, y) ∈ p.pairs

theorem rel_iff {p : FinPredicate} {x y : ℕ} : p.Rel x y ↔ (x, y) ∈ p.pairs := Iff.rfl

/-- Executable Boolean evaluation of `p` on `(x, y)`. -/
def eval (p : FinPredicate) (x y : ℕ) : Bool :=
  decide ((x, y) ∈ p.pairs)

theorem eval_eq_true_iff {p : FinPredicate} {x y : ℕ} : p.eval x y = true ↔ p.Rel x y := by
  simp only [eval, Rel, decide_eq_true_eq]

/-- Reflexivity on `p.dom`. -/
def IsRefl (p : FinPredicate) : Prop :=
  ∀ x ∈ p.dom, p.Rel x x

/-- Symmetry on `p.dom`. -/
def IsSymm (p : FinPredicate) : Prop :=
  ∀ x ∈ p.dom, ∀ y ∈ p.dom, p.Rel x y → p.Rel y x

/-- Transitivity on `p.dom`. -/
def IsTrans (p : FinPredicate) : Prop :=
  ∀ x ∈ p.dom, ∀ y ∈ p.dom, ∀ z ∈ p.dom, p.Rel x y → p.Rel y z → p.Rel x z

/-- Antisymmetry on `p.dom`. -/
def IsAntisymm (p : FinPredicate) : Prop :=
  ∀ x ∈ p.dom, ∀ y ∈ p.dom, p.Rel x y → p.Rel y x → x = y

/-- Totality on `p.dom`. -/
def IsTotal (p : FinPredicate) : Prop :=
  ∀ x ∈ p.dom, ∀ y ∈ p.dom, p.Rel x y ∨ p.Rel y x

/-- Partial order on `p.dom` (reflexive, transitive, antisymmetric). -/
def IsPartialOrder (p : FinPredicate) : Prop :=
  p.IsRefl ∧ p.IsTrans ∧ p.IsAntisymm

/-- Total order on `p.dom` (partial order and total). -/
def IsTotalOrder (p : FinPredicate) : Prop :=
  p.IsPartialOrder ∧ p.IsTotal

/-- Classical equality predicate on `p.dom`. -/
def IsEquality (p : FinPredicate) : Prop :=
  ∀ x ∈ p.dom, ∀ y ∈ p.dom, p.Rel x y ↔ x = y

theorem isRefl_iff {p : FinPredicate} : p.IsRefl ↔ ∀ x ∈ p.dom, p.Rel x x := Iff.rfl

theorem isSymm_iff {p : FinPredicate} :
    p.IsSymm ↔ ∀ x ∈ p.dom, ∀ y ∈ p.dom, p.Rel x y → p.Rel y x := Iff.rfl

theorem isTrans_iff {p : FinPredicate} :
    p.IsTrans ↔ ∀ x ∈ p.dom, ∀ y ∈ p.dom, ∀ z ∈ p.dom, p.Rel x y → p.Rel y z → p.Rel x z :=
  Iff.rfl

theorem isAntisymm_iff {p : FinPredicate} :
    p.IsAntisymm ↔ ∀ x ∈ p.dom, ∀ y ∈ p.dom, p.Rel x y → p.Rel y x → x = y := Iff.rfl

theorem isTotal_iff {p : FinPredicate} :
    p.IsTotal ↔ ∀ x ∈ p.dom, ∀ y ∈ p.dom, p.Rel x y ∨ p.Rel y x := Iff.rfl

theorem isPartialOrder_iff {p : FinPredicate} :
    p.IsPartialOrder ↔ p.IsRefl ∧ p.IsTrans ∧ p.IsAntisymm := Iff.rfl

theorem isTotalOrder_iff {p : FinPredicate} :
    p.IsTotalOrder ↔ p.IsPartialOrder ∧ p.IsTotal := Iff.rfl

theorem isEquality_iff {p : FinPredicate} :
    p.IsEquality ↔ ∀ x ∈ p.dom, ∀ y ∈ p.dom, p.Rel x y ↔ x = y := Iff.rfl

theorem IsEquality.isSymm {p : FinPredicate} (h : p.IsEquality) : p.IsSymm := by
  intro x hx y hy hxy
  exact (h y hy x hx).mpr ((h x hx y hy).mp hxy).symm

theorem IsEquality.isTrans {p : FinPredicate} (h : p.IsEquality) : p.IsTrans := by
  intro x hx y hy z hz hxy hyz
  exact (h x hx z hz).mpr (((h x hx y hy).mp hxy).trans ((h y hy z hz).mp hyz))

/-- Executable reflexivity checker. -/
def isReflBool (p : FinPredicate) : Bool :=
  p.dom.all fun x => decide ((x, x) ∈ p.pairs)

/-- Executable symmetry checker. -/
def isSymmBool (p : FinPredicate) : Bool :=
  p.dom.all fun x => p.dom.all fun y => !(decide ((x, y) ∈ p.pairs)) || decide ((y, x) ∈ p.pairs)

/-- Executable transitivity checker. -/
def isTransBool (p : FinPredicate) : Bool :=
  p.dom.all fun x => p.dom.all fun y => p.dom.all fun z =>
    !(decide ((x, y) ∈ p.pairs) && decide ((y, z) ∈ p.pairs)) || decide ((x, z) ∈ p.pairs)

/-- Executable antisymmetry checker. -/
def isAntisymmBool (p : FinPredicate) : Bool :=
  p.dom.all fun x => p.dom.all fun y =>
    !(decide ((x, y) ∈ p.pairs) && decide ((y, x) ∈ p.pairs)) || decide (x = y)

/-- Executable totality checker. -/
def isTotalBool (p : FinPredicate) : Bool :=
  p.dom.all fun x => p.dom.all fun y => decide ((x, y) ∈ p.pairs) || decide ((y, x) ∈ p.pairs)

/-- Executable partial-order checker. -/
def isPartialOrderBool (p : FinPredicate) : Bool :=
  p.isReflBool && p.isTransBool && p.isAntisymmBool

/-- Executable total-order checker. -/
def isTotalOrderBool (p : FinPredicate) : Bool :=
  p.isPartialOrderBool && p.isTotalBool

/-- Executable equality-predicate checker. -/
def isEqualityBool (p : FinPredicate) : Bool :=
  p.dom.all fun x => p.dom.all fun y => decide ((x, y) ∈ p.pairs) == decide (x = y)

theorem isReflBool_eq_true_iff {p : FinPredicate} : p.isReflBool = true ↔ p.IsRefl := by
  simp only [isReflBool, IsRefl, Rel, List.all_eq_true, decide_eq_true_eq]

theorem isSymmBool_eq_true_iff {p : FinPredicate} : p.isSymmBool = true ↔ p.IsSymm := by
  simp only [isSymmBool, IsSymm, Rel, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or]

theorem isTransBool_eq_true_iff {p : FinPredicate} : p.isTransBool = true ↔ p.IsTrans := by
  simp only [isTransBool, IsTrans, Rel, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · intro h x hx y hy z hz hxy hyz
    by_contra hnot
    exact (h x hx y hy z hz).resolve_right hnot hxy hyz
  · intro h x hx y hy z hz
    by_cases hxy : (x, y) ∈ p.pairs
    · by_cases hyz : (y, z) ∈ p.pairs
      · exact Or.inr (h x hx y hy z hz hxy hyz)
      · exact Or.inl (fun _ => hyz)
    · exact Or.inl (fun h1 => (hxy h1).elim)

theorem isAntisymmBool_eq_true_iff {p : FinPredicate} :
    p.isAntisymmBool = true ↔ p.IsAntisymm := by
  simp only [isAntisymmBool, IsAntisymm, Rel, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · intro h x hx y hy hxy hyx
    by_contra hne
    exact (h x hx y hy).resolve_right hne hxy hyx
  · intro h x hx y hy
    by_cases hxy : (x, y) ∈ p.pairs
    · by_cases hyx : (y, x) ∈ p.pairs
      · exact Or.inr (h x hx y hy hxy hyx)
      · exact Or.inl (fun _ => hyx)
    · exact Or.inl (fun h1 => (hxy h1).elim)

theorem isTotalBool_eq_true_iff {p : FinPredicate} : p.isTotalBool = true ↔ p.IsTotal := by
  simp only [isTotalBool, IsTotal, Rel, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem isPartialOrderBool_eq_true_iff {p : FinPredicate} :
    p.isPartialOrderBool = true ↔ p.IsPartialOrder := by
  simp only [isPartialOrderBool, IsPartialOrder, Bool.and_eq_true, isReflBool_eq_true_iff,
    isTransBool_eq_true_iff, isAntisymmBool_eq_true_iff, and_assoc]

theorem isTotalOrderBool_eq_true_iff {p : FinPredicate} :
    p.isTotalOrderBool = true ↔ p.IsTotalOrder := by
  simp only [isTotalOrderBool, IsTotalOrder, Bool.and_eq_true, isPartialOrderBool_eq_true_iff,
    isTotalBool_eq_true_iff]

theorem isEqualityBool_eq_true_iff {p : FinPredicate} :
    p.isEqualityBool = true ↔ p.IsEquality := by
  simp only [isEqualityBool, IsEquality, Rel, List.all_eq_true, beq_iff_eq, decide_eq_decide]

@[fun_prop]
theorem computableInPolyTime_eval :
    ComputableInPolyTime (fun q : (FinPredicate × ℕ) × ℕ => q.1.1.eval q.1.2 q.2)
      (encPair (encPair encFinPredicate encNat) encNat) encBool := by
  simp only [eval]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_isReflBool :
    ComputableInPolyTime isReflBool encFinPredicate encBool := by
  unfold isReflBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_isSymmBool :
    ComputableInPolyTime isSymmBool encFinPredicate encBool := by
  unfold isSymmBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_isTransBool :
    ComputableInPolyTime isTransBool encFinPredicate encBool := by
  unfold isTransBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_isAntisymmBool :
    ComputableInPolyTime isAntisymmBool encFinPredicate encBool := by
  unfold isAntisymmBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_isTotalBool :
    ComputableInPolyTime isTotalBool encFinPredicate encBool := by
  unfold isTotalBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_isPartialOrderBool :
    ComputableInPolyTime isPartialOrderBool encFinPredicate encBool := by
  unfold isPartialOrderBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_isTotalOrderBool :
    ComputableInPolyTime isTotalOrderBool encFinPredicate encBool := by
  unfold isTotalOrderBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_isEqualityBool :
    ComputableInPolyTime isEqualityBool encFinPredicate encBool := by
  unfold isEqualityBool
  fun_prop

end FinPredicate

/-! ### Encoded `EVPP` instances and semantic bridge -/

/-- An encoded instance of the Error Validation Problem with Predicates (`EVPP`, Section 4,
`main.tex:475-477`). -/
@[ext]
structure EVPPInstance where
  /-- One finite predicate (with its domain) per attribute `0, ..., preds.length - 1`. -/
  preds : List FinPredicate
  /-- Tuples of the relation `r` (mathematical relation is `tuples.toFinset`). -/
  tuples : List (List ℕ)
  /-- Left-hand side attribute indices `X ⊆ R` of the FD `X → A`. -/
  lhs : List ℕ
  /-- Right-hand side attribute index `A ∈ R` of the FD `X → A`. -/
  rhs : ℕ
  /-- Rational error threshold `k`. -/
  threshold : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `EVPPInstance` using framed lists, binary naturals, and `encRat`. -/
enc_structure encEVPPInstance : EVPPInstance where
  preds : (encList encFinPredicate),
  tuples : (encList (encList encNat)),
  lhs : (encList encNat),
  rhs : encNat,
  threshold : encRat

namespace EVPPInstance

/-- Well-formedness of an `EVPPInstance`: `X ∪ {A} ⊆ R`, the relation `r` is nonempty, every tuple
assigns one value per attribute in `R`, and each attribute value belongs to the corresponding
attribute domain. -/
structure WellFormed (inst : EVPPInstance) : Prop where
  /-- The RHS attribute `A` belongs to the scheme `R`. -/
  rhs_lt : inst.rhs < inst.preds.length
  /-- Every LHS attribute `B ∈ X` belongs to the scheme `R`. -/
  lhs_lt : ∀ B ∈ inst.lhs, B < inst.preds.length
  /-- The relation `r` is nonempty so `g_3(r, X → A) = 1 - max|s| / |r|` has positive
  denominator. -/
  tuples_ne_nil : inst.tuples ≠ []
  /-- Every tuple has length equal to the number of attributes. -/
  tuples_len : ∀ t ∈ inst.tuples, t.length = inst.preds.length
  /-- Every tuple entry `t[i]` lies in `dom(i)`. -/
  tuples_dom : ∀ t ∈ inst.tuples, ∀ i (hi : i < inst.preds.length),
    t.getD i 0 ∈ (inst.preds[i]).dom

/-- Executable well-formedness checker. -/
def wellFormedBool (inst : EVPPInstance) : Bool :=
  decide (inst.rhs < inst.preds.length) &&
    inst.lhs.all (fun B => decide (B < inst.preds.length)) &&
    !(inst.tuples.isEmpty) &&
    inst.tuples.all fun t =>
      decide (t.length = inst.preds.length) &&
      (List.range inst.preds.length).all fun i =>
        decide (t.getD i 0 ∈ (inst.preds.getD i default).dom)

theorem wellFormedBool_eq_true_iff {inst : EVPPInstance} :
    inst.wellFormedBool = true ↔ inst.WellFormed := by
  simp only [wellFormedBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, List.mem_range]
  constructor
  · rintro ⟨⟨⟨hrhs, hlhs⟩, hne⟩, htup⟩
    refine ⟨hrhs, hlhs, hne, fun t ht => (htup t ht).1, fun t ht i hi => ?_⟩
    have hdom := (htup t ht).2 i hi
    rwa [List.getD_eq_getElem _ _ hi] at hdom
  · intro h
    refine ⟨⟨⟨h.rhs_lt, h.lhs_lt⟩, h.tuples_ne_nil⟩,
      fun t ht => ⟨h.tuples_len t ht, fun i hi => ?_⟩⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact h.tuples_dom t ht i hi

@[fun_prop]
theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime wellFormedBool encEVPPInstance encBool := by
  have hlen : ComputableInPolyTime (fun inst : EVPPInstance => inst.preds.length)
      encEVPPInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have h1 : ComputableInPolyTime (fun inst : EVPPInstance => decide (inst.rhs < inst.preds.length))
      encEVPPInstance encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) hlen
  have h2 : ComputableInPolyTime
      (fun inst : EVPPInstance => inst.lhs.all fun B => decide (B < inst.preds.length))
      encEVPPInstance encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop)
      (ComputableInPolyTime.binary_lt' (by fun_prop) (hlen.comp (by fun_prop)))
  have h3 : ComputableInPolyTime (fun inst : EVPPInstance => !(inst.tuples.isEmpty))
      encEVPPInstance encBool := by
    fun_prop
  have h4 : ComputableInPolyTime
      (fun inst : EVPPInstance => inst.tuples.all fun t =>
        decide (t.length = inst.preds.length) &&
        (List.range inst.preds.length).all fun i =>
          decide (t.getD i 0 ∈ (inst.preds.getD i default).dom))
      encEVPPInstance encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    have ha : ComputableInPolyTime
        (fun p : EVPPInstance × List ℕ => decide (p.2.length = p.1.preds.length))
        (encPair encEVPPInstance (encList encNat)) encBool := by
      have hbl : ComputableInPolyTime
          (fun p : EVPPInstance × List ℕ => p.2.length == p.1.preds.length)
          (encPair encEVPPInstance (encList encNat)) encBool :=
        ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop)
      exact hbl.of_enc_eq fun p => congrArg encBool (by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq])
    have hb : ComputableInPolyTime
        (fun p : EVPPInstance × List ℕ =>
          (List.range p.1.preds.length).all fun i =>
            decide (p.2.getD i 0 ∈ (p.1.preds.getD i default).dom))
        (encPair encEVPPInstance (encList encNat)) encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      have hgetT : ComputableInPolyTime
          (fun q : (EVPPInstance × List ℕ) × ℕ => q.1.2.getD q.2 0)
          (encPair (encPair encEVPPInstance (encList encNat)) encUnary) encNat :=
        ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
      have hgetP : ComputableInPolyTime
          (fun q : (EVPPInstance × List ℕ) × ℕ => (q.1.1.preds.getD q.2 default).dom)
          (encPair (encPair encEVPPInstance (encList encNat)) encUnary) (encList encNat) :=
        encFinPredicate_dom_polyTime
          (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) default)
      exact ComputableInPolyTime.decide_mem hgetP hgetT
    exact ComputableInPolyTime.bool_and' ha hb
  unfold wellFormedBool
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4

/-- Duplicate-free list of declared tuples of `inst`. -/
def distinctTuples (inst : EVPPInstance) : List (List ℕ) :=
  selectDistinct inst.tuples (List.replicate inst.tuples.length true)

theorem mem_distinctTuples {inst : EVPPInstance} {t : List ℕ} :
    t ∈ inst.distinctTuples ↔ t ∈ inst.tuples :=
  mem_selectDistinct_replicate

theorem nodup_distinctTuples (inst : EVPPInstance) : inst.distinctTuples.Nodup :=
  nodup_selectDistinct _ _

theorem length_distinctTuples (inst : EVPPInstance) :
    inst.distinctTuples.length = inst.tuples.toFinset.card :=
  length_selectDistinct_replicate inst.tuples

@[fun_prop]
theorem computableInPolyTime_distinctTuples :
    ComputableInPolyTime distinctTuples encEVPPInstance (encList (encList encNat)) := by
  unfold distinctTuples
  fun_prop

/-- Per-attribute domain `{v : ℕ // v ∈ inst.preds[i].dom}` for `inst`. -/
abbrev toDom (inst : EVPPInstance) (i : Fin inst.preds.length) : Type :=
  {v : ℕ // v ∈ (inst.preds[i]).dom}

/-- Predicate family on `inst.toDom` lifted from `inst.preds`. -/
def toPreds (inst : EVPPInstance) (i : Fin inst.preds.length)
    (x y : inst.toDom i) : Prop :=
  (inst.preds[i]).Rel x.1 y.1

theorem toPreds_iff {inst : EVPPInstance} {i : Fin inst.preds.length}
    {x y : inst.toDom i} :
    inst.toPreds i x y ↔ (inst.preds[i]).Rel x.1 y.1 := Iff.rfl

/-- Functional dependency `X → A` on `Fin inst.preds.length` lifted from a well-formed instance. -/
def toFD (inst : EVPPInstance) (hwf : inst.WellFormed) :
    FunctionalDep (Fin inst.preds.length) where
  lhs := (inst.lhs.attach.map fun b =>
    (⟨b.1, hwf.lhs_lt b.1 b.2⟩ : Fin inst.preds.length)).toFinset
  rhs := ⟨inst.rhs, hwf.rhs_lt⟩

theorem mem_toFD_lhs_iff {inst : EVPPInstance} (hwf : inst.WellFormed)
    (i : Fin inst.preds.length) :
    i ∈ (inst.toFD hwf).lhs ↔ i.1 ∈ inst.lhs := by
  simp only [toFD, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨b, hb, hbi⟩
    have : b = i.1 := congrArg Fin.val hbi
    exact this ▸ hb
  · intro hi
    exact ⟨i.1, hi, rfl⟩

theorem toFD_rhs {inst : EVPPInstance} (hwf : inst.WellFormed) :
    (inst.toFD hwf).rhs = ⟨inst.rhs, hwf.rhs_lt⟩ := by
  rfl

/-- Lift a tuple list `t ∈ inst.tuples` to a dependent tuple over `inst.toDom`. -/
def toTuple (inst : EVPPInstance) (hwf : inst.WellFormed) (t : List ℕ) (ht : t ∈ inst.tuples) :
    Tuple inst.toDom :=
  fun i => ⟨t.getD i.1 0, hwf.tuples_dom t ht i.1 i.2⟩

theorem toTuple_val {inst : EVPPInstance} (hwf : inst.WellFormed)
    (t : List ℕ) (ht : t ∈ inst.tuples) (i : Fin inst.preds.length) :
    (inst.toTuple hwf t ht i).1 = t.getD i.1 0 := by
  rfl

theorem toTuple_inj {inst : EVPPInstance} (hwf : inst.WellFormed)
    {t₁ t₂ : List ℕ} (ht₁ : t₁ ∈ inst.tuples) (ht₂ : t₂ ∈ inst.tuples)
    (heq : inst.toTuple hwf t₁ ht₁ = inst.toTuple hwf t₂ ht₂) : t₁ = t₂ := by
  apply List.ext_getElem ((hwf.tuples_len t₁ ht₁).trans (hwf.tuples_len t₂ ht₂).symm)
  intro i hi₁ hi₂
  have hlen : i < inst.preds.length := hwf.tuples_len t₁ ht₁ ▸ hi₁
  have hval := congrArg Subtype.val (congrFun heq ⟨i, hlen⟩)
  simpa only [toTuple, List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] using hval

/-- Lift any subset `S : Finset (List ℕ)` of `inst.tuples` to a subrelation of `inst.toRelation`. -/
def toSubrelation (inst : EVPPInstance) (hwf : inst.WellFormed) (S : Finset (List ℕ))
    (hS : ∀ t ∈ S, t ∈ inst.tuples) : Finset (Tuple inst.toDom) :=
  S.attach.map
    ⟨fun x => inst.toTuple hwf x.1 (hS x.1 x.2),
      fun a b h => Subtype.ext (inst.toTuple_inj hwf (hS a.1 a.2) (hS b.1 b.2) h)⟩

/-- Mathematical finite relation lifted from `inst.tuples.toFinset`. -/
def toRelation (inst : EVPPInstance) (hwf : inst.WellFormed) : Finset (Tuple inst.toDom) :=
  inst.toSubrelation hwf inst.tuples.toFinset (fun _ ht => List.mem_toFinset.mp ht)

theorem card_toSubrelation (inst : EVPPInstance) (hwf : inst.WellFormed) (S : Finset (List ℕ))
    (hS : ∀ t ∈ S, t ∈ inst.tuples) :
    (inst.toSubrelation hwf S hS).card = S.card := by
  simp [toSubrelation]

theorem card_toRelation (inst : EVPPInstance) (hwf : inst.WellFormed) :
    (inst.toRelation hwf).card = inst.distinctTuples.length := by
  rw [toRelation, card_toSubrelation, length_distinctTuples]

theorem toRelation_nonempty (inst : EVPPInstance) (hwf : inst.WellFormed) :
    (inst.toRelation hwf).Nonempty := by
  rw [← Finset.card_pos, card_toRelation, length_distinctTuples, Finset.card_pos]
  cases h : inst.tuples with
  | nil => exact (hwf.tuples_ne_nil h).elim
  | cons t ts => exact ⟨t, List.mem_toFinset.mpr (by simp)⟩

theorem mem_toRelation_iff {inst : EVPPInstance} (hwf : inst.WellFormed)
    {u : Tuple inst.toDom} :
    u ∈ inst.toRelation hwf ↔ ∃ (t : List ℕ) (ht : t ∈ inst.tuples), inst.toTuple hwf t ht = u := by
  simp only [toRelation, toSubrelation, Finset.mem_map, Finset.mem_attach, true_and,
    Subtype.exists, List.mem_toFinset]
  rfl

theorem toSubrelation_subset_toRelation (inst : EVPPInstance) (hwf : inst.WellFormed)
    (S : Finset (List ℕ)) (hS : ∀ t ∈ S, t ∈ inst.tuples) :
    inst.toSubrelation hwf S hS ⊆ inst.toRelation hwf := by
  intro u hu
  simp only [toSubrelation, toRelation, Finset.mem_map, Finset.mem_attach, true_and,
    Subtype.exists] at hu ⊢
  rcases hu with ⟨t, htS, rfl⟩
  exact ⟨t, List.mem_toFinset.mpr (hS t htS), rfl⟩

theorem exists_subrelation_eq (inst : EVPPInstance) (hwf : inst.WellFormed)
    {s : Finset (Tuple inst.toDom)} (hs : s ⊆ inst.toRelation hwf) :
    ∃ (S : Finset (List ℕ)) (hS : ∀ t ∈ S, t ∈ inst.tuples),
      inst.toSubrelation hwf S hS = s := by
  classical
  let S : Finset (List ℕ) :=
    inst.tuples.toFinset.filter fun t =>
      if ht : t ∈ inst.tuples then inst.toTuple hwf t ht ∈ s else False
  have hS : ∀ t ∈ S, t ∈ inst.tuples := fun t ht =>
    List.mem_toFinset.mp (Finset.mem_filter.mp ht).1
  refine ⟨S, hS, ?_⟩
  ext u
  simp only [toSubrelation, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨t, htS, rfl⟩
    have hf := (Finset.mem_filter.mp htS).2
    have ht := hS t htS
    have hmem : inst.toTuple hwf t ht ∈ s := by simpa [ht] using hf
    exact hmem
  · intro hu
    have huR := hs hu
    simp only [toRelation, toSubrelation, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists] at huR
    rcases huR with ⟨t, ht, rfl⟩
    have ht' : t ∈ inst.tuples := List.mem_toFinset.mp ht
    refine ⟨t, Finset.mem_filter.mpr ⟨ht, ?_⟩, rfl⟩
    have hmem : inst.toTuple hwf t ht' ∈ s := hu
    simpa [ht'] using hmem

/-- Pairwise FD satisfaction test on two tuple lists `t₁, t₂`. -/
def pairSatisfiesBool (inst : EVPPInstance) (t₁ t₂ : List ℕ) : Bool :=
  !(inst.lhs.all fun B => (inst.preds.getD B default).eval (t₁.getD B 0) (t₂.getD B 0)) ||
    (inst.preds.getD inst.rhs default).eval (t₁.getD inst.rhs 0) (t₂.getD inst.rhs 0)

theorem pairSatisfiesBool_eq (inst : EVPPInstance) (t₁ t₂ : List ℕ) :
    inst.pairSatisfiesBool t₁ t₂ =
      (!(inst.lhs.all fun B => (inst.preds.getD B default).eval (t₁.getD B 0) (t₂.getD B 0)) ||
        (inst.preds.getD inst.rhs default).eval (t₁.getD inst.rhs 0) (t₂.getD inst.rhs 0)) := by
  rfl

/-- Executable FD satisfaction test on a list of tuples `l`. -/
def listSatisfiesBool (inst : EVPPInstance) (l : List (List ℕ)) : Bool :=
  l.all fun t₁ => l.all fun t₂ => inst.pairSatisfiesBool t₁ t₂

theorem pairSatisfiesBool_eq_true_iff {inst : EVPPInstance} (hwf : inst.WellFormed)
    {t₁ t₂ : List ℕ} (ht₁ : t₁ ∈ inst.tuples) (ht₂ : t₂ ∈ inst.tuples) :
    inst.pairSatisfiesBool t₁ t₂ = true ↔
      (∀ B ∈ (inst.toFD hwf).lhs,
        inst.toPreds B (inst.toTuple hwf t₁ ht₁ B) (inst.toTuple hwf t₂ ht₂ B)) →
      inst.toPreds (inst.toFD hwf).rhs
        (inst.toTuple hwf t₁ ht₁ (inst.toFD hwf).rhs)
        (inst.toTuple hwf t₂ ht₂ (inst.toFD hwf).rhs) := by
  have hrhs_eq : (inst.preds.getD inst.rhs default).Rel (t₁.getD inst.rhs 0) (t₂.getD inst.rhs 0) ↔
      inst.toPreds (inst.toFD hwf).rhs
        (inst.toTuple hwf t₁ ht₁ (inst.toFD hwf).rhs)
        (inst.toTuple hwf t₂ ht₂ (inst.toFD hwf).rhs) := by
    simp only [toPreds, toFD, toTuple, List.getD_eq_getElem _ _ hwf.rhs_lt]
    rfl
  have hlhs_eq :
      (∀ B ∈ inst.lhs, (inst.preds.getD B default).Rel (t₁.getD B 0) (t₂.getD B 0)) ↔
      (∀ B ∈ (inst.toFD hwf).lhs,
        inst.toPreds B (inst.toTuple hwf t₁ ht₁ B) (inst.toTuple hwf t₂ ht₂ B)) := by
    constructor
    · intro h B hB
      have hB' : B.1 ∈ inst.lhs := (inst.mem_toFD_lhs_iff hwf B).mp hB
      have hrel := h B.1 hB'
      rw [List.getD_eq_getElem _ _ B.2] at hrel
      exact hrel
    · intro h B hB
      have hBlt : B < inst.preds.length := hwf.lhs_lt B hB
      have hB' : (⟨B, hBlt⟩ : Fin inst.preds.length) ∈ (inst.toFD hwf).lhs :=
        (inst.mem_toFD_lhs_iff hwf ⟨B, hBlt⟩).mpr hB
      rw [List.getD_eq_getElem _ _ hBlt]
      exact h ⟨B, hBlt⟩ hB'
  rw [← hrhs_eq, ← hlhs_eq]
  unfold pairSatisfiesBool
  simp only [Bool.or_eq_true, Bool.not_eq_true', FinPredicate.eval_eq_true_iff]
  constructor
  · intro h hX
    rcases h with hfalse | hA
    · have hall : (inst.lhs.all fun B =>
          (inst.preds.getD B default).eval (t₁.getD B 0) (t₂.getD B 0)) = true := by
        rw [List.all_eq_true]
        intro B hB
        exact FinPredicate.eval_eq_true_iff.mpr (hX B hB)
      rw [hall] at hfalse
      exact Bool.noConfusion hfalse
    · exact hA
  · intro h
    cases hall : inst.lhs.all fun B =>
        (inst.preds.getD B default).eval (t₁.getD B 0) (t₂.getD B 0)
    · exact Or.inl rfl
    · refine Or.inr (h fun B hB => ?_)
      rw [List.all_eq_true] at hall
      exact FinPredicate.eval_eq_true_iff.mp (hall B hB)

theorem listSatisfiesBool_eq_true_iff {inst : EVPPInstance} (hwf : inst.WellFormed)
    {l : List (List ℕ)} (hl : ∀ t ∈ l, t ∈ inst.tuples) :
    inst.listSatisfiesBool l = true ↔
      SatisfiesWithPreds inst.toPreds
        (inst.toSubrelation hwf l.toFinset (fun t ht => hl t (List.mem_toFinset.mp ht)))
        (inst.toFD hwf) := by
  rw [satisfiesWithPreds_iff]
  simp only [listSatisfiesBool, List.all_eq_true, toSubrelation, Finset.mem_map,
    Finset.mem_attach, true_and, Subtype.exists, List.mem_toFinset]
  constructor
  · intro h u₁ ⟨t₁, ht₁, hu₁⟩ u₂ ⟨t₂, ht₂, hu₂⟩ hX
    subst hu₁; subst hu₂
    exact (inst.pairSatisfiesBool_eq_true_iff hwf (hl t₁ ht₁) (hl t₂ ht₂)).mp (h t₁ ht₁ t₂ ht₂) hX
  · intro h t₁ ht₁ t₂ ht₂
    rw [inst.pairSatisfiesBool_eq_true_iff hwf (hl t₁ ht₁) (hl t₂ ht₂)]
    exact h _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩

@[fun_prop]
theorem computableInPolyTime_pairSatisfiesBool :
    ComputableInPolyTime
      (fun q : (EVPPInstance × List ℕ) × List ℕ => q.1.1.pairSatisfiesBool q.1.2 q.2)
      (encPair (encPair encEVPPInstance (encList encNat)) (encList encNat)) encBool := by
  have hevalAt :
      ComputableInPolyTime
        (fun q : ((EVPPInstance × List ℕ) × List ℕ) × ℕ =>
          (q.1.1.1.preds.getD q.2 default).eval (q.1.1.2.getD q.2 0) (q.1.2.getD q.2 0))
        (encPair (encPair (encPair encEVPPInstance (encList encNat)) (encList encNat)) encNat)
        encBool := by
    have hp : ComputableInPolyTime
        (fun q : ((EVPPInstance × List ℕ) × List ℕ) × ℕ => q.1.1.1.preds.getD q.2 default)
        (encPair (encPair (encPair encEVPPInstance (encList encNat)) (encList encNat)) encNat)
        encFinPredicate :=
      ComputableInPolyTime.listGetD_binary default (by fun_prop) (by fun_prop)
    have ht1 : ComputableInPolyTime
        (fun q : ((EVPPInstance × List ℕ) × List ℕ) × ℕ => q.1.1.2.getD q.2 0)
        (encPair (encPair (encPair encEVPPInstance (encList encNat)) (encList encNat)) encNat)
        encNat :=
      ComputableInPolyTime.listGetD_binary 0 (by fun_prop) (by fun_prop)
    have ht2 : ComputableInPolyTime
        (fun q : ((EVPPInstance × List ℕ) × List ℕ) × ℕ => q.1.2.getD q.2 0)
        (encPair (encPair (encPair encEVPPInstance (encList encNat)) (encList encNat)) encNat)
        encNat :=
      ComputableInPolyTime.listGetD_binary 0 (by fun_prop) (by fun_prop)
    exact FinPredicate.computableInPolyTime_eval.comp ((hp.prod ht1).prod ht2)
  have hlhs : ComputableInPolyTime
      (fun q : (EVPPInstance × List ℕ) × List ℕ =>
        q.1.1.lhs.all fun B =>
          (q.1.1.preds.getD B default).eval (q.1.2.getD B 0) (q.2.getD B 0))
      (encPair (encPair encEVPPInstance (encList encNat)) (encList encNat)) encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) hevalAt
  have hrhs : ComputableInPolyTime
      (fun q : (EVPPInstance × List ℕ) × List ℕ =>
        (q.1.1.preds.getD q.1.1.rhs default).eval
          (q.1.2.getD q.1.1.rhs 0) (q.2.getD q.1.1.rhs 0))
      (encPair (encPair encEVPPInstance (encList encNat)) (encList encNat)) encBool :=
    hevalAt.comp (ComputableInPolyTime.id'.prod (by fun_prop))
  unfold pairSatisfiesBool
  exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hlhs) hrhs

@[fun_prop]
theorem computableInPolyTime_listSatisfiesBool :
    ComputableInPolyTime (fun p : EVPPInstance × List (List ℕ) => p.1.listSatisfiesBool p.2)
      (encPair encEVPPInstance (encList (encList encNat))) encBool := by
  unfold listSatisfiesBool
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  exact computableInPolyTime_pairSatisfiesBool.comp
    (((ComputableInPolyTime.fst _ _).fst'.fst'.prod
      (ComputableInPolyTime.fst _ _).snd').prod (ComputableInPolyTime.snd _ _))

/-! ### Predicate-property classes on `EVPPInstance` -/

/-- Every attribute predicate in `inst` is symmetric and transitive (Theorem 1, `thm:vpp-ref`). -/
def AllSymTra (inst : EVPPInstance) : Prop :=
  ∀ p ∈ inst.preds, p.IsSymm ∧ p.IsTrans

/-- Every attribute predicate in `inst` is symmetric and reflexive (Theorem 2, `thm:vpp-tra`). -/
def AllSymRef (inst : EVPPInstance) : Prop :=
  ∀ p ∈ inst.preds, p.IsSymm ∧ p.IsRefl

/-- Every attribute predicate in `inst` is transitive, reflexive, and antisymmetric
(Theorem 3, `thm:vpp-sym`; partial orders / ordered FDs, Corollary 1, `cor:ods`). -/
def AllTraRefAsym (inst : EVPPInstance) : Prop :=
  ∀ p ∈ inst.preds, p.IsPartialOrder

/-- Ordered functional dependencies: every attribute predicate is a partial order
(Section 6, `cor:ods`, `main.tex:748-756`). -/
abbrev AllOrderedFD (inst : EVPPInstance) : Prop :=
  inst.AllTraRefAsym

/-- Every LHS predicate in `X` is transitive and the RHS predicate `A` is a total order
(Proposition 1, `prop:total-order`). -/
def LhsTraRhsTotal (inst : EVPPInstance) : Prop :=
  (∀ B ∈ inst.lhs, (inst.preds.getD B default).IsTrans) ∧
    (inst.preds.getD inst.rhs default).IsTotalOrder

/-- Every attribute predicate in `inst` is a total order (Corollary 2, `cor:total-order`). -/
def AllTotalOrder (inst : EVPPInstance) : Prop :=
  ∀ p ∈ inst.preds, p.IsTotalOrder

/-- Every attribute predicate in `inst` is equality (classical `EVP`, Section 3). -/
def AllEquality (inst : EVPPInstance) : Prop :=
  ∀ p ∈ inst.preds, p.IsEquality

theorem allSymTra_iff {inst : EVPPInstance} :
    inst.AllSymTra ↔ ∀ p ∈ inst.preds, p.IsSymm ∧ p.IsTrans := Iff.rfl

theorem allSymRef_iff {inst : EVPPInstance} :
    inst.AllSymRef ↔ ∀ p ∈ inst.preds, p.IsSymm ∧ p.IsRefl := Iff.rfl

theorem allTraRefAsym_iff {inst : EVPPInstance} :
    inst.AllTraRefAsym ↔ ∀ p ∈ inst.preds, p.IsPartialOrder := Iff.rfl

theorem lhsTraRhsTotal_iff {inst : EVPPInstance} :
    inst.LhsTraRhsTotal ↔
      (∀ B ∈ inst.lhs, (inst.preds.getD B default).IsTrans) ∧
        (inst.preds.getD inst.rhs default).IsTotalOrder := Iff.rfl

theorem allTotalOrder_iff {inst : EVPPInstance} :
    inst.AllTotalOrder ↔ ∀ p ∈ inst.preds, p.IsTotalOrder := Iff.rfl

theorem allEquality_iff {inst : EVPPInstance} :
    inst.AllEquality ↔ ∀ p ∈ inst.preds, p.IsEquality := Iff.rfl

/-- Executable checker for `AllSymTra`. -/
def allSymTraBool (inst : EVPPInstance) : Bool :=
  inst.preds.all fun p => p.isSymmBool && p.isTransBool

/-- Executable checker for `AllSymRef`. -/
def allSymRefBool (inst : EVPPInstance) : Bool :=
  inst.preds.all fun p => p.isSymmBool && p.isReflBool

/-- Executable checker for `AllTraRefAsym` / `AllOrderedFD`. -/
def allTraRefAsymBool (inst : EVPPInstance) : Bool :=
  inst.preds.all fun p => p.isPartialOrderBool

/-- Executable checker for `LhsTraRhsTotal`. -/
def lhsTraRhsTotalBool (inst : EVPPInstance) : Bool :=
  (inst.lhs.all fun B => (inst.preds.getD B default).isTransBool) &&
    (inst.preds.getD inst.rhs default).isTotalOrderBool

/-- Executable checker for `AllTotalOrder`. -/
def allTotalOrderBool (inst : EVPPInstance) : Bool :=
  inst.preds.all fun p => p.isTotalOrderBool

/-- Executable checker for `AllEquality`. -/
def allEqualityBool (inst : EVPPInstance) : Bool :=
  inst.preds.all fun p => p.isEqualityBool

theorem allSymTraBool_eq_true_iff {inst : EVPPInstance} :
    inst.allSymTraBool = true ↔ inst.AllSymTra := by
  simp only [allSymTraBool, AllSymTra, List.all_eq_true, Bool.and_eq_true,
    FinPredicate.isSymmBool_eq_true_iff, FinPredicate.isTransBool_eq_true_iff]

theorem allSymRefBool_eq_true_iff {inst : EVPPInstance} :
    inst.allSymRefBool = true ↔ inst.AllSymRef := by
  simp only [allSymRefBool, AllSymRef, List.all_eq_true, Bool.and_eq_true,
    FinPredicate.isSymmBool_eq_true_iff, FinPredicate.isReflBool_eq_true_iff]

theorem allTraRefAsymBool_eq_true_iff {inst : EVPPInstance} :
    inst.allTraRefAsymBool = true ↔ inst.AllTraRefAsym := by
  simp only [allTraRefAsymBool, AllTraRefAsym, List.all_eq_true,
    FinPredicate.isPartialOrderBool_eq_true_iff]

theorem lhsTraRhsTotalBool_eq_true_iff {inst : EVPPInstance} :
    inst.lhsTraRhsTotalBool = true ↔ inst.LhsTraRhsTotal := by
  simp only [lhsTraRhsTotalBool, LhsTraRhsTotal, Bool.and_eq_true, List.all_eq_true,
    FinPredicate.isTransBool_eq_true_iff, FinPredicate.isTotalOrderBool_eq_true_iff]

theorem allTotalOrderBool_eq_true_iff {inst : EVPPInstance} :
    inst.allTotalOrderBool = true ↔ inst.AllTotalOrder := by
  simp only [allTotalOrderBool, AllTotalOrder, List.all_eq_true,
    FinPredicate.isTotalOrderBool_eq_true_iff]

theorem allEqualityBool_eq_true_iff {inst : EVPPInstance} :
    inst.allEqualityBool = true ↔ inst.AllEquality := by
  simp only [allEqualityBool, AllEquality, List.all_eq_true,
    FinPredicate.isEqualityBool_eq_true_iff]

theorem AllTotalOrder.lhsTraRhsTotal {inst : EVPPInstance} (hwf : inst.WellFormed)
    (htot : inst.AllTotalOrder) : inst.LhsTraRhsTotal := by
  refine ⟨fun B hB => ?_, ?_⟩
  · have hBlt := hwf.lhs_lt B hB
    rw [List.getD_eq_getElem _ _ hBlt]
    exact (htot _ (List.getElem_mem hBlt)).1.2.1
  · rw [List.getD_eq_getElem _ _ hwf.rhs_lt]
    exact htot _ (List.getElem_mem hwf.rhs_lt)

theorem AllEquality.allSymTra {inst : EVPPInstance} (heq : inst.AllEquality) :
    inst.AllSymTra :=
  fun p hp => ⟨(heq p hp).isSymm, (heq p hp).isTrans⟩

@[fun_prop]
theorem computableInPolyTime_allSymTraBool :
    ComputableInPolyTime allSymTraBool encEVPPInstance encBool := by
  unfold allSymTraBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_allSymRefBool :
    ComputableInPolyTime allSymRefBool encEVPPInstance encBool := by
  unfold allSymRefBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_allTraRefAsymBool :
    ComputableInPolyTime allTraRefAsymBool encEVPPInstance encBool := by
  unfold allTraRefAsymBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_lhsTraRhsTotalBool :
    ComputableInPolyTime lhsTraRhsTotalBool encEVPPInstance encBool := by
  unfold lhsTraRhsTotalBool
  have h1 : ComputableInPolyTime
      (fun inst : EVPPInstance =>
        inst.lhs.all fun B => (inst.preds.getD B default).isTransBool)
      encEVPPInstance encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    exact FinPredicate.computableInPolyTime_isTransBool.comp
      (ComputableInPolyTime.listGetD_binary default (by fun_prop) (by fun_prop))
  have h2 : ComputableInPolyTime
      (fun inst : EVPPInstance => (inst.preds.getD inst.rhs default).isTotalOrderBool)
      encEVPPInstance encBool :=
    FinPredicate.computableInPolyTime_isTotalOrderBool.comp
      (ComputableInPolyTime.listGetD_binary default (by fun_prop) (by fun_prop))
  exact ComputableInPolyTime.bool_and' h1 h2

@[fun_prop]
theorem computableInPolyTime_allTotalOrderBool :
    ComputableInPolyTime allTotalOrderBool encEVPPInstance encBool := by
  unfold allTotalOrderBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_allEqualityBool :
    ComputableInPolyTime allEqualityBool encEVPPInstance encBool := by
  unfold allEqualityBool
  fun_prop

end EVPPInstance

/-! ### The `EVPP` decision problem and its restricted classes -/

/-- The **Error Validation Problem with Predicates (`EVPP`, Section 4, `main.tex:475-477`)**:
well-formed instances `(R, Φ, r, X → A, k)` satisfying `g_3^Φ(r, X → A) ≤ k`. -/
def EVPP : Set EVPPInstance :=
  {inst | ∃ hwf : inst.WellFormed,
    g3ErrorWithPreds inst.toPreds (inst.toRelation hwf) (inst.toFD hwf) ≤ inst.threshold}

/-- `EVPP` restricted to symmetric and transitive predicates (Theorem 1, `thm:vpp-ref`). -/
def EVPP_symTra : Set EVPPInstance :=
  {inst | inst.AllSymTra ∧ inst ∈ EVPP}

/-- `EVPP` restricted to symmetric and reflexive predicates (Theorem 2, `thm:vpp-tra`). -/
def EVPP_symRef : Set EVPPInstance :=
  {inst | inst.AllSymRef ∧ inst ∈ EVPP}

/-- `EVPP` restricted to transitive, reflexive, and antisymmetric predicates
(Theorem 3, `thm:vpp-sym`). -/
def EVPP_traRefAsym : Set EVPPInstance :=
  {inst | inst.AllTraRefAsym ∧ inst ∈ EVPP}

/-- `EVPP` for ordered functional dependencies, where predicates are partial orders
(Corollary 1, `cor:ods`). -/
def EVPP_orderedFD : Set EVPPInstance :=
  {inst | inst.AllOrderedFD ∧ inst ∈ EVPP}

/-- `EVPP` restricted to transitive LHS predicates and a total-order RHS predicate
(Proposition 1, `prop:total-order`). -/
def EVPP_lhsTraRhsTotal : Set EVPPInstance :=
  {inst | inst.LhsTraRhsTotal ∧ inst ∈ EVPP}

/-- `EVPP` restricted to total orders on every attribute (Corollary 2, `cor:total-order`). -/
def EVPP_totalOrder : Set EVPPInstance :=
  {inst | inst.AllTotalOrder ∧ inst ∈ EVPP}

/-- Classical `EVP` with equality predicates (Section 3, `main.tex:372-374`). -/
def EVP_equality : Set EVPPInstance :=
  {inst | inst.AllEquality ∧ inst ∈ EVPP}

theorem mem_EVPP_iff {inst : EVPPInstance} :
    inst ∈ EVPP ↔ ∃ hwf : inst.WellFormed,
      g3ErrorWithPreds inst.toPreds (inst.toRelation hwf) (inst.toFD hwf) ≤ inst.threshold :=
  Iff.rfl

theorem mem_EVPP_symTra_iff {inst : EVPPInstance} :
    inst ∈ EVPP_symTra ↔ inst.AllSymTra ∧ inst ∈ EVPP := Iff.rfl

theorem mem_EVPP_symRef_iff {inst : EVPPInstance} :
    inst ∈ EVPP_symRef ↔ inst.AllSymRef ∧ inst ∈ EVPP := Iff.rfl

theorem mem_EVPP_traRefAsym_iff {inst : EVPPInstance} :
    inst ∈ EVPP_traRefAsym ↔ inst.AllTraRefAsym ∧ inst ∈ EVPP := Iff.rfl

theorem mem_EVPP_orderedFD_iff {inst : EVPPInstance} :
    inst ∈ EVPP_orderedFD ↔ inst.AllOrderedFD ∧ inst ∈ EVPP := Iff.rfl

theorem mem_EVPP_lhsTraRhsTotal_iff {inst : EVPPInstance} :
    inst ∈ EVPP_lhsTraRhsTotal ↔ inst.LhsTraRhsTotal ∧ inst ∈ EVPP := Iff.rfl

theorem mem_EVPP_totalOrder_iff {inst : EVPPInstance} :
    inst ∈ EVPP_totalOrder ↔ inst.AllTotalOrder ∧ inst ∈ EVPP := Iff.rfl

theorem mem_EVP_equality_iff {inst : EVPPInstance} :
    inst ∈ EVP_equality ↔ inst.AllEquality ∧ inst ∈ EVPP := Iff.rfl

theorem EVPP_orderedFD_eq_traRefAsym : EVPP_orderedFD = EVPP_traRefAsym := by
  ext inst
  rfl

/-! ### `EVPP ∈ NP` (Appendix A, `main.tex:919-929`) -/

/-- Executable check for an `EVPP` subset witness `(inst, l)`: `inst` is well-formed, `l` satisfies
the FD, and `1 - |l| / |distinctTuples inst| ≤ inst.threshold`. -/
def evppWitnessCheck (p : EVPPInstance × List (List ℕ)) : Bool :=
  p.1.wellFormedBool && p.1.listSatisfiesBool p.2 &&
    decide ((1 : ℚ) - (p.2.length : ℚ) / (p.1.distinctTuples.length : ℚ) ≤ p.1.threshold)

@[fun_prop]
theorem computableInPolyTime_evppWitnessCheck :
    ComputableInPolyTime evppWitnessCheck
      (encWithEntries encEVPPInstance (encList encNat)) encBool := by
  have h1 : ComputableInPolyTime (fun p : EVPPInstance × List (List ℕ) => p.1.wellFormedBool)
      (encWithEntries encEVPPInstance (encList encNat)) encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun p : EVPPInstance × List (List ℕ) => p.1.listSatisfiesBool p.2)
      (encWithEntries encEVPPInstance (encList encNat)) encBool := by fun_prop
  have hlenS : ComputableInPolyTime (fun p : EVPPInstance × List (List ℕ) => (p.2.length : ℚ))
      (encWithEntries encEVPPInstance (encList encNat)) encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have hlenR : ComputableInPolyTime
      (fun p : EVPPInstance × List (List ℕ) => (p.1.distinctTuples.length : ℚ))
      (encWithEntries encEVPPInstance (encList encNat)) encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have h3 : ComputableInPolyTime
      (fun p : EVPPInstance × List (List ℕ) =>
        decide ((1 : ℚ) - (p.2.length : ℚ) / (p.1.distinctTuples.length : ℚ) ≤ p.1.threshold))
      (encWithEntries encEVPPInstance (encList encNat)) encBool :=
    ComputableInPolyTime.rat_le'
      (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ))
        (ComputableInPolyTime.rat_div' hlenS hlenR))
      (by fun_prop)
  unfold evppWitnessCheck
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3

/-- **`EVPP` belongs to `NP`** (Appendix A, `main.tex:919-929`): a certificate is a subrelation
`s ⊆ r` satisfying `X → A` with `1 - |s| / |r| ≤ k`. -/
theorem EVPP_mem_NP : EVPP ∈ NP encEVPPInstance := by
  let P : EVPPInstance → Finset (List ℕ) → Prop := fun inst S =>
    inst.WellFormed ∧
      (∀ t₁ ∈ S, ∀ t₂ ∈ S, inst.pairSatisfiesBool t₁ t₂ = true) ∧
      (1 : ℚ) - (S.card : ℚ) / (inst.distinctTuples.length : ℚ) ≤ inst.threshold
  have hset : EVPP = {inst : EVPPInstance |
      ∃ S : Finset (List ℕ), (∀ t ∈ S, t ∈ inst.tuples) ∧ P inst S} := by
    ext inst
    simp only [EVPP, Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨hwf, hg3⟩
      rw [g3ErrorWithPreds_le_iff (inst.toRelation_nonempty hwf)] at hg3
      rcases hg3 with ⟨s, hsr, hsat, hle⟩
      obtain ⟨S, hS, rfl⟩ := inst.exists_subrelation_eq hwf hsr
      refine ⟨S, hS, hwf, ?_, ?_⟩
      · intro t₁ ht₁ t₂ ht₂
        rw [inst.pairSatisfiesBool_eq_true_iff hwf (hS t₁ ht₁) (hS t₂ ht₂)]
        have hu₁ : inst.toTuple hwf t₁ (hS t₁ ht₁) ∈ inst.toSubrelation hwf S hS := by
          simp only [EVPPInstance.toSubrelation, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists]
          exact ⟨t₁, ht₁, rfl⟩
        have hu₂ : inst.toTuple hwf t₂ (hS t₂ ht₂) ∈ inst.toSubrelation hwf S hS := by
          simp only [EVPPInstance.toSubrelation, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists]
          exact ⟨t₂, ht₂, rfl⟩
        exact (satisfiesWithPreds_iff.mp hsat) _ hu₁ _ hu₂
      · rwa [inst.card_toSubrelation hwf S hS, inst.card_toRelation hwf] at hle
    · rintro ⟨S, hS, hwf, hpair, hle⟩
      refine ⟨hwf, ?_⟩
      rw [g3ErrorWithPreds_le_iff (inst.toRelation_nonempty hwf)]
      refine ⟨inst.toSubrelation hwf S hS, inst.toSubrelation_subset_toRelation hwf S hS, ?_, ?_⟩
      · rw [satisfiesWithPreds_iff]
        intro u₁ hu₁ u₂ hu₂ hX
        simp only [EVPPInstance.toSubrelation, Finset.mem_map, Finset.mem_attach, true_and,
          Subtype.exists] at hu₁ hu₂
        rcases hu₁ with ⟨t₁, ht₁, rfl⟩
        rcases hu₂ with ⟨t₂, ht₂, rfl⟩
        exact (inst.pairSatisfiesBool_eq_true_iff hwf (hS t₁ ht₁) (hS t₂ ht₂)).mp
          (hpair t₁ ht₁ t₂ ht₂) hX
      · rwa [inst.card_toSubrelation hwf S hS, inst.card_toRelation hwf]
  rw [hset]
  refine mem_NP_of_subsetWitness (encγ := encList encNat)
    (vs := EVPPInstance.tuples) (by fun_prop)
    computableInPolyTime_evppWitnessCheck ?_
  intro inst l hnd _
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  simp only [evppWitnessCheck, EVPPInstance.listSatisfiesBool, Bool.and_eq_true,
    EVPPInstance.wellFormedBool_eq_true_iff, List.all_eq_true, decide_eq_true_eq, P,
    List.mem_toFinset, hcard, and_assoc]

/-- Restricting a problem in `NP` by a polynomial-time computable Boolean guard stays in `NP`. -/
theorem mem_NP_guard {c : EVPPInstance → Bool}
    (hc : ComputableInPolyTime c encEVPPInstance encBool)
    {A : Set EVPPInstance} (hA : A ∈ NP encEVPPInstance) :
    {inst | c inst = true ∧ inst ∈ A} ∈ NP encEVPPInstance := by
  obtain ⟨p, V, hV, hVer⟩ := mem_NP.mp hA
  refine mem_NP.mpr ⟨p, fun x => c x.1 && V x, ?_, hVer.guard⟩
  exact ComputableInPolyTime.bool_and' (hc.comp (ComputableInPolyTime.fst _ _)) hV

/-- `EVPP` restricted to symmetric and reflexive predicates belongs to `NP`. -/
theorem EVPP_symRef_mem_NP : EVPP_symRef ∈ NP encEVPPInstance := by
  have heq : EVPP_symRef = {inst | inst.allSymRefBool = true ∧ inst ∈ EVPP} := by
    ext inst
    simp [EVPP_symRef, EVPPInstance.allSymRefBool_eq_true_iff]
  rw [heq]
  exact mem_NP_guard EVPPInstance.computableInPolyTime_allSymRefBool EVPP_mem_NP

/-- `EVPP` restricted to transitive, reflexive, and antisymmetric predicates belongs to `NP`. -/
theorem EVPP_traRefAsym_mem_NP : EVPP_traRefAsym ∈ NP encEVPPInstance := by
  have heq : EVPP_traRefAsym = {inst | inst.allTraRefAsymBool = true ∧ inst ∈ EVPP} := by
    ext inst
    simp [EVPP_traRefAsym, EVPPInstance.allTraRefAsymBool_eq_true_iff]
  rw [heq]
  exact mem_NP_guard EVPPInstance.computableInPolyTime_allTraRefAsymBool EVPP_mem_NP

/-- `EVPP` for ordered functional dependencies belongs to `NP`. -/
theorem EVPP_orderedFD_mem_NP : EVPP_orderedFD ∈ NP encEVPPInstance :=
  EVPP_traRefAsym_mem_NP

end Papers.arxiv_2306_09006
