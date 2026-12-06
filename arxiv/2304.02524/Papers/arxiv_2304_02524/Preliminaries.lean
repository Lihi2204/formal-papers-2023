module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
public import CslibFrontier.Computability.Complexity.Problems.SAT.Declared
public import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.DenseRelabel
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import PaperLib.Computability.Complexity.SharpModP
public import PaperLib.Topology.JordanCurve.PlanarGraph.Subdivision
public import Papers.arxiv_2304_02524.Defs

import CslibFrontier.Computability.Complexity.AcceptCount
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared

/-!
# Preliminaries: Counting Complexity, CNF Structural Variants, and `#SAT` as ZH-Diagrams

This module formalizes Section 1 of Laakkonen, Meichanetzidis, and van de
Wetering (`arXiv:2304.02524`), establishing:

1. **Definition 1 (`SAT`, `#SAT`, `#_M SAT`)**: Boolean CNF formulas `φ : 𝔹^n → 𝔹` represented on
   `Cslib.Complexity.DeclaredCNF` under unary-variable-count input encoding `encUnaryDeclaredCNF`
   (so input size is `Θ(n + ∑ |c_i|)`), well-formedness characterization `wellFormed_iff_forall_lt`,
   model counting `SharpDeclaredSAT`, modular model counting
   `SharpModDeclaredSAT M`, and satisfiability `DeclaredSAT`, together with `#P`-, `#_M P`-, and
   `NP`-completeness via Cook–Levin.
2. **Formula graphs and syntactic restrictions (`kSAT`, `PL-`, `MON-`, `BI-`, `3DEG-`)**:
   bipartite variable-clause `incidenceSimpleGraph`, variable `primalSimpleGraph`, topological
   planarity `IsPlanarCNF`, monotonicity `IsMonotoneCNF`, primal bipartiteness `IsBipartiteCNF`,
   degree-`≤ 3` variable participation `IsThreeDegCNF`, and generic `#P` / `#_M P` / `NP`
   membership on any restricted domain `S : Set DeclaredCNF`.
3. **Section 1.3 (`#SAT` instances as scalar ZH-diagrams)**: translation `toZHFragDiagram` of any
   well-formed CNF formula into a scalar phase-free ZH-diagram (with variable Z-spiders, `0`-labeled
   clause H-boxes, and `π`-phase X-spider negations on positive literals) whose contracted scalar
   value equals `(φ.modelCount : ℂ)`.
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Section 1.1: `DeclaredCNF`, Unary-Count Input Encoding, and Definition 1 -/

/-- Canonical binary input encoding of a CNF formula `φ : 𝔹^n → 𝔹` (`DeclaredCNF`) pairing the
declared variable count `n = φ.numVars` in unary (`1^n`) with the clause list `φ.formula`
(`encCNF`), so input bit-length is polynomial in `(n, m)`. -/
abbrev encUnaryDeclaredCNF : DeclaredCNF ↪ List Bool :=
  encDeclaredCNF

/-- Total polynomial-time decoder for `encUnaryDeclaredCNF`. -/
abbrev unaryDeclaredCNFDecoder : Decoder encUnaryDeclaredCNF :=
  declaredCNFDecoder

/-- Projecting `DeclaredCNF.numVars` in unary is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_declaredNumVars :
    ComputableInPolyTime DeclaredCNF.numVars encUnaryDeclaredCNF encUnary := by
  fun_prop

/-- Projecting `DeclaredCNF.formula` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_declaredFormula :
    ComputableInPolyTime DeclaredCNF.formula encUnaryDeclaredCNF encCNF := by
  fun_prop

/-- Constructing a `DeclaredCNF` from `(numVars, formula)` is computable in polynomial time. -/
theorem computableInPolyTime_declaredCNFMk {α : Type} {encA : α ↪ List Bool}
    {n : α → ℕ} {f : α → CNF ℕ}
    (hn : ComputableInPolyTime n encA encUnary)
    (hf : ComputableInPolyTime f encA encCNF) :
    ComputableInPolyTime (fun a ↦ DeclaredCNF.mk (n a) (f a)) encA encUnaryDeclaredCNF :=
  encDeclaredCNF_mk_polyTime hn hf

/-- `DeclaredCNF.wellFormed` is computable in polynomial time under `encUnaryDeclaredCNF`. -/
@[fun_prop]
theorem computableInPolyTime_declaredWellFormed :
    ComputableInPolyTime DeclaredCNF.wellFormed encUnaryDeclaredCNF encBool :=
  DeclaredCNF.computableInPolyTime_wellFormed

/-- Boolean evaluation `φ(x₁, …, xₙ)` of a `DeclaredCNF` on an `n`-bit assignment
`x : Fin φ.numVars → Bool`. -/
@[expose]
def evalDeclaredCNF (φ : DeclaredCNF) (x : Fin φ.numVars → Bool) : Bool :=
  φ.formula.eval fun v ↦ if h : v < φ.numVars then x ⟨v, h⟩ else false

theorem evalDeclaredCNF_eq_eval (φ : DeclaredCNF) (x : Fin φ.numVars → Bool) :
    evalDeclaredCNF φ x =
      φ.formula.eval (fun v ↦ if h : v < φ.numVars then x ⟨v, h⟩ else false) := rfl

/-- Equivalence between `DeclaredCNF.WellFormed` and bounded variable indices `< φ.numVars`. -/
theorem wellFormed_iff_forall_lt (φ : DeclaredCNF) :
    φ.WellFormed ↔ ∀ v ∈ φ.formula.vars, v < φ.numVars :=
  Iff.rfl

/-- Exact characterization of `φ.modelCount` (`#(φ)` in Definition 1) as the cardinality of
`{x ∈ 𝔹^n | φ(x) = 1}`. -/
theorem modelCount_eq_card_satisfying (φ : DeclaredCNF) :
    φ.modelCount = (Finset.univ.filter fun x : Fin φ.numVars →
      Bool ↦ evalDeclaredCNF φ x = true).card := by
  unfold DeclaredCNF.modelCount CNF.modelCountOn evalDeclaredCNF
  let e : (Finset.range φ.numVars → Bool) ≃ (Fin φ.numVars → Bool) :=
    { toFun := fun τ i ↦ τ ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun x v ↦ x ⟨v.1, Finset.mem_range.mp v.2⟩
      left_inv := fun τ ↦ by ext ⟨v, hv⟩; rfl
      right_inv := fun x ↦ by ext ⟨i, hi⟩; rfl }
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv e fun τ ↦ ?_)
  have heq : (fun v ↦ if h : v < φ.numVars then e τ ⟨v, h⟩ else false) =
      (fun v ↦ if hv : v ∈ Finset.range φ.numVars then τ ⟨v, hv⟩ else false) := by
    ext v
    by_cases hv : v < φ.numVars <;> simp [e, hv]
  rw [heq]

/-- Upper bound `0 ≤ #(φ) ≤ 2^n` for any `n`-variable `DeclaredCNF`. -/
theorem modelCount_le_two_pow_numVars (φ : DeclaredCNF) :
    φ.modelCount ≤ 2 ^ φ.numVars := by
  rw [modelCount_eq_card_satisfying]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **Definition 1, Part 2 (`#SAT` on `DeclaredCNF`)**: number of satisfying Boolean assignments
`x ∈ 𝔹^n` of a well-formed CNF formula `φ : 𝔹^n → 𝔹` (and `0` if ill-formed). -/
@[expose]
def SharpDeclaredSAT (φ : DeclaredCNF) : ℕ :=
  if φ.wellFormed then φ.modelCount else 0

/-- **Definition 1, Part 3 (`#_M SAT` on `DeclaredCNF`)**: `#(φ) mod M`. -/
@[expose]
def SharpModDeclaredSAT (M : ℕ) (φ : DeclaredCNF) : ℕ :=
  SharpDeclaredSAT φ % M

theorem SharpModDeclaredSAT_eq_mod (M : ℕ) (φ : DeclaredCNF) :
    SharpModDeclaredSAT M φ = SharpDeclaredSAT φ % M := rfl

/-- On well-formed formulas, `SharpDeclaredSAT φ = φ.modelCount`. -/
@[simp]
theorem SharpDeclaredSAT_of_wellFormed {φ : DeclaredCNF} (hφ : φ.WellFormed) :
    SharpDeclaredSAT φ = φ.modelCount := by
  simp [SharpDeclaredSAT, φ.wellFormed_eq_true_iff.mpr hφ]

/-- On ill-formed formulas, `SharpDeclaredSAT φ = 0`. -/
theorem SharpDeclaredSAT_of_wellFormed_false {φ : DeclaredCNF} (hφ : φ.wellFormed = false) :
    SharpDeclaredSAT φ = 0 := by
  simp [SharpDeclaredSAT, hφ]

/-- Upper bound `SharpDeclaredSAT φ ≤ 2 ^ φ.numVars`. -/
theorem SharpDeclaredSAT_le_two_pow (φ : DeclaredCNF) :
    SharpDeclaredSAT φ ≤ 2 ^ φ.numVars := by
  unfold SharpDeclaredSAT
  split_ifs
  · exact modelCount_le_two_pow_numVars φ
  · exact Nat.zero_le _

/-- Bit-size bound `(SharpDeclaredSAT φ).size ≤ φ.numVars + 1`. -/
theorem SharpDeclaredSAT_size_le (φ : DeclaredCNF) :
    (SharpDeclaredSAT φ).size ≤ φ.numVars + 1 :=
  (Nat.size_le_size (SharpDeclaredSAT_le_two_pow φ)).trans (by simp [Nat.size_pow])

/-- **Definition 1, Part 1 (`SAT` vs `#SAT`)**: `φ ∈ DeclaredSAT ↔ #(φ) > 0`. -/
theorem mem_DeclaredSAT_iff_pos (φ : DeclaredCNF) :
    φ ∈ DeclaredSAT ↔ 0 < SharpDeclaredSAT φ := by
  unfold DeclaredSAT SharpDeclaredSAT
  by_cases hwf : φ.WellFormed
  · rw [ite_eq_left (φ.wellFormed_eq_true_iff.mpr hwf)]
    simp only [Set.mem_ofPred_eq, hwf, true_and]
    rw [modelCount_eq_card_satisfying, Finset.card_pos, Finset.Nonempty]
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨fun i ↦ σ i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      unfold evalDeclaredCNF
      rw [← hσ]
      exact CNF.eval_congr fun v hv ↦ by simp [hwf v hv]
    · rintro ⟨x, hx⟩
      exact ⟨fun v ↦ if h : v < φ.numVars then x ⟨v, h⟩ else false, (Finset.mem_filter.mp hx).2⟩
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    simp [hwf, hwff]

private def declaredSATVerifier (p : DeclaredCNF × List Bool) : Bool :=
  p.1.wellFormed &&
    (p.1.formula.all fun c ↦ c.any fun l ↦ p.2.getD l.1 false == l.2)

private lemma clause_eval_eq_any (σ : ℕ → Bool) (c : Clause ℕ) :
    c.eval σ = c.any fun l ↦ σ l.1 == l.2 :=
  rfl

private lemma cnf_eval_eq_all_any (σ : ℕ → Bool) (φ : CNF ℕ) :
    φ.eval σ = φ.all fun c ↦ c.any fun l ↦ σ l.1 == l.2 :=
  rfl

private lemma acceptCount_declaredSATVerifier (φ : DeclaredCNF) :
    acceptCount declaredSATVerifier φ φ.numVars = SharpDeclaredSAT φ := by
  by_cases hwf : φ.WellFormed
  · have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
    rw [SharpDeclaredSAT_of_wellFormed hwf, modelCount_eq_card_satisfying, acceptCount]
    congr 1; ext x
    have hcongr : declaredSATVerifier (φ, List.ofFn x) = evalDeclaredCNF φ x := by
      change (φ.wellFormed &&
          CNF.eval (fun v ↦ (List.ofFn x).getD v false) φ.formula) =
        CNF.eval (fun v ↦ if h : v < φ.numVars then x ⟨v, h⟩ else false) φ.formula
      rw [hwft, Bool.true_and]
      refine CNF.eval_congr fun v hv ↦ ?_
      have hlt : v < φ.numVars := hwf v hv
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [hlt]
    simp [hcongr]
  · have hwff : φ.wellFormed = false :=
      Bool.eq_false_iff.mpr (mt φ.wellFormed_eq_true_iff.mp hwf)
    rw [acceptCount_eq_zero_iff.mpr (fun _ ↦ by simp [declaredSATVerifier, hwff])]
    simp [SharpDeclaredSAT, hwff]

/-- `SharpDeclaredSAT` belongs to `#P` (`Cslib.Complexity.SharpP encUnaryDeclaredCNF`). -/
theorem SharpDeclaredSAT_mem_SharpP :
    SharpDeclaredSAT ∈ SharpP encUnaryDeclaredCNF := by
  have hV : ComputableInPolyTime declaredSATVerifier
      (encPair encUnaryDeclaredCNF encBits) encBool := by
    let litTest : List Bool × Literal ℕ → Bool :=
      fun q ↦ q.1.getD (min q.1.length q.2.1) false == q.2.2
    have hbits : ComputableInPolyTime (fun q : List Bool × Literal ℕ ↦ q.1)
        (encPair encBits (encPair encNat encBool)) encBits :=
      ComputableInPolyTime.fst _ _
    have hlen : ComputableInPolyTime (fun q : List Bool × Literal ℕ ↦ q.1.length)
        (encPair encBits (encPair encNat encBool)) encUnary :=
      ComputableInPolyTime.length_bits_comp hbits
    have hvar : ComputableInPolyTime (fun q : List Bool × Literal ℕ ↦ q.2.1)
        (encPair encBits (encPair encNat encBool)) encNat :=
      (ComputableInPolyTime.fst encNat encBool).comp (ComputableInPolyTime.snd _ _)
    have hmin : ComputableInPolyTime (fun q : List Bool × Literal ℕ ↦ min q.1.length q.2.1)
        (encPair encBits (encPair encNat encBool)) encUnary :=
      ComputableInPolyTime.binary_min_unary' hlen hvar
    have hget : ComputableInPolyTime
        (fun q : List Bool × Literal ℕ ↦ q.1.getD (min q.1.length q.2.1) false)
        (encPair encBits (encPair encNat encBool)) encBool :=
      ComputableInPolyTime.bitsGetDWithInput hbits hmin false
    have hpol : ComputableInPolyTime (fun q : List Bool × Literal ℕ ↦ q.2.2)
        (encPair encBits (encPair encNat encBool)) encBool :=
      (ComputableInPolyTime.snd encNat encBool).comp (ComputableInPolyTime.snd _ _)
    have hlit : ComputableInPolyTime litTest
        (encPair encBits (encPair encNat encBool)) encBool :=
      (ComputableInPolyTime.of_finite (fun r : Bool × Bool ↦ r.1 == r.2)).comp (hget.prod hpol)
    have hclause : ComputableInPolyTime
        (fun r : List Bool × Clause ℕ ↦ r.2.any fun l ↦ litTest (r.1, l))
        (encPair encBits (encList (encPair encNat encBool))) encBool :=
      ComputableInPolyTime.anyWithEncoding hlit
        (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    have hform : ComputableInPolyTime (fun p : DeclaredCNF × List Bool ↦ p.1.formula)
        (encPair encUnaryDeclaredCNF encBits)
        (encList (encList (encPair encNat encBool))) :=
      computableInPolyTime_declaredFormula.comp (ComputableInPolyTime.fst _ _)
    have hall : ComputableInPolyTime
        (fun p : DeclaredCNF × List Bool ↦
          p.1.formula.all fun c ↦ c.any fun l ↦ litTest (p.2, l))
        (encPair encUnaryDeclaredCNF encBits) encBool :=
      ComputableInPolyTime.allWithEncoding hclause (ComputableInPolyTime.snd _ _) hform
    have hwf : ComputableInPolyTime (fun p : DeclaredCNF × List Bool ↦ p.1.wellFormed)
        (encPair encUnaryDeclaredCNF encBits) encBool :=
      computableInPolyTime_declaredWellFormed.comp (ComputableInPolyTime.fst _ _)
    convert (ComputableInPolyTime.of_finite (fun r : Bool × Bool ↦ r.1 && r.2)).comp
      (hwf.prod hall) using 1
    ext ⟨φ, w⟩
    change declaredSATVerifier (φ, w) =
      (φ.wellFormed && (φ.formula.all fun c ↦ c.any fun l ↦
        w.getD (min w.length l.1) false == l.2))
    have hget_min : ∀ v : ℕ, w.getD (min w.length v) false = w.getD v false := fun v ↦ by
      rcases le_total v w.length with hle | hle
      · rw [min_eq_right hle]
      · rw [min_eq_left hle, List.getD_eq_default w false le_rfl, List.getD_eq_default w false hle]
    simp only [declaredSATVerifier, hget_min]
  have hm := mem_SharpP_of_polyTime_length (enc := encUnaryDeclaredCNF) hV
    computableInPolyTime_declaredNumVars
  convert hm using 1
  ext φ
  exact (acceptCount_declaredSATVerifier φ).symm

/-- `SharpModDeclaredSAT M` belongs to `#_M P`. -/
theorem SharpModDeclaredSAT_mem_SharpModP (M : ℕ) :
    SharpModDeclaredSAT M ∈ SharpModP M encUnaryDeclaredCNF :=
  mod_mem_SharpModP SharpDeclaredSAT_mem_SharpP M

/-- `DeclaredSAT` belongs to `NP`. -/
theorem DeclaredSAT_mem_NP :
    DeclaredSAT ∈ NP encUnaryDeclaredCNF :=
  mem_NP_iff_exists_SharpP.mpr ⟨SharpDeclaredSAT, SharpDeclaredSAT_mem_SharpP,
    mem_DeclaredSAT_iff_pos⟩

/-- Parsimonious embedding of any `CNF ℕ` into `DeclaredCNF` via dense variable relabeling. -/
@[expose]
def declaredOfCNF (φ : CNF ℕ) : DeclaredCNF :=
  ⟨φ.numVars, CNF.denseRelabel φ⟩

/-- `declaredOfCNF φ` is always well-formed. -/
theorem declaredOfCNF_wellFormed (φ : CNF ℕ) :
    (declaredOfCNF φ).WellFormed := by
  intro v hv
  exact CNF.mem_vars_denseRelabel_lt φ hv

/-- `declaredOfCNF` preserves exact clause lengths. -/
theorem declaredOfCNF_clause_length {k : ℕ} {φ : CNF ℕ} (h : ∀ c ∈ φ, c.length ≤ k) :
    ∀ c ∈ (declaredOfCNF φ).formula, c.length ≤ k :=
  (CNF.all_length_le_denseRelabel φ).mpr h

/-- `declaredOfCNF` is parsimonious (`SharpDeclaredSAT (declaredOfCNF φ) = SharpSAT φ`). -/
@[simp]
theorem SharpDeclaredSAT_declaredOfCNF (φ : CNF ℕ) :
    SharpDeclaredSAT (declaredOfCNF φ) = SharpSAT φ := by
  rw [SharpDeclaredSAT_of_wellFormed (declaredOfCNF_wellFormed φ)]
  exact CNF.modelCountOn_denseRelabel φ

/-- `declaredOfCNF` is computable in polynomial time (`encCNF → encUnaryDeclaredCNF`). -/
@[fun_prop]
theorem computableInPolyTime_declaredOfCNF :
    ComputableInPolyTime declaredOfCNF encCNF encUnaryDeclaredCNF :=
  computableInPolyTime_declaredCNFMk SAT.computableInPolyTime_numVars
    SAT.computableInPolyTime_denseRelabel

/-- `#SAT` on `DeclaredCNF` is `#P`-complete under polynomial-time counting Turing reductions. -/
theorem SharpDeclaredSAT_countingTuringComplete :
    CountingTuringComplete encUnaryDeclaredCNF SharpDeclaredSAT := by
  rw [← SharpModPComplete_zero_iff]
  refine ⟨by rw [SharpModP_zero]; exact SharpDeclaredSAT_mem_SharpP, ?_⟩
  refine SharpModPHard.trans cnfDecoder (sharpSAT_mod_sharpModPComplete 0).2 ?_
  refine countingTuringReducible_of_singleQuery declaredOfCNF
    (fun φ ↦ (declaredOfCNF φ).numVars + 1) (fun p ↦ p.2)
    computableInPolyTime_declaredOfCNF
    (by have h := computableInPolyTime_declaredNumVars.comp computableInPolyTime_declaredOfCNF
        fun_prop)
    (ComputableInPolyTime.snd _ _)
    (fun φ ↦ SharpDeclaredSAT_size_le (declaredOfCNF φ))
    (fun φ ↦ by simp)

/-- `#_M SAT` on `DeclaredCNF` is `#_M P`-complete for every modulus `M : ℕ`. -/
theorem SharpModDeclaredSAT_sharpModPComplete (M : ℕ) :
    SharpModPComplete M encUnaryDeclaredCNF (SharpModDeclaredSAT M) := by
  refine ⟨SharpModDeclaredSAT_mem_SharpModP M, ?_⟩
  refine SharpModPHard.trans cnfDecoder (sharpSAT_mod_sharpModPComplete M).2 ?_
  refine countingTuringReducible_of_singleQuery declaredOfCNF
    (fun φ ↦ (declaredOfCNF φ).numVars + 1) (fun p ↦ p.2)
    computableInPolyTime_declaredOfCNF
    (by have h := computableInPolyTime_declaredNumVars.comp computableInPolyTime_declaredOfCNF
        fun_prop)
    (ComputableInPolyTime.snd _ _)
    (fun φ ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans
      (SharpDeclaredSAT_size_le (declaredOfCNF φ)))
    (fun φ ↦ by simp [SharpModDeclaredSAT])

/-! ### Section 1.2: Formula Graphs and Structural Variants (`kSAT`, `PL-`, `MON-`, `BI-`,
  `3DEG-`) -/

/-- `φ ∈ kSAT`: `φ` is well-formed and every clause has length at most `k`. -/
@[expose]
def IsKSAT (k : ℕ) (φ : DeclaredCNF) : Prop :=
  φ.WellFormed ∧ ∀ c ∈ φ.formula, c.length ≤ k

/-- Variables occurring in a single clause `c` (in order of occurrence, with multiplicity). -/
@[expose]
def clauseVars {V : Type*} (c : Clause V) : List V :=
  c.map Prod.fst

@[simp] theorem clauseVars_nil {V : Type*} : clauseVars ([] : Clause V) = [] := rfl

@[simp] theorem clauseVars_cons {V : Type*} (l : Literal V) (c : Clause V) :
    clauseVars (l :: c) = l.1 :: clauseVars c := rfl

theorem clauseVars_eq_map {V : Type*} (c : Clause V) : clauseVars c = c.map Prod.fst := rfl

/-- Bipartite variable-clause incidence graph of `φ : DeclaredCNF`, with one vertex `Sum.inl i`
for each variable `i : Fin φ.numVars` and one vertex `Sum.inr j` for each clause
`j : Fin φ.formula.length`, connected iff variable `i.1` occurs in clause `φ.formula[j.1]`. -/
@[expose]
def incidenceSimpleGraph (φ : DeclaredCNF) :
    _root_.SimpleGraph (Fin φ.numVars ⊕ Fin φ.formula.length) where
  Adj
    | Sum.inl i, Sum.inr j => i.1 ∈ clauseVars (φ.formula[j.1])
    | Sum.inr j, Sum.inl i => i.1 ∈ clauseVars (φ.formula[j.1])
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

@[simp, grind =]
theorem incidenceSimpleGraph_adj_inl_inr (φ : DeclaredCNF) (i : Fin φ.numVars)
    (j : Fin φ.formula.length) :
    (incidenceSimpleGraph φ).Adj (Sum.inl i) (Sum.inr j) ↔ i.1 ∈ clauseVars (φ.formula[j.1]) :=
  Iff.rfl

@[simp, grind =]
theorem incidenceSimpleGraph_adj_inr_inl (φ : DeclaredCNF) (j : Fin φ.formula.length)
    (i : Fin φ.numVars) :
    (incidenceSimpleGraph φ).Adj (Sum.inr j) (Sum.inl i) ↔ i.1 ∈ clauseVars (φ.formula[j.1]) :=
  Iff.rfl

@[simp, grind =]
theorem incidenceSimpleGraph_adj_inl_inl (φ : DeclaredCNF) (i i' : Fin φ.numVars) :
    (incidenceSimpleGraph φ).Adj (Sum.inl i) (Sum.inl i') ↔ False := by
  simp [incidenceSimpleGraph]

@[simp, grind =]
theorem incidenceSimpleGraph_adj_inr_inr (φ : DeclaredCNF) (j j' : Fin φ.formula.length) :
    (incidenceSimpleGraph φ).Adj (Sum.inr j) (Sum.inr j') ↔ False := by
  simp [incidenceSimpleGraph]

/-- Primal variable graph of `φ : DeclaredCNF`, with one vertex per variable `i : Fin φ.numVars`
and an edge between distinct variables `i ≠ i'` iff they co-occur in some clause of `φ.formula`. -/
@[expose]
def primalSimpleGraph (φ : DeclaredCNF) : _root_.SimpleGraph (Fin φ.numVars) where
  Adj i i' := i ≠ i' ∧ ∃ c ∈ φ.formula, i.1 ∈ clauseVars c ∧ i'.1 ∈ clauseVars c
  symm := ⟨fun _ _ ⟨hne, c, hc, h1, h2⟩ ↦ ⟨hne.symm, c, hc, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem primalSimpleGraph_adj (φ : DeclaredCNF) (i i' : Fin φ.numVars) :
    (primalSimpleGraph φ).Adj i i' ↔
      i ≠ i' ∧ ∃ c ∈ φ.formula, i.1 ∈ clauseVars c ∧ i'.1 ∈ clauseVars c :=
  Iff.rfl

/-- **`PL-` (`IsPlanarCNF`)**: `φ` is well-formed and its bipartite incidence graph is
topologically planar in `ℂ`. -/
@[expose]
def IsPlanarCNF (φ : DeclaredCNF) : Prop :=
  φ.WellFormed ∧ (incidenceSimpleGraph φ).IsTopologicallyPlanar

/-- Stronger straight-line planarity predicate for CNF incidence graphs. -/
@[expose]
def IsStraightLinePlanarCNF (φ : DeclaredCNF) : Prop :=
  φ.WellFormed ∧ PaperLib.SimpleGraph.HasStraightLineDrawing (incidenceSimpleGraph φ)

/-- **`MON-` (`IsMonotoneCNF`)**: `φ` is well-formed and contains either no negated variables
(all literals positive) or no unnegated variables (all literals negative). -/
@[expose]
def IsMonotoneCNF (φ : DeclaredCNF) : Prop :=
  φ.WellFormed ∧
    ((∀ c ∈ φ.formula, ∀ l ∈ c, l.2 = true) ∨ (∀ c ∈ φ.formula, ∀ l ∈ c, l.2 = false))

/-- Positive monotone CNF predicate (all literals unnegated). -/
@[expose]
def IsPositiveCNF (φ : DeclaredCNF) : Prop :=
  φ.WellFormed ∧ ∀ c ∈ φ.formula, ∀ l ∈ c, l.2 = true

theorem IsPositiveCNF.isMonotoneCNF {φ : DeclaredCNF} (h : IsPositiveCNF φ) :
    IsMonotoneCNF φ :=
  ⟨h.1, Or.inl h.2⟩

/-- **`BI-` (`IsBipartiteCNF`)**: `φ` is well-formed and its primal variable graph is bipartite
(`2`-colorable), with every clause containing at most one variable from each color class. -/
@[expose]
def IsBipartiteCNF (φ : DeclaredCNF) : Prop :=
  φ.WellFormed ∧ (primalSimpleGraph φ).Colorable 2 ∧
    ∃ part : Fin φ.numVars → Bool, ∀ c ∈ φ.formula,
      ((clauseVars c).filter fun v ↦ ∃ hv : v < φ.numVars, part ⟨v, hv⟩ = false).Nodup ∧
      ((clauseVars c).filter fun v ↦ ∃ hv : v < φ.numVars, part ⟨v, hv⟩ = false).length ≤ 1 ∧
      ((clauseVars c).filter fun v ↦ ∃ hv : v < φ.numVars, part ⟨v, hv⟩ = true).Nodup ∧
      ((clauseVars c).filter fun v ↦ ∃ hv : v < φ.numVars, part ⟨v, hv⟩ = true).length ≤ 1

/-- **`3DEG-` (`IsThreeDegCNF`)**: `φ` is well-formed and each variable appears in at most `3`
clauses. -/
@[expose]
def IsThreeDegCNF (φ : DeclaredCNF) : Prop :=
  φ.WellFormed ∧ ∀ v < φ.numVars, (φ.formula.filter fun c ↦ v ∈ clauseVars c).length ≤ 3

/-- A total literal-occurrence bound `φ.formula.vars.count v ≤ 3` implies `IsThreeDegCNF φ`. -/
theorem isThreeDegCNF_of_vars_count_le_three {φ : DeclaredCNF} (hwf : φ.WellFormed)
    (hcnt : ∀ v < φ.numVars, φ.formula.vars.count v ≤ 3) : IsThreeDegCNF φ := by
  refine ⟨hwf, fun v hv ↦ le_trans ?_ (hcnt v hv)⟩
  have hle : ∀ f : CNF ℕ, (f.filter fun c ↦ v ∈ clauseVars c).length ≤ f.vars.count v := by
    intro f
    induction f with
    | nil => simp [CNF.vars]
    | cons c cs ih =>
      have hvars : CNF.vars (c :: cs) = clauseVars c ++ CNF.vars cs := by
        simp [CNF.vars, clauseVars]
      rw [hvars, List.count_append, List.filter_cons]
      by_cases h : v ∈ clauseVars c
      · have hc : 1 ≤ (clauseVars c).count v := List.count_pos_iff.mpr h
        simp [h]
        omega
      · simp [h]
        omega
  exact hle φ.formula

/-- Canonical binary encoding of a restricted CNF domain `S : Set DeclaredCNF`. -/
@[expose]
def encRestricted (S : Set DeclaredCNF) : {φ : DeclaredCNF // φ ∈ S} ↪ List Bool :=
  (Function.Embedding.subtype fun φ ↦ φ ∈ S).trans encUnaryDeclaredCNF

/-- `#SAT` restricted to instances in `S : Set DeclaredCNF`. -/
@[expose]
def sharpRestricted (S : Set DeclaredCNF) (φ : {φ : DeclaredCNF // φ ∈ S}) : ℕ :=
  SharpDeclaredSAT φ.1

theorem sharpRestricted_eq (S : Set DeclaredCNF) (φ : {φ : DeclaredCNF // φ ∈ S}) :
    sharpRestricted S φ = SharpDeclaredSAT φ.1 := rfl

/-- `#_M SAT` restricted to instances in `S : Set DeclaredCNF`. -/
@[expose]
def sharpModRestricted (M : ℕ) (S : Set DeclaredCNF) (φ : {φ : DeclaredCNF // φ ∈ S}) : ℕ :=
  SharpModDeclaredSAT M φ.1

/-- Decision `SAT` restricted to instances in `S : Set DeclaredCNF`. -/
@[expose]
def satRestricted (S : Set DeclaredCNF) : Set {φ : DeclaredCNF // φ ∈ S} :=
  {φ | φ.1 ∈ DeclaredSAT}

private theorem computableInPolyTime_subtypeVal (S : Set DeclaredCNF) :
    ComputableInPolyTime Subtype.val (encRestricted S) encUnaryDeclaredCNF :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl

/-- Every restricted `#SAT` variant belongs to `#P`. -/
theorem sharpRestricted_mem_SharpP (S : Set DeclaredCNF) :
    sharpRestricted S ∈ SharpP (encRestricted S) :=
  SharpP.comp_mem SharpDeclaredSAT_mem_SharpP (computableInPolyTime_subtypeVal S)

/-- Every restricted `#_M SAT` variant belongs to `#_M P`. -/
theorem sharpModRestricted_mem_SharpModP (M : ℕ) (S : Set DeclaredCNF) :
    sharpModRestricted M S ∈ SharpModP M (encRestricted S) :=
  mod_mem_SharpModP (sharpRestricted_mem_SharpP S) M

/-- Every restricted `SAT` variant belongs to `NP`. -/
theorem satRestricted_mem_NP (S : Set DeclaredCNF) :
    satRestricted S ∈ NP (encRestricted S) :=
  mem_NP_iff_exists_SharpP.mpr ⟨sharpRestricted S, sharpRestricted_mem_SharpP S,
    fun φ ↦ mem_DeclaredSAT_iff_pos φ.1⟩

/-- Helper establishing `CountingTuringReducible` into `sharpRestricted S` from a polynomial-time
map `r : α → DeclaredCNF` landing inside `S`. -/
theorem countingTuringReducible_to_restricted {α : Type} {encA : α ↪ List Bool}
    {S : Set DeclaredCNF} {f : α → ℕ}
    (r : α → DeclaredCNF) (bound : α → ℕ) (post : α × ℕ → ℕ)
    (hr_mem : ∀ a, r a ∈ S)
    (hr : ComputableInPolyTime r encA encUnaryDeclaredCNF)
    (hbound : ComputableInPolyTime bound encA encUnary)
    (hpost : ComputableInPolyTime post (encPair encA encNat) encNat)
    (hsize : ∀ a, (SharpDeclaredSAT (r a)).size ≤ bound a)
    (hspec : ∀ a, post (a, SharpDeclaredSAT (r a)) = f a) :
    CountingTuringReducible encA (encRestricted S) f (sharpRestricted S) :=
  countingTuringReducible_of_singleQuery (fun a ↦ ⟨r a, hr_mem a⟩) bound post
    (hr.of_enc_eq fun _ ↦ rfl) hbound hpost hsize hspec

/-- Helper establishing `CountingTuringReducible` into `sharpModRestricted M S` from a
polynomial-time map `r : α → DeclaredCNF` landing inside `S`. -/
theorem countingTuringReducible_to_modRestricted {α : Type} {encA : α ↪ List Bool}
    {M : ℕ} {S : Set DeclaredCNF} {f : α → ℕ}
    (r : α → DeclaredCNF) (bound : α → ℕ) (post : α × ℕ → ℕ)
    (hr_mem : ∀ a, r a ∈ S)
    (hr : ComputableInPolyTime r encA encUnaryDeclaredCNF)
    (hbound : ComputableInPolyTime bound encA encUnary)
    (hpost : ComputableInPolyTime post (encPair encA encNat) encNat)
    (hsize : ∀ a, (SharpModDeclaredSAT M (r a)).size ≤ bound a)
    (hspec : ∀ a, post (a, SharpModDeclaredSAT M (r a)) = f a) :
    CountingTuringReducible encA (encRestricted S) f (sharpModRestricted M S) :=
  countingTuringReducible_of_singleQuery (fun a ↦ ⟨r a, hr_mem a⟩) bound post
    (hr.of_enc_eq fun _ ↦ rfl) hbound hpost hsize hspec

/-! ### Section 1.3: Embedding `#SAT` Instances as Scalar ZH-Diagrams -/

/-- Translation of a well-formed CNF formula `φ : DeclaredCNF` into a scalar diagram in
`ZHFragDiagram k` (`§1.3`, de Beaudrap et al.):
- Wires `0 .. n - 1` carry variable values (pinned to `0`-phase Z-spiders so unused variables still
  contribute a factor of `2`).
- Wires `n .. n + L - 1` (`L = (occurrences φ.formula).length`) carry clause-side literal inputs.
- For each occurrence `o` at index `t < L`, a `2`-legged X-spider joins variable wire `o.lit.1` to
  wire `n + t`, with phase `π` (`isPi = true`) when `o.lit.2 = true` (unnegated variable) and phase
  `0` (`isPi = false`) when `o.lit.2 = false` (negated variable).
- Each clause `c_j` becomes a `0`-labeled H-box (`isNegOne = false`) attached to its occurrence
  wires `n + t`. -/
@[expose]
def toZHFragDiagram (k : ℕ) (φ : DeclaredCNF) : ZHFragDiagram k :=
  let n := φ.numVars
  let occs := occurrences φ.formula
  let W := n + occs.length
  if hwf : ∀ o ∈ occs, o.lit.1 < n then
    let varNodes : List (ZHFragNode k W) :=
      (List.finRange n).map fun i ↦
        ZHFragNode.zSpider [⟨i.1, by omega⟩] 0
    let litNodes : List (ZHFragNode k W) :=
      (List.finRange occs.length).map fun t ↦
        let o : Occurrence ℕ := occs[t.1]
        have hv : o.lit.1 < W := Nat.lt_add_right _ (hwf o (List.getElem_mem t.2))
        ZHFragNode.xSpider [⟨o.lit.1, hv⟩, ⟨n + t.1, by omega⟩] o.lit.2
    let clauseNodes : List (ZHFragNode k W) :=
      (List.finRange φ.formula.length).map fun j ↦
        let legs : List (Fin W) :=
          ((List.finRange occs.length).filter fun t ↦ occs[t.1].clause == j.1).map fun t ↦
            ⟨n + t.1, by omega⟩
        ZHFragNode.hBox legs false
    ⟨W, varNodes ++ litNodes ++ clauseNodes⟩
  else
    ⟨0, [ZHFragNode.hBox [] false]⟩

theorem toZHFragDiagram_of_occ_lt (k : ℕ) (φ : DeclaredCNF)
    (hwf : ∀ o ∈ occurrences φ.formula, o.lit.1 < φ.numVars) :
    toZHFragDiagram k φ =
      let n := φ.numVars
      let occs := occurrences φ.formula
      let W := n + occs.length
      let varNodes : List (ZHFragNode k W) :=
        (List.finRange n).map fun i ↦ ZHFragNode.zSpider [⟨i.1, by omega⟩] 0
      let litNodes : List (ZHFragNode k W) :=
        (List.finRange occs.length).map fun t ↦
          let o : Occurrence ℕ := occs[t.1]
          have hv : o.lit.1 < W := Nat.lt_add_right _ (hwf o (List.getElem_mem t.2))
          ZHFragNode.xSpider [⟨o.lit.1, hv⟩, ⟨n + t.1, by omega⟩] o.lit.2
      let clauseNodes : List (ZHFragNode k W) :=
        (List.finRange φ.formula.length).map fun j ↦
          let legs : List (Fin W) :=
            ((List.finRange occs.length).filter fun t ↦ occs[t.1].clause == j.1).map fun t ↦
              ⟨n + t.1, by omega⟩
          ZHFragNode.hBox legs false
      ⟨W, varNodes ++ litNodes ++ clauseNodes⟩ := by
  dsimp only [toZHFragDiagram]; rw [dite_eq_left hwf]

theorem toZHFragDiagram_of_not_occ_lt (k : ℕ) (φ : DeclaredCNF)
    (hnwf : ¬ ∀ o ∈ occurrences φ.formula, o.lit.1 < φ.numVars) :
    toZHFragDiagram k φ = ⟨0, [ZHFragNode.hBox [] false]⟩ := by
  dsimp only [toZHFragDiagram]; rw [dite_eq_right hnwf]

private lemma hbox_clause_eval_eq {W : ℕ} (legs : List (Fin W)) (σ : Fin W → Bool) :
    (ZHFragNode.hBox (k := 0) legs false).toZHNode.eval σ =
      if legs.any (fun w ↦ !(σ w)) then 1 else 0 := by
  rw [ZHFragNode.toZHNode_hBox, ZHNode.eval_mk, ZHGenKind.eval_hBox, hBoxTensor_eq_ite]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hall : ∀ j : Fin legs.length, σ legs[j] = true
  · rw [ite_eq_left hall]
    have hany : legs.any (fun w ↦ !(σ w)) = false := by
      rw [List.any_eq_false]
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hj : σ legs[(⟨i, hi⟩ : Fin legs.length)] = true := hall ⟨i, hi⟩
      simpa using hj
    simp [hany]
  · rw [ite_eq_right hall]
    obtain ⟨j, hj⟩ := not_forall.mp hall
    have hany : legs.any (fun w ↦ !(σ w)) = true :=
      List.any_eq_true.mpr ⟨legs[j], List.getElem_mem j.2, by cases h : σ legs[j] <;> simp_all⟩
    simp [hany]

private lemma prod_map_toZHNode_eval_eq_one {k W : ℕ} (l : List (ZHFragNode k W))
    (σ : Fin W → Bool) (h : ∀ fnd ∈ l, fnd.toZHNode.eval σ = 1) :
    ((l.map ZHFragNode.toZHNode).map fun nd ↦ nd.eval σ).prod = 1 := by
  refine List.prod_eq_one fun z hz ↦ ?_
  obtain ⟨nd, hnd, rfl⟩ := List.mem_map.mp hz
  obtain ⟨fnd, hfnd, rfl⟩ := List.mem_map.mp hnd
  exact h fnd hfnd

private lemma prod_map_toZHNode_eval_eq_zero {k W : ℕ} (l : List (ZHFragNode k W))
    (σ : Fin W → Bool) (h : ∃ fnd ∈ l, fnd.toZHNode.eval σ = 0) :
    ((l.map ZHFragNode.toZHNode).map fun nd ↦ nd.eval σ).prod = 0 := by
  obtain ⟨fnd, hfnd, hz⟩ := h
  exact List.prod_eq_zero (List.mem_map.mpr ⟨fnd.toZHNode,
    List.mem_map.mpr ⟨fnd, hfnd, rfl⟩, hz⟩)

private lemma prod_map_toZHNode_eval_map {α : Type*} {k W : ℕ} (l : List α)
    (f : α → ZHFragNode k W) (g : α → ℂ) (σ : Fin W → Bool)
    (h : ∀ a ∈ l, (f a).toZHNode.eval σ = g a) :
    (((l.map f).map ZHFragNode.toZHNode).map fun nd ↦ nd.eval σ).prod = (l.map g).prod := by
  rw [List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a ha ↦ h a ha)

/-- **Exact ZH-Diagram Semantics of `#SAT` (`§1.3`)**: for every well-formed CNF formula `φ`,
the scalar evaluation of `toZHFragDiagram k φ` equals `(φ.modelCount : ℂ)`. -/
theorem toZHFragDiagram_eval (k : ℕ) (φ : DeclaredCNF) (hφ : φ.WellFormed) :
    (toZHFragDiagram k φ).toZHDiagram.eval = (φ.modelCount : ℂ) := by
  have hwf_occ : ∀ o ∈ occurrences φ.formula, o.lit.1 < φ.numVars := fun o ho ↦
    hφ o.lit.1 (variable_mem_of_mem_occurrences ho)
  dsimp only [toZHFragDiagram]
  rw [dite_eq_left_of_eq_true (eq_true hwf_occ)]
  rw [ZHFragDiagram.toZHDiagram_eq, ZHDiagram.eval_eq_sum]
  dsimp only
  let n := φ.numVars
  let occs := occurrences φ.formula
  let W := n + occs.length
  let splitW : (Fin W → Bool) ≃ (Fin n → Bool) × (Fin occs.length → Bool) :=
    { toFun := fun σ ↦ (fun i ↦ σ ⟨i.1, by omega⟩, fun t ↦ σ ⟨n + t.1, by omega⟩)
      invFun := fun ⟨x, y⟩ w ↦ if h : w.1 < n then x ⟨w.1, h⟩ else y ⟨w.1 - n, by omega⟩
      left_inv := fun σ ↦ by
        ext ⟨w, hw⟩
        by_cases h : w < n
        · simp [h]
        · simp [h, Nat.add_sub_cancel' (Nat.le_of_not_lt h)]
      right_inv := fun ⟨x, y⟩ ↦ by
        ext i
        · simp [i.2]
        · have hnot : ¬ (n + i.1 < n) := by omega
          simp [hnot] }
  rw [← Equiv.sum_comp splitW.symm, Fintype.sum_prod_type]
  have hcard_sum : (φ.modelCount : ℂ) =
      ∑ x : Fin n → Bool, if evalDeclaredCNF φ x = true then (1 : ℂ) else 0 := by
    rw [modelCount_eq_card_satisfying, Finset.card_filter]
    push_cast
    rfl
  rw [hcard_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let y₀ : Fin occs.length → Bool := fun t ↦
    let o := occs[t.1]'(t.2)
    have hv : o.lit.1 < n := hwf_occ o (List.getElem_mem t.2)
    if o.lit.2 then !(x ⟨o.lit.1, hv⟩) else x ⟨o.lit.1, hv⟩
  rw [Finset.sum_eq_single y₀]
  · simp only [List.map_append, List.prod_append]
    let σ₀ := splitW.symm (x, y₀)
    have hσ_var : ∀ i : Fin n, σ₀ ⟨i.1, by omega⟩ = x i := fun i ↦ by
      dsimp [σ₀, splitW]; simp [i.2]
    have hσ_occ : ∀ t : Fin occs.length, σ₀ ⟨n + t.1, by omega⟩ = y₀ t := fun t ↦ by
      have hnot : ¬ (n + t.1 < n) := by omega
      dsimp [σ₀, splitW]; simp [hnot]
    rw [prod_map_toZHNode_eval_eq_one _ _ (fun fnd hfnd ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hfnd
      simp), one_mul]
    rw [prod_map_toZHNode_eval_eq_one _ _ (fun fnd hfnd ↦ by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hfnd
      have hv : ((occurrences φ.formula)[t.1]'(t.2)).lit.1 < φ.numVars :=
        hwf_occ _ (List.getElem_mem t.2)
      have h0 : (splitW.symm (x, y₀)) ⟨((occurrences φ.formula)[t.1]'(t.2)).lit.1,
          Nat.lt_add_right _ hv⟩ = x ⟨((occurrences φ.formula)[t.1]'(t.2)).lit.1, hv⟩ :=
        hσ_var ⟨((occurrences φ.formula)[t.1]'(t.2)).lit.1, hv⟩
      have h1 : (splitW.symm (x, y₀)) ⟨φ.numVars + t.1, Nat.add_lt_add_left t.2 φ.numVars⟩ =
          (if ((occurrences φ.formula)[t.1]'(t.2)).lit.2 then
            !(x ⟨((occurrences φ.formula)[t.1]'(t.2)).lit.1, hv⟩)
          else x ⟨((occurrences φ.formula)[t.1]'(t.2)).lit.1, hv⟩) := hσ_occ t
      rw [ZHFragNode.toZHNode_xSpider, ZHNode.eval_mk]
      cases hb : ((occurrences φ.formula)[t.1]'(t.2)).lit.2 <;>
        simp [hb, ZHGenKind.eval_xSpider, h0, h1]), one_mul]
    have hcl_val : ∀ j : Fin φ.formula.length,
        (ZHFragNode.hBox (k := k)
          (((List.finRange occs.length).filter fun t ↦ (occs[t.1]'(t.2)).clause == j.1).map fun t ↦
            (⟨n + t.1, by omega⟩ : Fin W)) false).toZHNode.eval (splitW.symm (x, y₀)) =
        if (φ.formula[j.1]'(j.2)).eval (fun v ↦ if h : v < n then x ⟨v, h⟩ else false) = true then 1
        else 0 := by
      intro j
      set legs : List (Fin W) :=
        ((List.finRange occs.length).filter fun t ↦ (occs[t.1]'(t.2)).clause == j.1).map fun t ↦
          ⟨n + t.1, by omega⟩
      have heval_eq : (ZHFragNode.hBox (k := k) legs false).toZHNode.eval (splitW.symm (x, y₀)) =
          (ZHFragNode.hBox (k := 0) legs false).toZHNode.eval (splitW.symm (x, y₀)) := rfl
      rw [heval_eq, hbox_clause_eval_eq]
      have hany_iff : legs.any (fun w ↦ !(splitW.symm (x, y₀) w)) = true ↔
          (φ.formula[j.1]'(j.2)).eval (fun v ↦ if h : v < n then x ⟨v, h⟩ else false) = true := by
        rw [List.any_eq_true, clause_eval_eq_any, List.any_eq_true]
        constructor
        · rintro ⟨w, hw, hnw⟩
          obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hw
          have hcl_eq : (occs[t.1]'(t.2)).clause = j.1 := by
            simpa using (List.mem_filter.mp ht_filt).2
          have ho_mem : occs[t.1]'(t.2) ∈ occurrences φ.formula := List.getElem_mem t.2
          obtain ⟨_, hpos, hlit_eq⟩ := mem_occurrences.mp ho_mem
          refine ⟨(occs[t.1]'(t.2)).lit, ?_, ?_⟩
          · rw [hlit_eq]; simp [hcl_eq]
          · have hv : (occs[t.1]'(t.2)).lit.1 < n := hwf_occ _ ho_mem
            have hocc_t : splitW.symm (x, y₀) ⟨n + t.1, by omega⟩ = y₀ t := hσ_occ t
            rw [hocc_t] at hnw
            dsimp [y₀] at hnw
            rw [dite_eq_left hv]
            cases hb : (occs[t.1]'(t.2)).lit.2 <;> cases hx : x ⟨(occs[t.1]'(t.2)).lit.1, hv⟩ <;>
              simp [hb, hx] at hnw ⊢
        · rintro ⟨l, hl_mem, hl_sat⟩
          obtain ⟨pos, hpos, rfl⟩ := List.getElem_of_mem hl_mem
          let o : Occurrence ℕ := ⟨j.1, pos, (φ.formula[j.1]'(j.2))[pos]'(hpos)⟩
          have ho_mem : o ∈ occs := mem_occurrences.mpr ⟨j.2, hpos, rfl⟩
          obtain ⟨t_idx, ht_lt, ht_eq⟩ := List.getElem_of_mem ho_mem
          let t : Fin occs.length := ⟨t_idx, ht_lt⟩
          refine ⟨⟨n + t.1, by omega⟩, List.mem_map.mpr ⟨t, List.mem_filter.mpr
            ⟨List.mem_finRange t, by simp [t, ht_eq, o]⟩, rfl⟩, ?_⟩
          have hv : (occs[t.1]'(t.2)).lit.1 < n := hwf_occ _ (List.getElem_mem t.2)
          have hocc_t : splitW.symm (x, y₀) ⟨n + t.1, by omega⟩ = y₀ t := hσ_occ t
          rw [hocc_t]
          dsimp [y₀]
          have hv' : ((φ.formula[j.1]'(j.2))[pos]'(hpos)).1 < n := by simpa [t, ht_eq, o] using hv
          rw [dite_eq_left hv'] at hl_sat
          simp only [t, ht_eq, o]
          cases hb : ((φ.formula[j.1]'(j.2))[pos]'(hpos)).2 <;>
            cases hx : x ⟨((φ.formula[j.1]'(j.2))[pos]'(hpos)).1, hv'⟩ <;>
            simp [hb, hx] at hl_sat ⊢
      by_cases hsat :
          (φ.formula[j.1]'(j.2)).eval (fun v ↦ if h : v < n then x ⟨v, h⟩ else false) = true
      · rw [ite_eq_left hsat, ite_eq_left (hany_iff.mpr hsat)]
      · have hnot : legs.any (fun w ↦ !(splitW.symm (x, y₀) w)) = false :=
          Bool.eq_false_iff.mpr (mt hany_iff.mp hsat)
        rw [ite_eq_right hsat, ite_eq_right (by simp [hnot])]
    rw [prod_map_toZHNode_eval_map _ _
      (fun j : Fin φ.formula.length ↦
        if (φ.formula[j.1]'(j.2)).eval (fun v ↦ if h : v < n then x ⟨v, h⟩ else false) = true then
          (1 : ℂ) else 0) _ (fun j _ ↦ hcl_val j)]
    by_cases hall : evalDeclaredCNF φ x = true
    · rw [ite_eq_left hall]
      refine List.prod_eq_one fun z hz ↦ ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
      have hj : (φ.formula[j.1]'(j.2)).eval
          (fun v ↦ if h : v < n then x ⟨v, h⟩ else false) = true :=
        List.all_eq_true.mp hall _ (List.getElem_mem j.2)
      simp [hj]
    · rw [ite_eq_right hall]
      have hex : ∃ c ∈ φ.formula,
          (c.eval fun v ↦ if h : v < n then x ⟨v, h⟩ else false) = false := by
        by_contra hno; push Not at hno
        apply hall
        exact List.all_eq_true.mpr fun c hc ↦ Bool.eq_true_of_not_eq_false (hno c hc)
      obtain ⟨c, hc_mem, hc_false⟩ := hex
      obtain ⟨j_idx, hj_lt, rfl⟩ := List.getElem_of_mem hc_mem
      refine List.prod_eq_zero (List.mem_map.mpr ⟨⟨j_idx, hj_lt⟩,
        List.mem_finRange _, ?_⟩)
      simp [hc_false]
  · intro y _ hne
    have hex : ∃ t : Fin occs.length, y t ≠ y₀ t := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨t, ht_ne⟩ := hex
    simp only [List.map_append, List.prod_append]
    rw [prod_map_toZHNode_eval_eq_zero
      ((List.finRange occs.length).map fun s ↦
        ZHFragNode.xSpider (k := k) (numWires := W)
          [⟨(occs[s.1]'(s.2)).lit.1, Nat.lt_add_right _ (hwf_occ _ (List.getElem_mem s.2))⟩,
           ⟨n + s.1, by omega⟩] (occs[s.1]'(s.2)).lit.2)
      (splitW.symm (x, y))
      ⟨_, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩, ?_⟩, mul_zero, zero_mul]
    have hv : (occs[t.1]'(t.2)).lit.1 < n := hwf_occ _ (List.getElem_mem t.2)
    have h0 : splitW.symm (x, y) ⟨(occs[t.1]'(t.2)).lit.1, Nat.lt_add_right _ hv⟩ =
        x ⟨(occs[t.1]'(t.2)).lit.1, hv⟩ := by
      dsimp [splitW]; simp [hv]
    have h1 : splitW.symm (x, y) ⟨n + t.1, by omega⟩ = y t := by
      have hnot : ¬ (n + t.1 < n) := by omega
      dsimp [splitW]; simp [hnot]
    rw [ZHFragNode.toZHNode_xSpider, ZHNode.eval_mk]
    dsimp only [y₀] at ht_ne
    cases hb : (occs[t.1]'(t.2)).lit.2 <;>
      cases hx : x ⟨(occs[t.1]'(t.2)).lit.1, hv⟩ <;>
      cases hy : y t <;>
      simp [hb, hx, hy, ZHGenKind.eval_xSpider, h0, h1] at ht_ne ⊢
  · intro hmem; exact (hmem (Finset.mem_univ y₀)).elim

end Papers.arxiv_2304_02524

end
