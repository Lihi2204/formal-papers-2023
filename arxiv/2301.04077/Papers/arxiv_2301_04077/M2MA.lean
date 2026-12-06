module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevin George, "ALMA: Automata Learner using
   Modulo 2 Multiplicity Automata", arXiv:2301.04077, https://arxiv.org/abs/2301.04077. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Languages.RegularLanguage
public import CslibFrontier.Computability.Automata.Weighted.Rep
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2301_04077.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# M2MA Semantics, Boolean Operations, Figure 1 Example, and Sparse GF(2) Representation

This module formalizes Section 2.2 and Figure 1 (`main.tex:68-100`), the M2MA
Boolean closure properties referenced in Sections 1 and 2.2 (`main.tex:51,102`), and the sparse
row representation modulo 2 described in Section 4.2 (`main.tex:225`) of Nevin George,
*ALMA: Automata Learner using Modulo 2 Multiplicity Automata* (`arXiv:2301.04077`).

## Main definitions

* `repReindex`: state-space reindexing for weighted linear representations.
* `m2maToDFA`: the canonical finite DFA on state vectors `Q → ZMod 2` equivalent to an M2MA.
* `m2maOne`, `m2maInter`, `m2maCompl`, `m2maUnion`: M2MA constructions for constant `⊤`,
  intersection (Kronecker product), complementation (`1 + f`), and union (`f + g + fg`).
* `ExampleSym`, `exampleM2MA`, `exampleDFA`, `exampleStateVec`: the 3-dimensional M2MA `M` and
  equivalent 6-state DFA from Section 2.2 / Figure 1 (`main.tex:71-100`).
* `toSparseRow`, `ofSparseRow`, `sparseDot`, `sparseVecMul`, `sparseMatMul`,
  `sparseReduce`, `sparseIsIndependent`: sparse index-set row representation and modulo-2 linear
  algebra including computable sparse linear-independence testing (`main.tex:225`).

## Main results

* `m2maToDFA_language_eq`, `m2maLanguage_isRegular`: every M2MA accepts a regular language.
* `m2maInter_language`, `m2maCompl_language`, `m2maUnion_language`,
  `m2maLanguage_eq_iff_add_eq_zero`: closure of M2MAs under intersection, complementation,
  union, and reduction of equivalence to emptiness.
* `exampleM2MA_equiv_exampleDFA`, `exampleM2MA_reachableStates_eq`: exact equivalence of `M`
  and Figure 1, verifying all state transitions and accepting states (`main.tex:71-100`).
* `sparseDot_eq_dotProduct`, `ofSparseRow_sparseVecMul`, `sparseMatMul_eq_mul`,
  `sparseIsIndependent_eq_true_iff`: correctness of the sparse GF(2) representation and
  computable linear-independence test (`main.tex:225`).
-/

public section

namespace Papers.arxiv_2301_04077

open Cslib Cslib.Automata Cslib.Automata.Weighted Matrix

/-! ### Canonical Equivalent DFA and Regularity of M2MA Languages -/

section M2MADFA

variable {Sym Q : Type*} [Fintype Q]

/-- Reindex the state space of a linear representation along an equivalence `e : Q ≃ Q'`. -/
def repReindex {K Q' : Type*} (e : Q ≃ Q') (A : Rep K Sym Q) : Rep K Sym Q' where
  lam q' := A.lam (e.symm q')
  mu a := Matrix.of fun p' q' => A.mu a (e.symm p') (e.symm q')
  gam q' := A.gam (e.symm q')

/-- Reindexing a representation along `e : Q ≃ Q'` preserves `tail` via `e.symm`. -/
theorem repReindex_tail {K Q' : Type*} [CommRing K] [Fintype Q'] (e : Q ≃ Q')
    (A : Rep K Sym Q) (w : List Sym) (q' : Q') :
    (repReindex e A).tail w q' = A.tail w (e.symm q') := by
  induction w generalizing q' with
  | nil => rfl
  | cons a w ih =>
    rw [Rep.tail, Rep.tail]
    simp only [Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv e.symm _ _ fun x' => ?_
    rw [ih x']
    rfl

/-- Reindexing a representation along `e : Q ≃ Q'` preserves its realized series. -/
theorem repReindex_series {K Q' : Type*} [CommRing K] [Fintype Q'] (e : Q ≃ Q')
    (A : Rep K Sym Q) (w : List Sym) :
    (repReindex e A).series w = A.series w := by
  rw [Rep.series, Rep.series]
  simp only [dotProduct]
  refine Fintype.sum_equiv e.symm _ _ fun x' => ?_
  rw [repReindex_tail e A w x']
  rfl

/-- The canonical equivalent DFA of an M2MA `A`, whose states are row vectors `Q → ZMod 2`,
initial state is `v_Iᵀ`, transition on `σ` is `v ↦ v ᵥ* μ_σ`, and accepting states satisfy
`v ⬝ᵥ v_F = 1` (`main.tex:69-71`). -/
def m2maToDFA (A : Rep (ZMod 2) Sym Q) : DA.FinAcc (Q → ZMod 2) Sym where
  tr v a := v ᵥ* A.mu a
  start := A.lam
  accept := { v | v ⬝ᵥ A.gam = 1 }

/-- Running `m2maToDFA A` from vector `v` on word `w` produces `v ᵥ* μ(w)`. -/
theorem m2maToDFA_mtr [DecidableEq Q] (A : Rep (ZMod 2) Sym Q) (v : Q → ZMod 2) (w : List Sym) :
    (m2maToDFA A).mtr v w = v ᵥ* wordMatrix A w := by
  induction w generalizing v with
  | nil =>
    rw [FLTS.mtr_nil_eq, wordMatrix_nil, Matrix.vecMul_one]
  | cons a w ih =>
    have hcons : (m2maToDFA A).mtr v (a :: w) = (m2maToDFA A).mtr ((m2maToDFA A).tr v a) w := rfl
    rw [hcons, ih, wordMatrix_cons]
    simp [m2maToDFA, Matrix.vecMul_vecMul]

/-- Running `m2maToDFA A` from its initial state on `w` yields `stateVec A w`. -/
theorem m2maToDFA_mtr_start [DecidableEq Q] (A : Rep (ZMod 2) Sym Q) (w : List Sym) :
    (m2maToDFA A).mtr (m2maToDFA A).start w = stateVec A w := by
  rw [stateVec_eq_vecMul_wordMatrix]
  exact m2maToDFA_mtr A A.lam w

/-- `m2maToDFA A` accepts the exact same language as the M2MA `A` (`main.tex:69-71`). -/
theorem m2maToDFA_language_eq (A : Rep (ZMod 2) Sym Q) :
    Acceptor.language (m2maToDFA A) = m2maLanguage A := by
  classical
  ext w
  rw [mem_m2maLanguage_iff, series_eq_stateVec_dotProduct]
  change (m2maToDFA A).mtr (m2maToDFA A).start w ∈ (m2maToDFA A).accept ↔ _
  rw [m2maToDFA_mtr_start]
  rfl

/-- Every M2MA accepts a regular language (`Cslib.Language.IsRegular`). -/
theorem m2maLanguage_isRegular (A : Rep (ZMod 2) Sym Q) : (m2maLanguage A).IsRegular := by
  rw [Cslib.Language.IsRegular.iff_dfa]
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let A' : M2MA Sym (Fintype.card Q) := repReindex e A
  refine ⟨Fin (Fintype.card Q) → ZMod 2, inferInstance, m2maToDFA A', ?_⟩
  rw [m2maToDFA_language_eq]
  ext w
  rw [mem_m2maLanguage_iff, mem_m2maLanguage_iff, repReindex_series]

end M2MADFA

/-! ### Boolean Operations on M2MAs (Sections 1 and 2.2) -/

section M2MAOperations

variable {Sym Q Q₁ Q₂ : Type*} [Fintype Q] [Fintype Q₁] [Fintype Q₂]

/-- The 1-dimensional constant-`1` M2MA accepting every finite word (`⊤`). -/
def m2maOne : M2MA Sym 1 where
  lam _ := 1
  mu _ := Matrix.of fun _ _ => 1
  gam _ := 1

/-- `m2maOne` has tail identically `1`. -/
theorem m2maOne_tail (w : List Sym) (i : Fin 1) : (m2maOne : M2MA Sym 1).tail w i = 1 := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [Rep.tail]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    rw [ih 0]
    rfl

/-- `m2maOne` evaluates to `1` on every word. -/
theorem m2maOne_series (w : List Sym) : (m2maOne : M2MA Sym 1).series w = 1 := by
  rw [Rep.series]
  simp only [dotProduct, Fin.sum_univ_one]
  rw [m2maOne_tail w 0]
  rfl

/-- `m2maOne` accepts the universal language `⊤`. -/
theorem m2maOne_language : m2maLanguage (m2maOne : M2MA Sym 1) = ⊤ := by
  ext w
  rw [mem_m2maLanguage_iff, m2maOne_series]
  exact ⟨fun _ => trivial, fun _ => rfl⟩

/-- Hadamard/Kronecker product of two M2MAs, realizing intersection of their languages
(`main.tex:51,102`). -/
def m2maInter (A : Rep (ZMod 2) Sym Q₁) (B : Rep (ZMod 2) Sym Q₂) :
    Rep (ZMod 2) Sym (Q₁ × Q₂) where
  lam pq := A.lam pq.1 * B.lam pq.2
  mu a := Matrix.of fun p q => A.mu a p.1 q.1 * B.mu a p.2 q.2
  gam pq := A.gam pq.1 * B.gam pq.2

/-- The tail of the Kronecker product `m2maInter A B` factors pointwise. -/
theorem m2maInter_tail (A : Rep (ZMod 2) Sym Q₁) (B : Rep (ZMod 2) Sym Q₂)
    (w : List Sym) (p : Q₁ × Q₂) :
    (m2maInter A B).tail w p = A.tail w p.1 * B.tail w p.2 := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    rw [Rep.tail, Rep.tail, Rep.tail]
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ih (x, y)]
    change (A.mu a p.1 x * B.mu a p.2 y) * (A.tail w x * B.tail w y) = _
    ring

/-- The series of `m2maInter A B` is the pointwise product `f_A(w) * f_B(w)` in `GF(2)`. -/
theorem m2maInter_series (A : Rep (ZMod 2) Sym Q₁) (B : Rep (ZMod 2) Sym Q₂) (w : List Sym) :
    (m2maInter A B).series w = A.series w * B.series w := by
  rw [Rep.series, Rep.series, Rep.series]
  simp only [dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [m2maInter_tail A B w (x, y)]
  change (A.lam x * B.lam y) * (A.tail w x * B.tail w y) = _
  ring

/-- `m2maInter A B` accepts the intersection of `m2maLanguage A` and `m2maLanguage B`
(`main.tex:51,102`). -/
theorem m2maInter_language (A : Rep (ZMod 2) Sym Q₁) (B : Rep (ZMod 2) Sym Q₂) :
    m2maLanguage (m2maInter A B) = m2maLanguage A ⊓ m2maLanguage B := by
  ext w
  change w ∈ m2maLanguage (m2maInter A B) ↔ w ∈ m2maLanguage A ∧ w ∈ m2maLanguage B
  rw [mem_m2maLanguage_iff, mem_m2maLanguage_iff, mem_m2maLanguage_iff, m2maInter_series]
  rcases zmod2_eq_zero_or_one (A.series w) with hA | hA <;>
    rcases zmod2_eq_zero_or_one (B.series w) with hB | hB <;>
    simp [hA, hB]

/-- Complementation of an M2MA `A` via `1 + f_A(w)` in `GF(2)` using `Rep.add`
(`main.tex:51,102`). -/
def m2maCompl (A : Rep (ZMod 2) Sym Q) : Rep (ZMod 2) Sym (Fin 1 ⊕ Q) :=
  (m2maOne : M2MA Sym 1).add A

/-- The series of `m2maCompl A` is `1 + A.series w`. -/
theorem m2maCompl_series (A : Rep (ZMod 2) Sym Q) (w : List Sym) :
    (m2maCompl A).series w = 1 + A.series w := by
  rw [m2maCompl, Rep.add_series, m2maOne_series]

/-- `m2maCompl A` accepts the complement `(m2maLanguage A)ᶜ` (`main.tex:51,102`). -/
theorem m2maCompl_language (A : Rep (ZMod 2) Sym Q) :
    m2maLanguage (m2maCompl A) = (m2maLanguage A)ᶜ := by
  ext w
  change w ∈ m2maLanguage (m2maCompl A) ↔ ¬ w ∈ m2maLanguage A
  rw [mem_m2maLanguage_iff, mem_m2maLanguage_iff, m2maCompl_series]
  rcases zmod2_eq_zero_or_one (A.series w) with hA | hA
  · simp [hA]
  · simp [hA]

/-- Union of two M2MAs via `f_A + f_B + f_A * f_B` in `GF(2)` (`main.tex:51,102`). -/
def m2maUnion (A : Rep (ZMod 2) Sym Q₁) (B : Rep (ZMod 2) Sym Q₂) :
    Rep (ZMod 2) Sym ((Q₁ ⊕ Q₂) ⊕ (Q₁ × Q₂)) :=
  (A.add B).add (m2maInter A B)

/-- The series of `m2maUnion A B` is `A.series w + B.series w + A.series w * B.series w`. -/
theorem m2maUnion_series (A : Rep (ZMod 2) Sym Q₁) (B : Rep (ZMod 2) Sym Q₂) (w : List Sym) :
    (m2maUnion A B).series w = A.series w + B.series w + A.series w * B.series w := by
  rw [m2maUnion, Rep.add_series, Rep.add_series, m2maInter_series]

/-- `m2maUnion A B` accepts the union `m2maLanguage A + m2maLanguage B` (`main.tex:51,102`). -/
theorem m2maUnion_language (A : Rep (ZMod 2) Sym Q₁) (B : Rep (ZMod 2) Sym Q₂) :
    m2maLanguage (m2maUnion A B) = m2maLanguage A + m2maLanguage B := by
  ext w
  change w ∈ m2maLanguage (m2maUnion A B) ↔ w ∈ m2maLanguage A ∨ w ∈ m2maLanguage B
  rw [mem_m2maLanguage_iff, mem_m2maLanguage_iff, mem_m2maLanguage_iff, m2maUnion_series]
  rcases zmod2_eq_zero_or_one (A.series w) with hA | hA <;>
    rcases zmod2_eq_zero_or_one (B.series w) with hB | hB
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]
  · simp only [hA, hB, mul_one, or_self, iff_true]
    decide

/-- Two M2MAs are equivalent iff their `GF(2)` sum `A.add B` accepts the empty language
(`main.tex:51,102`). -/
theorem m2maLanguage_eq_iff_add_eq_zero (A : Rep (ZMod 2) Sym Q₁) (B : Rep (ZMod 2) Sym Q₂) :
    m2maLanguage A = m2maLanguage B ↔ m2maLanguage (A.add B) = 0 := by
  rw [m2maLanguage_eq_iff_series_eq]
  constructor
  · intro h
    ext w
    change w ∈ m2maLanguage (A.add B) ↔ False
    rw [mem_m2maLanguage_iff, Rep.add_series, h]
    rcases zmod2_eq_zero_or_one (B.series w) with hB | hB
    · simp [hB]
    · simp only [hB, iff_false]
      decide
  · intro h
    funext w
    have hw : (A.add B).series w ≠ 1 := by
      intro h1
      have hmem : w ∈ m2maLanguage (A.add B) := (mem_m2maLanguage_iff _ _).mpr h1
      rw [h] at hmem
      exact hmem
    rw [Rep.add_series] at hw
    rcases zmod2_eq_zero_or_one (A.series w) with hA | hA <;>
      rcases zmod2_eq_zero_or_one (B.series w) with hB | hB
    · rw [hA, hB]
    · exfalso; exact hw (by simp [hA, hB])
    · exfalso; exact hw (by simp [hA, hB])
    · rw [hA, hB]

/-- An M2MA accepts the empty language iff every reachable state vector is orthogonal to `v_F`
(`main.tex:51,102`). -/
theorem m2maLanguage_eq_zero_iff_reachable [DecidableEq Q] (A : Rep (ZMod 2) Sym Q) :
    m2maLanguage A = 0 ↔ ∀ v ∈ reachableStates A, v ⬝ᵥ A.gam = 0 := by
  constructor
  · intro h v hv
    obtain ⟨w, rfl⟩ := (mem_reachableStates_iff A v).mp hv
    have hw : A.series w ≠ 1 := by
      intro h1
      have hmem : w ∈ m2maLanguage A := (mem_m2maLanguage_iff A w).mpr h1
      rw [h] at hmem
      exact hmem
    rw [series_eq_stateVec_dotProduct] at hw
    rcases zmod2_eq_zero_or_one (stateVec A w ⬝ᵥ A.gam) with h0 | h1
    · exact h0
    · exact absurd h1 hw
  · intro h
    ext w
    change w ∈ m2maLanguage A ↔ False
    rw [mem_m2maLanguage_iff, series_eq_stateVec_dotProduct,
      h _ ((mem_reachableStates_iff A _).mpr ⟨w, rfl⟩)]
    simp

end M2MAOperations

/-! ### Worked Example M2MA `M` and Figure 1 DFA (`main.tex:71-100`) -/

section ExampleM2MA

/-- Binary alphabet `{a, b}` for the worked M2MA example `M` (`main.tex:71`). -/
inductive ExampleSym : Type
  | a
  | b
  deriving DecidableEq

/-- `Fintype` instance for `ExampleSym`. -/
instance : Fintype ExampleSym where
  elems := {.a, .b}
  complete x := by cases x <;> simp

/-- The 3-dimensional example M2MA `M` over `{a, b}` adapted from Angluin et al. in
Section 2.2 (`main.tex:71`). -/
def exampleM2MA : M2MA ExampleSym 3 where
  lam i := match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 0
  mu x := match x with
    | .a => Matrix.of fun i j => match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨0, _⟩, ⟨2, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨2, _⟩ => 0
      | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨2, _⟩ => 1
    | .b => Matrix.of fun i j => match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨2, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨2, _⟩ => 1
      | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨2, _⟩ => 0
  gam i := match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 0

/-- The 6 state vectors `s₀ = 100`, `s₁ = 010`, `s₂ = 101`, `s₃ = 001`, `s₄ = 111`, `s₅ = 110`
displayed in Figure 1 (`main.tex:77-82`). -/
def exampleStateVec : Fin 6 → Fin 3 → ZMod 2
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0]
  | ⟨2, _⟩ => ![1, 0, 1]
  | ⟨3, _⟩ => ![0, 0, 1]
  | ⟨4, _⟩ => ![1, 1, 1]
  | ⟨5, _⟩ => ![1, 1, 0]

/-- The 6-state DFA from Figure 1 (`main.tex:72-100`). -/
def exampleDFA : DA.FinAcc (Fin 6) ExampleSym where
  start := 0
  accept := {0, 1, 2}
  tr s x := match s, x with
    | ⟨0, _⟩, .a => 3 | ⟨0, _⟩, .b => 1
    | ⟨1, _⟩, .a => 0 | ⟨1, _⟩, .b => 2
    | ⟨2, _⟩, .a => 5 | ⟨2, _⟩, .b => 0
    | ⟨3, _⟩, .a => 4 | ⟨3, _⟩, .b => 5
    | ⟨4, _⟩, .a => 1 | ⟨4, _⟩, .b => 3
    | ⟨5, _⟩, .a => 2 | ⟨5, _⟩, .b => 4

/-- `exampleStateVec` maps the Figure 1 transition diagram faithfully to `v ↦ v ᵥ* μ_σ`. -/
theorem exampleStateVec_tr (s : Fin 6) (x : ExampleSym) :
    exampleStateVec s ᵥ* exampleM2MA.mu x = exampleStateVec (exampleDFA.tr s x) := by
  fin_cases s <;> cases x <;> ext j <;> fin_cases j <;> decide

/-- Explicit verification of `(1, 0, 0) μ_a = (0, 0, 1)` from `main.tex:71`. -/
theorem exampleM2MA_step_a :
    stateVec exampleM2MA [.a] = exampleStateVec 3 := by
  have h0 : stateVec exampleM2MA [] = exampleStateVec 0 := by
    rw [stateVec_nil]
    ext j; fin_cases j <;> rfl
  have h1 : stateVec exampleM2MA [.a] = stateVec exampleM2MA [] ᵥ* exampleM2MA.mu .a :=
    stateVec_append_singleton exampleM2MA [] .a
  rw [h1, h0]
  exact exampleStateVec_tr 0 .a

/-- Explicit verification of `(1, 0, 0) μ_b = (0, 1, 0)` from `main.tex:71`. -/
theorem exampleM2MA_step_b :
    stateVec exampleM2MA [.b] = exampleStateVec 1 := by
  have h0 : stateVec exampleM2MA [] = exampleStateVec 0 := by
    rw [stateVec_nil]
    ext j; fin_cases j <;> rfl
  have h1 : stateVec exampleM2MA [.b] = stateVec exampleM2MA [] ᵥ* exampleM2MA.mu .b :=
    stateVec_append_singleton exampleM2MA [] .b
  rw [h1, h0]
  exact exampleStateVec_tr 0 .b

/-- Accepting states of `exampleDFA` (`100`, `010`, `101`) are precisely those with
`v ⬝ᵥ v_F = 1` (`main.tex:71`). -/
theorem exampleStateVec_accept_iff (s : Fin 6) :
    exampleStateVec s ⬝ᵥ exampleM2MA.gam = 1 ↔ s ∈ exampleDFA.accept := by
  fin_cases s <;>
    simp [exampleStateVec, exampleM2MA, exampleDFA, dotProduct, Fin.sum_univ_three]

/-- Running `exampleM2MA` on any word `w` produces the state vector of `exampleDFA` on `w`. -/
theorem exampleM2MA_stateVec_eq (w : List ExampleSym) :
    stateVec exampleM2MA w = exampleStateVec (exampleDFA.mtr exampleDFA.start w) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [stateVec_nil, FLTS.mtr_nil_eq]
    ext j
    fin_cases j <;> rfl
  | append_singleton w x ih =>
    rw [stateVec_append_singleton, ih, exampleStateVec_tr, FLTS.mtr_concat_eq]

/-- The example M2MA `M` and the 6-state DFA in Figure 1 accept the exact same language
(`main.tex:71-100`). -/
theorem exampleM2MA_equiv_exampleDFA :
    m2maLanguage exampleM2MA = Acceptor.language exampleDFA := by
  ext w
  rw [mem_m2maLanguage_iff, series_eq_stateVec_dotProduct, exampleM2MA_stateVec_eq,
    exampleStateVec_accept_iff]
  rfl

/-- Explicit series evaluation of `exampleM2MA` on the short words spanning its `3 × 3`
Hankel basis. -/
theorem exampleM2MA_series_basis_words :
    exampleM2MA.series [] = 1 ∧
    exampleM2MA.series [.a] = 0 ∧
    exampleM2MA.series [.a, .a] = 0 ∧
    exampleM2MA.series [.a, .a, .a] = 1 ∧
    exampleM2MA.series [.b] = 1 ∧
    exampleM2MA.series [.b, .a] = 1 ∧
    exampleM2MA.series [.b, .a, .a] = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The reachable state set of `exampleM2MA` is precisely the 6 vectors of Figure 1. -/
theorem exampleM2MA_reachableStates_eq :
    reachableStates exampleM2MA = Set.range exampleStateVec := by
  ext v
  rw [mem_reachableStates_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨exampleDFA.mtr exampleDFA.start w, (exampleM2MA_stateVec_eq w).symm⟩
  · rintro ⟨s, rfl⟩
    fin_cases s
    · exact ⟨[], exampleM2MA_stateVec_eq []⟩
    · exact ⟨[.b], exampleM2MA_stateVec_eq [.b]⟩
    · exact ⟨[.b, .b], exampleM2MA_stateVec_eq [.b, .b]⟩
    · exact ⟨[.a], exampleM2MA_stateVec_eq [.a]⟩
    · exact ⟨[.a, .a], exampleM2MA_stateVec_eq [.a, .a]⟩
    · exact ⟨[.a, .b], exampleM2MA_stateVec_eq [.a, .b]⟩

end ExampleM2MA

/-! ### Section 4.2: Sparse Row Representation Modulo 2 (`main.tex:225`) -/

section SparseGF2

variable {d : ℕ}

/-- Sparse index-set representation of a `GF(2)` row vector: the set of column indices holding `1`
(`main.tex:225`). -/
def toSparseRow (v : Fin d → ZMod 2) : Finset (Fin d) :=
  Finset.univ.filter (fun j => v j = 1)

/-- Dense `GF(2)` row vector reconstructed from a sparse support set. -/
def ofSparseRow (s : Finset (Fin d)) : Fin d → ZMod 2 :=
  fun j => if j ∈ s then 1 else 0

/-- Membership characterization for `toSparseRow`. -/
theorem mem_toSparseRow_iff (v : Fin d → ZMod 2) (j : Fin d) :
    j ∈ toSparseRow v ↔ v j = 1 := by
  simp [toSparseRow]

/-- `ofSparseRow` is a left inverse to `toSparseRow`. -/
theorem ofSparseRow_toSparseRow (v : Fin d → ZMod 2) :
    ofSparseRow (toSparseRow v) = v := by
  ext j
  simp only [ofSparseRow, mem_toSparseRow_iff]
  rcases zmod2_eq_zero_or_one (v j) with h | h <;> simp [h]

/-- `toSparseRow` is a left inverse to `ofSparseRow`. -/
theorem toSparseRow_ofSparseRow (s : Finset (Fin d)) :
    toSparseRow (ofSparseRow s) = s := by
  ext j
  simp [toSparseRow, ofSparseRow]

/-- Sparse dot product modulo 2: parity of the intersection cardinality (`main.tex:225`). -/
def sparseDot (s₁ s₂ : Finset (Fin d)) : ZMod 2 :=
  ((s₁ ∩ s₂).card : ZMod 2)

/-- Sparse dot product equals the dense `ZMod 2` dot product (`main.tex:225`). -/
theorem sparseDot_eq_dotProduct (v w : Fin d → ZMod 2) :
    sparseDot (toSparseRow v) (toSparseRow w) = v ⬝ᵥ w := by
  rw [sparseDot, dotProduct, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (toSparseRow v ∩ toSparseRow w))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_inter, mem_toSparseRow_iff, mem_toSparseRow_iff] at hj
    simp [hj.1, hj.2]
  · intro j _ hj
    rw [Finset.mem_inter, mem_toSparseRow_iff, mem_toSparseRow_iff] at hj
    rcases zmod2_eq_zero_or_one (v j) with hv | hv <;>
      rcases zmod2_eq_zero_or_one (w j) with hw | hw <;> simp_all

/-- Sparse row-by-matrix multiplication modulo 2, taking the sparse support of the row and the
sparse column supports of the matrix (`main.tex:225`). -/
def sparseVecMul (s : Finset (Fin d)) (cols : Fin d → Finset (Fin d)) : Finset (Fin d) :=
  Finset.univ.filter (fun j => sparseDot s (cols j) = 1)

/-- Sparse row-by-matrix multiplication agrees with dense `v ᵥ* M` (`main.tex:225`). -/
theorem ofSparseRow_sparseVecMul (v : Fin d → ZMod 2) (M : Matrix (Fin d) (Fin d) (ZMod 2)) :
    ofSparseRow (sparseVecMul (toSparseRow v) (fun j => toSparseRow (fun i => M i j))) =
      v ᵥ* M := by
  ext j
  simp only [ofSparseRow, sparseVecMul, Finset.mem_filter, Finset.mem_univ, true_and,
    sparseDot_eq_dotProduct]
  change (if v ⬝ᵥ (fun i => M i j) = 1 then (1 : ZMod 2) else 0) = v ⬝ᵥ (fun i => M i j)
  rcases zmod2_eq_zero_or_one (v ⬝ᵥ (fun i => M i j)) with h | h <;> simp [h]

/-- Sparse matrix-by-matrix multiplication modulo 2 from sparse row and column supports
(`main.tex:225`). -/
def sparseMatMul (rowsA colsB : Fin d → Finset (Fin d)) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j => sparseDot (rowsA i) (colsB j)

/-- Sparse matrix multiplication equals dense `A * B` over `GF(2)` (`main.tex:225`). -/
theorem sparseMatMul_eq_mul (A B : Matrix (Fin d) (Fin d) (ZMod 2)) :
    sparseMatMul (fun i => toSparseRow (A i)) (fun j => toSparseRow (fun k => B k j)) = A * B := by
  ext i j
  simp only [sparseMatMul, Matrix.of_apply, sparseDot_eq_dotProduct, Matrix.mul_apply, dotProduct]

/-- Worked sparse-row example from `main.tex:225`: `[0, 1, 0, 0, 0, 1]` has 0-indexed support
`{1, 5}` (corresponding to 1-indexed `[2, 6]`). -/
theorem sparseRow_paper_example :
    toSparseRow (![0, 1, 0, 0, 0, 1] : Fin 6 → ZMod 2) = {⟨1, by decide⟩, ⟨5, by decide⟩} := by
  ext j
  fin_cases j <;> simp [toSparseRow]

/-- Symmetric difference of sparse supports corresponds to vector addition in `GF(2)`. -/
theorem ofSparseRow_symmDiff (s₁ s₂ : Finset (Fin d)) :
    ofSparseRow (symmDiff s₁ s₂) = ofSparseRow s₁ + ofSparseRow s₂ := by
  ext j
  by_cases h1 : j ∈ s₁ <;> by_cases h2 : j ∈ s₂
  · simp only [ofSparseRow, symmDiff_def, h1, h2, Pi.add_apply, Finset.mem_union,
      Finset.mem_sdiff, not_true_eq_false, and_false, or_self, ↓reduceIte]
    decide
  · simp only [ofSparseRow, symmDiff_def, h1, h2, Pi.add_apply, Finset.mem_union,
      Finset.mem_sdiff, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero]
  · simp only [ofSparseRow, symmDiff_def, h1, h2, Pi.add_apply, Finset.mem_union,
      Finset.mem_sdiff, not_false_eq_true, and_self, or_true, ↓reduceIte, zero_add]
  · simp only [ofSparseRow, symmDiff_def, h1, h2, Pi.add_apply, Finset.mem_union,
      Finset.mem_sdiff, false_and, or_self, ↓reduceIte, add_zero]

/-- Reduce a sparse `GF(2)` row `s` against an ascending pivot-echelon basis `basis`
(`main.tex:225`). -/
def sparseReduce (basis : List (Fin d × Finset (Fin d))) (s : Finset (Fin d)) :
    Finset (Fin d) :=
  basis.foldl (fun acc pb => if pb.1 ∈ acc then symmDiff acc pb.2 else acc) s

/-- Insert a pivot pair `(p, b)` into an ascending pivot list. -/
def sparseInsertPivot (pb : Fin d × Finset (Fin d)) :
    List (Fin d × Finset (Fin d)) → List (Fin d × Finset (Fin d))
  | [] => [pb]
  | x :: xs => if pb.1 < x.1 then pb :: x :: xs else x :: sparseInsertPivot pb xs

/-- Computable recursive helper for `sparseIsIndependent` maintaining an ascending sparse
pivot-echelon basis (`main.tex:225`). -/
def sparseIsIndependentAux (basis : List (Fin d × Finset (Fin d))) :
    List (Finset (Fin d)) → Bool
  | [] => true
  | s :: ss =>
    let r := sparseReduce basis s
    if h : r.Nonempty then
      sparseIsIndependentAux (sparseInsertPivot (r.min' h, r) basis) ss
    else false

/-- Computable sparse `GF(2)` linear-independence test for a list of sparse rows
(`main.tex:225`). -/
def sparseIsIndependent (rows : List (Finset (Fin d))) : Bool :=
  sparseIsIndependentAux [] rows

private def SparseEchelon (basis : List (Fin d × Finset (Fin d))) : Prop :=
  basis.Pairwise (fun x y => x.1 < y.1) ∧
    ∀ pb ∈ basis, pb.1 ∈ pb.2 ∧ ∀ q ∈ pb.2, pb.1 ≤ q

private def sparseSpan (basis : List (Fin d × Finset (Fin d))) :
    Submodule (ZMod 2) (Fin d → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun i : Fin basis.length => ofSparseRow basis[i].2)

private theorem ofSparseRow_mem_sparseSpan {basis : List (Fin d × Finset (Fin d))}
    {pb : Fin d × Finset (Fin d)} (hmem : pb ∈ basis) :
    ofSparseRow pb.2 ∈ sparseSpan basis := by
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨i, hi, rfl⟩ := hmem
  exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

private theorem sparseReduce_sub_mem_span (basis : List (Fin d × Finset (Fin d)))
    (s : Finset (Fin d)) :
    ofSparseRow (sparseReduce basis s) - ofSparseRow s ∈ sparseSpan basis := by
  have hgen : ∀ (rest : List (Fin d × Finset (Fin d))) (acc : Finset (Fin d)),
      (∀ pb ∈ rest, ofSparseRow pb.2 ∈ sparseSpan basis) →
      ofSparseRow (rest.foldl (fun a pb => if pb.1 ∈ a then symmDiff a pb.2 else a) acc) -
        ofSparseRow acc ∈ sparseSpan basis := by
    intro rest
    induction rest with
    | nil =>
      intro acc _
      simp
    | cons x xs ih =>
      intro acc hrest
      simp only [List.foldl_cons]
      have hx : ofSparseRow x.2 ∈ sparseSpan basis := hrest x (by simp)
      have hxs : ∀ pb ∈ xs, ofSparseRow pb.2 ∈ sparseSpan basis :=
        fun pb hpb => hrest pb (by simp [hpb])
      split_ifs with h
      · have ih' := ih (symmDiff acc x.2) hxs
        rw [ofSparseRow_symmDiff] at ih'
        have heq : ofSparseRow (xs.foldl (fun a pb => if pb.1 ∈ a then symmDiff a pb.2 else a)
            (symmDiff acc x.2)) - ofSparseRow acc =
            (ofSparseRow (xs.foldl (fun a pb => if pb.1 ∈ a then symmDiff a pb.2 else a)
              (symmDiff acc x.2)) - (ofSparseRow acc + ofSparseRow x.2)) + ofSparseRow x.2 := by
          abel
        rw [heq]
        exact Submodule.add_mem _ ih' hx
      · exact ih acc hxs
  exact hgen basis s (fun pb hpb => ofSparseRow_mem_sparseSpan hpb)

private theorem sparseReduce_pivot_not_mem {basis : List (Fin d × Finset (Fin d))}
    (hech : SparseEchelon basis) (s : Finset (Fin d)) :
    ∀ pb ∈ basis, pb.1 ∉ sparseReduce basis s := by
  have hgen : ∀ (rest : List (Fin d × Finset (Fin d))) (acc : Finset (Fin d)),
      SparseEchelon rest →
      ∀ pb ∈ rest,
        pb.1 ∉ rest.foldl (fun a x => if x.1 ∈ a then symmDiff a x.2 else a) acc := by
    intro rest
    induction rest with
    | nil => intro _ _ _ hmem; simp at hmem
    | cons x xs ih =>
      intro acc hrest pb hpb
      have hpair : (∀ y ∈ xs, x.1 < y.1) ∧ xs.Pairwise (fun a b => a.1 < b.1) := by
        simpa [SparseEchelon] using hrest.1
      have hx_prop : x.1 ∈ x.2 ∧ ∀ q ∈ x.2, x.1 ≤ q := hrest.2 x (by simp)
      have hxs_ech : SparseEchelon xs := ⟨hpair.2, fun z hz => hrest.2 z (by simp [hz])⟩
      let acc' := if x.1 ∈ acc then symmDiff acc x.2 else acc
      have hx_not_acc' : x.1 ∉ acc' := by
        dsimp [acc']
        split_ifs with hx
        · simp [symmDiff_def, hx, hx_prop.1]
        · exact hx
      have h_no_reintro : ∀ (ys : List (Fin d × Finset (Fin d))) (a : Finset (Fin d)),
          (∀ y ∈ ys, x.1 < y.1) →
          (∀ y ∈ ys, y.1 ∈ y.2 ∧ ∀ q ∈ y.2, y.1 ≤ q) →
          x.1 ∉ a →
          x.1 ∉ ys.foldl (fun u y => if y.1 ∈ u then symmDiff u y.2 else u) a := by
        intro ys
        induction ys with
        | nil => intro a _ _ ha; exact ha
        | cons y ys' ihy =>
          intro a hlt hyprop ha
          simp only [List.foldl_cons]
          refine ihy _ (fun z hz => hlt z (by simp [hz]))
            (fun z hz => hyprop z (by simp [hz])) ?_
          split_ifs with hy
          · have hxy : x.1 < y.1 := hlt y (by simp)
            have hx_not_y : x.1 ∉ y.2 := fun hmem =>
              Nat.not_le.mpr hxy ((hyprop y (by simp)).2 x.1 hmem)
            simp [symmDiff_def, ha, hx_not_y]
          · exact ha
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hpb with rfl | hmem
      · exact h_no_reintro xs acc' hpair.1 (fun z hz => hrest.2 z (by simp [hz])) hx_not_acc'
      · exact ih acc' hxs_ech pb hmem
  exact hgen basis s hech

private theorem ofSparseRow_eq_zero_iff (s : Finset (Fin d)) :
    ofSparseRow s = 0 ↔ s = ∅ := by
  constructor
  · intro h
    ext j
    have hj := congrFun h j
    by_cases hm : j ∈ s
    · simp [ofSparseRow, hm] at hj
    · simp [hm]
  · rintro rfl
    ext j
    simp [ofSparseRow]

private theorem sparseEchelon_linear_combo_zero {basis : List (Fin d × Finset (Fin d))}
    (hech : SparseEchelon basis) (c : Fin basis.length → ZMod 2)
    (hzero : ∀ pb ∈ basis, (∑ i : Fin basis.length, c i • ofSparseRow basis[i].2) pb.1 = 0) :
    c = 0 := by
  by_contra hc
  have hex : ∃ i : Fin basis.length, c i ≠ 0 := by
    by_contra hnone
    apply hc
    ext i
    by_contra hci
    exact hnone ⟨i, hci⟩
  let S : Finset (Fin basis.length) := Finset.univ.filter (fun i => c i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ := S.min' hS
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
  have hci₀ : c i₀ = 1 := by
    have hne : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    rcases zmod2_eq_zero_or_one (c i₀) with h | h
    · exact absurd h hne
    · exact h
  have hp₀_mem : basis[i₀].1 ∈ basis[i₀].2 :=
    (hech.2 basis[i₀] (List.getElem_mem _)).1
  have hsum0 : (∑ i : Fin basis.length, c i • ofSparseRow basis[i].2) basis[i₀].1 = 0 :=
    hzero basis[i₀] (List.getElem_mem _)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum0
  have hterm : ∀ i : Fin basis.length,
      c i * ofSparseRow basis[i].2 basis[i₀].1 = if i = i₀ then 1 else 0 := by
    intro i
    rcases lt_trichotomy i i₀ with hlt | rfl | hgt
    · have hnotS : i ∉ S := fun hm => Nat.not_le.mpr hlt (Finset.min'_le S i hm)
      have hci : c i = 0 := by
        by_contra hne
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hci, ne_of_lt hlt]
    · simp only [hci₀, ofSparseRow, hp₀_mem, ↓reduceIte, one_mul]
    · have hp_lt : basis[i₀].1 < basis[i].1 :=
        (List.pairwise_iff_get.mp hech.1) i₀ i hgt
      have hmin : ∀ q ∈ basis[i].2, basis[i].1 ≤ q :=
        (hech.2 basis[i] (List.getElem_mem _)).2
      have hnot_mem : basis[i₀].1 ∉ basis[i].2 := fun hm =>
        Nat.not_le.mpr hp_lt (hmin _ hm)
      simp only [ofSparseRow, ne_of_gt hgt, ↓reduceIte, hnot_mem, mul_zero]
  simp_rw [hterm] at hsum0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum0
  exact one_ne_zero hsum0

private theorem sparseReduce_eq_empty_iff {basis : List (Fin d × Finset (Fin d))}
    (hech : SparseEchelon basis) (s : Finset (Fin d)) :
    sparseReduce basis s = ∅ ↔ ofSparseRow s ∈ sparseSpan basis := by
  have hdiff := sparseReduce_sub_mem_span basis s
  constructor
  · intro he
    rw [he, (ofSparseRow_eq_zero_iff (∅ : Finset (Fin d))).mpr rfl, zero_sub] at hdiff
    exact neg_mem_iff.mp hdiff
  · intro hs
    have hr_mem : ofSparseRow (sparseReduce basis s) ∈ sparseSpan basis := by
      have heq : ofSparseRow (sparseReduce basis s) =
          (ofSparseRow (sparseReduce basis s) - ofSparseRow s) + ofSparseRow s := by abel
      rw [heq]
      exact Submodule.add_mem _ hdiff hs
    rw [sparseSpan, Submodule.mem_span_range_iff_exists_fun] at hr_mem
    obtain ⟨c, hc⟩ := hr_mem
    have hzero : ∀ pb ∈ basis,
        (∑ i : Fin basis.length, c i • ofSparseRow basis[i].2) pb.1 = 0 := by
      intro pb hpb
      rw [hc]
      have hnot := sparseReduce_pivot_not_mem hech s pb hpb
      simp [ofSparseRow, hnot]
    have hc0 := sparseEchelon_linear_combo_zero hech c hzero
    have hsum0 : (∑ i : Fin basis.length, c i • ofSparseRow basis[i].2) = 0 := by
      rw [hc0]
      simp
    rw [hsum0] at hc
    exact (ofSparseRow_eq_zero_iff _).mp hc.symm

private theorem sparseEchelon_linearIndependent {basis : List (Fin d × Finset (Fin d))}
    (hech : SparseEchelon basis) :
    LinearIndependent (ZMod 2) (fun i : Fin basis.length => ofSparseRow basis[i].2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hzero : ∀ pb ∈ basis, (∑ j : Fin basis.length, c j • ofSparseRow basis[j].2) pb.1 = 0 := by
    intro pb _
    rw [hc, Pi.zero_apply]
  have hc0 := sparseEchelon_linear_combo_zero hech c hzero
  exact congrFun hc0 i

private theorem sparseInsertPivot_mem_iff (pb : Fin d × Finset (Fin d))
    (basis : List (Fin d × Finset (Fin d))) (x : Fin d × Finset (Fin d)) :
    x ∈ sparseInsertPivot pb basis ↔ x = pb ∨ x ∈ basis := by
  induction basis with
  | nil => simp [sparseInsertPivot]
  | cons y ys ih =>
    simp only [sparseInsertPivot]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]
      tauto

private theorem sparseInsertPivot_pairwise {pb : Fin d × Finset (Fin d)}
    {basis : List (Fin d × Finset (Fin d))}
    (hp : basis.Pairwise (fun x y => x.1 < y.1))
    (hne : ∀ x ∈ basis, pb.1 ≠ x.1) :
    (sparseInsertPivot pb basis).Pairwise (fun x y => x.1 < y.1) := by
  induction basis with
  | nil => simp [sparseInsertPivot]
  | cons y ys ih =>
    simp only [sparseInsertPivot]
    have hpy : pb.1 ≠ y.1 := hne y (by simp)
    split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨?_, hp⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hlt
      · exact lt_trans hlt ((List.pairwise_cons.mp hp).1 z hmem)
    · have hgt : y.1 < pb.1 := lt_of_le_of_ne (not_lt.mp hlt) hpy.symm
      refine List.pairwise_cons.mpr ⟨?_, ih (List.pairwise_cons.mp hp).2
        (fun z hz => hne z (by simp [hz]))⟩
      intro z hz
      rw [sparseInsertPivot_mem_iff] at hz
      rcases hz with rfl | hmem
      · exact hgt
      · exact (List.pairwise_cons.mp hp).1 z hmem

private theorem sparseSpan_insertPivot (pb : Fin d × Finset (Fin d))
    (basis : List (Fin d × Finset (Fin d))) :
    sparseSpan (sparseInsertPivot pb basis) =
      Submodule.span (ZMod 2)
        (insert (ofSparseRow pb.2)
          (Set.range fun i : Fin basis.length => ofSparseRow basis[i].2)) := by
  have set_eq : (Set.range fun i : Fin (sparseInsertPivot pb basis).length =>
      ofSparseRow (sparseInsertPivot pb basis)[i].2) =
      insert (ofSparseRow pb.2)
        (Set.range fun i : Fin basis.length => ofSparseRow basis[i].2) := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hmem : (sparseInsertPivot pb basis)[i] ∈ sparseInsertPivot pb basis :=
        List.getElem_mem _
      rw [sparseInsertPivot_mem_iff] at hmem
      rcases hmem with heq | hmem
      · left; rw [heq]
      · right
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨j, hj, hjeq⟩ := hmem
        exact ⟨⟨j, hj⟩, congrArg (fun x => ofSparseRow x.2) hjeq⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · have hmem : pb ∈ sparseInsertPivot pb basis :=
          (sparseInsertPivot_mem_iff pb basis pb).mpr (Or.inl rfl)
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨i, hi, hieq⟩ := hmem
        exact ⟨⟨i, hi⟩, congrArg (fun x => ofSparseRow x.2) hieq⟩
      · have hmem : basis[j] ∈ sparseInsertPivot pb basis :=
          (sparseInsertPivot_mem_iff pb basis basis[j]).mpr (Or.inr (List.getElem_mem _))
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨i, hi, hieq⟩ := hmem
        exact ⟨⟨i, hi⟩, congrArg (fun x => ofSparseRow x.2) hieq⟩
  rw [sparseSpan, set_eq]

private theorem sparseSpan_add_eq (basis : List (Fin d × Finset (Fin d))) (s : Finset (Fin d))
    (h : (sparseReduce basis s).Nonempty) :
    sparseSpan (sparseInsertPivot ((sparseReduce basis s).min' h, sparseReduce basis s) basis) =
      Submodule.span (ZMod 2)
        (insert (ofSparseRow s)
          (Set.range fun i : Fin basis.length => ofSparseRow basis[i].2)) := by
  rw [sparseSpan_insertPivot]
  set r := sparseReduce basis s
  have hdiff : ofSparseRow r - ofSparseRow s ∈ sparseSpan basis := sparseReduce_sub_mem_span basis s
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro v (rfl | ⟨i, rfl⟩)
    · have hr : ofSparseRow r = (ofSparseRow r - ofSparseRow s) + ofSparseRow s := by abel
      rw [hr]
      refine Submodule.add_mem _ ?_ (Submodule.subset_span (Set.mem_insert _ _))
      exact Submodule.span_mono (Set.subset_insert _ _) hdiff
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro v (rfl | ⟨i, rfl⟩)
    · have hs : ofSparseRow s = ofSparseRow r - (ofSparseRow r - ofSparseRow s) := by abel
      rw [hs]
      refine Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert _ _)) ?_
      exact Submodule.span_mono (Set.subset_insert _ _) hdiff
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

private theorem linearIndependent_sum_elim_iff {α β M : Type*}
    [AddCommGroup M] [Module (ZMod 2) M] [Finite α] [Finite β]
    {g : α → M} {h : β → M} :
    LinearIndependent (ZMod 2) (Sum.elim g h) ↔
      LinearIndependent (ZMod 2) g ∧ LinearIndependent (ZMod 2) h ∧
        Disjoint (Submodule.span (ZMod 2) (Set.range g))
          (Submodule.span (ZMod 2) (Set.range h)) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hsum
    refine ⟨fun c hc a => hsum (Sum.elim c 0) (by simpa using hc) (Sum.inl a),
      fun c hc b => hsum (Sum.elim 0 c) (by simpa using hc) (Sum.inr b), ?_⟩
    rw [disjoint_iff]
    apply le_antisymm _ bot_le
    rintro x ⟨hx1, hx2⟩
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hx1 hx2
    obtain ⟨c1, hc1⟩ := hx1
    obtain ⟨c2, hc2⟩ := hx2
    have h0 : ∑ z : α ⊕ β, Sum.elim c1 (-c2) z • Sum.elim g h z = 0 := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_smul,
        Finset.sum_neg_distrib, hc1, hc2, add_neg_cancel]
    have hc0 := hsum (Sum.elim c1 (-c2)) h0
    have hc1z : ∀ a, c1 a = 0 := fun a => hc0 (Sum.inl a)
    simp [← hc1, hc1z]
  · rintro ⟨hg, hh, hdisj⟩ c hc
    have hsplit : ∑ a : α, c (Sum.inl a) • g a = ∑ b : β, (-c (Sum.inr b)) • h b := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hc
      simp only [neg_smul, Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left hc
    have hmem1 : (∑ a : α, c (Sum.inl a) • g a) ∈ Submodule.span (ZMod 2) (Set.range g) :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hmem2 : (∑ a : α, c (Sum.inl a) • g a) ∈ Submodule.span (ZMod 2) (Set.range h) := by
      rw [hsplit]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    have h0 : ∑ a : α, c (Sum.inl a) • g a = 0 := hdisj.le_bot ⟨hmem1, hmem2⟩
    have h0' : ∑ b : β, c (Sum.inr b) • h b = 0 := by
      have : ∑ a : α, c (Sum.inl a) • g a + ∑ b : β, c (Sum.inr b) • h b = 0 := by
        simpa [Fintype.sum_sum_type] using hc
      simpa [h0] using this
    rintro (a | b)
    · exact hg (fun a => c (Sum.inl a)) h0 a
    · exact hh (fun b => c (Sum.inr b)) h0' b

private theorem linearIndependent_sum_elim_exchange {ι₁ ι₂ ι₃ : Type*}
    [Finite ι₁] [Finite ι₂] [Finite ι₃]
    {b₁ : ι₁ → (Fin d → ZMod 2)} {b₂ : ι₂ → (Fin d → ZMod 2)} {f : ι₃ → (Fin d → ZMod 2)}
    (hb₁ : LinearIndependent (ZMod 2) b₁) (hb₂ : LinearIndependent (ZMod 2) b₂)
    (hspan : Submodule.span (ZMod 2) (Set.range b₁) = Submodule.span (ZMod 2) (Set.range b₂)) :
    LinearIndependent (ZMod 2) (Sum.elim b₁ f) ↔ LinearIndependent (ZMod 2) (Sum.elim b₂ f) := by
  rw [linearIndependent_sum_elim_iff, linearIndependent_sum_elim_iff, hspan]
  simp [hb₁, hb₂]

private theorem sparseIsIndependentAux_iff (rows : List (Finset (Fin d)))
    (basis : List (Fin d × Finset (Fin d))) (hech : SparseEchelon basis) :
    sparseIsIndependentAux basis rows = true ↔
      LinearIndependent (ZMod 2)
        (Sum.elim (fun j : Fin basis.length => ofSparseRow basis[j].2)
          (fun i : Fin rows.length => ofSparseRow rows[i])) := by
  induction rows generalizing basis with
  | nil =>
    simp only [sparseIsIndependentAux]
    have hli : LinearIndependent (ZMod 2)
        (fun j : Fin basis.length => ofSparseRow basis[j].2) :=
      sparseEchelon_linearIndependent hech
    have : IsEmpty (Fin ([] : List (Finset (Fin d))).length) := ⟨fun i => Fin.elim0 i⟩
    have hsum : LinearIndependent (ZMod 2)
        (Sum.elim (fun j : Fin basis.length => ofSparseRow basis[j].2)
          (fun i : Fin ([] : List (Finset (Fin d))).length => ofSparseRow ([] : List _)[i])) := by
      rw [linearIndependent_sum_elim_iff]
      refine ⟨hli, linearIndependent_empty_type, ?_⟩
      simp [Set.range_eq_empty]
    simp only [hsum]
  | cons s ss ih =>
    simp only [sparseIsIndependentAux]
    set r := sparseReduce basis s
    have hcons : LinearIndependent (ZMod 2)
        (Sum.elim (fun j : Fin basis.length => ofSparseRow basis[j].2)
          (fun i : Fin (s :: ss).length => ofSparseRow (s :: ss)[i])) ↔
        LinearIndependent (ZMod 2)
          (Sum.elim (Sum.elim (fun j : Fin basis.length => ofSparseRow basis[j].2)
            (fun _ : Unit => ofSparseRow s))
            (fun i : Fin ss.length => ofSparseRow ss[i])) := by
      let e : Fin basis.length ⊕ Fin (s :: ss).length ≃
          (Fin basis.length ⊕ Unit) ⊕ Fin ss.length :=
        { toFun := fun x => match x with
            | Sum.inl j => Sum.inl (Sum.inl j)
            | Sum.inr i => Fin.cases (Sum.inl (Sum.inr ())) (fun i' => Sum.inr i') i
          invFun := fun y => match y with
            | Sum.inl (Sum.inl j) => Sum.inl j
            | Sum.inl (Sum.inr ()) => Sum.inr 0
            | Sum.inr i' => Sum.inr i'.succ
          left_inv := fun x => by
            rcases x with j | i
            · rfl
            · cases i using Fin.cases <;> rfl
          right_inv := fun y => by
            rcases y with (j | ⟨⟩) | i' <;> rfl }
      rw [← linearIndependent_equiv e]
      have hfun : (Sum.elim (Sum.elim (fun j : Fin basis.length => ofSparseRow basis[j].2)
            (fun _ : Unit => ofSparseRow s))
            (fun i : Fin ss.length => ofSparseRow ss[i])) ∘ e =
          Sum.elim (fun j : Fin basis.length => ofSparseRow basis[j].2)
            (fun i : Fin (s :: ss).length => ofSparseRow (s :: ss)[i]) := by
        ext x
        rcases x with j | i
        · rfl
        · cases i using Fin.cases <;> rfl
      rw [hfun]
    rw [hcons]
    by_cases hr : r.Nonempty
    · have hs_not : ofSparseRow s ∉ sparseSpan basis := by
        rw [← sparseReduce_eq_empty_iff hech s]
        exact hr.ne_empty
      have hnot_mem : ∀ x ∈ basis, r.min' hr ≠ x.1 := by
        intro x hx heq
        have hp_mem : r.min' hr ∈ r := Finset.min'_mem r hr
        rw [heq] at hp_mem
        exact sparseReduce_pivot_not_mem hech s x hx hp_mem
      let basis' := sparseInsertPivot (r.min' hr, r) basis
      have hech' : SparseEchelon basis' := by
        refine ⟨sparseInsertPivot_pairwise hech.1 hnot_mem, ?_⟩
        intro pb hpb
        rw [sparseInsertPivot_mem_iff] at hpb
        rcases hpb with rfl | hmem
        · exact ⟨Finset.min'_mem r hr, fun q hq => Finset.min'_le r q hq⟩
        · exact hech.2 pb hmem
      have hli_s : LinearIndependent (ZMod 2)
          (Sum.elim (fun j : Fin basis.length => ofSparseRow basis[j].2)
            (fun _ : Unit => ofSparseRow s)) := by
        rw [linearIndependent_sum_elim_iff]
        refine ⟨sparseEchelon_linearIndependent hech, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro c hc _
          have hc0 : c () • ofSparseRow s = 0 := by simpa using hc
          have hne0 : ofSparseRow s ≠ 0 := fun h0 => hs_not (h0 ▸ Submodule.zero_mem _)
          rcases zmod2_eq_zero_or_one (c ()) with h | h
          · exact h
          · rw [h, one_smul] at hc0
            exact absurd hc0 hne0
        · rw [disjoint_iff]
          apply le_antisymm _ bot_le
          intro x hx
          rcases hx with ⟨hx1, hx2⟩
          rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hx2
          obtain ⟨c, rfl⟩ := hx2
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hx1 ⊢
          rcases zmod2_eq_zero_or_one (c ()) with h | h
          · simp [h]
          · rw [h, one_smul] at hx1
            exact absurd hx1 hs_not
      have hspan_eq : Submodule.span (ZMod 2)
          (Set.range (fun j : Fin basis'.length => ofSparseRow basis'[j].2)) =
          Submodule.span (ZMod 2)
            (Set.range (Sum.elim (fun j : Fin basis.length => ofSparseRow basis[j].2)
              (fun _ : Unit => ofSparseRow s))) := by
        have hrange : Set.range (Sum.elim (fun j : Fin basis.length => ofSparseRow basis[j].2)
            (fun _ : Unit => ofSparseRow s)) =
            insert (ofSparseRow s)
              (Set.range fun j : Fin basis.length => ofSparseRow basis[j].2) := by
          ext v
          simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, exists_const,
            Set.mem_insert_iff]
          tauto
        rw [hrange]
        exact sparseSpan_add_eq basis s hr
      simp only [hr, ↓reduceDIte]
      rw [ih basis' hech']
      exact linearIndependent_sum_elim_exchange
        (sparseEchelon_linearIndependent hech') hli_s hspan_eq
    · have hs_mem : ofSparseRow s ∈ sparseSpan basis := by
        rw [← sparseReduce_eq_empty_iff hech s]
        exact Finset.not_nonempty_iff_eq_empty.mp hr
      simp only [hr, ↓reduceDIte, Bool.false_eq_true, false_iff]
      intro hli
      rw [linearIndependent_sum_elim_iff] at hli
      have hli1 := hli.1
      rw [linearIndependent_sum_elim_iff] at hli1
      have hdisj := hli1.2.2
      have hmem2 : ofSparseRow s ∈
          Submodule.span (ZMod 2) (Set.range fun _ : Unit => ofSparseRow s) :=
        Submodule.subset_span ⟨(), rfl⟩
      have h0 : ofSparseRow s = 0 := hdisj.le_bot ⟨hs_mem, hmem2⟩
      exact hli1.2.1.ne_zero () h0

/-- **Correctness of sparse linear-independence testing (`main.tex:225`)**: `sparseIsIndependent`
returns `true` if and only if the reconstructed `GF(2)` row vectors `ofSparseRow rows[i]` are
linearly independent over `ZMod 2`. -/
theorem sparseIsIndependent_eq_true_iff (rows : List (Finset (Fin d))) :
    sparseIsIndependent rows = true ↔
      LinearIndependent (ZMod 2) (fun i : Fin rows.length => ofSparseRow rows[i]) := by
  have hech : SparseEchelon ([] : List (Fin d × Finset (Fin d))) := by
    simp [SparseEchelon]
  have h := sparseIsIndependentAux_iff rows [] hech
  have : IsEmpty (Fin ([] : List (Finset (Fin d))).length) := ⟨fun i => Fin.elim0 i⟩
  rw [sparseIsIndependent, h, linearIndependent_sum_elim_iff]
  simp [linearIndependent_empty_type, Set.range_eq_empty]

/-- Concrete verification of `sparseIsIndependent` on sparse `GF(2)` rows (`main.tex:225`). -/
theorem sparseIsIndependent_paper_example :
    sparseIsIndependent
      [toSparseRow (![0, 1, 0, 0, 0, 1] : Fin 6 → ZMod 2),
       toSparseRow (![1, 1, 0, 0, 0, 0] : Fin 6 → ZMod 2),
       toSparseRow (![1, 0, 0, 0, 0, 1] : Fin 6 → ZMod 2)] = false ∧
    sparseIsIndependent
      [toSparseRow (![0, 1, 0, 0, 0, 1] : Fin 6 → ZMod 2),
       toSparseRow (![1, 1, 0, 0, 0, 0] : Fin 6 → ZMod 2)] = true := by
  decide

end SparseGF2

attribute [nolint defsWithUnderscore]
  repReindex m2maToDFA m2maOne m2maInter m2maCompl m2maUnion
  instDecidableEqExampleSym instFintypeExampleSym exampleM2MA exampleStateVec exampleDFA
  toSparseRow ofSparseRow sparseDot sparseVecMul sparseMatMul
  sparseReduce sparseInsertPivot sparseIsIndependentAux sparseIsIndependent

end Papers.arxiv_2301_04077
