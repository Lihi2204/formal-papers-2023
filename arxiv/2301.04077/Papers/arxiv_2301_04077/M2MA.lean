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
public import Papers.arxiv_2301_04077.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# M2MA Semantics, Boolean Operations, Figure 1 Example, and Sparse GF(2) Representation

This module formalizes Section 2.2 (`\label{M2MA}`, Figure 1 `\label{DFAforM}`), the M2MA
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
* `toSparseRow`, `ofSparseRow`, `sparseDot`, `sparseVecMul`, `sparseMatMul`: sparse index-set
  row representation and modulo-2 linear algebra (`main.tex:225`).

## Main results

* `m2maToDFA_language_eq`, `m2maLanguage_isRegular`: every M2MA accepts a regular language.
* `m2maInter_language`, `m2maCompl_language`, `m2maUnion_language`,
  `m2maLanguage_eq_iff_add_eq_zero`: closure of M2MAs under intersection, complementation,
  union, and reduction of equivalence to emptiness.
* `exampleM2MA_equiv_exampleDFA`, `exampleM2MA_reachableStates_eq`: exact equivalence of `M`
  and Figure 1, verifying all state transitions and accepting states (`main.tex:71-100`).
* `sparseDot_eq_dotProduct`, `ofSparseRow_sparseVecMul`, `sparseMatMul_eq_mul`: correctness of
  the sparse GF(2) representation (`main.tex:225`).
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

/-- The 6-state DFA from Figure 1 (`\label{DFAforM}`, `main.tex:72-100`). -/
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

end SparseGF2

end Papers.arxiv_2301_04077
