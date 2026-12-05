module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nada Damljanović, Miroslav Ćirić, Jelena
   Ignjatović, "Weighted Automata over Vector Spaces", arXiv:2309.02751,
   https://arxiv.org/abs/2309.02751, DOI: https://doi.org/10.4204/EPTCS.386.7. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Automata.Weighted.Rep
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import TauCeti.Computability.DFAO
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Three Models of Weighted Automata over the Reals

This module defines the three models of real-valued weighted automata studied in Section 3 of
*Weighted Automata over Vector Spaces* (`arXiv:2309.02751`, `main.tex:176-271`) by Nada Damljanović,
Miroslav Ćirić, and Jelena Ignjatović, reusing upstream `Cslib.Automata.Weighted.Rep` and
`TauCeti.DFAO`:

1. **Weighted finite automata (WFA)** over `ℝ` (`WeightedFiniteAutomaton`), with both the
   depth-first path-sum semantics (`main.tex:184-191`) and breadth-first matrix-vector semantics
   (`main.tex:196-203`), together with their generated function (`main.tex:205-213`).
2. **Crisp-deterministic weighted automata (CDWA)** over `ℝ` (`CrispDetWeightedAutomaton`),
   represented directly by `TauCeti.DFAO X D ℝ`, together with the embedding of a finite CDWA as a
   special WFA (`main.tex:222-240`).
3. **Weighted automata over a vector space (WAVS)** (`VectorSpaceAutomaton`), together with
   reachability, linearity (`main.tex:312-317`), minimality (`main.tex:244`), and (complete)
   language equivalence (`main.tex:270`).

## Main definitions

* `Papers.arxiv_2309_02751.WordFunction`: real-valued word functions `List X → ℝ`.
* `Papers.arxiv_2309_02751.WeightedFiniteAutomaton`: WFA over `ℝ`, built on
  `Cslib.Automata.Weighted.Rep`.
* `Papers.arxiv_2309_02751.CrispDetWeightedAutomaton`: CDWA over `ℝ`, built on `TauCeti.DFAO`.
* `Papers.arxiv_2309_02751.VectorSpaceAutomaton`: weighted automaton whose state set is a subset
  of a real vector space `V`.
* `Papers.arxiv_2309_02751.VectorSpaceAutomaton.IsLinear`: linearity of transitions and terminal
  weights on `Submodule.span ℝ A.states`.

## Main results

* `Papers.arxiv_2309_02751.WeightedFiniteAutomaton.pathSumBehavior_eq_behavior`: depth-first
  path-sum semantics agrees with breadth-first linear representation semantics (`eq:behA`,
  `eq:behAe`, `eq:behAl`, `eq:behAel`).
* `Papers.arxiv_2309_02751.WeightedFiniteAutomaton.generated_eq_sup'_abs`: the generated
  function equals the coordinatewise maximum absolute value on nonempty finite state spaces
  (`eq:genA`, `eq:max.norm`).
* `Papers.arxiv_2309_02751.CrispDetWeightedAutomaton.toWeightedFiniteAutomaton_behavior`:
  a finite CDWA embedded as a WFA computes the same word function (`main.tex:227`).
-/

public section

namespace Papers.arxiv_2309_02751

open scoped Matrix ENNReal

/-! ### Word functions -/

/-- A real-valued word function `f : X* → ℝ`, reusing `Cslib.Automata.Weighted.Series`. -/
abbrev WordFunction (X : Type*) := Cslib.Automata.Weighted.Series ℝ X

/-! ### Section 3.1: Weighted finite automata -/

/-- A weighted finite automaton (linear representation) over `ℝ` with alphabet `X` and state type
`A`, directly reusing `Cslib.Automata.Weighted.Rep`. Finiteness `[Fintype A]` and nonemptiness
`[Nonempty A]` are supplied where required. -/
abbrev WeightedFiniteAutomaton (X A : Type*) := Cslib.Automata.Weighted.Rep ℝ X A

namespace WeightedFiniteAutomaton

variable {X A : Type*}

/-- The transition matrix `M_u` associated with a word `u`, defined by `M_ε = I` and
`M_{x u} = M_x * M_u` (`main.tex:200`). -/
def wordMatrix [Fintype A] [DecidableEq A] (𝒜 : WeightedFiniteAutomaton X A) :
    List X → Matrix A A ℝ
  | [] => 1
  | x :: u => 𝒜.mu x * wordMatrix 𝒜 u

@[simp]
theorem wordMatrix_nil [Fintype A] [DecidableEq A] (𝒜 : WeightedFiniteAutomaton X A) :
    𝒜.wordMatrix [] = 1 := by
  rfl

@[simp]
theorem wordMatrix_cons [Fintype A] [DecidableEq A] (𝒜 : WeightedFiniteAutomaton X A)
    (x : X) (u : List X) :
    𝒜.wordMatrix (x :: u) = 𝒜.mu x * 𝒜.wordMatrix u := by
  rfl

theorem wordMatrix_singleton [Fintype A] [DecidableEq A] (𝒜 : WeightedFiniteAutomaton X A)
    (x : X) :
    𝒜.wordMatrix [x] = 𝒜.mu x := by
  simp [wordMatrix]

theorem wordMatrix_append [Fintype A] [DecidableEq A] (𝒜 : WeightedFiniteAutomaton X A)
    (u v : List X) :
    𝒜.wordMatrix (u ++ v) = 𝒜.wordMatrix u * 𝒜.wordMatrix v := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [List.cons_append, wordMatrix_cons, ih, Matrix.mul_assoc]

theorem wordMatrix_append_singleton [Fintype A] [DecidableEq A] (𝒜 : WeightedFiniteAutomaton X A)
    (u : List X) (x : X) :
    𝒜.wordMatrix (u ++ [x]) = 𝒜.wordMatrix u * 𝒜.mu x := by
  rw [wordMatrix_append, wordMatrix_singleton]

/-- The state weight vector `σ_u = σ · M_u` reached after reading a word `u`, defined inductively
by `σ_ε = σ` and `σ_{u x} = σ_u · M_x` (`main.tex:209`). -/
def stateVec [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) (u : List X) : A → ℝ :=
  u.foldl (fun v x ↦ v ᵥ* 𝒜.mu x) 𝒜.lam

@[simp]
theorem stateVec_nil [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) :
    𝒜.stateVec [] = 𝒜.lam := by
  rfl

@[simp]
theorem stateVec_append_singleton [Fintype A] (𝒜 : WeightedFiniteAutomaton X A)
    (u : List X) (x : X) :
    𝒜.stateVec (u ++ [x]) = 𝒜.stateVec u ᵥ* 𝒜.mu x := by
  simp [stateVec, List.foldl_append]

theorem stateVec_append [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) (u v : List X) :
    𝒜.stateVec (u ++ v) = v.foldl (fun w x ↦ w ᵥ* 𝒜.mu x) (𝒜.stateVec u) := by
  simp [stateVec, List.foldl_append]

theorem stateVec_eq_vecMul_wordMatrix [Fintype A] [DecidableEq A]
    (𝒜 : WeightedFiniteAutomaton X A) (u : List X) :
    𝒜.stateVec u = 𝒜.lam ᵥ* 𝒜.wordMatrix u := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u x ih =>
    rw [stateVec_append_singleton, ih, wordMatrix_append_singleton, Matrix.vecMul_vecMul]

/-- The behavior `⟦𝒜⟧ : X* → ℝ` computed by a weighted finite automaton, reusing
`Cslib.Automata.Weighted.Rep.series` (`eq:behAl`, `eq:behAel`). -/
def behavior [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) : WordFunction X :=
  𝒜.series

@[simp]
theorem behavior_nil [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) :
    𝒜.behavior [] = 𝒜.lam ⬝ᵥ 𝒜.gam := by
  rfl

private theorem foldl_vecMul_dotProduct_tail [Fintype A] (𝒜 : WeightedFiniteAutomaton X A)
    (u : List X) (v : A → ℝ) :
    (u.foldl (fun w x ↦ w ᵥ* 𝒜.mu x) v) ⬝ᵥ 𝒜.gam = v ⬝ᵥ 𝒜.tail u := by
  induction u generalizing v with
  | nil => rfl
  | cons x u ih =>
    simp only [List.foldl_cons, Cslib.Automata.Weighted.Rep.tail]
    rw [ih (v ᵥ* 𝒜.mu x), Matrix.dotProduct_mulVec]

/-- Breadth-first state-vector formula `⟦𝒜⟧(u) = σ_u · τ` (`eq:behAl`, `eq:behAel`). -/
theorem behavior_eq_stateVec_dotProduct [Fintype A] (𝒜 : WeightedFiniteAutomaton X A)
    (u : List X) :
    𝒜.behavior u = 𝒜.stateVec u ⬝ᵥ 𝒜.gam :=
  (foldl_vecMul_dotProduct_tail 𝒜 u 𝒜.lam).symm

/-- Linear-representation matrix-product formula `⟦𝒜⟧(u) = σ · (M_u · τ)` (`eq:behAl`). -/
theorem behavior_eq_init_dotProduct_wordMatrix [Fintype A] [DecidableEq A]
    (𝒜 : WeightedFiniteAutomaton X A) (u : List X) :
    𝒜.behavior u = 𝒜.lam ⬝ᵥ (𝒜.wordMatrix u *ᵥ 𝒜.gam) := by
  rw [behavior_eq_stateVec_dotProduct, stateVec_eq_vecMul_wordMatrix, Matrix.dotProduct_mulVec]

/-- Depth-first path-sum semantics of a weighted finite automaton (`eq:behA`, `eq:behAe`): sum over
all paths `(a_0, a_1, …, a_k) ∈ A^{k+1}` of
`σ(a_0) · δ(a_0, x_1, a_1) · … · δ(a_{k-1}, x_k, a_k) · τ(a_k)`. -/
def pathSumBehavior [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) (u : List X) : ℝ :=
  ∑ p : Fin (u.length + 1) → A,
    𝒜.lam (p 0) *
      (∏ i : Fin u.length, 𝒜.mu (u.get i) (p i.castSucc) (p i.succ)) *
      𝒜.gam (p (Fin.last u.length))

private theorem pathSum_tail [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) (u : List X)
    (a : A) :
    (∑ q : Fin u.length → A,
      (∏ i : Fin u.length,
        𝒜.mu (u.get i) (Fin.cons (α := fun _ ↦ A) a q i.castSucc)
          (Fin.cons (α := fun _ ↦ A) a q i.succ)) *
        𝒜.gam (Fin.cons (α := fun _ ↦ A) a q (Fin.last u.length))) = 𝒜.tail u a := by
  induction u generalizing a with
  | nil =>
    simp [Cslib.Automata.Weighted.Rep.tail]
  | cons x u ih =>
    let e : (Fin (u.length + 1) → A) ≃ A × (Fin u.length → A) :=
      (Fin.consEquiv (fun _ : Fin (u.length + 1) ↦ A)).symm
    have hsum := Fintype.sum_equiv e
      (fun q : Fin (u.length + 1) → A ↦
        (∏ i : Fin (u.length + 1),
          𝒜.mu ((x :: u).get i) (Fin.cons (α := fun _ ↦ A) a q i.castSucc)
            (Fin.cons (α := fun _ ↦ A) a q i.succ)) *
          𝒜.gam (Fin.cons (α := fun _ ↦ A) a q (Fin.last (u.length + 1))))
      (fun s : A × (Fin u.length → A) ↦
        𝒜.mu x a s.1 * ((∏ i : Fin u.length,
          𝒜.mu (u.get i) (Fin.cons (α := fun _ ↦ A) s.1 s.2 i.castSucc)
            (Fin.cons (α := fun _ ↦ A) s.1 s.2 i.succ)) *
          𝒜.gam (Fin.cons (α := fun _ ↦ A) s.1 s.2 (Fin.last u.length))))
      (fun q ↦ by
        rw [Fin.prod_univ_succ]
        have htail : ∀ j : Fin (u.length + 1),
            Fin.cons (α := fun _ ↦ A) a q j.succ =
              Fin.cons (α := fun _ ↦ A) (q 0) (Fin.tail q) j := by
          intro j
          refine Fin.cases ?_ (fun k ↦ ?_) j
          · simp [Fin.succ_zero_eq_one]
          · simp [Fin.tail]
        have hprod :
            (∏ i : Fin u.length,
              𝒜.mu ((x :: u).get i.succ) (Fin.cons (α := fun _ ↦ A) a q i.succ.castSucc)
                (Fin.cons (α := fun _ ↦ A) a q i.succ.succ)) =
            ∏ i : Fin u.length,
              𝒜.mu (u.get i)
                (Fin.cons (α := fun _ ↦ A) (q 0) (Fin.tail q) i.castSucc)
                (Fin.cons (α := fun _ ↦ A) (q 0) (Fin.tail q) i.succ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have h1 : Fin.cons (α := fun _ ↦ A) a q i.succ.castSucc =
              Fin.cons (α := fun _ ↦ A) (q 0) (Fin.tail q) i.castSucc := by
            rw [← Fin.succ_castSucc]
            exact htail i.castSucc
          have h2 : Fin.cons (α := fun _ ↦ A) a q i.succ.succ =
              Fin.cons (α := fun _ ↦ A) (q 0) (Fin.tail q) i.succ := htail i.succ
          rw [h1, h2]
          rfl
        have hlast : Fin.cons (α := fun _ ↦ A) a q (Fin.last (u.length + 1)) =
            Fin.cons (α := fun _ ↦ A) (q 0) (Fin.tail q) (Fin.last u.length) := by
          rw [← Fin.succ_last]
          exact htail (Fin.last u.length)
        rw [hprod, hlast]
        simp only [e, Fin.consEquiv_symm_apply, List.get_eq_getElem,
          List.getElem_cons_zero, Fin.val_zero, Fin.castSucc_zero, Fin.cons_zero,
          Fin.cons_succ, mul_assoc])
    calc
      _ = ∑ s : A × (Fin u.length → A),
            𝒜.mu x a s.1 * ((∏ i : Fin u.length,
              𝒜.mu (u.get i) (Fin.cons (α := fun _ ↦ A) s.1 s.2 i.castSucc)
                (Fin.cons (α := fun _ ↦ A) s.1 s.2 i.succ)) *
              𝒜.gam (Fin.cons (α := fun _ ↦ A) s.1 s.2 (Fin.last u.length))) := hsum
      _ = ∑ b : A, 𝒜.mu x a b * 𝒜.tail u b := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, ih]
      _ = 𝒜.tail (x :: u) a := rfl

/-- Depth-first path-sum semantics agrees with breadth-first linear representation semantics
(`main.tex:184-203`). -/
theorem pathSumBehavior_eq_behavior [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) (u : List X) :
    𝒜.pathSumBehavior u = 𝒜.behavior u := by
  let e : (Fin (u.length + 1) → A) ≃ A × (Fin u.length → A) :=
    (Fin.consEquiv (fun _ : Fin (u.length + 1) ↦ A)).symm
  unfold pathSumBehavior
  rw [Fintype.sum_equiv e _ (fun s : A × (Fin u.length → A) ↦
    𝒜.lam s.1 * ((∏ i : Fin u.length,
      𝒜.mu (u.get i) (Fin.cons (α := fun _ ↦ A) s.1 s.2 i.castSucc)
        (Fin.cons (α := fun _ ↦ A) s.1 s.2 i.succ)) *
      𝒜.gam (Fin.cons (α := fun _ ↦ A) s.1 s.2 (Fin.last u.length))))]
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, pathSum_tail]
    rfl
  · intro p
    simp only [e, Fin.consEquiv_symm_apply, Fin.cons_self_tail, mul_assoc]

/-- The function `⟦𝒜⟧_g(u) = ‖σ_u‖_∞` generated by a weighted finite automaton
(`eq:genA`, `eq:max.norm`). Mathlib's `Norm` on `A → ℝ` is the maximum norm `‖α‖_∞`. -/
def generated [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) : WordFunction X :=
  fun u ↦ ‖𝒜.stateVec u‖

/-- Evaluation formula for the generated function of a weighted finite automaton. -/
theorem generated_apply [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) (u : List X) :
    𝒜.generated u = ‖𝒜.stateVec u‖ := by
  rfl

theorem generated_nonneg [Fintype A] (𝒜 : WeightedFiniteAutomaton X A) (u : List X) :
    0 ≤ 𝒜.generated u :=
  norm_nonneg _

/-- Explicit coordinate maximum formula `⟦𝒜⟧_g(u) = max_{a ∈ A} |σ_u(a)|` on a nonempty finite
state space (`eq:max.norm`). -/
theorem generated_eq_sup'_abs [Fintype A] [Nonempty A] (𝒜 : WeightedFiniteAutomaton X A)
    (u : List X) :
    𝒜.generated u = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |𝒜.stateVec u a|) := by
  unfold generated
  rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty (fun a ↦ ‖𝒜.stateVec u a‖₊)]
  apply le_antisymm
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ ‖𝒜.stateVec u a‖₊)
    rw [ha]
    have hle : |𝒜.stateVec u a| ≤
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ |𝒜.stateVec u b|) :=
      Finset.le_sup' (f := fun b ↦ |𝒜.stateVec u b|) (Finset.mem_univ a)
    simpa [Real.norm_eq_abs] using hle
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    have ha : ‖𝒜.stateVec u a‖₊ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ ‖𝒜.stateVec u b‖₊) :=
      Finset.le_sup' (f := fun b ↦ ‖𝒜.stateVec u b‖₊) (Finset.mem_univ a)
    simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr ha

end WeightedFiniteAutomaton

/-! ### Section 3.2: Crisp-deterministic weighted automata -/

/-- A crisp-deterministic weighted automaton `𝒟 = (D, d_0, Δ, θ)` over `ℝ`, reusing
`TauCeti.DFAO`. The state type `D` may be finite or infinite and is automatically nonempty via
`start : D`. -/
abbrev CrispDetWeightedAutomaton (X D : Type*) := TauCeti.DFAO X D ℝ

namespace CrispDetWeightedAutomaton

variable {X D : Type*}

/-- The transition map `Δ_u : D → D` induced by a word `u` (`main.tex:235`). -/
def transitionMap (𝒟 : CrispDetWeightedAutomaton X D) (u : List X) : D → D :=
  fun a ↦ 𝒟.evalFrom a u

@[simp]
theorem transitionMap_nil (𝒟 : CrispDetWeightedAutomaton X D) (a : D) :
    𝒟.transitionMap [] a = a :=
  𝒟.evalFrom_nil a

@[simp]
theorem transitionMap_singleton (𝒟 : CrispDetWeightedAutomaton X D) (x : X) (a : D) :
    𝒟.transitionMap [x] a = 𝒟.step a x :=
  𝒟.evalFrom_singleton a x

theorem transitionMap_append (𝒟 : CrispDetWeightedAutomaton X D) (u v : List X) (a : D) :
    𝒟.transitionMap (u ++ v) a = 𝒟.transitionMap v (𝒟.transitionMap u a) :=
  𝒟.evalFrom_append a u v

/-- The behavior `⟦𝒟⟧(u) = θ(Δ*(d_0, u))` of a crisp-deterministic weighted automaton
(`eq:behD`). -/
def behavior (𝒟 : CrispDetWeightedAutomaton X D) : WordFunction X :=
  fun u ↦ 𝒟.output (𝒟.eval u)

/-- Evaluation formula for the behavior of a crisp-deterministic weighted automaton. -/
theorem behavior_apply (𝒟 : CrispDetWeightedAutomaton X D) (u : List X) :
    𝒟.behavior u = 𝒟.output (𝒟.eval u) := by
  rfl

@[simp]
theorem behavior_nil (𝒟 : CrispDetWeightedAutomaton X D) :
    𝒟.behavior [] = 𝒟.output 𝒟.start := by
  simp [behavior]

/-- Viewing a finite crisp-deterministic weighted automaton as a weighted finite automaton whose
initial vector is the indicator of `d_0` and whose transition matrices are `{0, 1}`-valued
row-stochastic transition matrices (`main.tex:227`). -/
noncomputable def toWeightedFiniteAutomaton (𝒟 : CrispDetWeightedAutomaton X D) :
    WeightedFiniteAutomaton X D where
  lam a := by classical exact if a = 𝒟.start then 1 else 0
  mu x a b := by classical exact if b = 𝒟.step a x then 1 else 0
  gam := 𝒟.output

theorem toWeightedFiniteAutomaton_stateVec [Fintype D] (𝒟 : CrispDetWeightedAutomaton X D)
    (u : List X) :
    𝒟.toWeightedFiniteAutomaton.stateVec u =
      fun b ↦ by classical exact if b = 𝒟.eval u then 1 else 0 := by
  classical
  induction u using List.reverseRecOn with
  | nil =>
    ext b
    simp [toWeightedFiniteAutomaton]
  | append_singleton u x ih =>
    ext b
    rw [WeightedFiniteAutomaton.stateVec_append_singleton, ih, Matrix.vecMul]
    simp only [dotProduct, toWeightedFiniteAutomaton, TauCeti.DFAO.eval_append_singleton]
    rw [Finset.sum_eq_single (𝒟.eval u)]
    · simp
    · intro a _ ha
      simp [ha]
    · intro h
      exact (h (Finset.mem_univ _)).elim

/-- Embedding a finite crisp-deterministic weighted automaton as a weighted finite automaton
preserves its behavior (`main.tex:227`). -/
theorem toWeightedFiniteAutomaton_behavior [Fintype D] (𝒟 : CrispDetWeightedAutomaton X D) :
    𝒟.toWeightedFiniteAutomaton.behavior = 𝒟.behavior := by
  classical
  funext u
  rw [WeightedFiniteAutomaton.behavior_eq_stateVec_dotProduct,
    toWeightedFiniteAutomaton_stateVec]
  simp [dotProduct, toWeightedFiniteAutomaton, behavior]

end CrispDetWeightedAutomaton

/-! ### Section 3.3: Weighted automata over a vector space -/

/-- A weighted automaton over a real vector space `V` with alphabet `X` (`main.tex:244`).
It consists of a subset `states ⊆ V` together with a deterministic transition system with initial
state in `states` and real terminal weights (`TauCeti.DFAO X states ℝ`). In particular `states` is
automatically nonempty (inhabited by `toDFAO.start`). -/
structure VectorSpaceAutomaton (X V : Type*) where
  /-- The set `S ⊆ V` of vector states. -/
  states : Set V
  /-- The deterministic transition system `(σ, δ, Θ)` on `S`. -/
  toDFAO : TauCeti.DFAO X states ℝ

namespace VectorSpaceAutomaton

variable {X V : Type*}

/-- The initial vector state `σ ∈ S`. -/
def init (𝒜 : VectorSpaceAutomaton X V) : 𝒜.states :=
  𝒜.toDFAO.start

/-- The deterministic transition function `δ : S × X → S`. -/
def step (𝒜 : VectorSpaceAutomaton X V) (α : 𝒜.states) (x : X) : 𝒜.states :=
  𝒜.toDFAO.step α x

/-- The terminal weights function `Θ : S → ℝ`. -/
def output (𝒜 : VectorSpaceAutomaton X V) (α : 𝒜.states) : ℝ :=
  𝒜.toDFAO.output α

/-- The extended transition function `δ* : S × X* → S` (`main.tex:246`). -/
def evalFrom (𝒜 : VectorSpaceAutomaton X V) (α : 𝒜.states) (u : List X) : 𝒜.states :=
  𝒜.toDFAO.evalFrom α u

/-- The state `σ_u = δ*(σ, u) ∈ S` reached after reading `u` (`main.tex:251`). -/
def eval (𝒜 : VectorSpaceAutomaton X V) (u : List X) : 𝒜.states :=
  𝒜.toDFAO.eval u

/-- The transition map `δ_u : S → S` induced by `u` (`main.tex:247`). -/
def transitionMap (𝒜 : VectorSpaceAutomaton X V) (u : List X) : 𝒜.states → 𝒜.states :=
  fun α ↦ 𝒜.evalFrom α u

/-- Initial state equals `toDFAO.start`. -/
theorem init_eq (𝒜 : VectorSpaceAutomaton X V) : 𝒜.init = 𝒜.toDFAO.start := by
  rfl

/-- Transition equals `toDFAO.step`. -/
theorem step_eq (𝒜 : VectorSpaceAutomaton X V) (α : 𝒜.states) (x : X) :
    𝒜.step α x = 𝒜.toDFAO.step α x := by
  rfl

/-- Output equals `toDFAO.output`. -/
theorem output_eq (𝒜 : VectorSpaceAutomaton X V) (α : 𝒜.states) :
    𝒜.output α = 𝒜.toDFAO.output α := by
  rfl

/-- Extended transition equals `toDFAO.evalFrom`. -/
theorem evalFrom_eq (𝒜 : VectorSpaceAutomaton X V) (α : 𝒜.states) (u : List X) :
    𝒜.evalFrom α u = 𝒜.toDFAO.evalFrom α u := by
  rfl

/-- Reached state equals `toDFAO.eval`. -/
theorem eval_eq (𝒜 : VectorSpaceAutomaton X V) (u : List X) :
    𝒜.eval u = 𝒜.toDFAO.eval u := by
  rfl

theorem states_nonempty (𝒜 : VectorSpaceAutomaton X V) : 𝒜.states.Nonempty :=
  ⟨𝒜.init.1, 𝒜.init.2⟩

@[simp]
theorem evalFrom_nil (𝒜 : VectorSpaceAutomaton X V) (α : 𝒜.states) :
    𝒜.evalFrom α [] = α :=
  𝒜.toDFAO.evalFrom_nil α

@[simp]
theorem evalFrom_cons (𝒜 : VectorSpaceAutomaton X V) (α : 𝒜.states) (x : X) (u : List X) :
    𝒜.evalFrom α (x :: u) = 𝒜.evalFrom (𝒜.step α x) u :=
  𝒜.toDFAO.evalFrom_cons α x u

@[simp]
theorem evalFrom_append (𝒜 : VectorSpaceAutomaton X V) (α : 𝒜.states) (u v : List X) :
    𝒜.evalFrom α (u ++ v) = 𝒜.evalFrom (𝒜.evalFrom α u) v :=
  𝒜.toDFAO.evalFrom_append α u v

theorem evalFrom_append_singleton (𝒜 : VectorSpaceAutomaton X V) (α : 𝒜.states)
    (u : List X) (x : X) :
    𝒜.evalFrom α (u ++ [x]) = 𝒜.step (𝒜.evalFrom α u) x :=
  𝒜.toDFAO.evalFrom_append_singleton α u x

@[simp]
theorem eval_nil (𝒜 : VectorSpaceAutomaton X V) : 𝒜.eval [] = 𝒜.init :=
  𝒜.toDFAO.eval_nil

@[simp]
theorem eval_append (𝒜 : VectorSpaceAutomaton X V) (u v : List X) :
    𝒜.eval (u ++ v) = 𝒜.evalFrom (𝒜.eval u) v :=
  𝒜.toDFAO.eval_append u v

theorem eval_append_singleton (𝒜 : VectorSpaceAutomaton X V) (u : List X) (x : X) :
    𝒜.eval (u ++ [x]) = 𝒜.step (𝒜.eval u) x :=
  𝒜.toDFAO.eval_append_singleton u x

theorem transitionMap_append (𝒜 : VectorSpaceAutomaton X V) (u v : List X) (α : 𝒜.states) :
    𝒜.transitionMap (u ++ v) α = 𝒜.transitionMap v (𝒜.transitionMap u α) :=
  𝒜.evalFrom_append α u v

/-- The set `S' = {σ_u | u ∈ X*} ⊆ S` of reachable vector states (`main.tex:309`, `567`). -/
def reachableStates (𝒜 : VectorSpaceAutomaton X V) : Set V :=
  Set.range fun u ↦ (𝒜.eval u : V)

theorem reachableStates_subset_states (𝒜 : VectorSpaceAutomaton X V) :
    𝒜.reachableStates ⊆ 𝒜.states := by
  rintro _ ⟨u, rfl⟩
  exact (𝒜.eval u).2

/-- The behavior `⟦𝒜⟧(u) = Θ(δ*(σ, u))` computed by a weighted automaton over a vector space
(`eq:behAvs`). -/
def behavior (𝒜 : VectorSpaceAutomaton X V) : WordFunction X :=
  fun u ↦ 𝒜.output (𝒜.eval u)

/-- Evaluation formula for the behavior of a weighted automaton over a vector space. -/
theorem behavior_apply (𝒜 : VectorSpaceAutomaton X V) (u : List X) :
    𝒜.behavior u = 𝒜.output (𝒜.eval u) := by
  rfl

@[simp]
theorem behavior_nil (𝒜 : VectorSpaceAutomaton X V) :
    𝒜.behavior [] = 𝒜.output 𝒜.init := by
  simp [behavior]

/-- The generated function `⟦𝒜⟧_g(u) = ‖δ*(σ, u)‖` when `V` carries a norm (`eq:genAvs`). -/
def generated [Norm V] (𝒜 : VectorSpaceAutomaton X V) : WordFunction X :=
  fun u ↦ ‖(𝒜.eval u : V)‖

/-- Evaluation formula for the generated function of a weighted automaton over a normed space. -/
theorem generated_apply [Norm V] (𝒜 : VectorSpaceAutomaton X V) (u : List X) :
    𝒜.generated u = ‖(𝒜.eval u : V)‖ := by
  rfl

/-- Extended supremum norm `‖g‖_∞ = sup_{t ∈ T} |g(t)| ∈ [0, ∞]` on an arbitrary real function
space `T → ℝ`, avoiding finite-supremum junk values on unbounded functions (`main.tex:263`). -/
noncomputable def supENorm {T : Type*} (g : T → ℝ) : ℝ≥0∞ :=
  ⨆ t : T, ENNReal.ofReal |g t|

/-- Evaluation formula for `supENorm`. -/
theorem supENorm_apply {T : Type*} (g : T → ℝ) :
    supENorm g = ⨆ t : T, ENNReal.ofReal |g t| := by
  rfl

/-- The extended-norm generated function `⟦𝒜⟧_g(u) = sup_{t ∈ T} |σ_u(t)| ∈ [0, ∞]` for a
weighted automaton over a real function space `T → ℝ` (`eq:genAvs`, `main.tex:261-265`). -/
noncomputable def generatedENorm {T : Type*} (𝒜 : VectorSpaceAutomaton X (T → ℝ)) (u : List X) :
    ℝ≥0∞ :=
  supENorm (𝒜.eval u : T → ℝ)

/-- Evaluation formula for `generatedENorm`. -/
theorem generatedENorm_apply {T : Type*} (𝒜 : VectorSpaceAutomaton X (T → ℝ)) (u : List X) :
    𝒜.generatedENorm u = supENorm (𝒜.eval u : T → ℝ) := by
  rfl

/-- A weighted automaton `𝒜 = (S, σ, {δ_x}, Θ)` over a real vector space `V` is *linear* if every
transition `δ_x : S → S` is the restriction of a linear operator `δ'_x : span(S) → span(S)` and
`Θ : S → ℝ` is the restriction of a linear functional `Θ' : span(S) → ℝ` (`eq:lin.waovs`,
`main.tex:312-317`). -/
def IsLinear [AddCommGroup V] [Module ℝ V] (𝒜 : VectorSpaceAutomaton X V) : Prop :=
  (∀ x : X, ∃ L : Submodule.span ℝ 𝒜.states →ₗ[ℝ] Submodule.span ℝ 𝒜.states,
      ∀ α : 𝒜.states, (L ⟨α.1, Submodule.subset_span α.2⟩ : V) = (𝒜.step α x : V)) ∧
  (∃ Θ' : Submodule.span ℝ 𝒜.states →ₗ[ℝ] ℝ,
      ∀ α : 𝒜.states, Θ' ⟨α.1, Submodule.subset_span α.2⟩ = 𝒜.output α)

/-- Characterization of linearity of a weighted automaton over a vector space. -/
theorem isLinear_iff [AddCommGroup V] [Module ℝ V] (𝒜 : VectorSpaceAutomaton X V) :
    𝒜.IsLinear ↔
      (∀ x : X, ∃ L : Submodule.span ℝ 𝒜.states →ₗ[ℝ] Submodule.span ℝ 𝒜.states,
        ∀ α : 𝒜.states, (L ⟨α.1, Submodule.subset_span α.2⟩ : V) = (𝒜.step α x : V)) ∧
      (∃ Θ' : Submodule.span ℝ 𝒜.states →ₗ[ℝ] ℝ,
        ∀ α : 𝒜.states, Θ' ⟨α.1, Submodule.subset_span α.2⟩ = 𝒜.output α) :=
  Iff.rfl

/-- A weighted automaton `𝒜` over a vector space computing `f` is *minimal* if its state set has
cardinality at most that of every weighted automaton over any real vector space (in the same
universe `v`) computing `f` (`main.tex:244`, `543`). -/
def IsMinimal.{u, v} {X : Type u} {V : Type v} (𝒜 : VectorSpaceAutomaton X V)
    (f : WordFunction X) : Prop :=
  𝒜.behavior = f ∧
  ∀ (W : Type v) [AddCommGroup W] [Module ℝ W] (ℬ : VectorSpaceAutomaton X W),
    ℬ.behavior = f → Cardinal.mk 𝒜.states ≤ Cardinal.mk ℬ.states

/-- Characterization of minimality of a weighted automaton over a vector space. -/
theorem isMinimal_iff.{u, v} {X : Type u} {V : Type v} (𝒜 : VectorSpaceAutomaton X V)
    (f : WordFunction X) :
    𝒜.IsMinimal f ↔
      𝒜.behavior = f ∧
      ∀ (W : Type v) [AddCommGroup W] [Module ℝ W] (ℬ : VectorSpaceAutomaton X W),
        ℬ.behavior = f → Cardinal.mk 𝒜.states ≤ Cardinal.mk ℬ.states :=
  Iff.rfl

end VectorSpaceAutomaton

/-! ### Section 4: Language equivalence and complete language equivalence -/

/-- Two word functions being equal, used to express language equivalence between automata of any
of the three models (`main.tex:270`). -/
def IsLanguageEquivalent {X : Type*} (f g : WordFunction X) : Prop :=
  f = g

/-- Characterization of language equivalence. -/
theorem isLanguageEquivalent_iff {X : Type*} (f g : WordFunction X) :
    IsLanguageEquivalent f g ↔ f = g :=
  Iff.rfl

/-- Complete language equivalence: equality of both computed behaviors and generated functions
(`main.tex:270`). -/
def IsCompletelyLanguageEquivalent {X : Type*}
    (f₁ g₁ f₂ g₂ : WordFunction X) : Prop :=
  f₁ = f₂ ∧ g₁ = g₂

/-- Characterization of complete language equivalence. -/
theorem isCompletelyLanguageEquivalent_iff {X : Type*}
    (f₁ g₁ f₂ g₂ : WordFunction X) :
    IsCompletelyLanguageEquivalent f₁ g₁ f₂ g₂ ↔ f₁ = f₂ ∧ g₁ = g₂ :=
  Iff.rfl

end Papers.arxiv_2309_02751
