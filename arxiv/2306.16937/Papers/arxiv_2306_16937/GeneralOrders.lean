module

/- Source paper attribution (adapted work):
   Adapted from: Anas Mifrani, "A Counterexample and a Corrective to the Vector Extension of the
   Bellman Equations of a Markov Decision Process", arXiv:2306.16937 (2023-06-29),
   https://arxiv.org/abs/2306.16937. Copyright © 2023 Anas Mifrani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2306_16937.Sufficiency

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# General Ordering Relations `(C1)` and `(C2)` Under Deterministic Dynamics

This module formalizes Section 7 (Conclusion) of Mifrani (arXiv:2306.16937), extending the validity
of White's equations under deterministic dynamics (`M.IsDeterministic`) from the componentwise order
to general binary relations `R : (Fin m → ℝ) → (Fin m → ℝ) → Prop`:

- **Relation-parametric White equations (`relWhiteSet`, `relWhitePreSet`, `IsRelWhiteSolution`,
  `HasRelPropertyP`)**: defines the generalized Bellman operator `Order.relMaximalElements R` and
  proves that `M.IsDeterministic` implies `M.HasRelPropertyP R` for every relation `R`.
- **General sufficiency (`relWhiteSet_eq_relMaximalElements_of_hasRelPropertyP`)**: under
  transitivity, translation monotonicity, nonnegative scaling monotonicity, kernel existence on
  `M.markovReturnSet t s`, and `M.HasRelPropertyP R`, `M.relWhiteSet R t s` equals
  `Order.relMaximalElements R (M.markovReturnSet t s)`.
- **Chain-upper-bounded partial orders `(C2)`**: proves validity under `M.IsDeterministic` and
  conditions `(C2)` using Zorn's lemma (`Order.exists_mem_maximalElements_of_chain_bddAbove`).
- **Topological compact-kernel orders `(C1)` (repaired and literal disproof)**: proves validity
  under `M.IsDeterministic` and conditions `(C1)` augmented with antisymmetry (noting that
  reflexivity follows automatically from translation and nonnegative-scaling monotonicity whenever
  `R` is nonempty, and treating empty `R` directly); constructs `c1CounterexampleMDP` and preorder
  `c1CounterexampleRel` (`x 0 ≤ y 0`) satisfying determinism and all four literal clauses of `(C1)`
  while falsifying `relWhiteSet R 0 0 = Order.relMaximalElements R (markovReturnSet 0 0)`.

## Main declarations

- `ProbabilityTheory.VectorMDP.relWhiteSet`, `ProbabilityTheory.VectorMDP.relWhitePreSet`,
  `ProbabilityTheory.VectorMDP.IsRelWhiteSolution`,
  `ProbabilityTheory.VectorMDP.HasRelPropertyP`.
- `ProbabilityTheory.VectorMDP.IsDeterministic.hasRelPropertyP`,
  `ProbabilityTheory.VectorMDP.relWhiteSet_eq_relMaximalElements_of_hasRelPropertyP`.
- `ProbabilityTheory.VectorMDP.IsDeterministic.relWhiteSet_eq_relMaximalElements_of_c2`,
  `ProbabilityTheory.VectorMDP.IsDeterministic.isRelWhiteSolution_of_c2`.
- `ProbabilityTheory.VectorMDP.IsDeterministic.relWhiteSet_eq_relMaximalElements_of_c1_repaired`,
  `ProbabilityTheory.VectorMDP.IsDeterministic.isRelWhiteSolution_of_c1_repaired`.
- `ProbabilityTheory.VectorMDP.c1CounterexampleRel`,
  `ProbabilityTheory.VectorMDP.c1CounterexampleMDP`,
  `ProbabilityTheory.VectorMDP.c1CounterexampleMDP_isDeterministic`,
  `ProbabilityTheory.VectorMDP.c1_literal_conditions_hold`,
  `ProbabilityTheory.VectorMDP.c1_literal_counterexample`.

## Source correspondence

- `main.tex` (Section 7):
  - Relation-parametric White equations & Property `(P)`: `VectorMDP.relWhiteSet`,
    `VectorMDP.relWhitePreSet`, `VectorMDP.IsRelWhiteSolution`, `VectorMDP.HasRelPropertyP`,
    `VectorMDP.IsDeterministic.hasRelPropertyP`,
    `VectorMDP.relWhiteSet_eq_relMaximalElements_of_hasRelPropertyP`.
  - Condition `(C2)`: `VectorMDP.IsDeterministic.relWhiteSet_eq_relMaximalElements_of_c2`,
    `VectorMDP.IsDeterministic.isRelWhiteSolution_of_c2`.
  - Condition `(C1)` (repaired and literal disproof):
    `VectorMDP.IsDeterministic.relWhiteSet_eq_relMaximalElements_of_c1_repaired`,
    `VectorMDP.IsDeterministic.isRelWhiteSolution_of_c1_repaired`,
    `VectorMDP.c1CounterexampleRel`, `VectorMDP.c1CounterexampleMDP`,
    `VectorMDP.c1CounterexampleMDP_isDeterministic`,
    `VectorMDP.c1_literal_conditions_hold`, `VectorMDP.c1_literal_counterexample`.

## Formalization Notes

- Section 7 condition `(C1)` (`main.tex` lines 447–452) requires only that the relation be
  transitive (omitting antisymmetry and reflexivity), citing White (1977) under the same incomplete
  axioms as Theorem 2. Under `(C1)` conditions (3)–(4), any nonempty relation is automatically
  reflexive, while dropping antisymmetry breaks the equality `U_t(s) = e_R(V_t(s))`, as witnessed
  by `c1CounterexampleMDP` and `c1CounterexampleRel` (`c1_literal_counterexample`). Adding
  antisymmetry suffices (`relWhiteSet_eq_relMaximalElements_of_c1_repaired`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology

namespace ProbabilityTheory

namespace VectorMDP

section RelWhiteSystem

variable {S A : Type*} {m N : ℕ} [Fintype S] [TopologicalSpace A]
variable (M : VectorMDP S A m N)

/-- Auxiliary backward solver for relation-parametric White equations in remaining steps `r`. -/
def relWhiteSetAux (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop) : ℕ → ℕ → S → Set (Fin m → ℝ)
  | 0, _, s => {M.terminalReward s}
  | r + 1, t, s =>
    if ht : t < N - 1 then
      Order.relMaximalElements R (M.whiteBellmanSet (relWhiteSetAux R r (t + 1)) ⟨t, ht⟩ s)
    else {M.terminalReward s}

/-- Canonical solution `U_t(s)` to White's equations for a binary relation `R`. -/
def relWhiteSet (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop) (t : Fin N) (s : S) : Set (Fin m → ℝ) :=
  M.relWhiteSetAux R (N - 1 - t.val) t.val s

/-- Definitional unfolding of `VectorMDP.relWhiteSet`. -/
lemma relWhiteSet_def (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop) (t : Fin N) (s : S) :
    M.relWhiteSet R t s = M.relWhiteSetAux R (N - 1 - t.val) t.val s := rfl

/-- Relation-parametric pre-Pareto backup set `F_t(s)`. -/
def relWhitePreSet (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop) (t : Fin (N - 1)) (s : S) :
    Set (Fin m → ℝ) :=
  M.whiteBellmanSet (M.relWhiteSet R (M.succEpoch t)) t s

/-- Definitional unfolding of `VectorMDP.relWhitePreSet`. -/
lemma relWhitePreSet_def (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop) (t : Fin (N - 1)) (s : S) :
    M.relWhitePreSet R t s = M.whiteBellmanSet (M.relWhiteSet R (M.succEpoch t)) t s := rfl

/-- Membership characterization for `VectorMDP.relWhitePreSet`. -/
@[simp, grind =]
lemma mem_relWhitePreSet_iff {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop} {t : Fin (N - 1)} {s : S}
    {w : Fin m → ℝ} :
    w ∈ M.relWhitePreSet R t s ↔ ∃ (a : M.availAction s) (v : S → Fin m → ℝ),
      (∀ j, v j ∈ M.relWhiteSet R (M.succEpoch t) j) ∧
        w = M.reward t s a.1 + ∑ j : S, M.transition t s a.1 j • v j := Iff.rfl

/-- Terminal boundary equation for `VectorMDP.relWhiteSet`. -/
@[simp]
lemma relWhiteSet_lastEpoch (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop) (s : S) :
    M.relWhiteSet R M.lastEpoch s = {M.terminalReward s} := by
  simp [relWhiteSet, relWhiteSetAux]

/-- Backward recursion for `VectorMDP.relWhiteSet` at decision epoch `t`. -/
lemma relWhiteSet_epochCast (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop) (t : Fin (N - 1)) (s : S) :
    M.relWhiteSet R (M.epochCast t) s = Order.relMaximalElements R (M.relWhitePreSet R t s) := by
  have htr : N - 1 - t.val = (N - 1 - (t.val + 1)) + 1 := by have := t.isLt; omega
  change M.relWhiteSetAux R (N - 1 - t.val) t.val s = _
  rw [htr, relWhiteSetAux]
  simp only [t.isLt, ↓reduceDIte]
  rfl

/-- Every element of `M.relWhiteSet R` belongs to `M.relWhitePreSet R` at decision epochs. -/
lemma relWhiteSet_subset_relWhitePreSet (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop)
    (t : Fin (N - 1)) (s : S) :
    M.relWhiteSet R (M.epochCast t) s ⊆ M.relWhitePreSet R t s := by
  rw [relWhiteSet_epochCast]
  exact Order.relMaximalElements_subset R _

/-- Predicate asserting that `U` solves the relation-parametric White equations for `R`. -/
def IsRelWhiteSolution (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop)
    (U : (t : Fin N) → S → Set (Fin m → ℝ)) : Prop :=
  (∀ s, U M.lastEpoch s = {M.terminalReward s}) ∧
    ∀ (t : Fin (N - 1)) (s : S),
      U (M.epochCast t) s =
        Order.relMaximalElements R (M.whiteBellmanSet (U (M.succEpoch t)) t s)

/-- Definitional unfolding of `VectorMDP.IsRelWhiteSolution`. -/
theorem isRelWhiteSolution_def (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop)
    (U : (t : Fin N) → S → Set (Fin m → ℝ)) :
    M.IsRelWhiteSolution R U =
      ((∀ s, U M.lastEpoch s = {M.terminalReward s}) ∧
        ∀ (t : Fin (N - 1)) (s : S),
          U (M.epochCast t) s =
            Order.relMaximalElements R (M.whiteBellmanSet (U (M.succEpoch t)) t s)) := rfl

/-- Logical characterization of `VectorMDP.IsRelWhiteSolution`. -/
@[simp, grind =]
lemma isRelWhiteSolution_iff {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop}
    {U : (t : Fin N) → S → Set (Fin m → ℝ)} :
    M.IsRelWhiteSolution R U ↔
      (∀ s, U M.lastEpoch s = {M.terminalReward s}) ∧
        ∀ (t : Fin (N - 1)) (s : S),
          U (M.epochCast t) s =
            Order.relMaximalElements R (M.whiteBellmanSet (U (M.succEpoch t)) t s) := Iff.rfl

/-- `M.relWhiteSet R` solves the relation-parametric White equations for `R`. -/
theorem isRelWhiteSolution_relWhiteSet (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop) :
    M.IsRelWhiteSolution R (M.relWhiteSet R) :=
  ⟨M.relWhiteSet_lastEpoch R, M.relWhiteSet_epochCast R⟩

private lemma isRelWhiteSolution_eq_aux {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop}
    {U : (t : Fin N) → S → Set (Fin m → ℝ)} (hU : M.IsRelWhiteSolution R U) :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r →
      ∀ s, U ⟨t₀, ht₀⟩ s = M.relWhiteSet R ⟨t₀, ht₀⟩ s
  | 0, t₀, _, htr, s => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    exact (hU.1 s).trans (M.relWhiteSet_lastEpoch R s).symm
  | r + 1, t₀, ht₀, htr, s => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    change U (M.epochCast t') s = M.relWhiteSet R (M.epochCast t') s
    rw [hU.2 t' s, M.relWhiteSet_epochCast R t' s, M.relWhitePreSet_def]
    have hsucc : U (M.succEpoch t') = M.relWhiteSet R (M.succEpoch t') :=
      funext fun j ↦ isRelWhiteSolution_eq_aux hU r (t₀ + 1) (by omega) (by omega) j
    rw [hsucc]

/-- Uniqueness of solutions to the relation-parametric White equations. -/
theorem IsRelWhiteSolution.eq_relWhiteSet {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop}
    {U : (t : Fin N) → S → Set (Fin m → ℝ)} (hU : M.IsRelWhiteSolution R U) :
    U = M.relWhiteSet R :=
  funext fun t ↦ funext fun s ↦ M.isRelWhiteSolution_eq_aux hU (N - 1 - t.val) t.val t.isLt rfl s

/-- Relation-parametric Markovian backup feasibility predicate for a binary relation `R`. -/
def HasRelPropertyP (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop) : Prop :=
  ∀ (t : Fin (N - 1)) (s : S), M.relWhitePreSet R t s ⊆ M.markovReturnSet (M.epochCast t) s

/-- Definitional unfolding of `VectorMDP.HasRelPropertyP`. -/
theorem hasRelPropertyP_def (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop) :
    M.HasRelPropertyP R =
      ∀ (t : Fin (N - 1)) (s : S),
        M.relWhitePreSet R t s ⊆ M.markovReturnSet (M.epochCast t) s := rfl

/-- Logical characterization of `VectorMDP.HasRelPropertyP`. -/
@[simp, grind =]
lemma hasRelPropertyP_iff {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop} :
    M.HasRelPropertyP R ↔
      ∀ (t : Fin (N - 1)) (s : S),
        M.relWhitePreSet R t s ⊆ M.markovReturnSet (M.epochCast t) s := Iff.rfl

private lemma relWhiteSet_ge_eq_whiteSet_aux :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r → ∀ s : S,
      M.relWhiteSet (fun y x ↦ x ≤ y) ⟨t₀, ht₀⟩ s = M.whiteSet ⟨t₀, ht₀⟩ s
  | 0, t₀, ht₀, htr, s => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    have heq : (⟨N - 1, ht₀⟩ : Fin N) = M.lastEpoch := rfl
    rw [heq, M.relWhiteSet_lastEpoch, M.whiteSet_lastEpoch]
  | r + 1, t₀, ht₀, htr, s => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    have heq : (⟨t₀, ht₀⟩ : Fin N) = M.epochCast t' := rfl
    have hIH : ∀ j : S,
        M.relWhiteSet (fun y x ↦ x ≤ y) (M.succEpoch t') j = M.whiteSet (M.succEpoch t') j :=
      fun j ↦ relWhiteSet_ge_eq_whiteSet_aux r (t₀ + 1) (by omega) (by omega) j
    have hpre : M.relWhitePreSet (fun y x ↦ x ≤ y) t' s = M.whitePreSet t' s := by
      ext w
      rw [M.mem_relWhitePreSet_iff, M.mem_whitePreSet_iff]
      simp_rw [hIH]
    rw [heq, M.relWhiteSet_epochCast, M.whiteSet_epochCast, hpre,
      Order.relMaximalElements_ge_eq_maximalElements]

/-- When `R y x` is `x ≤ y`, `M.relWhiteSet R` reduces to `M.whiteSet`. -/
theorem relWhiteSet_ge_eq_whiteSet (t : Fin N) (s : S) :
    M.relWhiteSet (fun y x ↦ x ≤ y) t s = M.whiteSet t s :=
  M.relWhiteSet_ge_eq_whiteSet_aux (N - 1 - t.val) t.val t.isLt rfl s

end RelWhiteSystem

section GeneralSufficiencyAndCriteria

variable {S A : Type*} {m N : ℕ} [Fintype S] [TopologicalSpace A]
variable {M : VectorMDP S A m N}

private lemma relWhitePreSet_subset_markovReturnSet_of_succ_eq_lastEpoch
    (M : VectorMDP S A m N) (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop)
    {t : Fin (N - 1)} (ht : M.succEpoch t = M.lastEpoch) (s : S) :
    M.relWhitePreSet R t s ⊆ M.markovReturnSet (M.epochCast t) s := by
  intro w hw
  obtain ⟨a, v, hv, rfl⟩ := M.mem_relWhitePreSet_iff.mp hw
  let π₀ : M.MarkovPolicy := fun _ j ↦ Classical.arbitrary (M.availAction j)
  let π : M.MarkovPolicy := M.replaceActionAt π₀ t s a
  refine M.mem_markovReturnSet_iff.mpr ⟨π, ?_⟩
  rw [M.markovExpectedReward_step π t s,
    show π t s = a from M.replaceActionAt_self π₀ t s a]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvj : v j = M.terminalReward j := by
    have hmem := hv j
    rw [ht, M.relWhiteSet_lastEpoch R j, Set.mem_singleton_iff] at hmem
    exact hmem
  rw [hvj, ht, M.markovExpectedReward_lastEpoch π j]

private lemma hasRelPropertyP_of_isDeterministic_aux (M : VectorMDP S A m N)
    (hdet : M.IsDeterministic) (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop) :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N - 1), N - 2 - t₀ = r → ∀ s : S,
      M.relWhitePreSet R ⟨t₀, ht₀⟩ s ⊆ M.markovReturnSet (M.epochCast ⟨t₀, ht₀⟩) s
  | 0, t₀, ht₀, htr, s => by
    have htlast : M.succEpoch ⟨t₀, ht₀⟩ = M.lastEpoch := by
      apply Fin.ext
      change t₀ + 1 = N - 1
      omega
    exact relWhitePreSet_subset_markovReturnSet_of_succ_eq_lastEpoch M R htlast s
  | r + 1, t₀, ht₀, htr, s => by
    have ht1 : t₀ + 1 < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht₀⟩
    let t1 : Fin (N - 1) := ⟨t₀ + 1, ht1⟩
    have hsucc : M.succEpoch t' = M.epochCast t1 := rfl
    intro f hf
    obtain ⟨a, v, hv, rfl⟩ := M.mem_relWhitePreSet_iff.mp hf
    obtain ⟨sPlus, hsPlus⟩ := hdet t' s a
    have hsum_v : ∑ j : S, M.transition t' s a.1 j • v j = v sPlus := by
      rw [Finset.sum_eq_single sPlus]
      · rw [hsPlus, one_smul]
      · intro j _ hne
        rw [M.transition_eq_zero_of_eq_one hsPlus hne, zero_smul]
      · intro hnot
        exact absurd (Finset.mem_univ sPlus) hnot
    have hv_pre : v sPlus ∈ M.relWhitePreSet R t1 sPlus := by
      have hv_white := hv sPlus
      rw [hsucc] at hv_white
      exact M.relWhiteSet_subset_relWhitePreSet R t1 sPlus hv_white
    have hv_ret : v sPlus ∈ M.markovReturnSet (M.epochCast t1) sPlus :=
      hasRelPropertyP_of_isDeterministic_aux M hdet R r (t₀ + 1) ht1 (by omega) sPlus hv_pre
    obtain ⟨π₁, hπ₁⟩ := M.mem_markovReturnSet_iff.mp hv_ret
    let π : M.MarkovPolicy := M.replaceActionAt π₁ t' s a
    refine M.mem_markovReturnSet_iff.mpr ⟨π, ?_⟩
    rw [M.markovExpectedReward_step π t' s,
      show π t' s = a from M.replaceActionAt_self π₁ t' s a, hsum_v]
    congr 1
    rw [Finset.sum_eq_single sPlus]
    · rw [hsPlus, one_smul, hsucc]
      have htail :
          M.markovExpectedReward π (M.epochCast t1) sPlus =
            M.markovExpectedReward π₁ (M.epochCast t1) sPlus :=
        M.markovExpectedReward_congr_tail (M.epochCast t1) sPlus fun k hk j ↦
          M.replaceActionAt_of_gt π₁ t' s a hk j
      exact htail.trans hπ₁
    · intro j _ hne
      rw [M.transition_eq_zero_of_eq_one hsPlus hne, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ sPlus) hnot

/-- Deterministic transition dynamics (`M.IsDeterministic`) imply relation-parametric backup
feasibility `M.HasRelPropertyP R` for every binary relation `R`. -/
theorem IsDeterministic.hasRelPropertyP (hdet : M.IsDeterministic)
    (R : (Fin m → ℝ) → (Fin m → ℝ) → Prop) : M.HasRelPropertyP R := by
  rw [M.hasRelPropertyP_iff]
  intro t s
  exact hasRelPropertyP_of_isDeterministic_aux M hdet R (N - 2 - t.val) t.val t.isLt rfl s

private lemma rel_sum_le_sum {ι : Type*} {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z) (hadd : ∀ x y z, R x y → R (x + z) (y + z))
    {s : Finset ι} (hs : s.Nonempty) {f g : ι → Fin m → ℝ} (hfg : ∀ i ∈ s, R (f i) (g i)) :
    R (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hfg a (Finset.mem_singleton_self a)
  | cons a s has hne ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have ha : R (f a) (g a) := hfg a (Finset.mem_cons_self a s)
    have hs' : R (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
      ih fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi)
    have h1 : R (f a + ∑ i ∈ s, f i) (f a + ∑ i ∈ s, g i) := by
      simpa [add_comm] using hadd _ _ (f a) hs'
    have h2 : R (f a + ∑ i ∈ s, g i) (g a + ∑ i ∈ s, g i) :=
      hadd _ _ (∑ i ∈ s, g i) ha
    exact htrans _ _ _ h1 h2

private lemma rel_sum_smul_le_sum_smul {ι : Type*} {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z) (hadd : ∀ x y z, R x y → R (x + z) (y + z))
    (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x y, R x y → R (a • x) (a • y))
    {s : Finset ι} (hs : s.Nonempty) {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    {x y : ι → Fin m → ℝ} (hxy : ∀ i ∈ s, R (x i) (y i)) :
    R (∑ i ∈ s, p i • x i) (∑ i ∈ s, p i • y i) :=
  rel_sum_le_sum htrans hadd hs fun i hi ↦ hsmul (p i) (hp i hi) (x i) (y i) (hxy i hi)

private lemma relWhiteSet_eq_relMaximalElements_aux (M : VectorMDP S A m N)
    {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hadd : ∀ x y z, R x y → R (x + z) (y + z))
    (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x y, R x y → R (a • x) (a • y))
    (hkernel : ∀ (t : Fin N) (s : S) (u : Fin m → ℝ),
      u ∈ M.markovReturnSet t s →
        ∃ v ∈ Order.relMaximalElements R (M.markovReturnSet t s), R v u)
    (hP : M.HasRelPropertyP R) :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r → ∀ s : S,
      M.relWhiteSet R ⟨t₀, ht₀⟩ s = Order.relMaximalElements R (M.markovReturnSet ⟨t₀, ht₀⟩ s)
  | 0, t₀, ht₀, htr, s => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    have heq : (⟨N - 1, ht₀⟩ : Fin N) = M.lastEpoch := rfl
    have hlast : M.markovReturnSet M.lastEpoch s = {M.terminalReward s} := by
      ext v
      rw [M.mem_markovReturnSet_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨π, rfl⟩
        exact M.markovExpectedReward_lastEpoch π s
      · rintro rfl
        let π₀ : M.MarkovPolicy := fun _ j ↦ Classical.arbitrary (M.availAction j)
        exact ⟨π₀, M.markovExpectedReward_lastEpoch π₀ s⟩
    rw [heq, M.relWhiteSet_lastEpoch R s, hlast, Order.relMaximalElements_singleton]
  | r + 1, t₀, ht₀, htr, s => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    have heq : (⟨t₀, ht₀⟩ : Fin N) = M.epochCast t' := rfl
    have hIH : ∀ j : S, M.relWhiteSet R (M.succEpoch t') j =
        Order.relMaximalElements R (M.markovReturnSet (M.succEpoch t') j) :=
      fun j ↦ relWhiteSet_eq_relMaximalElements_aux M htrans hadd hsmul hkernel hP r (t₀ + 1)
        (by omega) (by omega) j
    have hP_t : M.relWhitePreSet R t' s ⊆ M.markovReturnSet (M.epochCast t') s :=
      M.hasRelPropertyP_iff.mp hP t' s
    have hsub₁ : Order.relMaximalElements R (M.markovReturnSet (M.epochCast t') s) ⊆
        M.relWhiteSet R (M.epochCast t') s := by
      intro v hv
      obtain ⟨hvV, hvMax⟩ := Order.mem_relMaximalElements_iff.mp hv
      obtain ⟨π, rfl⟩ := M.mem_markovReturnSet_iff.mp hvV
      have hdom : ∀ j : S, ∃ wj ∈ Order.relMaximalElements R
          (M.markovReturnSet (M.succEpoch t') j),
          R wj (M.markovExpectedReward π (M.succEpoch t') j) :=
        fun j ↦ hkernel (M.succEpoch t') j _ ⟨π, rfl⟩
      choose w hw_mem hw_le using hdom
      let wTot : Fin m → ℝ :=
        M.reward t' s (π t' s).1 + ∑ j : S, M.transition t' s (π t' s).1 j • w j
      have hw_white : ∀ j : S, w j ∈ M.relWhiteSet R (M.succEpoch t') j := fun j ↦ by
        rw [hIH j]; exact hw_mem j
      have hwTot_pre : wTot ∈ M.relWhitePreSet R t' s :=
        M.mem_relWhitePreSet_iff.mpr ⟨π t' s, w, hw_white, rfl⟩
      have hS_ne : (Finset.univ : Finset S).Nonempty := by
        obtain ⟨s₀⟩ := M.state_nonempty
        exact ⟨s₀, Finset.mem_univ s₀⟩
      have hadd' : ∀ z x y : Fin m → ℝ, R x y → R (z + x) (z + y) := fun z x y h ↦ by
        simpa [add_comm] using hadd x y z h
      have hle : R wTot (M.markovExpectedReward π (M.epochCast t') s) := by
        rw [M.markovExpectedReward_step π t' s]
        exact hadd' (M.reward t' s (π t' s).1) _ _
          (rel_sum_smul_le_sum_smul htrans hadd hsmul hS_ne
            (fun j _ ↦ M.transition_nonneg t' s (π t' s).1 j (π t' s).2) fun j _ ↦ hw_le j)
      have hwTot_eq : wTot = M.markovExpectedReward π (M.epochCast t') s :=
        hvMax wTot (hP_t hwTot_pre) hle
      have hv_pre : M.markovExpectedReward π (M.epochCast t') s ∈ M.relWhitePreSet R t' s := by
        rw [← hwTot_eq]; exact hwTot_pre
      rw [M.relWhiteSet_epochCast R t' s, Order.mem_relMaximalElements_iff]
      exact ⟨hv_pre, fun y hy hle_y ↦ hvMax y (hP_t hy) hle_y⟩
    have hsub₂ : M.relWhiteSet R (M.epochCast t') s ⊆
        Order.relMaximalElements R (M.markovReturnSet (M.epochCast t') s) := by
      intro u hu
      rw [M.relWhiteSet_epochCast R t' s, Order.mem_relMaximalElements_iff] at hu
      rw [Order.mem_relMaximalElements_iff]
      refine ⟨hP_t hu.1, fun y hy hyu ↦ ?_⟩
      obtain ⟨v, hv_max, hvy⟩ := hkernel (M.epochCast t') s y hy
      have hv_pre : v ∈ M.relWhitePreSet R t' s :=
        M.relWhiteSet_subset_relWhitePreSet R t' s (hsub₁ hv_max)
      have hvu : v = u := hu.2 v hv_pre (htrans v y u hvy hyu)
      have hu_max : u ∈ Order.relMaximalElements R (M.markovReturnSet (M.epochCast t') s) := by
        rw [← hvu]; exact hv_max
      exact hu_max.2 y hy hyu
    rw [heq]
    exact Set.Subset.antisymm hsub₂ hsub₁

/-- General sufficiency criterion for an arbitrary binary relation `R`: under transitivity,
translation and nonnegative-scaling monotonicity, kernel domination on `markovReturnSet`, and
`M.HasRelPropertyP R`, `M.relWhiteSet R t s` equals
`Order.relMaximalElements R (M.markovReturnSet t s)`. -/
theorem relWhiteSet_eq_relMaximalElements_of_hasRelPropertyP (M : VectorMDP S A m N)
    {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hadd : ∀ x y z, R x y → R (x + z) (y + z))
    (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x y, R x y → R (a • x) (a • y))
    (hkernel : ∀ (t : Fin N) (s : S) (u : Fin m → ℝ),
      u ∈ M.markovReturnSet t s →
        ∃ v ∈ Order.relMaximalElements R (M.markovReturnSet t s), R v u)
    (hP : M.HasRelPropertyP R) (t : Fin N) (s : S) :
    M.relWhiteSet R t s = Order.relMaximalElements R (M.markovReturnSet t s) :=
  relWhiteSet_eq_relMaximalElements_aux M htrans hadd hsmul hkernel hP
    (N - 1 - t.val) t.val t.isLt rfl s

/-- Under deterministic dynamics, any partial order `R` whose nonempty chains in
`M.markovReturnSet t s` have upper bounds in `M.markovReturnSet t s` and that is monotone under
translation and nonnegative scaling satisfies
`M.relWhiteSet R t s = Order.relMaximalElements R (M.markovReturnSet t s)`. -/
theorem IsDeterministic.relWhiteSet_eq_relMaximalElements_of_c2 (hdet : M.IsDeterministic)
    {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hanti : ∀ x y, R x y → R y x → x = y)
    (hchain : ∀ (t : Fin N) (s : S) (c : Set (Fin m → ℝ)),
      c ⊆ M.markovReturnSet t s → c.Nonempty → IsChain (fun x y ↦ R y x) c →
        ∃ b ∈ M.markovReturnSet t s, ∀ z ∈ c, R b z)
    (hadd : ∀ x y z, R x y → R (x + z) (y + z))
    (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x y, R x y → R (a • x) (a • y))
    (t : Fin N) (s : S) :
    M.relWhiteSet R t s = Order.relMaximalElements R (M.markovReturnSet t s) := by
  let instPO : PartialOrder (Fin m → ℝ) :=
    { le := fun x y ↦ R y x
      lt := fun x y ↦ R y x ∧ ¬ R x y
      le_refl := hrefl
      le_trans := fun _ _ _ hab hbc ↦ htrans _ _ _ hbc hab
      le_antisymm := fun _ _ hab hba ↦ hanti _ _ hba hab
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
  have hkernel : ∀ (t' : Fin N) (s' : S) (u : Fin m → ℝ),
      u ∈ M.markovReturnSet t' s' →
        ∃ v ∈ Order.relMaximalElements R (M.markovReturnSet t' s'), R v u := fun t' s' u hu ↦
    @Order.exists_mem_maximalElements_of_chain_bddAbove (Fin m → ℝ) instPO
      (M.markovReturnSet t' s') (hchain t' s') u hu
  exact relWhiteSet_eq_relMaximalElements_of_hasRelPropertyP M htrans hadd hsmul hkernel
    (hdet.hasRelPropertyP R) t s

/-- Under determinism, chain upper boundedness in `M.markovReturnSet`, and translation and
nonnegative-scaling monotonicity for a partial order `R`,
`(t, s) ↦ Order.relMaximalElements R (M.markovReturnSet t s)` solves the `R`-parametric White
equations. -/
theorem IsDeterministic.isRelWhiteSolution_of_c2 (hdet : M.IsDeterministic)
    {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hanti : ∀ x y, R x y → R y x → x = y)
    (hchain : ∀ (t : Fin N) (s : S) (c : Set (Fin m → ℝ)),
      c ⊆ M.markovReturnSet t s → c.Nonempty → IsChain (fun x y ↦ R y x) c →
        ∃ b ∈ M.markovReturnSet t s, ∀ z ∈ c, R b z)
    (hadd : ∀ x y z, R x y → R (x + z) (y + z))
    (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x y, R x y → R (a • x) (a • y)) :
    M.IsRelWhiteSolution R (fun t s ↦ Order.relMaximalElements R (M.markovReturnSet t s)) := by
  have heq : (fun t s ↦ Order.relMaximalElements R (M.markovReturnSet t s)) = M.relWhiteSet R := by
    funext t s
    exact (hdet.relWhiteSet_eq_relMaximalElements_of_c2
      hrefl htrans hanti hchain hadd hsmul t s).symm
  rw [heq]
  exact M.isRelWhiteSolution_relWhiteSet R

private lemma relWhiteSet_eq_markovReturnSet_of_empty_rel (M : VectorMDP S A m N)
    (hdet : M.IsDeterministic) {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop}
    (hempty : ∀ x y, ¬ R x y) :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < N), N - 1 - t₀ = r → ∀ s : S,
      M.relWhiteSet R ⟨t₀, ht₀⟩ s = M.markovReturnSet ⟨t₀, ht₀⟩ s
  | 0, t₀, ht₀, htr, s => by
    have hteq : t₀ = N - 1 := by omega
    subst hteq
    have heq : (⟨N - 1, ht₀⟩ : Fin N) = M.lastEpoch := rfl
    rw [heq, M.relWhiteSet_lastEpoch R s]
    ext v
    rw [M.mem_markovReturnSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      let π₀ : M.MarkovPolicy := fun _ j ↦ Classical.arbitrary (M.availAction j)
      exact ⟨π₀, M.markovExpectedReward_lastEpoch π₀ s⟩
    · rintro ⟨π, rfl⟩
      exact M.markovExpectedReward_lastEpoch π s
  | r + 1, t₀, ht₀, htr, s => by
    have ht1 : t₀ < N - 1 := by omega
    let t' : Fin (N - 1) := ⟨t₀, ht1⟩
    have heq : (⟨t₀, ht₀⟩ : Fin N) = M.epochCast t' := rfl
    have hIH : ∀ j : S, M.relWhiteSet R (M.succEpoch t') j =
        M.markovReturnSet (M.succEpoch t') j :=
      fun j ↦ relWhiteSet_eq_markovReturnSet_of_empty_rel M hdet hempty r (t₀ + 1)
        (by omega) (by omega) j
    have hmax_eq : Order.relMaximalElements R (M.relWhitePreSet R t' s) =
        M.relWhitePreSet R t' s := by
      ext v
      rw [Order.mem_relMaximalElements_iff]
      exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, fun y _ hyx ↦ False.elim (hempty y v hyx)⟩⟩
    rw [heq, M.relWhiteSet_epochCast R t' s, hmax_eq]
    refine Set.Subset.antisymm (M.hasRelPropertyP_iff.mp (hdet.hasRelPropertyP R) t' s) ?_
    intro v hv
    obtain ⟨π, rfl⟩ := M.mem_markovReturnSet_iff.mp hv
    obtain ⟨sPlus, hsPlus⟩ := hdet t' s (π t' s)
    let w : S → Fin m → ℝ := fun j ↦ M.markovExpectedReward π (M.succEpoch t') j
    have hw_mem : ∀ j : S, w j ∈ M.relWhiteSet R (M.succEpoch t') j := fun j ↦ by
      rw [hIH j]
      exact M.mem_markovReturnSet_iff.mpr ⟨π, rfl⟩
    refine M.mem_relWhitePreSet_iff.mpr ⟨π t' s, w, hw_mem, ?_⟩
    exact M.markovExpectedReward_step π t' s

/-- Under deterministic dynamics, if `R` is transitive and antisymmetric with closed upper
sections in `M.markovReturnSet t s` and is monotone under translation and nonnegative scaling
(from which reflexivity follows whenever `R` is nonempty), then
`M.relWhiteSet R t s = Order.relMaximalElements R (M.markovReturnSet t s)`. -/
theorem IsDeterministic.relWhiteSet_eq_relMaximalElements_of_c1_repaired
    (hdet : M.IsDeterministic) {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hanti : ∀ x y, R x y → R y x → x = y)
    (hclosed : ∀ (t : Fin N) (s : S) (u : Fin m → ℝ),
      u ∈ M.markovReturnSet t s → IsClosed {v ∈ M.markovReturnSet t s | R v u})
    (hadd : ∀ x y z, R x y → R (x + z) (y + z))
    (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x y, R x y → R (a • x) (a • y))
    (t : Fin N) (s : S) :
    M.relWhiteSet R t s = Order.relMaximalElements R (M.markovReturnSet t s) := by
  by_cases hne : ∃ x₀ y₀ : Fin m → ℝ, R x₀ y₀
  · obtain ⟨x₀, y₀, hxy⟩ := hne
    have h00 : R (0 : Fin m → ℝ) 0 := by
      simpa using hsmul 0 le_rfl x₀ y₀ hxy
    have hrefl : ∀ z : Fin m → ℝ, R z z := fun z ↦ by
      simpa using hadd 0 0 z h00
    have hkernel : ∀ (t' : Fin N) (s' : S) (u : Fin m → ℝ),
        u ∈ M.markovReturnSet t' s' →
          ∃ v ∈ Order.relMaximalElements R (M.markovReturnSet t' s'), R v u := fun t' s' u hu ↦
      Order.exists_mem_relMaximalElements_of_isCompact hrefl htrans hanti
        (M.markovReturnSet_isCompact t' s') (hclosed t' s') u hu
    exact relWhiteSet_eq_relMaximalElements_of_hasRelPropertyP M htrans hadd hsmul hkernel
      (hdet.hasRelPropertyP R) t s
  · push Not at hne
    have hwhite := relWhiteSet_eq_markovReturnSet_of_empty_rel M hdet hne
      (N - 1 - t.val) t.val t.isLt rfl s
    rw [hwhite]
    ext v
    rw [Order.mem_relMaximalElements_iff]
    exact ⟨fun hv ↦ ⟨hv, fun y _ hyx ↦ False.elim (hne y v hyx)⟩, fun hv ↦ hv.1⟩

/-- Under determinism, closed upper sections in `M.markovReturnSet`, and translation and
nonnegative-scaling monotonicity for a transitive antisymmetric relation `R`,
`(t, s) ↦ Order.relMaximalElements R (M.markovReturnSet t s)` solves the `R`-parametric White
equations. -/
theorem IsDeterministic.isRelWhiteSolution_of_c1_repaired
    (hdet : M.IsDeterministic) {R : (Fin m → ℝ) → (Fin m → ℝ) → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hanti : ∀ x y, R x y → R y x → x = y)
    (hclosed : ∀ (t : Fin N) (s : S) (u : Fin m → ℝ),
      u ∈ M.markovReturnSet t s → IsClosed {v ∈ M.markovReturnSet t s | R v u})
    (hadd : ∀ x y z, R x y → R (x + z) (y + z))
    (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x y, R x y → R (a • x) (a • y)) :
    M.IsRelWhiteSolution R (fun t s ↦ Order.relMaximalElements R (M.markovReturnSet t s)) := by
  have heq : (fun t s ↦ Order.relMaximalElements R (M.markovReturnSet t s)) = M.relWhiteSet R := by
    funext t s
    exact (hdet.relWhiteSet_eq_relMaximalElements_of_c1_repaired
      htrans hanti hclosed hadd hsmul t s).symm
  rw [heq]
  exact M.isRelWhiteSolution_relWhiteSet R

end GeneralSufficiencyAndCriteria

section C1LiteralErratum

/-- Preorder on `ℝ^2` comparing only the first coordinate (`x 0 ≤ y 0`): transitive, closed upper
sections, translation and nonnegative-scaling monotonic, yet non-antisymmetric. -/
def c1CounterexampleRel (y x : Fin 2 → ℝ) : Prop :=
  x 0 ≤ y 0

/-- Definitional unfolding of `VectorMDP.c1CounterexampleRel`. -/
theorem c1CounterexampleRel_def (y x : Fin 2 → ℝ) :
    c1CounterexampleRel y x = (x 0 ≤ y 0) := rfl

/-- Logical characterization of `VectorMDP.c1CounterexampleRel`. -/
@[simp, grind =]
lemma c1CounterexampleRel_iff {y x : Fin 2 → ℝ} :
    c1CounterexampleRel y x ↔ x 0 ≤ y 0 := Iff.rfl

/-- Stage reward function for `c1CounterexampleMDP`. -/
def c1Reward (t : Fin 2) (s a : Fin 2) : Fin 2 → ℝ :=
  if t = 0 ∧ s = 0 ∧ a = 0 then ![2, 0]
  else if t = 1 ∧ s = 1 ∧ a = 0 then ![1, 0]
  else if t = 1 ∧ s = 1 ∧ a = 1 then ![1, 1]
  else ![0, 0]

/-- Definitional unfolding of `VectorMDP.c1Reward`. -/
lemma c1Reward_def (t : Fin 2) (s a : Fin 2) :
    c1Reward t s a =
      (if t = 0 ∧ s = 0 ∧ a = 0 then ![2, 0]
      else if t = 1 ∧ s = 1 ∧ a = 0 then ![1, 0]
      else if t = 1 ∧ s = 1 ∧ a = 1 then ![1, 1]
      else ![0, 0]) := rfl

/-- Transition probability function for `c1CounterexampleMDP`. -/
def c1Transition (t : Fin 2) (s a j : Fin 2) : ℝ :=
  if t = 0 ∧ s = 0 ∧ a = 1 then (if j = 1 then 1 else 0)
  else (if j = 0 then 1 else 0)

/-- Definitional unfolding of `VectorMDP.c1Transition`. -/
lemma c1Transition_def (t : Fin 2) (s a j : Fin 2) :
    c1Transition t s a j =
      (if t = 0 ∧ s = 0 ∧ a = 1 then (if j = 1 then 1 else 0)
      else (if j = 0 then 1 else 0)) := rfl

/-- Concrete `3`-epoch, `2`-state, `2`-action, `2`-objective deterministic vector MDP witnessing
failure of the relation-parametric White equations for non-antisymmetric preorders. -/
def c1CounterexampleMDP : VectorMDP (Fin 2) (Fin 2) 2 3 where
  horizon_ge := by omega
  state_nonempty := ⟨0⟩
  avail _ := Set.univ
  avail_compact _ := isCompact_univ
  avail_nonempty _ := Set.univ_nonempty
  reward := c1Reward
  reward_continuous _ _ := continuous_of_discreteTopology.continuousOn
  terminalReward _ := ![0, 0]
  transition := c1Transition
  transition_nonneg t s a j _ := by
    fin_cases t <;> fin_cases s <;> fin_cases a <;> fin_cases j <;> norm_num [c1Transition]
  transition_sum_one t s a _ := by
    fin_cases t <;> fin_cases s <;> fin_cases a <;> norm_num [c1Transition]
  transition_continuous _ _ _ := continuous_of_discreteTopology.continuousOn

/-- `c1CounterexampleMDP` has deterministic transition dynamics
(`c1CounterexampleMDP.IsDeterministic`). -/
theorem c1CounterexampleMDP_isDeterministic : c1CounterexampleMDP.IsDeterministic := by
  intro t s a
  by_cases h : t = 0 ∧ s = 0 ∧ a.1 = 1
  · refine ⟨1, ?_⟩
    change c1Transition t s a.1 1 = 1
    simp [c1Transition, h]
  · refine ⟨0, ?_⟩
    change c1Transition t s a.1 0 = 1
    simp [c1Transition, h]

/-- Verification that `c1CounterexampleMDP` and `c1CounterexampleRel` satisfy transitivity, closed
upper sections in `markovReturnSet`, translation monotonicity, and nonnegative-scaling
monotonicity. -/
theorem c1_literal_conditions_hold :
    (∀ x y z, c1CounterexampleRel x y → c1CounterexampleRel y z → c1CounterexampleRel x z) ∧
    (∀ (t : Fin 3) (s : Fin 2) (u : Fin 2 → ℝ),
      u ∈ c1CounterexampleMDP.markovReturnSet t s →
        IsClosed {v ∈ c1CounterexampleMDP.markovReturnSet t s | c1CounterexampleRel v u}) ∧
    (∀ x y z : Fin 2 → ℝ, c1CounterexampleRel x y → c1CounterexampleRel (x + z) (y + z)) ∧
    (∀ a : ℝ, 0 ≤ a → ∀ x y : Fin 2 → ℝ,
      c1CounterexampleRel x y → c1CounterexampleRel (a • x) (a • y)) := by
  refine ⟨fun _ _ _ h1 h2 ↦ le_trans h2 h1, fun t s u _ ↦ ?_, fun x y z h ↦ ?_,
    fun a ha x y h ↦ mul_le_mul_of_nonneg_left h ha⟩
  · exact (c1CounterexampleMDP.markovReturnSet_isCompact t s).isClosed.inter
      (isClosed_le continuous_const (continuous_apply 0))
  · dsimp only [c1CounterexampleRel, Pi.add_apply] at h ⊢
    linarith

/-- Separation witness without antisymmetry: in `c1CounterexampleMDP`,
`c1CounterexampleMDP.relWhiteSet c1CounterexampleRel 0 0 = ∅`, whereas `![2, 0]` belongs to
`Order.relMaximalElements c1CounterexampleRel (c1CounterexampleMDP.markovReturnSet 0 0)`. -/
theorem c1_literal_counterexample :
    c1CounterexampleMDP.relWhiteSet c1CounterexampleRel 0 0 ≠
      Order.relMaximalElements c1CounterexampleRel (c1CounterexampleMDP.markovReturnSet 0 0) := by
  have hU11_empty : c1CounterexampleMDP.relWhiteSet c1CounterexampleRel 1 1 = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hw
    have h1 : (1 : Fin 3) = c1CounterexampleMDP.epochCast 1 := rfl
    rw [h1, c1CounterexampleMDP.relWhiteSet_epochCast, Order.mem_relMaximalElements_iff] at hw
    obtain ⟨hw_pre, hw_max⟩ := hw
    obtain ⟨a, v, hv, rfl⟩ := c1CounterexampleMDP.mem_relWhitePreSet_iff.mp hw_pre
    have hlast : c1CounterexampleMDP.succEpoch 1 = c1CounterexampleMDP.lastEpoch := rfl
    have hv0 : ∀ j : Fin 2, v j = ![0, 0] := fun j ↦ by
      have hmem := hv j
      rw [hlast, c1CounterexampleMDP.relWhiteSet_lastEpoch, Set.mem_singleton_iff] at hmem
      exact hmem
    have hmem10 : ![1, 0] ∈ c1CounterexampleMDP.relWhitePreSet c1CounterexampleRel 1 1 := by
      refine c1CounterexampleMDP.mem_relWhitePreSet_iff.mpr
        ⟨⟨0, Set.mem_univ _⟩, fun _ ↦ ![0, 0], fun j ↦ by
          rw [hlast, c1CounterexampleMDP.relWhiteSet_lastEpoch]; rfl, ?_⟩
      ext i; fin_cases i <;> simp [c1CounterexampleMDP, c1Reward, c1Transition]
    have hmem11 : ![1, 1] ∈ c1CounterexampleMDP.relWhitePreSet c1CounterexampleRel 1 1 := by
      refine c1CounterexampleMDP.mem_relWhitePreSet_iff.mpr
        ⟨⟨1, Set.mem_univ _⟩, fun _ ↦ ![0, 0], fun j ↦ by
          rw [hlast, c1CounterexampleMDP.relWhiteSet_lastEpoch]; rfl, ?_⟩
      ext i; fin_cases i <;> simp [c1CounterexampleMDP, c1Reward, c1Transition]
    have hax : a.1 = 0 ∨ a.1 = 1 := by
      obtain ⟨x, _⟩ := a
      fin_cases x <;> simp
    rcases hax with hax | hax
    · have hsum : c1CounterexampleMDP.reward 1 1 a.1 +
          ∑ j : Fin 2, c1CounterexampleMDP.transition 1 1 a.1 j • v j = ![1, 0] := by
        simp_rw [hv0, hax]
        ext i; fin_cases i <;> simp [c1CounterexampleMDP, c1Reward, c1Transition]
      have hrel : c1CounterexampleRel ![1, 1]
          (c1CounterexampleMDP.reward 1 1 a.1 +
            ∑ j : Fin 2, c1CounterexampleMDP.transition 1 1 a.1 j • v j) := by
        rw [hsum]; change (1 : ℝ) ≤ 1; exact le_rfl
      have heq := hw_max ![1, 1] hmem11 hrel
      rw [hsum] at heq
      have h1_coord := congrFun heq 1
      norm_num at h1_coord
    · have hsum : c1CounterexampleMDP.reward 1 1 a.1 +
          ∑ j : Fin 2, c1CounterexampleMDP.transition 1 1 a.1 j • v j = ![1, 1] := by
        simp_rw [hv0, hax]
        ext i; fin_cases i <;> simp [c1CounterexampleMDP, c1Reward, c1Transition]
      have hrel : c1CounterexampleRel ![1, 0]
          (c1CounterexampleMDP.reward 1 1 a.1 +
            ∑ j : Fin 2, c1CounterexampleMDP.transition 1 1 a.1 j • v j) := by
        rw [hsum]; change (1 : ℝ) ≤ 1; exact le_rfl
      have heq := hw_max ![1, 0] hmem10 hrel
      rw [hsum] at heq
      have h1_coord := congrFun heq 1
      norm_num at h1_coord
  have hU00_empty : c1CounterexampleMDP.relWhiteSet c1CounterexampleRel 0 0 = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hw
    have h0 : (0 : Fin 3) = c1CounterexampleMDP.epochCast 0 := rfl
    rw [h0, c1CounterexampleMDP.relWhiteSet_epochCast, Order.mem_relMaximalElements_iff] at hw
    obtain ⟨a, v, hv, _⟩ := c1CounterexampleMDP.mem_relWhitePreSet_iff.mp hw.1
    have hv1 := hv 1
    have hsucc : c1CounterexampleMDP.succEpoch 0 = 1 := rfl
    rw [hsucc, hU11_empty] at hv1
    exact hv1
  have h20_max : ![2, 0] ∈ Order.relMaximalElements c1CounterexampleRel
      (c1CounterexampleMDP.markovReturnSet 0 0) := by
    rw [Order.mem_relMaximalElements_iff]
    refine ⟨?_, fun y hy hrel ↦ ?_⟩
    · let π₀ : c1CounterexampleMDP.MarkovPolicy := fun _ _ ↦ ⟨0, Set.mem_univ _⟩
      refine c1CounterexampleMDP.mem_markovReturnSet_iff.mpr ⟨π₀, ?_⟩
      have h0 : (0 : Fin 3) = c1CounterexampleMDP.epochCast 0 := rfl
      have h1 : c1CounterexampleMDP.succEpoch 0 = c1CounterexampleMDP.epochCast 1 := rfl
      have h2 : c1CounterexampleMDP.succEpoch 1 = c1CounterexampleMDP.lastEpoch := rfl
      rw [h0, c1CounterexampleMDP.markovExpectedReward_step π₀ 0 0, h1,
        Fin.sum_univ_two, c1CounterexampleMDP.markovExpectedReward_step π₀ 1 0, h2]
      simp_rw [c1CounterexampleMDP.markovExpectedReward_lastEpoch π₀]
      ext i; fin_cases i <;> simp [c1CounterexampleMDP, c1Reward, c1Transition, π₀]
    · obtain ⟨π, rfl⟩ := c1CounterexampleMDP.mem_markovReturnSet_iff.mp hy
      have h0 : (0 : Fin 3) = c1CounterexampleMDP.epochCast 0 := rfl
      have h1 : c1CounterexampleMDP.succEpoch 0 = c1CounterexampleMDP.epochCast 1 := rfl
      have h2 : c1CounterexampleMDP.succEpoch 1 = c1CounterexampleMDP.lastEpoch := rfl
      change (![2, 0] : Fin 2 → ℝ) 0 ≤ (c1CounterexampleMDP.markovExpectedReward π 0 0) 0 at hrel
      simp only [Matrix.cons_val_zero] at hrel
      rw [h0, c1CounterexampleMDP.markovExpectedReward_step π 0 0, h1, Fin.sum_univ_two] at hrel ⊢
      have hpi0 : (π 0 0).1 = 0 ∨ (π 0 0).1 = 1 := by
        obtain ⟨x, _⟩ := π 0 0
        fin_cases x <;> simp
      rcases hpi0 with hpi0 | hpi0
      · rw [hpi0, c1CounterexampleMDP.markovExpectedReward_step π 1 0, h2]
        simp_rw [c1CounterexampleMDP.markovExpectedReward_lastEpoch π]
        ext i; fin_cases i <;> simp [c1CounterexampleMDP, c1Reward, c1Transition]
      · rw [hpi0, c1CounterexampleMDP.markovExpectedReward_step π 1 1, h2] at hrel
        simp_rw [c1CounterexampleMDP.markovExpectedReward_lastEpoch π] at hrel
        have hpi1 : (π 1 1).1 = 0 ∨ (π 1 1).1 = 1 := by
          obtain ⟨x, _⟩ := π 1 1
          fin_cases x <;> simp
        rcases hpi1 with hpi1 | hpi1 <;>
          simp [hpi1, c1CounterexampleMDP, c1Reward, c1Transition] at hrel
  intro heq
  have hmem := h20_max
  rw [← heq, hU00_empty] at hmem
  exact hmem

end C1LiteralErratum

end VectorMDP

end ProbabilityTheory
