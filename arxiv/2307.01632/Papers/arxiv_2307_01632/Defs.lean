module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "An imitation model based on
   the majority", arXiv:2307.01632v1, https://arxiv.org/abs/2307.01632v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Majority-Based Imitation Model: Definitions and Canonical Realization

This module defines the discrete-time majority-based imitation model on a finite simple graph
and constructs a canonical product-space realization of the stochastic dynamics.

## Main declarations

- `Papers.arxiv_2307_01632.spinVal`: embeds binary opinions `Bool` into `ℤ` as `±1`.
- `Papers.arxiv_2307_01632.majorityUpdate`: single-step deterministic opinion update when an
  agent and a social neighbor are selected.
- `Papers.arxiv_2307_01632.imitationTrajectory`: discrete-time opinion trajectory induced by
  an initial opinion configuration and a sequence of agent-neighbor selections.
- `Papers.arxiv_2307_01632.disagreementPotential`: potential function `Z_t` counting ordered
  pairs of vertices that either disagree in opinion or are non-adjacent.
- `Papers.arxiv_2307_01632.IsConsensus` and `Papers.arxiv_2307_01632.consensusEvent`:
  consensus predicate and sample-space consensus event at stabilization time.
- `Papers.arxiv_2307_01632.HasFourConsecutiveAlternating`: pattern of four consecutive path
  vertices carrying opinions `1, 1, -1, -1`.
- `Papers.arxiv_2307_01632.canonicalMeasure`: canonical product probability measure realizing
  i.i.d. Bernoulli(`p`) initial opinions and independent uniform oriented-edge selections.

## Source correspondence

- `main.tex` (`arXiv:2307.01632v1`), Section 1 (mechanism display),
  Section 2 (consensus event $\mathscr{C}$), and Section 3 (potential $Z_t$, handshaking identity
  (1), stabilization time $T$, and four-vertex alternating pattern).
-/

public section

namespace Papers.arxiv_2307_01632

open SimpleGraph Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Numerical spin value `±1` associated with a binary opinion (`true ↦ 1`, `false ↦ -1`). -/
def spinVal (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp]
theorem spinVal_true : spinVal true = 1 := by
  rw [spinVal]; rfl

@[simp]
theorem spinVal_false : spinVal false = -1 := by
  rw [spinVal]; rfl

@[simp]
theorem spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by
  cases b <;> simp

theorem spinVal_injective : Function.Injective spinVal := by
  intro a b hab
  cases a <;> cases b <;> simp_all

@[simp]
theorem spinVal_inj {a b : Bool} : spinVal a = spinVal b ↔ a = b :=
  spinVal_injective.eq_iff

section GeneralDefs

variable {V : Type*}

/-- All agents hold identical opinions. -/
def IsConsensus (x : V → Bool) : Prop :=
  ∀ i j : V, x i = x j

theorem isConsensus_def (x : V → Bool) :
    IsConsensus x ↔ ∀ i j : V, x i = x j := by
  rw [IsConsensus]

private lemma bool_not_eq_iff (a b : Bool) : (!a) = (!b) ↔ a = b := by
  cases a <;> cases b <;> decide

@[simp]
theorem isConsensus_not (x : V → Bool) :
    IsConsensus (fun i => !(x i)) ↔ IsConsensus x := by
  simp only [isConsensus_def, bool_not_eq_iff]

/-- Four pairwise distinct consecutive path vertices `(a, b, c, d)` carrying opinions
`1, 1, -1, -1` (`true, true, false, false`). -/
def HasFourConsecutiveAlternating (G : SimpleGraph V) (x : V → Bool) : Prop :=
  ∃ a b c d : V,
    [a, b, c, d].Nodup ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
    x a = true ∧ x b = true ∧ x c = false ∧ x d = false

theorem hasFourConsecutiveAlternating_def (G : SimpleGraph V) (x : V → Bool) :
    HasFourConsecutiveAlternating G x ↔
      ∃ a b c d : V,
        [a, b, c, d].Nodup ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        x a = true ∧ x b = true ∧ x c = false ∧ x d = false := by
  rw [HasFourConsecutiveAlternating]

end GeneralDefs

section FiniteGraphDefs

variable {V : Type*} [Fintype V]

/-- Number of social neighbors of `i` in `G` currently holding opinion `b`. -/
def neighborOpinionCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (i : V) (b : Bool) : ℕ :=
  #{u ∈ G.neighborFinset i | x u = b}

theorem neighborOpinionCount_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (i : V) (b : Bool) :
    neighborOpinionCount G x i b = #{u ∈ G.neighborFinset i | x u = b} := by
  rw [neighborOpinionCount]

@[simp]
theorem neighborOpinionCount_not (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (i : V) (b : Bool) :
    neighborOpinionCount G (fun u => !(x u)) i (!b) = neighborOpinionCount G x i b := by
  simp only [neighborOpinionCount_def, bool_not_eq_iff]

/-- Partition of `G.neighborFinset i` into neighbors agreeing with `b` and neighbors disagreeing. -/
theorem neighborOpinionCount_add_not (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (i : V) (b : Bool) :
    neighborOpinionCount G x i b + neighborOpinionCount G x i (!b) = G.degree i := by
  have hpart :
      #{u ∈ G.neighborFinset i | x u = b} + #{u ∈ G.neighborFinset i | ¬x u = b} =
        #(G.neighborFinset i) :=
    Finset.card_filter_add_card_filter_not (fun u => x u = b)
  have hneg : {u ∈ G.neighborFinset i | ¬x u = b} = {u ∈ G.neighborFinset i | x u = !b} := by
    ext u
    cases b <;> cases x u <;> simp
  rw [neighborOpinionCount_def, neighborOpinionCount_def, ← hneg, hpart,
    card_neighborFinset_eq_degree]

/-- Potential function `Z_t = ∑_{i, j} (𝟙{x_i ≠ x_j} ∨ 𝟙{(i, j) ∉ E})`. -/
def disagreementPotential (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : ℕ :=
  ∑ i : V, ∑ j : V, if x i ≠ x j ∨ ¬G.Adj i j then 1 else 0

theorem disagreementPotential_def (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    disagreementPotential G x =
      ∑ i : V, ∑ j : V, if x i ≠ x j ∨ ¬G.Adj i j then 1 else 0 := by
  rw [disagreementPotential]

@[simp]
theorem disagreementPotential_not (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    disagreementPotential G (fun i => !(x i)) = disagreementPotential G x := by
  simp only [disagreementPotential_def, ne_eq, bool_not_eq_iff]

theorem disagreementPotential_le_sq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    disagreementPotential G x ≤ (Fintype.card V) ^ 2 := by
  rw [disagreementPotential_def]
  calc
    (∑ i : V, ∑ j : V, if x i ≠ x j ∨ ¬G.Adj i j then 1 else 0)
      ≤ ∑ _i : V, ∑ _j : V, 1 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs <;> omega
    _ = (Fintype.card V) ^ 2 := by
        simp [sq]

/-- Exact handshaking decomposition of `disagreementPotential`:
`Z(G, x) = (∑ i, #{j ∈ N_i | x_i ≠ x_j}) + |V|^2 - 2|E|`. -/
theorem disagreementPotential_eq_sum_add (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    disagreementPotential G x =
      (∑ i : V, #{j ∈ G.neighborFinset i | x i ≠ x j}) +
        (Fintype.card V) ^ 2 - 2 * #G.edgeFinset := by
  classical
  have hrow : ∀ i : V,
      (∑ j : V, if x i ≠ x j ∨ ¬G.Adj i j then 1 else 0) =
        #{j ∈ G.neighborFinset i | x i ≠ x j} + (Fintype.card V - G.degree i) := by
    intro i
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
        (p := fun j => G.Adj i j)
        (f := fun j => if x i ≠ x j ∨ ¬G.Adj i j then 1 else 0)).symm
    have hadj_sum :
        (∑ j ∈ Finset.univ with G.Adj i j, if x i ≠ x j ∨ ¬G.Adj i j then 1 else 0) =
          #{j ∈ G.neighborFinset i | x i ≠ x j} := by
      have hfilt :
          (Finset.univ.filter fun j => G.Adj i j) = G.neighborFinset i := by
        ext j
        simp
      rw [hfilt, Finset.card_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hadj : G.Adj i j := by simpa using hj
      simp [hadj]
    have hnonadj_sum :
        (∑ j ∈ Finset.univ with ¬G.Adj i j, if x i ≠ x j ∨ ¬G.Adj i j then 1 else 0) =
          Fintype.card V - G.degree i := by
      have hcard :
          #{j ∈ (Finset.univ : Finset V) | ¬G.Adj i j} = Fintype.card V - G.degree i := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset V)) (fun j => G.Adj i j)
        have hfilt : #{j ∈ (Finset.univ : Finset V) | G.Adj i j} = G.degree i := by
          rw [← card_neighborFinset_eq_degree]
          congr 1
          ext j
          simp
        rw [Finset.card_univ, hfilt] at htot
        omega
      rw [← hcard, Finset.card_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : G.Adj i j <;> simp [hadj]
    rw [hsplit, hadj_sum, hnonadj_sum]
  have hsum_sub :
      (∑ i : V, (Fintype.card V - G.degree i)) =
        (∑ _i : V, Fintype.card V) - ∑ i : V, G.degree i := by
    rw [← Finset.sum_tsub_distrib _ (fun i _ => (G.degree_lt_card_verts i).le)]
  have hdeg_le : ∑ i : V, G.degree i ≤ ∑ _i : V, Fintype.card V :=
    Finset.sum_le_sum fun i _ => (G.degree_lt_card_verts i).le
  rw [disagreementPotential_def]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, hsum_sub, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← sq,
    sum_degrees_eq_twice_card_edges] at *
  omega

/-- Characterization of consensus via vanishing maximum spin difference
`max_{i,j} (x_i - x_j) = 0`. -/
theorem isConsensus_iff_sup_spin_diff_eq_zero [Nonempty V] (x : V → Bool) :
    IsConsensus x ↔
      ((Finset.univ ×ˢ Finset.univ).sup'
        (Finset.univ_nonempty.product Finset.univ_nonempty)
        fun p : V × V => spinVal (x p.1) - spinVal (x p.2)) = 0 := by
  constructor
  · intro hcons
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun p _ => ?_
      rw [hcons p.1 p.2, sub_self]
    · obtain ⟨i₀⟩ := ‹Nonempty V›
      have hmem : (i₀, i₀) ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)) := by simp
      calc
        (0 : ℤ) = spinVal (x i₀) - spinVal (x i₀) := by simp
        _ ≤ _ :=
          Finset.le_sup' (f := fun p : V × V => spinVal (x p.1) - spinVal (x p.2)) hmem
  · intro hsup i j
    have hij : spinVal (x i) - spinVal (x j) ≤ 0 := by
      have hmem : (i, j) ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)) := by simp
      calc
        spinVal (x i) - spinVal (x j)
          ≤ (Finset.univ ×ˢ Finset.univ).sup'
              (Finset.univ_nonempty.product Finset.univ_nonempty)
              fun p : V × V => spinVal (x p.1) - spinVal (x p.2) :=
            Finset.le_sup' (f := fun p : V × V => spinVal (x p.1) - spinVal (x p.2)) hmem
        _ = 0 := hsup
    have hji : spinVal (x j) - spinVal (x i) ≤ 0 := by
      have hmem : (j, i) ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)) := by simp
      calc
        spinVal (x j) - spinVal (x i)
          ≤ (Finset.univ ×ˢ Finset.univ).sup'
              (Finset.univ_nonempty.product Finset.univ_nonempty)
              fun p : V × V => spinVal (x p.1) - spinVal (x p.2) :=
            Finset.le_sup' (f := fun p : V × V => spinVal (x p.1) - spinVal (x p.2)) hmem
        _ = 0 := hsup
    have heq : spinVal (x i) = spinVal (x j) := by omega
    exact spinVal_injective heq

end FiniteGraphDefs

section DynamicsDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-step majority-based imitation update when agent `k` and neighbor `j` are selected:
`k` adopts `x j` if and only if `j ∈ N_k` and strictly more neighbors of `k` hold `x j` than
`x k`. -/
def majorityUpdate (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (k j : V) : V → Bool :=
  if j ∈ G.neighborFinset k ∧
      neighborOpinionCount G x k (x k) < neighborOpinionCount G x k (x j) then
    Function.update x k (x j)
  else
    x

theorem majorityUpdate_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (k j : V) :
    majorityUpdate G x k j =
      if j ∈ G.neighborFinset k ∧
          neighborOpinionCount G x k (x k) < neighborOpinionCount G x k (x j) then
        Function.update x k (x j)
      else
        x := by
  rw [majorityUpdate]

@[simp]
theorem majorityUpdate_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) {k j i : V} (hik : i ≠ k) :
    majorityUpdate G x k j i = x i := by
  rw [majorityUpdate_def]
  split_ifs <;> simp [Function.update_of_ne hik]

theorem majorityUpdate_apply_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (k j : V) :
    majorityUpdate G x k j k =
      if j ∈ G.neighborFinset k ∧
          neighborOpinionCount G x k (x k) < neighborOpinionCount G x k (x j) then
        x j
      else
        x k := by
  rw [majorityUpdate_def]
  split_ifs <;> simp

@[simp]
theorem majorityUpdate_not (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (k j : V) :
    majorityUpdate G (fun u => !(x u)) k j = fun u => !(majorityUpdate G x k j u) := by
  ext u
  rw [majorityUpdate_def, majorityUpdate_def]
  simp only [neighborOpinionCount_not]
  split_ifs with h <;> by_cases huk : u = k <;> simp [huk]

/-- Exact characterization of when agent `k` changes opinion at a single step. -/
theorem majorityUpdate_self_ne_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (k j : V) :
    majorityUpdate G x k j k ≠ x k ↔
      j ∈ G.neighborFinset k ∧
        neighborOpinionCount G x k (x k) <
          neighborOpinionCount G x k (majorityUpdate G x k j k) := by
  rw [majorityUpdate_apply_self]
  split_ifs with h
  · rcases h with ⟨hj, hlt⟩
    refine ⟨fun _ => ⟨hj, hlt⟩, fun _ hEq => ?_⟩
    rw [hEq] at hlt
    exact Nat.lt_irrefl _ hlt
  · simp

/-- Discrete-time opinion trajectory induced by initial opinions `x₀` and selection sequence
`sel`. -/
def imitationTrajectory (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (sel : ℕ → V × V) : ℕ → V → Bool
  | 0 => x₀
  | t + 1 =>
      let x := imitationTrajectory G x₀ sel t
      majorityUpdate G x (sel t).1 (sel t).2

@[simp]
theorem imitationTrajectory_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (sel : ℕ → V × V) :
    imitationTrajectory G x₀ sel 0 = x₀ := by
  rw [imitationTrajectory]

@[simp]
theorem imitationTrajectory_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (sel : ℕ → V × V) (t : ℕ) :
    imitationTrajectory G x₀ sel (t + 1) =
      majorityUpdate G (imitationTrajectory G x₀ sel t) (sel t).1 (sel t).2 := by
  rw [imitationTrajectory]

@[simp]
theorem imitationTrajectory_not (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (sel : ℕ → V × V) (t : ℕ) :
    imitationTrajectory G (fun u => !(x₀ u)) sel t =
      fun u => !(imitationTrajectory G x₀ sel t u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp [imitationTrajectory_succ, ih]

/-- Earliest time `T` after which no agent changes opinion:
`T = inf {t ≥ 0 : ∀ s ≥ t, x_s = x_{s+1}}`. -/
noncomputable def stabilizationTime (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (sel : ℕ → V × V)
    (hstab : ∃ t : ℕ, ∀ s ≥ t,
      imitationTrajectory G x₀ sel s = imitationTrajectory G x₀ sel (s + 1)) : ℕ := by
  classical
  exact Nat.find hstab

theorem stabilizationTime_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (sel : ℕ → V × V)
    (hstab : ∃ t : ℕ, ∀ s ≥ t,
      imitationTrajectory G x₀ sel s = imitationTrajectory G x₀ sel (s + 1)) :
    ∀ s ≥ stabilizationTime G x₀ sel hstab,
      imitationTrajectory G x₀ sel s = imitationTrajectory G x₀ sel (s + 1) := by
  classical
  rw [stabilizationTime]
  exact Nat.find_spec hstab

theorem imitationTrajectory_eq_of_ge_stabilizationTime (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (sel : ℕ → V × V)
    (hstab : ∃ t : ℕ, ∀ s ≥ t,
      imitationTrajectory G x₀ sel s = imitationTrajectory G x₀ sel (s + 1))
    {s : ℕ} (hs : stabilizationTime G x₀ sel hstab ≤ s) :
    imitationTrajectory G x₀ sel s =
      imitationTrajectory G x₀ sel (stabilizationTime G x₀ sel hstab) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc, ← stabilizationTime_spec G x₀ sel hstab _ (Nat.le_add_right _ _)]
      exact ih (Nat.le_add_right _ _)

/-- Event of sample points reaching consensus at stabilization time. -/
def consensusEvent {Ω : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : Ω → V → Bool) (sel : ℕ → Ω → V × V)
    (hstab : ∀ ω, ∃ t : ℕ, ∀ s ≥ t,
      imitationTrajectory G (x₀ ω) (fun n => sel n ω) s =
        imitationTrajectory G (x₀ ω) (fun n => sel n ω) (s + 1)) : Set Ω :=
  {ω | IsConsensus
    (imitationTrajectory G (x₀ ω) (fun n => sel n ω)
      (stabilizationTime G (x₀ ω) (fun n => sel n ω) (hstab ω)))}

@[simp]
theorem mem_consensusEvent_iff {Ω : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : Ω → V → Bool) (sel : ℕ → Ω → V × V)
    (hstab : ∀ ω, ∃ t : ℕ, ∀ s ≥ t,
      imitationTrajectory G (x₀ ω) (fun n => sel n ω) s =
        imitationTrajectory G (x₀ ω) (fun n => sel n ω) (s + 1))
    (ω : Ω) :
    ω ∈ consensusEvent G x₀ sel hstab ↔
      IsConsensus
        (imitationTrajectory G (x₀ ω) (fun n => sel n ω)
          (stabilizationTime G (x₀ ω) (fun n => sel n ω) (hstab ω))) := by
  rw [consensusEvent]
  rfl

end DynamicsDefs

section CanonicalProjections

variable {V : Type*}

/-- Product sample space `(V → Bool) × (ℕ → V × V)` carrying initial opinions on the first
coordinate and step-`t` oriented edge selections on the second coordinate. -/
abbrev CanonicalOmega (V : Type*) :=
  (V → Bool) × (ℕ → V × V)

/-- Initial opinion configuration projection on `CanonicalOmega V`. -/
def canonicalInitOpinions (ω : CanonicalOmega V) (i : V) : Bool :=
  ω.1 i

theorem canonicalInitOpinions_def (ω : CanonicalOmega V) (i : V) :
    canonicalInitOpinions ω i = ω.1 i := by
  rw [canonicalInitOpinions]

/-- Step-`t` oriented-edge selection projection on `CanonicalOmega V`. -/
def canonicalSelection (t : ℕ) (ω : CanonicalOmega V) : V × V :=
  ω.2 t

theorem canonicalSelection_def (t : ℕ) (ω : CanonicalOmega V) :
    canonicalSelection t ω = ω.2 t := by
  rw [canonicalSelection]

theorem canonicalInitOpinions_measurable [MeasurableSpace V] (i : V) :
    Measurable fun ω : CanonicalOmega V => canonicalInitOpinions ω i :=
  (measurable_pi_apply i).comp measurable_fst

theorem canonicalSelection_measurable [MeasurableSpace V] (t : ℕ) :
    Measurable (canonicalSelection (V := V) t) :=
  (measurable_pi_apply t).comp measurable_snd

end CanonicalProjections

section CanonicalProductSpace

variable {V : Type*} [Fintype V] [MeasurableSpace V]

private lemma isProbabilityMeasure_uniformOfFinset {α : Type*} [MeasurableSpace α]
    {s : Finset α} (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  refine ⟨?_⟩
  simp [Measure.uniformOfFinset,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne') (ENNReal.natCast_ne_top _)]

private noncomputable def stepSelectionMeasure (G : SimpleGraph V) [DecidableRel G.Adj] :
    Measure (V × V) :=
  (Measure.uniformOfFinset (Finset.univ : Finset V)).bind fun k =>
    if (G.neighborFinset k).Nonempty then
      (Measure.uniformOfFinset (G.neighborFinset k)).map fun j => (k, j)
    else
      Measure.dirac (k, k)

private instance stepSelectionMeasure_isProbabilityMeasure (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V] [DiscreteMeasurableSpace V] :
    IsProbabilityMeasure (stepSelectionMeasure G) := by
  have huniv : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset V)) :=
    isProbabilityMeasure_uniformOfFinset Finset.univ_nonempty
  refine ⟨?_⟩
  rw [stepSelectionMeasure, Measure.bind_apply MeasurableSet.univ
    (Measurable.of_discrete).aemeasurable]
  have h1 : ∀ k : V,
      (if (G.neighborFinset k).Nonempty then
        (Measure.uniformOfFinset (G.neighborFinset k)).map fun j => (k, j)
      else
        Measure.dirac (k, k)) Set.univ = 1 := by
    intro k
    split_ifs with hk
    · have hu := isProbabilityMeasure_uniformOfFinset hk
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    · simp
  simp_rw [h1]
  simp

private lemma stepSelectionMeasure_apply_singleton_of_adj (G : SimpleGraph V)
    [DecidableRel G.Adj] [DiscreteMeasurableSpace V]
    {i u : V} (hu : u ∈ G.neighborFinset i) :
    stepSelectionMeasure G {(i, u)} =
      (Fintype.card V : ℝ≥0∞)⁻¹ * (G.degree i : ℝ≥0∞)⁻¹ := by
  classical
  have hne : (G.neighborFinset i).Nonempty := ⟨u, hu⟩
  rw [stepSelectionMeasure, Measure.bind_apply (MeasurableSet.singleton _)
    (Measurable.of_discrete).aemeasurable, lintegral_fintype]
  have hterm : ∀ k : V,
      (if (G.neighborFinset k).Nonempty then
        (Measure.uniformOfFinset (G.neighborFinset k)).map fun j => (k, j)
      else
        Measure.dirac (k, k)) {(i, u)} *
      Measure.uniformOfFinset (Finset.univ : Finset V) {k} =
      if k = i then (Fintype.card V : ℝ≥0∞)⁻¹ * (G.degree i : ℝ≥0∞)⁻¹ else 0 := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, hne, Measure.map_apply Measurable.of_discrete
        (MeasurableSet.singleton _)]
      have hpre : ((fun j : V => (k, j)) ⁻¹' {(k, u)}) = {u} := by
        ext j
        simp
      rw [hpre, Measure.uniformOfFinset_apply_singleton_of_mem hu,
        Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ k),
        Finset.card_univ, card_neighborFinset_eq_degree, mul_comm]
    · simp only [hki, ↓reduceIte]
      split_ifs with hkne
      · rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _)]
        have hpre : ((fun j : V => (k, j)) ⁻¹' {(i, u)}) = ∅ := by
          ext j
          simp [hki]
        simp [hpre]
      · have hne_pair : (i, u) ≠ (k, k) := by simp [Ne.symm hki]
        simp [hne_pair]
  simp_rw [hterm]
  simp

private lemma stepSelectionMeasure_apply_singleton_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] [DiscreteMeasurableSpace V] {q : V × V}
    (hq : ¬((G.neighborFinset q.1).Nonempty → q.2 ∈ G.neighborFinset q.1)) :
    stepSelectionMeasure G {q} = 0 := by
  classical
  push Not at hq
  rcases hq with ⟨hne, hnotMem⟩
  rw [stepSelectionMeasure, Measure.bind_apply (MeasurableSet.singleton _)
    (Measurable.of_discrete).aemeasurable, lintegral_fintype]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkp : k = q.1
  · subst hkp
    simp only [hne, ↓reduceIte,
      Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _)]
    have hpre : ((fun j : V => (q.1, j)) ⁻¹' {q}) = {q.2} := by
      ext j
      simp [Prod.ext_iff]
    rw [hpre, Measure.uniformOfFinset_apply_singleton_of_notMem hnotMem, zero_mul]
  · split_ifs with hkne
    · rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _)]
      have hpre : ((fun j : V => (k, j)) ⁻¹' {q}) = ∅ := by
        ext j
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hmem
        exact hkp (congrArg Prod.fst hmem)
      simp [hpre]
    · have hne_pair : q ≠ (k, k) := by
        intro hEq
        exact hkp (congrArg Prod.fst hEq).symm
      simp [hne_pair]

/-- Canonical product probability measure on `CanonicalOmega V` with i.i.d. `Bernoulli(p)` initial
opinions and independent uniform neighbor selections at every step. -/
noncomputable def canonicalMeasure (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ≥0) (hp : p ≤ 1) : Measure (CanonicalOmega V) :=
  (Measure.infinitePi fun _ : V => bernoulliMeasure true false ⟨(p : ℝ), ⟨p.2, hp⟩⟩).prod
    (Measure.infinitePi fun _ : ℕ => stepSelectionMeasure G)

instance canonicalMeasure_isProbabilityMeasure (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] [DiscreteMeasurableSpace V] (p : ℝ≥0) (hp : p ≤ 1) :
    IsProbabilityMeasure (canonicalMeasure G p hp) := by
  rw [canonicalMeasure]
  infer_instance

private lemma measurePreserving_canonicalInitOpinions (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] [DiscreteMeasurableSpace V] (p : ℝ≥0) (hp : p ≤ 1) (i : V) :
    MeasurePreserving (fun ω : CanonicalOmega V => canonicalInitOpinions ω i)
      (canonicalMeasure G p hp) (bernoulliMeasure true false ⟨(p : ℝ), ⟨p.2, hp⟩⟩) := by
  have hmp_fst :
      MeasurePreserving Prod.fst (canonicalMeasure G p hp)
        (Measure.infinitePi fun _ : V => bernoulliMeasure true false ⟨(p : ℝ), ⟨p.2, hp⟩⟩) := by
    rw [canonicalMeasure]
    exact measurePreserving_fst
  exact (measurePreserving_eval_infinitePi
    (fun _ : V => bernoulliMeasure true false ⟨(p : ℝ), ⟨p.2, hp⟩⟩) i).comp hmp_fst

/-- Initial opinions on `CanonicalOmega V` are mutually independent across vertices. -/
theorem canonicalInitOpinions_iIndepFun (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] [DiscreteMeasurableSpace V] (p : ℝ≥0) (hp : p ≤ 1) :
    iIndepFun (fun i (ω : CanonicalOmega V) => canonicalInitOpinions ω i)
      (canonicalMeasure G p hp) := by
  have hmp_fst :
      MeasurePreserving Prod.fst (canonicalMeasure G p hp)
        (Measure.infinitePi fun _ : V => bernoulliMeasure true false ⟨(p : ℝ), ⟨p.2, hp⟩⟩) := by
    rw [canonicalMeasure]
    exact measurePreserving_fst
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map canonicalInitOpinions_measurable]
  have hfun :
      (fun (ω : CanonicalOmega V) (i : V) => canonicalInitOpinions ω i) = Prod.fst := by
    ext ω i
    exact canonicalInitOpinions_def ω i
  rw [hfun, hmp_fst.map_eq]
  congr 1
  funext i
  exact (measurePreserving_canonicalInitOpinions G p hp i).map_eq.symm

/-- Each vertex starts with opinion `true` (`+1`) with probability `p`. -/
theorem canonicalInitOpinions_prob_true (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] [DiscreteMeasurableSpace V] (p : ℝ≥0) (hp : p ≤ 1) (i : V) :
    (canonicalMeasure G p hp).real {ω | canonicalInitOpinions ω i = true} = p := by
  have hpre :
      {ω : CanonicalOmega V | canonicalInitOpinions ω i = true} =
        (fun ω : CanonicalOmega V => canonicalInitOpinions ω i) ⁻¹' {true} := rfl
  rw [Measure.real, hpre,
    (measurePreserving_canonicalInitOpinions G p hp i).measure_preimage
      (MeasurableSet.singleton true).nullMeasurableSet,
    bernoulliMeasure_apply_of_mem_of_notMem ⟨(p : ℝ), ⟨p.2, hp⟩⟩
      (MeasurableSet.singleton true) (Set.mem_singleton true) (by simp)]
  simp

private lemma measurePreserving_canonicalSelection (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] [DiscreteMeasurableSpace V] (p : ℝ≥0) (hp : p ≤ 1) (t : ℕ) :
    MeasurePreserving (canonicalSelection (V := V) t)
      (canonicalMeasure G p hp) (stepSelectionMeasure G) := by
  have hmp_snd :
      MeasurePreserving Prod.snd (canonicalMeasure G p hp)
        (Measure.infinitePi fun _ : ℕ => stepSelectionMeasure G) := by
    rw [canonicalMeasure]
    exact measurePreserving_snd
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ => stepSelectionMeasure G) t).comp hmp_snd

/-- Step selections on `CanonicalOmega V` are mutually independent across time steps `t`. -/
theorem canonicalSelection_iIndepFun (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] [DiscreteMeasurableSpace V] (p : ℝ≥0) (hp : p ≤ 1) :
    iIndepFun (canonicalSelection (V := V)) (canonicalMeasure G p hp) := by
  have hmp_snd :
      MeasurePreserving Prod.snd (canonicalMeasure G p hp)
        (Measure.infinitePi fun _ : ℕ => stepSelectionMeasure G) := by
    rw [canonicalMeasure]
    exact measurePreserving_snd
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map canonicalSelection_measurable]
  have hfun :
      (fun (ω : CanonicalOmega V) (t : ℕ) => canonicalSelection t ω) = Prod.snd := by
    funext ω t
    exact canonicalSelection_def t ω
  rw [hfun, hmp_snd.map_eq]
  congr 1
  funext t
  exact (measurePreserving_canonicalSelection G p hp t).map_eq.symm

/-- Every oriented edge `(i, u)` (`u ∈ N_i`) is selected at each step with uniform positive
probability `(|V| · deg_G(i))⁻¹` under `canonicalMeasure`. -/
theorem canonicalSelection_pos_prob (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] [DiscreteMeasurableSpace V] (p : ℝ≥0) (hp : p ≤ 1)
    {i u : V} (hu : u ∈ G.neighborFinset i) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ t : ℕ,
      (c : ℝ≥0∞) ≤ (canonicalMeasure G p hp) {ω | canonicalSelection t ω = (i, u)} := by
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  have hdeg_pos : 0 < G.degree i := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, hu⟩
  refine ⟨((Fintype.card V : ℝ≥0) * (G.degree i : ℝ≥0))⁻¹, by positivity, fun t => ?_⟩
  have hpre :
      {ω : CanonicalOmega V | canonicalSelection t ω = (i, u)} =
        (canonicalSelection (V := V) t) ⁻¹' {(i, u)} := rfl
  rw [hpre, (measurePreserving_canonicalSelection G p hp t).measure_preimage
    (MeasurableSet.singleton (i, u)).nullMeasurableSet,
    stepSelectionMeasure_apply_singleton_of_adj G hu]
  have hne1 : (Fintype.card V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  rw [ENNReal.coe_inv (by positivity), ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_natCast,
    ENNReal.mul_inv (Or.inl hne1) (Or.inl (ENNReal.natCast_ne_top _))]

/-- Almost surely under `canonicalMeasure`, whenever `N_{k_t}` is nonempty, `j_t ∈ N_{k_t}`. -/
theorem canonicalSelection_ae_mem_neighbor (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] [DiscreteMeasurableSpace V] (p : ℝ≥0) (hp : p ≤ 1) :
    ∀ᵐ ω ∂(canonicalMeasure G p hp), ∀ t : ℕ,
      (G.neighborFinset (canonicalSelection t ω).1).Nonempty →
        (canonicalSelection t ω).2 ∈ G.neighborFinset (canonicalSelection t ω).1 := by
  rw [ae_all_iff]
  intro t
  let bad : Set (V × V) :=
    {q | ¬((G.neighborFinset q.1).Nonempty → q.2 ∈ G.neighborFinset q.1)}
  have hpre :
      {ω : CanonicalOmega V |
        ¬((G.neighborFinset (canonicalSelection t ω).1).Nonempty →
          (canonicalSelection t ω).2 ∈ G.neighborFinset (canonicalSelection t ω).1)} =
        (canonicalSelection (V := V) t) ⁻¹' bad := rfl
  change (canonicalMeasure G p hp)
    {ω : CanonicalOmega V |
      ¬((G.neighborFinset (canonicalSelection t ω).1).Nonempty →
        (canonicalSelection t ω).2 ∈ G.neighborFinset (canonicalSelection t ω).1)} = 0
  rw [hpre, (measurePreserving_canonicalSelection G p hp t).measure_preimage
    (MeasurableSet.of_discrete).nullMeasurableSet]
  rw [← Set.biUnion_of_singleton bad, measure_biUnion_null_iff (Set.to_countable bad)]
  intro q hq
  exact stepSelectionMeasure_apply_singleton_eq_zero G hq

end CanonicalProductSpace

end Papers.arxiv_2307_01632
