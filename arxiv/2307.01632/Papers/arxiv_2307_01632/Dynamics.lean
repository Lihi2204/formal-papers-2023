module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "An imitation model based on
   the majority", arXiv:2307.01632, https://arxiv.org/abs/2307.01632. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2307_01632.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Probability.BorelCantelli

/-!
# Majority-Based Imitation Model: Potential Monotonicity, Convergence, and Consensus

This module establishes the core deterministic and almost-sure dynamical properties of the
majority-based imitation model on a finite simple graph: step-by-step monotonicity of the
disagreement potential, finite-time stabilization of trajectories, local majority stability at
the stabilization time via the second Borel-Cantelli lemma, and equivalent characterizations of
consensus on connected graphs.

## Main declarations

- `Papers.arxiv_2307_01632.disagreementPotential_step_sub`: exact one-step drop identity
  `Z_t - Z_{t+1} = 2 * (#{i ∈ N_k : x_i = x_k'} - #{i ∈ N_k : x_i = x_k})`.
- `Papers.arxiv_2307_01632.disagreementPotential_antitone`: nonincreasing monotonicity of
  `disagreementPotential` along any imitation trajectory.
- `Papers.arxiv_2307_01632.eventually_imitationTrajectory_eq`: uniform finite-time stabilization
  of every trajectory, and `integral_disagreementPotential_stabilization_le` (`E[Z_T] ≤ E[Z_0]`).
- `Papers.arxiv_2307_01632.IsLocallyMajorityStable` and
  `Papers.arxiv_2307_01632.ae_stabilization_isLocallyMajorityStable`: almost-sure local
  majority stability at the stabilization time `T`.
- `Papers.arxiv_2307_01632.isConsensus_iff_adj_eq`,
  `Papers.arxiv_2307_01632.isConsensus_iff_disagreementPotential_eq`, and
  `Papers.arxiv_2307_01632.two_le_sum_disagreeing_neighbors_of_not_isConsensus`: equivalences
  between global consensus, edge agreement, and minimal potential on connected graphs.

## Source correspondence

- `main.tex` (`arXiv:2307.01632`), Section 3: Lemma `\ref{key}`
  (lines 100–116), Lemma `\ref{uniform convergence}` (lines 118–128), Lemma `\ref{lemma:fact}`
  (lines 129–134), and Lemma `\ref{equivalent statements for consensus}` (lines 136–153).

## Formalization Notes

- In `main.tex` (Lemma `\ref{equivalent statements for consensus}`,
  condition 3), the consensus value of $Z_T$ is written as $n(n-1) - 2|E|$. Because diagonal pairs
  $(i, i)$ satisfy $(i, i) \notin E$ and each contribute $1$ to $Z_T$, the exact threshold is
  $|V|^2 - 2|E|$, formalized in `isConsensus_iff_disagreementPotential_eq`.
-/

public section

namespace Papers.arxiv_2307_01632

open SimpleGraph Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section PotentialMonotonicity

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma majorityUpdate_eq_of_self_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) {k j : V} (hk : majorityUpdate G x k j k = x k) :
    majorityUpdate G x k j = x := by
  ext i
  by_cases hik : i = k
  · subst hik
    exact hk
  · exact majorityUpdate_apply_of_ne G x hik

private lemma bool_ne_eq_not (a b : Bool) (hne : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | exact absurd rfl hne | rfl

private lemma disagreementPotential_decompose_at (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V → Bool) (k : V) :
    disagreementPotential G y =
      1 + 2 * (neighborOpinionCount G y k (!(y k)) +
        #{u ∈ Finset.univ.erase k | ¬G.Adj k u}) +
        ∑ a ∈ Finset.univ.erase k, ∑ b ∈ Finset.univ.erase k,
          if y a ≠ y b ∨ ¬G.Adj a b then 1 else 0 := by
  classical
  let f : V → V → ℕ := fun a b => if y a ≠ y b ∨ ¬G.Adj a b then 1 else 0
  have hsymm : ∀ a b : V, f a b = f b a := by
    intro a b
    simp only [f, ne_comm, adj_comm]
  have hrow_split :
      (∑ a : V, ∑ b : V, f a b) =
        (∑ b : V, f k b) + ∑ a ∈ Finset.univ.erase k, ∑ b : V, f a b :=
    (Finset.add_sum_erase Finset.univ (fun a => ∑ b : V, f a b) (Finset.mem_univ k)).symm
  have hfirst_row :
      (∑ b : V, f k b) = f k k + ∑ b ∈ Finset.univ.erase k, f k b :=
    (Finset.add_sum_erase Finset.univ (fun b => f k b) (Finset.mem_univ k)).symm
  have hother_rows :
      (∑ a ∈ Finset.univ.erase k, ∑ b : V, f a b) =
        (∑ a ∈ Finset.univ.erase k, f a k) +
          ∑ a ∈ Finset.univ.erase k, ∑ b ∈ Finset.univ.erase k, f a b := by
    have hinner : ∀ a ∈ Finset.univ.erase k,
        (∑ b : V, f a b) = f a k + ∑ b ∈ Finset.univ.erase k, f a b := fun a _ =>
      (Finset.add_sum_erase Finset.univ (fun b => f a b) (Finset.mem_univ k)).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hdiag : f k k = 1 := by
    simp [f]
  have hcol_eq :
      (∑ a ∈ Finset.univ.erase k, f a k) = ∑ u ∈ Finset.univ.erase k, f k u :=
    Finset.sum_congr rfl fun a _ => hsymm a k
  have hspoke_part :=
    (Finset.sum_filter_add_sum_filter_not (s := Finset.univ.erase k)
      (p := fun u => G.Adj k u) (f := fun u => f k u)).symm
  have hadj_filt :
      (Finset.univ.erase k).filter (fun u => G.Adj k u) = G.neighborFinset k := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
  have hadj_spoke :
      (∑ u ∈ (Finset.univ.erase k).filter (fun u => G.Adj k u), f k u) =
        neighborOpinionCount G y k (!(y k)) := by
    rw [hadj_filt, neighborOpinionCount_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hadj : G.Adj k u := (mem_neighborFinset G k u).mp hu
    simp only [f, hadj, not_true_eq_false, or_false]
    cases y k <;> cases y u <;> simp
  have hnonadj_spoke :
      (∑ u ∈ (Finset.univ.erase k).filter (fun u => ¬G.Adj k u), f k u) =
        #{u ∈ Finset.univ.erase k | ¬G.Adj k u} := by
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hadj : G.Adj k u <;> simp [f, hadj]
  rw [disagreementPotential_def]
  change (∑ a : V, ∑ b : V, f a b) = _
  rw [hrow_split, hfirst_row, hother_rows, hdiag, hcol_eq, hspoke_part, hadj_spoke, hnonadj_spoke]
  dsimp only [f]
  omega

/-- Exact one-step drop identity for the disagreement potential `Z_t`
(`main.tex`, Lemma `\ref{key}`). -/
theorem disagreementPotential_step_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (k j : V) :
    disagreementPotential G x - disagreementPotential G (majorityUpdate G x k j) =
      2 * (neighborOpinionCount G x k (majorityUpdate G x k j k) -
        neighborOpinionCount G x k (x k)) := by
  by_cases hk : majorityUpdate G x k j k = x k
  · have hxeq : majorityUpdate G x k j = x := majorityUpdate_eq_of_self_eq G x hk
    rw [hxeq, Nat.sub_self, Nat.sub_self, Nat.mul_zero]
  · let x' := majorityUpdate G x k j
    have hx'k : x' k = !(x k) := bool_ne_eq_not (x' k) (x k) hk
    have hnot_x'k : (!(x' k)) = x k := by
      rw [hx'k, Bool.not_not]
    have hcount_x' :
        neighborOpinionCount G x' k (!(x' k)) = neighborOpinionCount G x k (x k) := by
      rw [hnot_x'k, neighborOpinionCount_def, neighborOpinionCount_def]
      congr 1
      ext u
      simp only [Finset.mem_filter, mem_neighborFinset]
      refine and_congr_right fun hadj => ?_
      dsimp only [x']
      rw [majorityUpdate_apply_of_ne G x (G.ne_of_adj hadj).symm]
    have hoff_eq :
        (∑ a ∈ Finset.univ.erase k, ∑ b ∈ Finset.univ.erase k,
          if x' a ≠ x' b ∨ ¬G.Adj a b then 1 else 0) =
        (∑ a ∈ Finset.univ.erase k, ∑ b ∈ Finset.univ.erase k,
          if x a ≠ x b ∨ ¬G.Adj a b then 1 else 0) := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      simp only [x', majorityUpdate_apply_of_ne G x (Finset.ne_of_mem_erase ha),
        majorityUpdate_apply_of_ne G x (Finset.ne_of_mem_erase hb)]
    have hlt :
        neighborOpinionCount G x k (x k) < neighborOpinionCount G x k (x' k) :=
      ((majorityUpdate_self_ne_iff G x k j).mp hk).2
    change disagreementPotential G x - disagreementPotential G x' =
      2 * (neighborOpinionCount G x k (x' k) - neighborOpinionCount G x k (x k))
    rw [disagreementPotential_decompose_at G x k, disagreementPotential_decompose_at G x' k,
      hcount_x', hoff_eq, ← hx'k]
    omega

/-- Updating a single agent never increases the disagreement potential. -/
theorem disagreementPotential_majorityUpdate_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (k j : V) :
    disagreementPotential G (majorityUpdate G x k j) ≤ disagreementPotential G x := by
  by_cases hk : majorityUpdate G x k j k = x k
  · rw [majorityUpdate_eq_of_self_eq G x hk]
  · have hsub := disagreementPotential_step_sub G x k j
    have hlt := ((majorityUpdate_self_ne_iff G x k j).mp hk).2
    omega

/-- Any step that changes the opinion configuration decreases the disagreement potential by at
least `2`. -/
theorem disagreementPotential_add_two_le_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → Bool} {k j : V} (hne : majorityUpdate G x k j ≠ x) :
    disagreementPotential G (majorityUpdate G x k j) + 2 ≤ disagreementPotential G x := by
  have hk : majorityUpdate G x k j k ≠ x k := fun hk =>
    hne (majorityUpdate_eq_of_self_eq G x hk)
  have hsub := disagreementPotential_step_sub G x k j
  have hlt := ((majorityUpdate_self_ne_iff G x k j).mp hk).2
  omega

/-- The disagreement potential `Z_t` is nonincreasing along every imitation trajectory
(`main.tex`, Lemma `\ref{key}`). -/
theorem disagreementPotential_antitone (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (sel : ℕ → V × V) :
    Antitone fun t => disagreementPotential G (imitationTrajectory G x₀ sel t) :=
  antitone_nat_of_succ_le fun t => by
    rw [imitationTrajectory_succ]
    exact disagreementPotential_majorityUpdate_le G _ _ _

end PotentialMonotonicity

section Convergence

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma imitationTrajectory_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (sel : ℕ → V × V) (t n : ℕ) :
    imitationTrajectory G (imitationTrajectory G x₀ sel t) (fun k => sel (t + k)) n =
      imitationTrajectory G x₀ sel (t + n) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [imitationTrajectory_succ, ih, ← Nat.add_assoc, imitationTrajectory_succ]

/-- Every discrete-time imitation trajectory stabilizes after finitely many steps
(`main.tex`, Lemma `\ref{uniform convergence}`). -/
theorem eventually_imitationTrajectory_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (sel : ℕ → V × V) :
    ∃ t : ℕ, ∀ s ≥ t,
      imitationTrajectory G x₀ sel s = imitationTrajectory G x₀ sel (s + 1) := by
  suffices h : ∀ m : ℕ, ∀ x₀ : V → Bool, ∀ sel : ℕ → V × V,
      disagreementPotential G x₀ = m →
      ∃ t : ℕ, ∀ s ≥ t,
        imitationTrajectory G x₀ sel s = imitationTrajectory G x₀ sel (s + 1) from
    h (disagreementPotential G x₀) x₀ sel rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro x₀ sel hm
      classical
      by_cases hall : ∀ s : ℕ,
          imitationTrajectory G x₀ sel s = imitationTrajectory G x₀ sel (s + 1)
      · exact ⟨0, fun s _ => hall s⟩
      · have hex : ∃ s : ℕ,
            imitationTrajectory G x₀ sel s ≠ imitationTrajectory G x₀ sel (s + 1) := by
          push Not at hall
          exact hall
        let t₀ := Nat.find hex
        have hne : imitationTrajectory G x₀ sel t₀ ≠ imitationTrajectory G x₀ sel (t₀ + 1) :=
          Nat.find_spec hex
        have hsucc_ne :
            majorityUpdate G (imitationTrajectory G x₀ sel t₀) (sel t₀).1 (sel t₀).2 ≠
              imitationTrajectory G x₀ sel t₀ := by
          rw [← imitationTrajectory_succ]
          exact hne.symm
        have hdrop :
            disagreementPotential G (imitationTrajectory G x₀ sel (t₀ + 1)) + 2 ≤
              disagreementPotential G (imitationTrajectory G x₀ sel t₀) := by
          rw [imitationTrajectory_succ]
          exact disagreementPotential_add_two_le_of_ne G hsucc_ne
        have hanti :
            disagreementPotential G (imitationTrajectory G x₀ sel t₀) ≤
              disagreementPotential G x₀ := by
          simpa using disagreementPotential_antitone G x₀ sel (Nat.zero_le t₀)
        have hlt_m :
            disagreementPotential G (imitationTrajectory G x₀ sel (t₀ + 1)) < m := by
          omega
        obtain ⟨t₁, ht₁⟩ := ih _ hlt_m
          (imitationTrajectory G x₀ sel (t₀ + 1)) (fun k => sel (t₀ + 1 + k)) rfl
        refine ⟨t₀ + 1 + t₁, fun s hs => ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
        have hd : t₁ ≤ t₁ + d := Nat.le_add_right t₁ d
        have hstep := ht₁ (t₁ + d) hd
        rw [imitationTrajectory_add, imitationTrajectory_add] at hstep
        simpa [Nat.add_assoc] using hstep

/-- Almost-sure finite-time stabilization under `canonicalMeasure`
(`main.tex`, Lemma `\ref{uniform convergence}`). -/
theorem ae_eventually_imitationTrajectory_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    [MeasurableSpace V] (p : ℝ≥0) (hp : p ≤ 1) :
    ∀ᵐ ω ∂canonicalMeasure G p hp,
      ∃ t : ℕ, ∀ s ≥ t,
        imitationTrajectory G (canonicalInitOpinions ω) (fun n => canonicalSelection n ω) s =
          imitationTrajectory G (canonicalInitOpinions ω)
            (fun n => canonicalSelection n ω) (s + 1) :=
  Filter.Eventually.of_forall fun ω =>
    eventually_imitationTrajectory_eq G (canonicalInitOpinions ω) (fun n => canonicalSelection n ω)

/-- The disagreement potential at stabilization time is bounded above by the initial potential. -/
theorem disagreementPotential_stabilization_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Bool) (sel : ℕ → V × V) :
    disagreementPotential G
        (imitationTrajectory G x₀ sel
          (stabilizationTime G x₀ sel (eventually_imitationTrajectory_eq G x₀ sel))) ≤
      disagreementPotential G x₀ := by
  simpa using disagreementPotential_antitone G x₀ sel (Nat.zero_le _)

private lemma measurable_canonicalTrajectory (G : SimpleGraph V) [DecidableRel G.Adj]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (t : ℕ) :
    Measurable fun ω : CanonicalOmega V =>
      imitationTrajectory G (canonicalInitOpinions ω) (fun n => canonicalSelection n ω) t := by
  induction t with
  | zero =>
      have hfun :
          (fun ω : CanonicalOmega V =>
            imitationTrajectory G (canonicalInitOpinions ω)
              (fun n => canonicalSelection n ω) 0) = Prod.fst := by
        ext ω i
        simp [imitationTrajectory_zero, canonicalInitOpinions_def]
      rw [hfun]
      exact measurable_fst
  | succ t ih =>
      simp only [imitationTrajectory_succ]
      exact (Measurable.of_discrete
        (f := fun q : (V → Bool) × (V × V) => majorityUpdate G q.1 q.2.1 q.2.2)).comp
        (ih.prodMk (canonicalSelection_measurable t))

theorem measurable_canonicalStabilizedState (G : SimpleGraph V) [DecidableRel G.Adj]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] :
    Measurable fun ω : CanonicalOmega V =>
      imitationTrajectory G (canonicalInitOpinions ω) (fun n => canonicalSelection n ω)
        (stabilizationTime G (canonicalInitOpinions ω) (fun n => canonicalSelection n ω)
          (eventually_imitationTrajectory_eq G _ _)) := by
  intro s _
  have hs_union : s = ⋃ y ∈ s, ({y} : Set (V → Bool)) := (Set.biUnion_of_singleton s).symm
  rw [hs_union, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun y _ => ?_
  have hpre_eq :
      ((fun ω : CanonicalOmega V =>
        imitationTrajectory G (canonicalInitOpinions ω) (fun n => canonicalSelection n ω)
          (stabilizationTime G (canonicalInitOpinions ω) (fun n => canonicalSelection n ω)
            (eventually_imitationTrajectory_eq G _ _))) ⁻¹' {y}) =
        ⋃ N : ℕ, ⋂ t : ℕ, ⋂ (_ : N ≤ t),
          (fun ω : CanonicalOmega V =>
            imitationTrajectory G (canonicalInitOpinions ω)
              (fun n => canonicalSelection n ω) t) ⁻¹' {y} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_iInter]
    let x₀ := canonicalInitOpinions ω
    let sel := fun n => canonicalSelection n ω
    let hstab := eventually_imitationTrajectory_eq G x₀ sel
    let T := stabilizationTime G x₀ sel hstab
    constructor
    · intro hy
      refine ⟨T, fun t ht => ?_⟩
      change imitationTrajectory G x₀ sel t = y
      rw [imitationTrajectory_eq_of_ge_stabilizationTime G x₀ sel hstab ht]
      exact hy
    · rintro ⟨N, hN⟩
      have h1 : imitationTrajectory G x₀ sel (max N T) = y := hN (max N T) (Nat.le_max_left N T)
      rw [imitationTrajectory_eq_of_ge_stabilizationTime G x₀ sel hstab (Nat.le_max_right N T)]
        at h1
      exact h1
  rw [hpre_eq]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun t =>
    MeasurableSet.iInter fun _ => ?_
  exact measurable_canonicalTrajectory G t (MeasurableSet.singleton (y : V → Bool))

/-- Expected disagreement potential at the stabilization time is at most the initial expected
disagreement potential (`E[Z_T] ≤ E[Z_0]`). -/
theorem integral_disagreementPotential_stabilization_le (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (p : ℝ≥0) (hp : p ≤ 1) :
    (∫ ω : CanonicalOmega V,
      (disagreementPotential G
        (imitationTrajectory G (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)
          (stabilizationTime G (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)
            (eventually_imitationTrajectory_eq G _ _))) : ℝ) ∂canonicalMeasure G p hp) ≤
      ∫ ω : CanonicalOmega V,
        (disagreementPotential G (canonicalInitOpinions ω) : ℝ) ∂canonicalMeasure G p hp := by
  let μ := canonicalMeasure G p hp
  let potReal : (V → Bool) → ℝ := fun x => (disagreementPotential G x : ℝ)
  have hpot_meas : Measurable potReal := Measurable.of_discrete
  let f : CanonicalOmega V → ℝ := fun ω =>
    potReal
      (imitationTrajectory G (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)
        (stabilizationTime G (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)
          (eventually_imitationTrajectory_eq G _ _)))
  let g : CanonicalOmega V → ℝ := fun ω => potReal (canonicalInitOpinions ω)
  have hf_meas : Measurable f := hpot_meas.comp (measurable_canonicalStabilizedState G)
  have hg_meas : Measurable g := by
    have hinit : Measurable (canonicalInitOpinions (V := V)) := by
      have hfun : (canonicalInitOpinions (V := V)) = Prod.fst := by
        ext ω i
        exact canonicalInitOpinions_def ω i
      rw [hfun]
      exact measurable_fst
    exact hpot_meas.comp hinit
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable ((Fintype.card V : ℝ) ^ 2) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast disagreementPotential_le_sq G _
  have hg_int : Integrable g μ := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable ((Fintype.card V : ℝ) ^ 2) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast disagreementPotential_le_sq G _
  refine integral_mono hf_int hg_int fun ω => ?_
  exact_mod_cast disagreementPotential_stabilization_le G
    (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)

end Convergence

section LocalMajorityStability

variable {V : Type*} [Fintype V]

/-- Every agent has at least as many social neighbors sharing its opinion as opposing its
opinion (`main.tex`, Lemma `\ref{lemma:fact}`). -/
def IsLocallyMajorityStable (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : Prop :=
  ∀ i : V, neighborOpinionCount G x i (!(x i)) ≤ neighborOpinionCount G x i (x i)

theorem isLocallyMajorityStable_def (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    IsLocallyMajorityStable G x ↔
      ∀ i : V, neighborOpinionCount G x i (!(x i)) ≤ neighborOpinionCount G x i (x i) := by
  rw [IsLocallyMajorityStable]

@[simp]
theorem isLocallyMajorityStable_not (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    IsLocallyMajorityStable G (fun i => !(x i)) ↔ IsLocallyMajorityStable G x := by
  simp only [isLocallyMajorityStable_def, neighborOpinionCount_not]

private lemma ae_frequently_canonicalSelection_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (p : ℝ≥0) (hp : p ≤ 1)
    {i u : V} (hu : u ∈ G.neighborFinset i) :
    ∀ᵐ ω ∂canonicalMeasure G p hp, ∀ N : ℕ, ∃ t ≥ N, canonicalSelection t ω = (i, u) := by
  let μ := canonicalMeasure G p hp
  let E : ℕ → Set (CanonicalOmega V) := fun t => {ω | canonicalSelection t ω = (i, u)}
  have hEm : ∀ t : ℕ, MeasurableSet (E t) := fun t =>
    canonicalSelection_measurable t (MeasurableSet.singleton (i, u))
  have hEi : iIndepSet E μ :=
    (iIndepSet_iff_meas_biInter hEm).mpr fun s =>
      (canonicalSelection_iIndepFun G p hp).meas_biInter
        (fun t _ => ⟨{(i, u)}, MeasurableSet.singleton (i, u), rfl⟩)
  obtain ⟨c, hc_pos, hc_le⟩ := canonicalSelection_pos_prob G p hp hu
  have htsum_c : (∑' _ : ℕ, (c : ℝ≥0∞)) = ∞ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.coe_ne_zero.mpr hc_pos.ne')
  have htsum_E : (∑' t : ℕ, μ (E t)) = ∞ :=
    top_unique (htsum_c ▸ tsum_le_tsum hc_le)
  have hlim : μ (Filter.limsup E Filter.atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hEm hEi htsum_E
  have hlim_meas : MeasurableSet (Filter.limsup E Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n =>
      MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hEm m
  have hae_lim : ∀ᵐ ω ∂μ, ω ∈ Filter.limsup E Filter.atTop := by
    rw [ae_iff]
    change μ (Filter.limsup E Filter.atTop)ᶜ = 0
    rw [measure_compl hlim_meas (measure_ne_top μ _), hlim, measure_univ, tsub_self]
  filter_upwards [hae_lim] with ω hω
  exact Filter.frequently_atTop.mp (Filter.mem_limsup_iff_frequently_mem.mp hω)

/-- Almost surely under `canonicalMeasure`, the opinion configuration at the stabilization time `T`
is locally majority-stable (`main.tex`, Lemma `\ref{lemma:fact}`). -/
theorem ae_stabilization_isLocallyMajorityStable (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (p : ℝ≥0) (hp : p ≤ 1) :
    ∀ᵐ ω ∂canonicalMeasure G p hp,
      IsLocallyMajorityStable G
        (imitationTrajectory G (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)
          (stabilizationTime G (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)
            (eventually_imitationTrajectory_eq G _ _))) := by
  simp_rw [isLocallyMajorityStable_def]
  rw [ae_all_iff]
  intro i
  have hae_neighbors :
      ∀ᵐ ω ∂canonicalMeasure G p hp,
        ∀ u ∈ G.neighborFinset i, ∀ N : ℕ, ∃ t ≥ N, canonicalSelection t ω = (i, u) := by
    rw [ae_all_iff]
    intro u
    by_cases hu : u ∈ G.neighborFinset i
    · exact (ae_frequently_canonicalSelection_eq G p hp hu).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hu
  filter_upwards [hae_neighbors] with ω hfreq
  by_contra hnot
  push Not at hnot
  have hpos_opp :
      0 < #{u ∈ G.neighborFinset i |
        imitationTrajectory G (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)
          (stabilizationTime G (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)
            (eventually_imitationTrajectory_eq G _ _)) u =
        !(imitationTrajectory G (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)
          (stabilizationTime G (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)
            (eventually_imitationTrajectory_eq G _ _)) i)} := by
    rw [← neighborOpinionCount_def]
    exact Nat.zero_lt_of_lt hnot
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hpos_opp
  simp only [Finset.mem_filter] at hu_mem
  rcases hu_mem with ⟨hu_nbr, hu_opp⟩
  set x₀ := canonicalInitOpinions ω
  set sel := fun t => canonicalSelection t ω
  set T := stabilizationTime G x₀ sel (eventually_imitationTrajectory_eq G x₀ sel)
  obtain ⟨t, ht_ge, hsel⟩ := hfreq u hu_nbr T
  have hsel' : sel t = (i, u) := hsel
  have ht_eq : imitationTrajectory G x₀ sel t = imitationTrajectory G x₀ sel T :=
    imitationTrajectory_eq_of_ge_stabilizationTime G x₀ sel _ ht_ge
  have hsucc_eq : imitationTrajectory G x₀ sel (t + 1) = imitationTrajectory G x₀ sel T :=
    imitationTrajectory_eq_of_ge_stabilizationTime G x₀ sel _ (Nat.le_succ_of_le ht_ge)
  have hstep :
      majorityUpdate G (imitationTrajectory G x₀ sel T) i u =
        imitationTrajectory G x₀ sel T := by
    calc
      majorityUpdate G (imitationTrajectory G x₀ sel T) i u
        = majorityUpdate G (imitationTrajectory G x₀ sel t) (sel t).1 (sel t).2 := by
            rw [ht_eq, hsel']
      _ = imitationTrajectory G x₀ sel (t + 1) := (imitationTrajectory_succ G x₀ sel t).symm
      _ = imitationTrajectory G x₀ sel T := hsucc_eq
  have hself :
      majorityUpdate G (imitationTrajectory G x₀ sel T) i u i =
        imitationTrajectory G x₀ sel T i :=
    congrFun hstep i
  rw [majorityUpdate_apply_self] at hself
  have hcond :
      u ∈ G.neighborFinset i ∧
        neighborOpinionCount G (imitationTrajectory G x₀ sel T) i
          (imitationTrajectory G x₀ sel T i) <
          neighborOpinionCount G (imitationTrajectory G x₀ sel T) i
            (imitationTrajectory G x₀ sel T u) := by
    refine ⟨hu_nbr, ?_⟩
    rw [hu_opp]
    exact hnot
  split_ifs at hself
  rw [hu_opp] at hself
  exact Bool.not_ne_self _ hself

end LocalMajorityStability

section ConsensusEquivalences

variable {V : Type*}

/-- On a finite graph, all adjacent vertices hold equal opinions if and only if the disagreement
potential attains its minimum `|V|^2 - 2|E|`
(`main.tex`, Lemma `\ref{equivalent statements for consensus}`). -/
theorem adj_eq_iff_disagreementPotential_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) :
    (∀ i j : V, G.Adj i j → x i = x j) ↔
      disagreementPotential G x = (Fintype.card V) ^ 2 - 2 * #G.edgeFinset := by
  have hdeg_le : 2 * #G.edgeFinset ≤ (Fintype.card V) ^ 2 := by
    rw [← sum_degrees_eq_twice_card_edges]
    calc
      (∑ i : V, G.degree i) ≤ ∑ _i : V, Fintype.card V :=
        Finset.sum_le_sum fun i _ => (G.degree_lt_card_verts i).le
      _ = (Fintype.card V) ^ 2 := by
        simp [sq]
  rw [disagreementPotential_eq_sum_add G x]
  have hzero_iff :
      (∑ i : V, #{j ∈ G.neighborFinset i | x i ≠ x j}) +
          (Fintype.card V) ^ 2 - 2 * #G.edgeFinset =
        (Fintype.card V) ^ 2 - 2 * #G.edgeFinset ↔
        (∑ i : V, #{j ∈ G.neighborFinset i | x i ≠ x j}) = 0 := by
    omega
  rw [hzero_iff, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    mem_neighborFinset, ne_eq, not_not]

/-- On a connected graph, global consensus is equivalent to agreement across every edge
(`main.tex`, Lemma `\ref{equivalent statements for consensus}`). -/
theorem isConsensus_iff_adj_eq {G : SimpleGraph V} (hconn : G.Connected) (x : V → Bool) :
    IsConsensus x ↔ ∀ i j : V, G.Adj i j → x i = x j := by
  rw [isConsensus_def]
  refine ⟨fun h i j _ => h i j, fun hadj i j => ?_⟩
  obtain ⟨p⟩ := hconn i j
  induction p with
  | nil => rfl
  | @cons u v w huv _ ih => exact (hadj u v huv).trans ih

/-- On a connected finite graph, global consensus is equivalent to the disagreement potential
attaining `|V|^2 - 2|E|`
(`main.tex`, Lemma `\ref{equivalent statements for consensus}`). -/
theorem isConsensus_iff_disagreementPotential_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (x : V → Bool) :
    IsConsensus x ↔
      disagreementPotential G x = (Fintype.card V) ^ 2 - 2 * #G.edgeFinset :=
  (isConsensus_iff_adj_eq hconn x).trans (adj_eq_iff_disagreementPotential_eq G x)

/-- On a connected finite graph, any non-consensus configuration has at least `2` disagreeing
oriented neighbor pairs (`∑_i #{j ∈ N_i : x_i ≠ x_j} ≥ 2`). -/
theorem two_le_sum_disagreeing_neighbors_of_not_isConsensus [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {x : V → Bool} (hnot : ¬IsConsensus x) :
    2 ≤ ∑ i : V, #{j ∈ G.neighborFinset i | x i ≠ x j} := by
  classical
  rw [isConsensus_iff_adj_eq hconn x] at hnot
  push Not at hnot
  obtain ⟨i, j, hadj, hne⟩ := hnot
  have hij : i ≠ j := G.ne_of_adj hadj
  have hj_pos : 1 ≤ #{u ∈ G.neighborFinset i | x i ≠ x u} :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨(mem_neighborFinset G i j).mpr hadj, hne⟩⟩
  have hi_pos : 1 ≤ #{u ∈ G.neighborFinset j | x j ≠ x u} :=
    Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨(mem_neighborFinset G j i).mpr hadj.symm, hne.symm⟩⟩
  calc
    2 ≤ #{u ∈ G.neighborFinset i | x i ≠ x u} + #{u ∈ G.neighborFinset j | x j ≠ x u} := by
        omega
    _ = ∑ v ∈ ({i, j} : Finset V), #{u ∈ G.neighborFinset v | x v ≠ x u} := by
        rw [Finset.sum_pair hij]
    _ ≤ ∑ v : V, #{u ∈ G.neighborFinset v | x v ≠ x u} :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ {i, j})

end ConsensusEquivalences

end Papers.arxiv_2307_01632
