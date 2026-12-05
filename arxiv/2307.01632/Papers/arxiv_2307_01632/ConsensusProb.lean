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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2307_01632.Dynamics
public import Papers.arxiv_2307_01632.SpecialGraphs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Majority-Based Imitation Model: Consensus Probability Bounds

This module formalizes the main consensus probability theorems of `arXiv:2307.01632v1`:
almost-sure consensus on complete graphs (`P(𝒞) = 1`), the general lower bound
`P(𝒞) ≥ 1 - 2 p (1 - p) |E|` on finite connected graphs, and the edge/tree corollaries when
`p ≤ 1 / (2|E|)`.

## Main declarations

- `Papers.arxiv_2307_01632.ae_complete_isConsensus` and
  `Papers.arxiv_2307_01632.consensusEvent_prob_complete`: almost-sure consensus and unit
  consensus probability on complete graphs.
- `Papers.arxiv_2307_01632.consensusEvent_prob_ge`: general lower bound
  `P(𝒞) ≥ 1 - 2 p (1 - p) |E|` on finite connected social graphs.
- `Papers.arxiv_2307_01632.isTree_iff_card_edgeFinset_eq`,
  `Papers.arxiv_2307_01632.consensusEvent_prob_ge_inv_two_mul_edges`, and
  `Papers.arxiv_2307_01632.consensusEvent_prob_ge_inv_two_mul_verts_sub_one_of_isTree`:
  tree edge-count characterization and `1 / (2|E|)` / `1 / (2(n - 1))` consensus lower bounds.
- `Papers.arxiv_2307_01632.disagreementPotential_complete_two_const_ne`: concrete counterexample
  showing `Z(K₂, 1) = 2 ≠ 2(2 - 1) - 2|E| = 0`.

## Source correspondence

- `main.tex` (`arXiv:2307.01632v1`), Section 2:
  Theorem 1 (lines 90–92) and Corollary 2 (lines 94–97);
  Section 3: Lemma 7 (lines 155–168) and Proof of Theorem 1 (lines 187–198).
-/

public section

namespace Papers.arxiv_2307_01632

open SimpleGraph Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section EventMeasurability

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]

private lemma measurableSet_consensusEvent (G : SimpleGraph V) [DecidableRel G.Adj] :
    MeasurableSet
      (consensusEvent G canonicalInitOpinions canonicalSelection
        (fun ω' => eventually_imitationTrajectory_eq G
          (canonicalInitOpinions ω') (fun t => canonicalSelection t ω'))) := by
  have hpre :
      consensusEvent G canonicalInitOpinions canonicalSelection
        (fun ω' => eventually_imitationTrajectory_eq G
          (canonicalInitOpinions ω') (fun t => canonicalSelection t ω')) =
        (fun ω : CanonicalOmega V =>
          imitationTrajectory G (canonicalInitOpinions ω) (fun n => canonicalSelection n ω)
            (stabilizationTime G (canonicalInitOpinions ω) (fun n => canonicalSelection n ω)
              (eventually_imitationTrajectory_eq G _ _))) ⁻¹' {x : V → Bool | IsConsensus x} := by
    ext ω
    exact mem_consensusEvent_iff G _ _ _ _
  rw [hpre]
  exact measurable_canonicalStabilizedState G MeasurableSet.of_discrete

end EventMeasurability

section CompleteConsensus

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- On the complete graph `⊤`, consensus is reached at the stabilization time almost surely
(`main.tex`, Lemma 7). -/
theorem ae_complete_isConsensus (p : ℝ≥0) (hp : p ≤ 1) :
    ∀ᵐ ω ∂canonicalMeasure (⊤ : SimpleGraph V) p hp,
      ω ∈ consensusEvent (⊤ : SimpleGraph V) canonicalInitOpinions canonicalSelection
        (fun ω' => eventually_imitationTrajectory_eq (⊤ : SimpleGraph V)
          (canonicalInitOpinions ω') (fun t => canonicalSelection t ω')) := by
  filter_upwards [ae_stabilization_isLocallyMajorityStable (⊤ : SimpleGraph V) p hp] with ω hstab
  rw [mem_consensusEvent_iff]
  rw [isLocallyMajorityStable_def] at hstab
  exact complete_isConsensus_of_locallyStable _ hstab

/-- On the complete graph `⊤`, the consensus event has probability `1`
(`main.tex`, Theorem 1, first part). -/
theorem consensusEvent_prob_complete (p : ℝ≥0) (hp : p ≤ 1) :
    (canonicalMeasure (⊤ : SimpleGraph V) p hp).real
      (consensusEvent (⊤ : SimpleGraph V) canonicalInitOpinions canonicalSelection
        (fun ω' => eventually_imitationTrajectory_eq (⊤ : SimpleGraph V)
          (canonicalInitOpinions ω') (fun t => canonicalSelection t ω'))) = 1 := by
  let μ := canonicalMeasure (⊤ : SimpleGraph V) p hp
  let C := consensusEvent (⊤ : SimpleGraph V) canonicalInitOpinions canonicalSelection
    (fun ω' => eventually_imitationTrajectory_eq (⊤ : SimpleGraph V)
      (canonicalInitOpinions ω') (fun t => canonicalSelection t ω'))
  have hcompl_zero : μ Cᶜ = 0 := ae_iff.mp (ae_complete_isConsensus p hp)
  have hmeas : MeasurableSet C := measurableSet_consensusEvent (⊤ : SimpleGraph V)
  have hC_one : μ C = 1 := by
    have hsum := measure_add_measure_compl hmeas (μ := μ)
    rw [hcompl_zero, add_zero, measure_univ] at hsum
    exact hsum
  change (μ C).toReal = 1
  rw [hC_one, ENNReal.toReal_one]

end CompleteConsensus

section InitialDisagreement

variable {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]

private lemma canonicalInitOpinions_prob_false (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ≥0) (hp : p ≤ 1) (i : V) :
    (canonicalMeasure G p hp).real {ω | canonicalInitOpinions ω i = false} = 1 - (p : ℝ) := by
  have hm : MeasurableSet {ω : CanonicalOmega V | canonicalInitOpinions ω i = true} :=
    canonicalInitOpinions_measurable i (MeasurableSet.singleton true)
  have hcompl :
      {ω : CanonicalOmega V | canonicalInitOpinions ω i = false} =
        {ω : CanonicalOmega V | canonicalInitOpinions ω i = true}ᶜ := by
    ext ω
    cases canonicalInitOpinions ω i <;> simp
  rw [hcompl, measureReal_compl hm, probReal_univ, canonicalInitOpinions_prob_true]

private lemma canonicalInitOpinions_prob_eq_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ≥0) (hp : p ≤ 1) {i j : V} (hij : i ≠ j) (bi bj : Bool) :
    (canonicalMeasure G p hp).real
      ({ω | canonicalInitOpinions ω i = bi} ∩ {ω | canonicalInitOpinions ω j = bj}) =
      (canonicalMeasure G p hp).real {ω | canonicalInitOpinions ω i = bi} *
        (canonicalMeasure G p hp).real {ω | canonicalInitOpinions ω j = bj} := by
  classical
  let s : Finset V := {i, j}
  let A : V → Set (CanonicalOmega V) := fun k =>
    if k = i then {ω | canonicalInitOpinions ω i = bi}
    else {ω | canonicalInitOpinions ω j = bj}
  have hA_meas : ∀ k ∈ s,
      MeasurableSet[(inferInstance : MeasurableSpace Bool).comap
        (fun ω : CanonicalOmega V => canonicalInitOpinions ω k)] (A k) := by
    intro k hk
    by_cases hki : k = i
    · subst hki
      refine ⟨{bi}, MeasurableSet.singleton bi, ?_⟩
      ext ω
      simp [A]
    · have hkj : k = j := by
        simpa [s, hki] using hk
      subst hkj
      refine ⟨{bj}, MeasurableSet.singleton bj, ?_⟩
      ext ω
      simp [A, Ne.symm hij]
  have hinter : (⋂ k ∈ s, A k) =
      {ω | canonicalInitOpinions ω i = bi} ∩ {ω | canonicalInitOpinions ω j = bj} := by
    ext ω
    simp [s, A, Ne.symm hij]
  have hind := (canonicalInitOpinions_iIndepFun G p hp).meas_biInter hA_meas
  rw [hinter, Finset.prod_pair hij] at hind
  simp only [A, ↓reduceIte, Ne.symm hij] at hind
  simp only [Measure.real, hind, ENNReal.toReal_mul]

/-- At `t = 0`, any two distinct vertices hold differing opinions with probability `2 p (1 - p)`. -/
theorem canonicalInitOpinions_prob_ne_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ≥0) (hp : p ≤ 1) {i j : V} (hij : i ≠ j) :
    (canonicalMeasure G p hp).real {ω | canonicalInitOpinions ω i ≠ canonicalInitOpinions ω j} =
      2 * (p : ℝ) * (1 - (p : ℝ)) := by
  let E₁ : Set (CanonicalOmega V) :=
    {ω | canonicalInitOpinions ω i = true} ∩ {ω | canonicalInitOpinions ω j = false}
  let E₂ : Set (CanonicalOmega V) :=
    {ω | canonicalInitOpinions ω i = false} ∩ {ω | canonicalInitOpinions ω j = true}
  have hunion : {ω : CanonicalOmega V | canonicalInitOpinions ω i ≠ canonicalInitOpinions ω j} =
      E₁ ∪ E₂ := by
    ext ω
    cases h1 : canonicalInitOpinions ω i <;> cases h2 : canonicalInitOpinions ω j <;>
      simp [E₁, E₂, h1, h2]
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have h := h1.1.symm.trans h2.1
    cases h
  have hE₂_meas : MeasurableSet E₂ :=
    (canonicalInitOpinions_measurable i (MeasurableSet.singleton false)).inter
      (canonicalInitOpinions_measurable j (MeasurableSet.singleton true))
  rw [hunion, measureReal_union hdisj hE₂_meas,
    canonicalInitOpinions_prob_eq_pair G p hp hij true false,
    canonicalInitOpinions_prob_eq_pair G p hp hij false true,
    canonicalInitOpinions_prob_true, canonicalInitOpinions_prob_false,
    canonicalInitOpinions_prob_false, canonicalInitOpinions_prob_true]
  ring

/-- Exact expected value of the initial disagreement potential `E[Z_0]`:
`E[Z_0] = 4 p (1 - p) |E| + |V|^2 - 2|E|`. -/
theorem integral_disagreementPotential_init (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ≥0) (hp : p ≤ 1) :
    (∫ ω : CanonicalOmega V,
      (disagreementPotential G (canonicalInitOpinions ω) : ℝ) ∂canonicalMeasure G p hp) =
      4 * (p : ℝ) * (1 - (p : ℝ)) * (#G.edgeFinset : ℝ) +
        ((Fintype.card V : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ)) := by
  classical
  let μ := canonicalMeasure G p hp
  have hdeg_le : 2 * #G.edgeFinset ≤ (Fintype.card V) ^ 2 := by
    rw [← sum_degrees_eq_twice_card_edges]
    calc
      (∑ i : V, G.degree i) ≤ ∑ _i : V, Fintype.card V :=
        Finset.sum_le_sum fun i _ => (G.degree_lt_card_verts i).le
      _ = (Fintype.card V) ^ 2 := by
        simp [sq]
  let c : ℝ := (Fintype.card V : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ)
  let indPair : V → V → CanonicalOmega V → ℝ := fun i j =>
    {ω : CanonicalOmega V | canonicalInitOpinions ω i ≠ canonicalInitOpinions ω j}.indicator
      (fun _ => (1 : ℝ))
  have hindPair_meas : ∀ i j : V, Measurable (indPair i j) := fun i j =>
    measurable_const.indicator
      ((MeasurableSet.of_discrete (s := {q : Bool × Bool | q.1 ≠ q.2})).preimage
        ((canonicalInitOpinions_measurable i).prodMk (canonicalInitOpinions_measurable j)))
  have hindPair_int : ∀ i j : V, Integrable (indPair i j) μ := by
    intro i j
    refine Integrable.of_bound (hindPair_meas i j).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    simp only [indPair, Set.indicator_apply, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hpointwise : ∀ ω : CanonicalOmega V,
      (disagreementPotential G (canonicalInitOpinions ω) : ℝ) =
        (∑ i : V, ∑ j ∈ G.neighborFinset i, indPair i j ω) + c := by
    intro ω
    rw [disagreementPotential_eq_sum_add G (canonicalInitOpinions ω),
      Nat.cast_sub (by omega : 2 * #G.edgeFinset ≤
        (∑ i : V, #{j ∈ G.neighborFinset i |
          canonicalInitOpinions ω i ≠ canonicalInitOpinions ω j}) + (Fintype.card V) ^ 2),
      Nat.cast_add, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, add_sub_assoc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hne : canonicalInitOpinions ω i ≠ canonicalInitOpinions ω j <;>
      simp [indPair, hne]
  have hsub_inner_int : ∀ (i : V) (s : Finset V),
      Integrable (fun ω : CanonicalOmega V => ∑ j ∈ s, indPair i j ω) μ := by
    intro i s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hindPair_int i a).add ih
  have hsub_outer_int : ∀ s : Finset V,
      Integrable (fun ω : CanonicalOmega V =>
        ∑ i ∈ s, ∑ j ∈ G.neighborFinset i, indPair i j ω) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hsub_inner_int a (G.neighborFinset a)).add ih
  have houter_eval :
      (∫ ω : CanonicalOmega V, ∑ i : V, ∑ j ∈ G.neighborFinset i, indPair i j ω ∂μ) =
        ∑ i : V, ∫ ω : CanonicalOmega V, ∑ j ∈ G.neighborFinset i, indPair i j ω ∂μ := by
    induction (Finset.univ : Finset V) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (hsub_inner_int a (G.neighborFinset a)) (hsub_outer_int s), ih]
  simp_rw [hpointwise]
  rw [integral_add (hsub_outer_int Finset.univ) (integrable_const c), integral_const,
    probReal_univ, one_smul, houter_eval]
  have hinner_int : ∀ i : V,
      (∫ ω : CanonicalOmega V, ∑ j ∈ G.neighborFinset i, indPair i j ω ∂μ) =
        (G.degree i : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ))) := by
    intro i
    have hsum_i :
        (∫ ω : CanonicalOmega V, ∑ j ∈ G.neighborFinset i, indPair i j ω ∂μ) =
          ∑ j ∈ G.neighborFinset i, ∫ ω : CanonicalOmega V, indPair i j ω ∂μ := by
      induction (G.neighborFinset i) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [integral_add (hindPair_int i a) (hsub_inner_int i s), ih]
    rw [hsum_i]
    have hterm : ∀ j ∈ G.neighborFinset i,
        (∫ ω : CanonicalOmega V, indPair i j ω ∂μ) = 2 * (p : ℝ) * (1 - (p : ℝ)) := by
      intro j hj
      have hadj : G.Adj i j := (mem_neighborFinset G i j).mp hj
      have hm : MeasurableSet
          {ω : CanonicalOmega V | canonicalInitOpinions ω i ≠ canonicalInitOpinions ω j} :=
        (MeasurableSet.of_discrete (s := {q : Bool × Bool | q.1 ≠ q.2})).preimage
          ((canonicalInitOpinions_measurable i).prodMk (canonicalInitOpinions_measurable j))
      rw [integral_indicator_const 1 hm, smul_eq_mul, mul_one]
      exact canonicalInitOpinions_prob_ne_of_ne G p hp (G.ne_of_adj hadj)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  simp_rw [hinner_int, ← Finset.sum_mul]
  have hdeg_sum_real : (∑ i : V, (G.degree i : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast sum_degrees_eq_twice_card_edges G
  rw [hdeg_sum_real]
  dsimp only [c]
  ring

end InitialDisagreement

section GeneralLowerBound

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- Lower bound on the consensus probability for any finite connected social graph:
`P(𝒞) ≥ 1 - 2 p (1 - p) |E|`
(`main.tex`, Theorem 1, second part). -/
theorem consensusEvent_prob_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (p : ℝ≥0) (hp : p ≤ 1) :
    1 - 2 * (p : ℝ) * (1 - (p : ℝ)) * (#G.edgeFinset : ℝ) ≤
      (canonicalMeasure G p hp).real
        (consensusEvent G canonicalInitOpinions canonicalSelection
          (fun ω' => eventually_imitationTrajectory_eq G
            (canonicalInitOpinions ω') (fun t => canonicalSelection t ω'))) := by
  let μ := canonicalMeasure G p hp
  let C : Set (CanonicalOmega V) :=
    consensusEvent G canonicalInitOpinions canonicalSelection
      (fun ω' => eventually_imitationTrajectory_eq G
        (canonicalInitOpinions ω') (fun t => canonicalSelection t ω'))
  let xT : CanonicalOmega V → V → Bool := fun ω =>
    imitationTrajectory G (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)
      (stabilizationTime G (canonicalInitOpinions ω) (fun t => canonicalSelection t ω)
        (eventually_imitationTrajectory_eq G _ _))
  have hC_meas : MeasurableSet C := measurableSet_consensusEvent G
  have hdeg_le : 2 * #G.edgeFinset ≤ (Fintype.card V) ^ 2 := by
    rw [← sum_degrees_eq_twice_card_edges]
    calc
      (∑ i : V, G.degree i) ≤ ∑ _i : V, Fintype.card V :=
        Finset.sum_le_sum fun i _ => (G.degree_lt_card_verts i).le
      _ = (Fintype.card V) ^ 2 := by
        simp [sq]
  let c : ℝ := (Fintype.card V : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ)
  let disag : CanonicalOmega V → ℝ := fun ω =>
    ((∑ i : V, #{j ∈ G.neighborFinset i | xT ω i ≠ xT ω j} : ℕ) : ℝ)
  have hdisag_meas : Measurable disag :=
    (Measurable.of_discrete
      (f := fun x : V → Bool => ((∑ i : V, #{j ∈ G.neighborFinset i | x i ≠ x j} : ℕ) : ℝ))).comp
      (measurable_canonicalStabilizedState G)
  have hdisag_int : Integrable disag μ := by
    refine Integrable.of_bound hdisag_meas.aestronglyMeasurable ((Fintype.card V : ℝ) ^ 2) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle_pot :
        (∑ i : V, #{j ∈ G.neighborFinset i | xT ω i ≠ xT ω j}) ≤
          disagreementPotential G (xT ω) := by
      rw [disagreementPotential_eq_sum_add G (xT ω)]
      omega
    exact (Nat.cast_le.mpr hle_pot).trans (by exact_mod_cast disagreementPotential_le_sq G (xT ω))
  let lhs : CanonicalOmega V → ℝ := Cᶜ.indicator (fun _ => (2 : ℝ))
  have hlhs_int : Integrable lhs μ :=
    (integrable_const (2 : ℝ)).indicator hC_meas.compl
  have hpointwise : ∀ ω : CanonicalOmega V, lhs ω ≤ disag ω := by
    intro ω
    by_cases hω : ω ∈ C
    · have hnot : ω ∉ Cᶜ := Set.notMem_compl_iff.mpr hω
      simp only [lhs, Set.indicator_of_notMem hnot, disag]
      exact Nat.cast_nonneg _
    · have hmem : ω ∈ Cᶜ := hω
      simp only [lhs, Set.indicator_of_mem hmem, disag]
      have hnot_cons : ¬IsConsensus (xT ω) := by
        simpa [C, xT, mem_consensusEvent_iff] using hω
      exact_mod_cast two_le_sum_disagreeing_neighbors_of_not_isConsensus hconn hnot_cons
  have hint_mono : (∫ ω : CanonicalOmega V, lhs ω ∂μ) ≤ ∫ ω : CanonicalOmega V, disag ω ∂μ :=
    integral_mono hlhs_int hdisag_int hpointwise
  have hlhs_eval : (∫ ω : CanonicalOmega V, lhs ω ∂μ) = 2 * (1 - μ.real C) := by
    simp only [lhs]
    rw [integral_indicator_const (2 : ℝ) hC_meas.compl, smul_eq_mul, measureReal_compl hC_meas,
      probReal_univ]
    ring
  have hpot_split : ∀ ω : CanonicalOmega V,
      (disagreementPotential G (xT ω) : ℝ) = disag ω + c := by
    intro ω
    rw [disagreementPotential_eq_sum_add G (xT ω),
      Nat.cast_sub (by omega : 2 * #G.edgeFinset ≤
        (∑ i : V, #{j ∈ G.neighborFinset i | xT ω i ≠ xT ω j}) + (Fintype.card V) ^ 2),
      Nat.cast_add]
    simp [disag, c, add_sub_assoc]
  have hdisag_eval :
      (∫ ω : CanonicalOmega V, disag ω ∂μ) + c =
        ∫ ω : CanonicalOmega V, (disagreementPotential G (xT ω) : ℝ) ∂μ := by
    simp_rw [hpot_split]
    rw [integral_add hdisag_int (integrable_const c), integral_const]
    simp
  have hstop := integral_disagreementPotential_stabilization_le G p hp
  have hinit := integral_disagreementPotential_init G p hp
  have hchain : 2 * (1 - μ.real C) ≤ 4 * (p : ℝ) * (1 - (p : ℝ)) * (#G.edgeFinset : ℝ) := by
    linarith
  linarith

end GeneralLowerBound

section TreeAndEdgeCorollaries

variable {V : Type*} [Fintype V]

/-- A finite connected simple graph `G` is a tree if and only if
`#G.edgeFinset + 1 = Fintype.card V`
(`main.tex`, Section 2, remark preceding Corollary 2). -/
theorem isTree_iff_card_edgeFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    G.IsTree ↔ #G.edgeFinset + 1 = Fintype.card V := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  exact ⟨fun h => h.2, fun h => ⟨hconn, h⟩⟩

/-- When `p ≤ 1 / (2|E|)` on a finite connected social graph with at least one edge, the consensus
probability satisfies `P(𝒞) ≥ 1 / (2|E|)`
(`main.tex`, Section 2, Corollary 2, first part). -/
theorem consensusEvent_prob_ge_inv_two_mul_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (hconn : G.Connected) (hedge : 1 ≤ #G.edgeFinset)
    (p : ℝ≥0) (hp : p ≤ 1) (hp_le : (p : ℝ) ≤ 1 / (2 * (#G.edgeFinset : ℝ))) :
    1 / (2 * (#G.edgeFinset : ℝ)) ≤
      (canonicalMeasure G p hp).real
        (consensusEvent G canonicalInitOpinions canonicalSelection
          (fun ω' => eventually_imitationTrajectory_eq G
            (canonicalInitOpinions ω') (fun t => canonicalSelection t ω'))) := by
  have hprob := consensusEvent_prob_ge G hconn p hp
  have he_pos : (0 : ℝ) < (#G.edgeFinset : ℝ) := Nat.cast_pos.mpr (by omega)
  have he_ge_one : (1 : ℝ) ≤ (#G.edgeFinset : ℝ) := Nat.one_le_cast.mpr hedge
  have h2e_pos : (0 : ℝ) < 2 * (#G.edgeFinset : ℝ) := by linarith
  have h2e_ge_two : (2 : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) := by linarith
  have hfac1 : 0 ≤ 1 / (2 * (#G.edgeFinset : ℝ)) - (p : ℝ) := sub_nonneg.mpr hp_le
  have hinv_le_half : 1 / (2 * (#G.edgeFinset : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2e_pos (by norm_num)]
    linarith
  have hfac2 : 0 ≤ 1 - 1 / (2 * (#G.edgeFinset : ℝ)) - (p : ℝ) := by linarith
  have hprod_nonneg :
      0 ≤ 2 * (#G.edgeFinset : ℝ) *
        (1 / (2 * (#G.edgeFinset : ℝ)) - (p : ℝ)) *
        (1 - 1 / (2 * (#G.edgeFinset : ℝ)) - (p : ℝ)) := by
    positivity
  have hid :
      1 - 2 * (p : ℝ) * (1 - (p : ℝ)) * (#G.edgeFinset : ℝ) - 1 / (2 * (#G.edgeFinset : ℝ)) =
        2 * (#G.edgeFinset : ℝ) *
          (1 / (2 * (#G.edgeFinset : ℝ)) - (p : ℝ)) *
          (1 - 1 / (2 * (#G.edgeFinset : ℝ)) - (p : ℝ)) := by
    field_simp
    ring
  linarith

/-- In particular, when `G` is a finite tree on `n ≥ 2` vertices and `p ≤ 1 / (2(n - 1))`, the
consensus probability satisfies `P(𝒞) ≥ 1 / (2(n - 1))`
(`main.tex`, Section 2, Corollary 2, second part). -/
theorem consensusEvent_prob_ge_inv_two_mul_verts_sub_one_of_isTree
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (htree : G.IsTree) (hn : 2 ≤ Fintype.card V)
    (p : ℝ≥0) (hp : p ≤ 1) (hp_le : (p : ℝ) ≤ 1 / (2 * ((Fintype.card V : ℝ) - 1))) :
    1 / (2 * ((Fintype.card V : ℝ) - 1)) ≤
      (canonicalMeasure G p hp).real
        (consensusEvent G canonicalInitOpinions canonicalSelection
          (fun ω' => eventually_imitationTrajectory_eq G
            (canonicalInitOpinions ω') (fun t => canonicalSelection t ω'))) := by
  have hcard : #G.edgeFinset + 1 = Fintype.card V := htree.card_edgeFinset
  have hedge : 1 ≤ #G.edgeFinset := by omega
  have he_real : (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have hcast : (#G.edgeFinset : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  rw [← he_real] at hp_le ⊢
  exact consensusEvent_prob_ge_inv_two_mul_edges G htree.connected hedge p hp hp_le

end TreeAndEdgeCorollaries

section ErrataCounterexample

/-- Concrete counterexample on `K₂` (`n = 2`, `|E| = 1`, connected) with constant `true` opinions:
`Z(K₂, 1) = 2 = n^2 - 2|E|`, refuting the formula `n(n - 1) - 2|E| = 0` written in
`main.tex` (Lemma 6, equation (1)). -/
theorem disagreementPotential_complete_two_const_ne :
    let G : SimpleGraph (Fin 2) := ⊤
    let x : Fin 2 → Bool := fun _ => true
    IsConsensus x ∧
      disagreementPotential G x = 2 ∧
      disagreementPotential G x ≠
        Fintype.card (Fin 2) * (Fintype.card (Fin 2) - 1) - 2 * #G.edgeFinset := by
  refine ⟨(isConsensus_def _).mpr fun _ _ => rfl, ?_, ?_⟩ <;>
    · simp only [disagreementPotential_def]
      decide

end ErrataCounterexample

end Papers.arxiv_2307_01632
