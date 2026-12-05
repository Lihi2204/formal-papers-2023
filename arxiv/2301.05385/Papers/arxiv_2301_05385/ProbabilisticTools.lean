module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Weighted Domination and Colouring in Random Graphs", arXiv:2301.05385 (v1),
https://arxiv.org/abs/2301.05385. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2301.05385/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.Moments.Rosenthal
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Probabilistic Concentration and Moment Prerequisites for Constrained and Weighted Colouring

This module establishes the combinatorial pair-finset encodings, edge-indicator independence and
Chernoff concentration bounds under `SimpleGraph.inhomogeneousRandomMeasure`, and moment-based
tail inequalities for independent identically distributed edge weights used in the constrained and
weighted colouring proofs of `arXiv:2301.05385`:

1. **Induced and incident pair finsets and edge indicators**:
   `SimpleGraph.inducedPairs`, `SimpleGraph.incidentPairs`, and `SimpleGraph.edgeIndicator`, with
   cardinalities `U.card.choose 2` and `Fintype.card V - 1`, bridges to induced edge counts,
   `SimpleGraph.inducedAverageDegree`, vertex degrees, and `SimpleGraph.IsIndepSet`.
2. **Independence and multiplicative deviation bounds under `inhomogeneousRandomMeasure`**:
   mutual independence and expectations of edge indicators, upper, lower, and two-sided relative
   deviation bounds with rate `(ε ^ 2 / 4) * μS` for `0 ≤ ε ≤ 1 / 2`, exact and exponential
   stable-set probability bounds, and vertex-degree and total-edge-count specializations.
3. **Moment integrability and tail inequalities for independent weights**:
   `L^k`–moment integrability equivalences (`ProbabilityTheory.memLp_natCast_iff_integrable_pow`
   and `ProbabilityTheory.memLp_two_mul_iff_integrable_pow`), uniform `O(t ^ (-s))` upper-tail
   bound via Rosenthal's inequality at exponent `2 * s`, Chebyshev upper-tail bound for sums of
   square-integrable weights, and `s`-th moment union bound for the maximum weight over a finite
   index set.

## Main declarations

- `SimpleGraph.inducedPairs`, `SimpleGraph.inducedPairs_def`, `SimpleGraph.mem_inducedPairs_iff`,
  `SimpleGraph.inducedPairs_subset_nonDiagSym2Finset`, `SimpleGraph.card_inducedPairs`,
  `SimpleGraph.card_edgeFinset_inter_inducedPairs`,
  `SimpleGraph.inducedAverageDegree_eq_two_mul_card_inter_inducedPairs_div`,
  `SimpleGraph.isIndepSet_iff_disjoint_inducedPairs`.
- `SimpleGraph.incidentPairs`, `SimpleGraph.incidentPairs_def`,
  `SimpleGraph.mem_incidentPairs_iff`, `SimpleGraph.incidentPairs_subset_nonDiagSym2Finset`,
  `SimpleGraph.card_incidentPairs`,
  `SimpleGraph.sum_neighborFinset_eq_sum_edgeFinset_inter_incidentPairs`,
  `SimpleGraph.card_edgeFinset_inter_incidentPairs`.
- `SimpleGraph.edgeIndicator`, `SimpleGraph.edgeIndicator_def`,
  `SimpleGraph.edgeIndicator_of_mem`, `SimpleGraph.edgeIndicator_of_notMem`,
  `SimpleGraph.edgeIndicator_mem_Icc`, `SimpleGraph.sum_edgeIndicator_eq_card_edgeFinset_inter`.
- `SimpleGraph.iIndepFun_edgeIndicator_inhomogeneousRandomMeasure`,
  `SimpleGraph.integral_edgeIndicator_inhomogeneousRandomMeasure`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_card_inter_ge_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_card_inter_le_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_abs_card_inter_sub_ge_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_isIndepSet`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_isIndepSet_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_degree_ge_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_degree_le_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_card_edgeFinset_abs_sub_ge_le`.
- `ProbabilityTheory.memLp_natCast_iff_integrable_pow`,
  `ProbabilityTheory.memLp_two_mul_iff_integrable_pow`,
  `ProbabilityTheory.exists_const_measureReal_sum_ge_two_mul_le_div_pow`,
  `ProbabilityTheory.measureReal_sum_ge_two_mul_le_variance_div`,
  `ProbabilityTheory.measureReal_exists_ge_le_card_mul_div_pow`.

## Source correspondence

Corresponds to Section 3 (`\label{sec_col}`) of `main.tex`:
- `\label{conc_est_f}` (deviation estimate for sums of independent Bernoulli indicators, and its
  induced-subgraph, vertex-degree, and total-edge-count applications in `\label{thm_col}`,
  `\label{nei_est}`, and `\label{e_edge_est}`):
  `SimpleGraph.iIndepFun_edgeIndicator_inhomogeneousRandomMeasure`,
  `SimpleGraph.integral_edgeIndicator_inhomogeneousRandomMeasure`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_card_inter_ge_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_card_inter_le_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_abs_card_inter_sub_ge_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_degree_ge_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_degree_le_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_card_edgeFinset_abs_sub_ge_le`.
- `\label{f_tot_one}` (stable-set cylinder probability and exponential upper bound in the proof of
  `\label{chi_h_bounds_low}` of `\label{thm_col}`):
  `SimpleGraph.isIndepSet_iff_disjoint_inducedPairs`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_isIndepSet`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_isIndepSet_le`.
- `\label{thm_grl}`, `\label{legally_blonde}`, `\label{leg_blonde2}` (finite `2s`-th moment
  integrability equivalence, incident-edge weight sum bridge, and `2s`-th centered moment tail
  bound for sums of i.i.d. weights in the proof of `\label{thm_grl}`(a)):
  `SimpleGraph.sum_neighborFinset_eq_sum_edgeFinset_inter_incidentPairs`,
  `ProbabilityTheory.memLp_natCast_iff_integrable_pow`,
  `ProbabilityTheory.memLp_two_mul_iff_integrable_pow`,
  `ProbabilityTheory.exists_const_measureReal_sum_ge_two_mul_le_div_pow`.
- `\label{w_tot_est}` (Chebyshev upper-tail bound for total edge weight in `\label{thm_grl}`(b)):
  `ProbabilityTheory.measureReal_sum_ge_two_mul_le_variance_div`.
- `\label{e_wt_est}` (`s`-th moment union bound for maximum edge weight in `\label{thm_grl}`(b)):
  `ProbabilityTheory.measureReal_exists_ge_le_card_mul_div_pow`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory unitInterval

namespace Papers.arxiv_2301_05385

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Induced pairs, incident pairs, and edge indicators -/

section PairFinsets

variable {V : Type*}

/-- The finset of unordered pairs of distinct vertices in `V` both of whose endpoints lie in `U`. -/
def inducedPairs [Fintype V] [DecidableEq V] (U : Finset V) : Finset (Sym2 V) :=
  (nonDiagSym2Finset V).filter (fun e ↦ ∀ v ∈ e, v ∈ U)

/-- Definitional unfolding of `SimpleGraph.inducedPairs`. -/
theorem inducedPairs_def [Fintype V] [DecidableEq V] (U : Finset V) :
    inducedPairs U = (nonDiagSym2Finset V).filter (fun e ↦ ∀ v ∈ e, v ∈ U) := by rfl

/-- Membership in `inducedPairs U`: a pair is non-diagonal and both endpoints belong to `U`. -/
@[simp, grind =]
theorem mem_inducedPairs_iff [Fintype V] [DecidableEq V] {U : Finset V} {e : Sym2 V} :
    e ∈ inducedPairs U ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ U := by
  simp [inducedPairs_def]

/-- Every induced pair of `U` is a non-diagonal unordered pair of `V`. -/
theorem inducedPairs_subset_nonDiagSym2Finset [Fintype V] [DecidableEq V] (U : Finset V) :
    inducedPairs U ⊆ nonDiagSym2Finset V :=
  Finset.filter_subset _ _

/-- The number of unordered pairs of distinct vertices inside `U` equals `U.card.choose 2`. -/
@[simp]
theorem card_inducedPairs [Fintype V] [DecidableEq V] (U : Finset V) :
    (inducedPairs U).card = U.card.choose 2 := by
  rw [← Fintype.card_coe U, ← card_nonDiagSym2Finset U]
  symm
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_)
    (fun e he ↦ ?_)
  · induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := by simpa using mem_nonDiagSym2Finset_iff.mp he
    have hab' : (a : V) ≠ (b : V) := fun h ↦ hab (Subtype.ext h)
    rw [Sym2.map_mk, mem_inducedPairs_iff]
    refine ⟨by simpa using hab', fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact a.2
    · exact b.2
  · exact Sym2.map.injective Subtype.val_injective h
  · induction e using Sym2.ind with | _ u v =>
    obtain ⟨hnd, huv⟩ := mem_inducedPairs_iff.mp he
    have hu : u ∈ U := huv u (Sym2.mem_mk_left u v)
    have hv : v ∈ U := huv v (Sym2.mem_mk_right u v)
    have hne : (⟨u, hu⟩ : U) ≠ ⟨v, hv⟩ := fun h ↦
      (Sym2.mk_isDiag_iff.not.mp hnd) (congrArg Subtype.val h)
    exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_nonDiagSym2Finset_iff.mpr (by simpa using hne),
      Sym2.map_mk Subtype.val _ _⟩

/-- The cardinality of `G.edgeFinset ∩ inducedPairs U` equals the number of edges in the induced
subgraph `G.induce (U : Set V)`. -/
theorem card_edgeFinset_inter_inducedPairs [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (G.edgeFinset ∩ inducedPairs U).card = #(G.induce (U : Set V)).edgeFinset := by
  symm
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_)
    (fun e he ↦ ?_)
  · induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a.1 b.1 := by simpa [mem_edgeFinset] using he
    rw [Sym2.map_mk, Finset.mem_inter, mem_edgeFinset, mem_inducedPairs_iff]
    refine ⟨hadj, by simpa using G.ne_of_adj hadj, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact a.2
    · exact b.2
  · exact Sym2.map.injective Subtype.val_injective h
  · induction e using Sym2.ind with | _ u v =>
    obtain ⟨heG, _, huv⟩ :=
      (Finset.mem_inter.mp he).imp mem_edgeFinset.mp mem_inducedPairs_iff.mp
    have hu : u ∈ U := huv u (Sym2.mem_mk_left u v)
    have hv : v ∈ U := huv v (Sym2.mem_mk_right u v)
    exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), by simpa [mem_edgeFinset] using heG,
      Sym2.map_mk Subtype.val _ _⟩

/-- The induced average degree `G.inducedAverageDegree U` equals
`2 * ((G.edgeFinset ∩ inducedPairs U).card : ℝ) / U.card`. -/
theorem inducedAverageDegree_eq_two_mul_card_inter_inducedPairs_div [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    G.inducedAverageDegree U =
      (2 * ((G.edgeFinset ∩ inducedPairs U).card : ℝ)) / (U.card : ℝ) := by
  rw [inducedAverageDegree_eq_two_mul_card_edgeFinset_div, card_edgeFinset_inter_inducedPairs]

/-- A finite vertex set `U` is independent in `G` if and only if no pair in `inducedPairs U` lies
in `G.edgeSet`. -/
theorem isIndepSet_iff_disjoint_inducedPairs [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) :
    G.IsIndepSet (U : Set V) ↔ ∀ e ∈ inducedPairs U, e ∉ G.edgeSet := by
  rw [isIndepSet_iff]
  constructor
  · intro hind e he heG
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨hnd, huv⟩ := mem_inducedPairs_iff.mp he
    have hu : u ∈ (U : Set V) := huv u (Sym2.mem_mk_left u v)
    have hv : v ∈ (U : Set V) := huv v (Sym2.mem_mk_right u v)
    exact hind hu hv (Sym2.mk_isDiag_iff.not.mp hnd) heG
  · intro hdisj u hu v hv hne hadj
    refine hdisj s(u, v) (mem_inducedPairs_iff.mpr ⟨by simpa using hne, fun w hw ↦ ?_⟩) hadj
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hu
    · exact hv

/-- The finset of unordered pairs of distinct vertices in `V` incident to `u`. -/
def incidentPairs [Fintype V] [DecidableEq V] (u : V) : Finset (Sym2 V) :=
  (nonDiagSym2Finset V).filter (fun e ↦ u ∈ e)

/-- Definitional unfolding of `SimpleGraph.incidentPairs`. -/
theorem incidentPairs_def [Fintype V] [DecidableEq V] (u : V) :
    incidentPairs u = (nonDiagSym2Finset V).filter (fun e ↦ u ∈ e) := by rfl

/-- Membership in `incidentPairs u`: a pair is non-diagonal and contains `u`. -/
@[simp, grind =]
theorem mem_incidentPairs_iff [Fintype V] [DecidableEq V] {u : V} {e : Sym2 V} :
    e ∈ incidentPairs u ↔ ¬ e.IsDiag ∧ u ∈ e := by
  simp [incidentPairs_def]

/-- Every pair incident to `u` is a non-diagonal unordered pair of `V`. -/
theorem incidentPairs_subset_nonDiagSym2Finset [Fintype V] [DecidableEq V] (u : V) :
    incidentPairs u ⊆ nonDiagSym2Finset V :=
  Finset.filter_subset _ _

/-- The number of non-diagonal pairs incident to `u` equals `Fintype.card V - 1`. -/
@[simp]
theorem card_incidentPairs [Fintype V] [DecidableEq V] (u : V) :
    (incidentPairs u).card = Fintype.card V - 1 := by
  have herase : (Finset.univ.erase u : Finset V).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  rw [← herase]
  symm
  refine Finset.card_bij (fun v _ ↦ s(u, v)) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ _ h ↦ ?_)
    (fun e he ↦ ?_)
  · have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    exact mem_incidentPairs_iff.mpr ⟨by simpa using hne, Sym2.mem_mk_left u v⟩
  · have hne₁ : v₁ ≠ u := Finset.ne_of_mem_erase hv₁
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, heq⟩
    · rfl
    · exact (hne₁ heq).elim
  · induction e using Sym2.ind with | _ a b =>
    obtain ⟨hnd, hu⟩ := mem_incidentPairs_iff.mp he
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩, rfl⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩, Sym2.eq_swap⟩

/-- Summing an edge weight `w : Sym2 V → ℝ` over `v ∈ G.neighborFinset u` via `s(u, v)` equals
summing `w e` over `e ∈ G.edgeFinset ∩ incidentPairs u`. -/
theorem sum_neighborFinset_eq_sum_edgeFinset_inter_incidentPairs [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (u : V) :
    ∑ v ∈ G.neighborFinset u, w s(u, v) = ∑ e ∈ G.edgeFinset ∩ incidentPairs u, w e := by
  refine Finset.sum_bij (fun v _ ↦ s(u, v)) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ _ h ↦ ?_)
    (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    exact Finset.mem_inter.mpr ⟨mem_edgeFinset.mpr hadj,
      mem_incidentPairs_iff.mpr ⟨by simpa using G.ne_of_adj hadj, Sym2.mem_mk_left u v⟩⟩
  · have hne₁ : u ≠ v₁ := G.ne_of_adj ((G.mem_neighborFinset u v₁).mp hv₁)
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, heq⟩
    · rfl
    · exact (hne₁ heq.symm).elim
  · induction e using Sym2.ind with | _ a b =>
    obtain ⟨hadj, _, hu⟩ :=
      (Finset.mem_inter.mp he).imp mem_edgeFinset.mp mem_incidentPairs_iff.mp
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact ⟨b, (G.mem_neighborFinset u b).mpr hadj, rfl⟩
    · exact ⟨a, (G.mem_neighborFinset u a).mpr hadj.symm, Sym2.eq_swap⟩

/-- The cardinality of `G.edgeFinset ∩ incidentPairs u` equals the degree `G.degree u`. -/
theorem card_edgeFinset_inter_incidentPairs [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.edgeFinset ∩ incidentPairs u).card = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree u]
  exact Nat.cast_injective (R := ℝ) (by
    simpa using (sum_neighborFinset_eq_sum_edgeFinset_inter_incidentPairs G (fun _ ↦ 1) u).symm)

/-- Real `{0, 1}`-valued indicator random variable of whether the unordered pair `e` belongs to
`G.edgeSet`. -/
noncomputable def edgeIndicator (e : Sym2 V) (G : SimpleGraph V) : ℝ :=
  @ite ℝ (e ∈ G.edgeSet) (Classical.propDecidable (e ∈ G.edgeSet)) 1 0

/-- Definitional `if`-expression for `SimpleGraph.edgeIndicator` under any decidability instance. -/
theorem edgeIndicator_def (e : Sym2 V) (G : SimpleGraph V) [Decidable (e ∈ G.edgeSet)] :
    edgeIndicator e G = if e ∈ G.edgeSet then 1 else 0 := by
  unfold edgeIndicator
  by_cases he : e ∈ G.edgeSet <;> simp [he]

@[simp, grind =]
theorem edgeIndicator_of_mem {e : Sym2 V} {G : SimpleGraph V} (he : e ∈ G.edgeSet) :
    edgeIndicator e G = 1 := by
  classical
  rw [edgeIndicator_def, ite_eq_left he]

@[simp, grind =]
theorem edgeIndicator_of_notMem {e : Sym2 V} {G : SimpleGraph V} (he : e ∉ G.edgeSet) :
    edgeIndicator e G = 0 := by
  classical
  rw [edgeIndicator_def, ite_eq_right he]

/-- Every edge indicator takes values in the unit interval `[0, 1]`. -/
theorem edgeIndicator_mem_Icc (e : Sym2 V) (G : SimpleGraph V) :
    edgeIndicator e G ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases he : e ∈ G.edgeSet <;> simp [he]

/-- Summing `edgeIndicator e G` over a finset `S` of pairs counts `G.edgeFinset ∩ S`. -/
theorem sum_edgeIndicator_eq_card_edgeFinset_inter [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (S : Finset (Sym2 V)) :
    ∑ e ∈ S, edgeIndicator e G = ((G.edgeFinset ∩ S).card : ℝ) := by
  have hinter : G.edgeFinset ∩ S = S.filter (· ∈ G.edgeFinset) := by
    ext e
    simp [and_comm]
  rw [hinter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ G.edgeSet <;> simp [he]

end PairFinsets

/-! ### 2. Independence and Chernoff deviation bounds under `inhomogeneousRandomMeasure` -/

section InhomogeneousConcentration

variable {V : Type*}

private lemma edgeIndicator_preimage_of_isDiag {e : Sym2 V} (he : e.IsDiag) (t : Set ℝ)
    [Decidable ((0 : ℝ) ∈ t)] :
    edgeIndicator e ⁻¹' t = if (0 : ℝ) ∈ t then Set.univ else ∅ := by
  ext G
  have hnot : e ∉ G.edgeSet := fun hmem ↦ G.not_isDiag_of_mem_edgeSet hmem he
  by_cases h0 : (0 : ℝ) ∈ t <;> simp [hnot, h0]

private lemma edgeIndicator_preimage_eq {e : Sym2 V} (t : Set ℝ)
    [Decidable ((1 : ℝ) ∈ t)] [Decidable ((0 : ℝ) ∈ t)] :
    edgeIndicator e ⁻¹' t =
      if (1 : ℝ) ∈ t then
        if (0 : ℝ) ∈ t then Set.univ else {G : SimpleGraph V | e ∈ G.edgeSet}
      else
        if (0 : ℝ) ∈ t then {G : SimpleGraph V | e ∉ G.edgeSet} else ∅ := by
  ext G
  by_cases he : e ∈ G.edgeSet <;> by_cases h1 : (1 : ℝ) ∈ t <;> by_cases h0 : (0 : ℝ) ∈ t <;>
    simp [he, h1, h0]

private lemma inhomogeneousRandomMeasure_edge_notMem [Fintype V]
    (p : Sym2 V → unitInterval) {e : Sym2 V} (he : ¬ e.IsDiag) :
    inhomogeneousRandomMeasure V p {G : SimpleGraph V | e ∉ G.edgeSet} =
      ENNReal.ofReal (1 - (p e : ℝ)) := by
  simpa using inhomogeneousRandomMeasure_cylinder (V := V) p (A := ∅) (B := {e})
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (fun _ he' ↦ (Finset.mem_singleton.mp he') ▸ he)
    (Finset.disjoint_empty_left {e})

private lemma iIndepFun_edgeIndicator_all [Fintype V] (p : Sym2 V → unitInterval) :
    iIndepFun (edgeIndicator (V := V)) (inhomogeneousRandomMeasure V p) := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets _ ↦ ?_
  by_cases hempty : ∃ e ∈ S, edgeIndicator e ⁻¹' sets e = (∅ : Set (SimpleGraph V))
  · obtain ⟨e₀, he₀S, he₀⟩ := hempty
    have hL : (⋂ e ∈ S, edgeIndicator e ⁻¹' sets e) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun G hG ↦ by
        have hmem := Set.mem_iInter₂.mp hG e₀ he₀S
        rw [he₀] at hmem
        exact hmem
    rw [hL, measure_empty]
    exact (Finset.prod_eq_zero he₀S (by rw [he₀, measure_empty])).symm
  · have hempty' : ∀ e ∈ S, edgeIndicator e ⁻¹' sets e ≠ ∅ :=
      fun e heS h ↦ hempty ⟨e, heS, h⟩
    have hdiag : ∀ e ∈ S, e.IsDiag → (0 : ℝ) ∈ sets e := fun e heS hdiag ↦ by
      by_contra h0
      apply hempty' e heS
      rw [edgeIndicator_preimage_of_isDiag hdiag, ite_eq_right h0]
    have hnondiag : ∀ e ∈ S, ¬ e.IsDiag → (1 : ℝ) ∈ sets e ∨ (0 : ℝ) ∈ sets e :=
      fun e heS hnd ↦ by
        by_contra hboth
        push Not at hboth
        apply hempty' e heS
        rw [edgeIndicator_preimage_eq, ite_eq_right hboth.1, ite_eq_right hboth.2]
    let A : Finset (Sym2 V) :=
      S.filter (fun e ↦ ¬ e.IsDiag ∧ (1 : ℝ) ∈ sets e ∧ (0 : ℝ) ∉ sets e)
    let B : Finset (Sym2 V) :=
      S.filter (fun e ↦ ¬ e.IsDiag ∧ (1 : ℝ) ∉ sets e ∧ (0 : ℝ) ∈ sets e)
    have hA : ∀ e ∈ A, ¬ e.IsDiag := fun e he ↦ (Finset.mem_filter.mp he).2.1
    have hB : ∀ e ∈ B, ¬ e.IsDiag := fun e he ↦ (Finset.mem_filter.mp he).2.1
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun e heA heB ↦
      (Finset.mem_filter.mp heB).2.2.1 (Finset.mem_filter.mp heA).2.2.1
    have hinter_eq : (⋂ e ∈ S, edgeIndicator e ⁻¹' sets e) =
        {G : SimpleGraph V | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)} := by
      ext G
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, A, B, Finset.mem_filter]
      constructor
      · intro hG
        refine ⟨fun e ⟨heS, _, h1, h0⟩ ↦ ?_, fun e ⟨heS, _, h1, h0⟩ ↦ ?_⟩
        · by_contra heG
          have hm := hG e heS
          rw [edgeIndicator_of_notMem heG] at hm
          exact h0 hm
        · intro heG
          have hm := hG e heS
          rw [edgeIndicator_of_mem heG] at hm
          exact h1 hm
      · rintro ⟨hGA, hGB⟩ e heS
        by_cases hd : e.IsDiag
        · have hnot : e ∉ G.edgeSet := fun hm ↦ G.not_isDiag_of_mem_edgeSet hm hd
          rw [edgeIndicator_of_notMem hnot]
          exact hdiag e heS hd
        · by_cases heG : e ∈ G.edgeSet
          · rw [edgeIndicator_of_mem heG]
            by_contra h1
            rcases hnondiag e heS hd with h1' | h0
            · exact h1 h1'
            · exact hGB e ⟨heS, hd, h1, h0⟩ heG
          · rw [edgeIndicator_of_notMem heG]
            by_contra h0
            rcases hnondiag e heS hd with h1 | h0'
            · exact heG (hGA e ⟨heS, hd, h1, h0⟩)
            · exact h0 h0'
    have hprodA : ∏ e ∈ A, ENNReal.ofReal (p e : ℝ) =
        ∏ e ∈ A, inhomogeneousRandomMeasure V p (edgeIndicator e ⁻¹' sets e) :=
      Finset.prod_congr rfl fun e heA ↦ by
        obtain ⟨_, hd, h1, h0⟩ := Finset.mem_filter.mp heA
        rw [edgeIndicator_preimage_eq, ite_eq_left h1, ite_eq_right h0,
          inhomogeneousRandomMeasure_edge_mem p hd]
    have hprodB : ∏ e ∈ B, ENNReal.ofReal (1 - (p e : ℝ)) =
        ∏ e ∈ B, inhomogeneousRandomMeasure V p (edgeIndicator e ⁻¹' sets e) :=
      Finset.prod_congr rfl fun e heB ↦ by
        obtain ⟨_, hd, h1, h0⟩ := Finset.mem_filter.mp heB
        rw [edgeIndicator_preimage_eq, ite_eq_right h1, ite_eq_left h0,
          inhomogeneousRandomMeasure_edge_notMem p hd]
    rw [hinter_eq, inhomogeneousRandomMeasure_cylinder p hA hB hdisj,
      ENNReal.ofReal_mul (Finset.prod_nonneg fun e _ ↦ (p e).2.1),
      ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ (p e).2.1),
      ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ sub_nonneg.mpr (p e).2.2),
      hprodA, hprodB, ← Finset.prod_union hdisj]
    refine Finset.prod_subset (Finset.union_subset (Finset.filter_subset _ S)
      (Finset.filter_subset _ S)) fun e heS heAB ↦ ?_
    by_cases hd : e.IsDiag
    · rw [edgeIndicator_preimage_of_isDiag hd, ite_eq_left (hdiag e heS hd), measure_univ]
    · have hboth : (1 : ℝ) ∈ sets e ∧ (0 : ℝ) ∈ sets e := by
        rcases hnondiag e heS hd with h1 | h0
        · refine ⟨h1, by_contra fun h0 ↦ heAB (Finset.mem_union_left B ?_)⟩
          exact Finset.mem_filter.mpr ⟨heS, hd, h1, h0⟩
        · refine ⟨by_contra fun h1 ↦ heAB (Finset.mem_union_right A ?_), h0⟩
          exact Finset.mem_filter.mpr ⟨heS, hd, h1, h0⟩
      rw [edgeIndicator_preimage_eq, ite_eq_left hboth.1, ite_eq_left hboth.2, measure_univ]

/-- Under `inhomogeneousRandomMeasure V p`, the edge indicators indexed by all non-diagonal pairs
`nonDiagSym2Finset V` are mutually independent. -/
theorem iIndepFun_edgeIndicator_inhomogeneousRandomMeasure [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    iIndepFun (fun e : nonDiagSym2Finset V ↦ edgeIndicator e.1)
      (inhomogeneousRandomMeasure V p) :=
  (iIndepFun_edgeIndicator_all p).precomp Subtype.val_injective

/-- For every non-diagonal pair `e ∈ nonDiagSym2Finset V`, the expectation of `edgeIndicator e`
under `inhomogeneousRandomMeasure V p` equals `p e`. -/
theorem integral_edgeIndicator_inhomogeneousRandomMeasure [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {e : Sym2 V} (he : e ∈ nonDiagSym2Finset V) :
    ∫ G, edgeIndicator e G ∂(inhomogeneousRandomMeasure V p) = (p e : ℝ) := by
  have heq : edgeIndicator e =
      ({G : SimpleGraph V | e ∈ G.edgeSet}).indicator (1 : SimpleGraph V → ℝ) := by
    ext G
    by_cases hG : e ∈ G.edgeSet <;> simp [hG]
  rw [heq, integral_indicator_one (Set.toFinite _).measurableSet,
    inhomogeneousRandomMeasure_real_edge_mem p (mem_nonDiagSym2Finset_iff.mp he)]

private lemma sum_integral_edgeIndicator_eq [Fintype V]
    (p : Sym2 V → unitInterval) {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    (∑ e ∈ S, ∫ G, edgeIndicator e G ∂(inhomogeneousRandomMeasure V p)) =
      ∑ e ∈ S, (p e : ℝ) := by
  classical
  exact Finset.sum_congr rfl fun e he ↦
    integral_edgeIndicator_inhomogeneousRandomMeasure p (mem_nonDiagSym2Finset_iff.mpr (hS e he))

/-- Upper-tail multiplicative Chernoff bound for the number of edges of `G` inside a finset `S` of
non-diagonal pairs under `inhomogeneousRandomMeasure V p`: for `0 ≤ ε ≤ 1 / 2` and
`μS = ∑ e ∈ S, (p e : ℝ)`, the probability of `(1 + ε) * μS ≤ (G.edgeFinset ∩ S).card` is at most
`exp (-(ε ^ 2 / 4) * μS)`. -/
theorem inhomogeneousRandomMeasure_real_card_inter_ge_le [Fintype V] [DecidableEq V]
    [∀ G : SimpleGraph V, Fintype G.edgeSet] (p : Sym2 V → unitInterval)
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V |
          (1 + ε) * (∑ e ∈ S, (p e : ℝ)) ≤ ((G.edgeFinset ∩ S).card : ℝ)} ≤
      Real.exp (-(ε ^ 2 / 4) * (∑ e ∈ S, (p e : ℝ))) := by
  have hmeas : ∀ e ∈ S, AEMeasurable (edgeIndicator e) (inhomogeneousRandomMeasure V p) :=
    fun e _ ↦ (measurable_of_finite (edgeIndicator e)).aemeasurable
  have h01 : ∀ e ∈ S,
      ∀ᵐ G ∂(inhomogeneousRandomMeasure V p), edgeIndicator e G ∈ Set.Icc (0 : ℝ) 1 :=
    fun e _ ↦ Filter.Eventually.of_forall (edgeIndicator_mem_Icc e)
  have hchern :=
    (iIndepFun_edgeIndicator_all p).measureReal_sum_ge_one_add_mul_le_exp_div_three
      hmeas h01 hε0 (by linarith : ε ≤ 1)
  rw [sum_integral_edgeIndicator_eq p hS] at hchern
  simp_rw [sum_edgeIndicator_eq_card_edgeFinset_inter] at hchern
  refine hchern.trans (Real.exp_le_exp.mpr ?_)
  have hμ : 0 ≤ ∑ e ∈ S, (p e : ℝ) := Finset.sum_nonneg fun e _ ↦ (p e).2.1
  have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
  nlinarith

/-- Lower-tail multiplicative Chernoff bound for the number of edges of `G` inside a finset `S` of
non-diagonal pairs under `inhomogeneousRandomMeasure V p`: for `0 ≤ ε` and
`μS = ∑ e ∈ S, (p e : ℝ)`, the probability of `(G.edgeFinset ∩ S).card ≤ (1 - ε) * μS` is at most
`exp (-(ε ^ 2 / 4) * μS)`. -/
theorem inhomogeneousRandomMeasure_real_card_inter_le_le [Fintype V] [DecidableEq V]
    [∀ G : SimpleGraph V, Fintype G.edgeSet] (p : Sym2 V → unitInterval)
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) {ε : ℝ} (hε0 : 0 ≤ ε) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V |
          ((G.edgeFinset ∩ S).card : ℝ) ≤ (1 - ε) * (∑ e ∈ S, (p e : ℝ))} ≤
      Real.exp (-(ε ^ 2 / 4) * (∑ e ∈ S, (p e : ℝ))) := by
  have hmeas : ∀ e ∈ S, AEMeasurable (edgeIndicator e) (inhomogeneousRandomMeasure V p) :=
    fun e _ ↦ (measurable_of_finite (edgeIndicator e)).aemeasurable
  have h01 : ∀ e ∈ S,
      ∀ᵐ G ∂(inhomogeneousRandomMeasure V p), edgeIndicator e G ∈ Set.Icc (0 : ℝ) 1 :=
    fun e _ ↦ Filter.Eventually.of_forall (edgeIndicator_mem_Icc e)
  have hchern :=
    (iIndepFun_edgeIndicator_all p).measureReal_sum_le_one_sub_mul_le_exp hmeas h01 hε0
  rw [sum_integral_edgeIndicator_eq p hS] at hchern
  simp_rw [sum_edgeIndicator_eq_card_edgeFinset_inter] at hchern
  refine hchern.trans (Real.exp_le_exp.mpr ?_)
  have hμ : 0 ≤ ∑ e ∈ S, (p e : ℝ) := Finset.sum_nonneg fun e _ ↦ (p e).2.1
  have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
  nlinarith

/-- Two-sided multiplicative deviation bound for the number of edges of `G` inside a finset `S` of
non-diagonal pairs under `inhomogeneousRandomMeasure V p`: for `0 ≤ ε ≤ 1 / 2` and
`μS = ∑ e ∈ S, (p e : ℝ)`, the probability of `ε * μS ≤ |(G.edgeFinset ∩ S).card - μS|` is at most
`2 * exp (-(ε ^ 2 / 4) * μS)`. -/
theorem inhomogeneousRandomMeasure_real_abs_card_inter_sub_ge_le [Fintype V] [DecidableEq V]
    [∀ G : SimpleGraph V, Fintype G.edgeSet] (p : Sym2 V → unitInterval)
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V |
          ε * (∑ e ∈ S, (p e : ℝ)) ≤ |((G.edgeFinset ∩ S).card : ℝ) - ∑ e ∈ S, (p e : ℝ)|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * (∑ e ∈ S, (p e : ℝ))) := by
  set μS : ℝ := ∑ e ∈ S, (p e : ℝ)
  have hup_eq : {G : SimpleGraph V | ε * μS ≤ ((G.edgeFinset ∩ S).card : ℝ) - μS} =
      {G : SimpleGraph V | (1 + ε) * μS ≤ ((G.edgeFinset ∩ S).card : ℝ)} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hlo_eq : {G : SimpleGraph V | ε * μS ≤ -(((G.edgeFinset ∩ S).card : ℝ) - μS)} =
      {G : SimpleGraph V | ((G.edgeFinset ∩ S).card : ℝ) ≤ (1 - ε) * μS} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  calc (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V | ε * μS ≤ |((G.edgeFinset ∩ S).card : ℝ) - μS|}
      ≤ (inhomogeneousRandomMeasure V p).real
          {G : SimpleGraph V | ε * μS ≤ ((G.edgeFinset ∩ S).card : ℝ) - μS} +
        (inhomogeneousRandomMeasure V p).real
          {G : SimpleGraph V | ε * μS ≤ -(((G.edgeFinset ∩ S).card : ℝ) - μS)} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ Real.exp (-(ε ^ 2 / 4) * μS) + Real.exp (-(ε ^ 2 / 4) * μS) := by
        rw [hup_eq, hlo_eq]
        exact add_le_add
          (inhomogeneousRandomMeasure_real_card_inter_ge_le p hS hε0 hε1)
          (inhomogeneousRandomMeasure_real_card_inter_le_le p hS hε0)
    _ = 2 * Real.exp (-(ε ^ 2 / 4) * μS) := (two_mul _).symm

/-- Exact probability that a vertex subset `U` is independent under
`inhomogeneousRandomMeasure V p`: the product of `1 - p e` over `e ∈ inducedPairs U`. -/
theorem inhomogeneousRandomMeasure_real_isIndepSet [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (U : Finset V) :
    (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | G.IsIndepSet (U : Set V)} =
      ∏ e ∈ inducedPairs U, (1 - (p e : ℝ)) := by
  have hset : {G : SimpleGraph V | G.IsIndepSet (U : Set V)} =
      {G : SimpleGraph V |
        (∀ e ∈ (∅ : Finset (Sym2 V)), e ∈ G.edgeSet) ∧
          (∀ e ∈ inducedPairs U, e ∉ G.edgeSet)} := by
    ext G
    simp [isIndepSet_iff_disjoint_inducedPairs]
  rw [measureReal_def, hset, inhomogeneousRandomMeasure_cylinder p
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (fun _ he ↦ (mem_inducedPairs_iff.mp he).1)
    (Finset.disjoint_empty_left _), Finset.prod_empty, one_mul,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (p e).2.2)]

/-- Exponential upper bound on the probability that `U` is an independent set under
`inhomogeneousRandomMeasure V p`: at most `exp (-(∑ e ∈ inducedPairs U, p e))`. -/
theorem inhomogeneousRandomMeasure_real_isIndepSet_le [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (U : Finset V) :
    (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | G.IsIndepSet (U : Set V)} ≤
      Real.exp (-(∑ e ∈ inducedPairs U, (p e : ℝ))) := by
  rw [inhomogeneousRandomMeasure_real_isIndepSet]
  calc ∏ e ∈ inducedPairs U, (1 - (p e : ℝ))
      ≤ ∏ e ∈ inducedPairs U, Real.exp (-(p e : ℝ)) :=
        Finset.prod_le_prod₀ (fun e _ ↦ sub_nonneg.mpr (p e).2.2) fun e _ ↦ by
          linarith [Real.add_one_le_exp (-(p e : ℝ))]
    _ = Real.exp (-(∑ e ∈ inducedPairs U, (p e : ℝ))) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- Upper-tail multiplicative Chernoff bound for the degree `G.degree u` of a vertex `u` under
`inhomogeneousRandomMeasure V p` for `0 ≤ ε ≤ 1 / 2`. -/
theorem inhomogeneousRandomMeasure_real_degree_ge_le [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (u : V) [∀ G : SimpleGraph V, Fintype (G.neighborSet u)]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V |
          (1 + ε) * (∑ e ∈ incidentPairs u, (p e : ℝ)) ≤ (G.degree u : ℝ)} ≤
      Real.exp (-(ε ^ 2 / 4) * (∑ e ∈ incidentPairs u, (p e : ℝ))) := by
  classical
  have hdeg : ∀ G : SimpleGraph V,
      (@degree V G u _ : ℝ) = ((G.edgeFinset ∩ incidentPairs u).card : ℝ) := fun G ↦ by
    rw [card_edgeFinset_inter_incidentPairs]
    exact congrArg Nat.cast (congrArg (@degree V G u) (Subsingleton.elim _ _))
  simp_rw [hdeg]
  exact inhomogeneousRandomMeasure_real_card_inter_ge_le p
    (fun _ he ↦ (mem_incidentPairs_iff.mp he).1) hε0 hε1

/-- Lower-tail multiplicative Chernoff bound for the degree `G.degree u` of a vertex `u` under
`inhomogeneousRandomMeasure V p` for `0 ≤ ε`. -/
theorem inhomogeneousRandomMeasure_real_degree_le_le [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (u : V) [∀ G : SimpleGraph V, Fintype (G.neighborSet u)]
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V |
          (G.degree u : ℝ) ≤ (1 - ε) * (∑ e ∈ incidentPairs u, (p e : ℝ))} ≤
      Real.exp (-(ε ^ 2 / 4) * (∑ e ∈ incidentPairs u, (p e : ℝ))) := by
  classical
  have hdeg : ∀ G : SimpleGraph V,
      (@degree V G u _ : ℝ) = ((G.edgeFinset ∩ incidentPairs u).card : ℝ) := fun G ↦ by
    rw [card_edgeFinset_inter_incidentPairs]
    exact congrArg Nat.cast (congrArg (@degree V G u) (Subsingleton.elim _ _))
  simp_rw [hdeg]
  exact inhomogeneousRandomMeasure_real_card_inter_le_le p
    (fun _ he ↦ (mem_incidentPairs_iff.mp he).1) hε0

/-- Two-sided multiplicative deviation bound for the total edge count `G.edgeFinset.card` under
`inhomogeneousRandomMeasure V p` for `0 ≤ ε ≤ 1 / 2`. -/
theorem inhomogeneousRandomMeasure_real_card_edgeFinset_abs_sub_ge_le [Fintype V] [DecidableEq V]
    [∀ G : SimpleGraph V, Fintype G.edgeSet] (p : Sym2 V → unitInterval)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V |
          ε * (∑ e ∈ nonDiagSym2Finset V, (p e : ℝ)) ≤
            |(G.edgeFinset.card : ℝ) - ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ)|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * (∑ e ∈ nonDiagSym2Finset V, (p e : ℝ))) := by
  have hinter : ∀ G : SimpleGraph V, G.edgeFinset ∩ nonDiagSym2Finset V = G.edgeFinset :=
    fun G ↦ Finset.inter_eq_left.mpr fun e he ↦
      mem_nonDiagSym2Finset_iff.mpr (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))
  have h := inhomogeneousRandomMeasure_real_abs_card_inter_sub_ge_le p
    (fun _ he ↦ mem_nonDiagSym2Finset_iff.mp he) hε0 hε1
  simp_rw [hinter] at h
  exact h

end InhomogeneousConcentration

end SimpleGraph

namespace ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 3. Moment and Chebyshev tail inequalities for independent weights -/

section WeightTails

universe u v

/-- For a measure `ν` on `ℝ` supported a.e. on `[0, ∞)` and any nonzero natural exponent `k`,
membership of `id : ℝ → ℝ` in `L^k(ν)` is equivalent to integrability of `fun x ↦ x ^ k` under
`ν`. -/
theorem memLp_natCast_iff_integrable_pow {ν : Measure ℝ} {k : ℕ} (hk : k ≠ 0)
    (hnn : ∀ᵐ x ∂ν, 0 ≤ x) :
    MemLp (id : ℝ → ℝ) (k : ℝ≥0∞) ν ↔ Integrable (fun x : ℝ ↦ x ^ k) ν := by
  rw [← integrable_norm_rpow_iff aestronglyMeasurable_id (Nat.cast_ne_zero.mpr hk)
    (ENNReal.natCast_ne_top k), ENNReal.toReal_natCast]
  refine integrable_congr ?_
  filter_upwards [hnn] with x hx
  dsimp only [id]
  rw [Real.rpow_natCast, Real.norm_of_nonneg hx]

/-- For any measure `ν` on `ℝ` and integer `s ≥ 1`, membership of `id : ℝ → ℝ` in `L^(2s)(ν)` is
equivalent to integrability of the even power `fun x ↦ x ^ (2 * s)` under `ν`. -/
theorem memLp_two_mul_iff_integrable_pow {ν : Measure ℝ} {s : ℕ} (hs : 1 ≤ s) :
    MemLp (id : ℝ → ℝ) (2 * s : ℝ≥0∞) ν ↔ Integrable (fun x : ℝ ↦ x ^ (2 * s)) ν := by
  have hcast : (2 * s : ℝ≥0∞) = ((2 * s : ℕ) : ℝ≥0∞) := by push_cast; rfl
  rw [hcast, ← integrable_norm_rpow_iff aestronglyMeasurable_id
    (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top (2 * s)), ENNReal.toReal_natCast]
  refine integrable_congr (.of_forall fun x ↦ ?_)
  dsimp only [id]
  rw [Real.rpow_natCast, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]

private lemma one_le_integral_of_ae_one_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable (id : ℝ → ℝ) ν) (h1 : ∀ᵐ x ∂ν, 1 ≤ x) :
    1 ≤ ∫ x, x ∂ν := by
  have hconst : (1 : ℝ) = ∫ _, (1 : ℝ) ∂ν := by simp
  rw [hconst]
  exact integral_mono_ae (integrable_const 1) hint h1

/-- Uniform `2s`-th moment upper-tail bound via Rosenthal's inequality: for any probability law
`ν` on `ℝ` supported on `[1, ∞)` with finite `2s`-th moment (`s ≥ 1`) and mean `μ0 = ∫ x, x ∂ν`,
there exists a positive constant `C` depending only on `ν` and `s` such that for every probability
space `(Ω, P)`, every family `Z : ι → Ω → ℝ` of mutually independent `ν`-distributed random
variables, every finite subset `A : Finset ι`, and every `t > 0` with `(A.card : ℝ) ≤ t`,
`P.real {ω | 2 * t * μ0 ≤ ∑ i ∈ A, Z i ω} ≤ C / t ^ s`. -/
theorem exists_const_measureReal_sum_ge_two_mul_le_div_pow
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {s : ℕ} (hs : 1 ≤ s)
    (hmem : MemLp (id : ℝ → ℝ) (2 * s : ℝ≥0∞) ν) (h1 : ∀ᵐ x ∂ν, 1 ≤ x) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {ι : Type v} (Z : ι → Ω → ℝ),
      iIndepFun Z P →
      (∀ i, Measure.map (Z i) P = ν) →
      (∀ i, AEMeasurable (Z i) P) →
      ∀ (A : Finset ι) {t : ℝ}, 0 < t → (A.card : ℝ) ≤ t →
        P.real {ω | 2 * t * (∫ x, x ∂ν) ≤ ∑ i ∈ A, Z i ω} ≤ C / t ^ s := by
  set p : ℝ := 2 * (s : ℝ)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hp2 : 2 ≤ p := by
    have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
    dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hp_enn : ENNReal.ofReal p = (2 * s : ℝ≥0∞) := by
    dsimp only [p]
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have hmem_p : MemLp (id : ℝ → ℝ) (ENNReal.ofReal p) ν := hp_enn.symm ▸ hmem
  have h1le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p)
  have h2le_p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp2
  have hint_ν : Integrable (id : ℝ → ℝ) ν := hmem_p.integrable h1le_p
  set μ0 : ℝ := ∫ x, x ∂ν
  have hμ0_ge1 : 1 ≤ μ0 := one_le_integral_of_ae_one_le hint_ν h1
  have hμ0_pos : 0 < μ0 := by linarith
  let X0 : ℝ → ℝ := fun x ↦ x - μ0
  have hX0_meas : Measurable X0 := measurable_id.sub measurable_const
  have hX0_Lp : MemLp X0 (ENNReal.ofReal p) ν := hmem_p.sub (memLp_const μ0)
  have hX0_L2 : MemLp X0 2 ν := hX0_Lp.mono_exponent h2le_p
  have hX0_mean : ∫ x, X0 x ∂ν = 0 := by
    change ∫ x, id x - μ0 ∂ν = 0
    rw [integral_sub hint_ν (integrable_const μ0), integral_const, probReal_univ, one_smul]
    exact sub_self μ0
  set K : ℝ := rosenthalExplicitConst * rosenthalOrderScale p
  have hK_pos : 0 < K := mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos hp2)
  set M0 : ℝ := max (eLpNorm X0 2 ν).toReal (eLpNorm X0 (ENNReal.ofReal p) ν).toReal
  have hM0_nn : 0 ≤ M0 := le_max_of_le_left ENNReal.toReal_nonneg
  set C : ℝ := (K * M0 / μ0) ^ (2 * s) + 1
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro Ω _ P _ ι Z hindep hmap hmeas A t ht hcard
  by_cases hA : A = ∅
  · subst hA
    have hempty : {ω : Ω | 2 * t * μ0 ≤ ∑ i ∈ (∅ : Finset ι), Z i ω} = ∅ := by
      ext ω
      simp only [Finset.sum_empty, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      positivity
    rw [hempty, measureReal_empty]
    positivity
  · have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    have ht1 : 1 ≤ t := (Nat.one_le_cast.mpr hA_ne.card_pos).trans hcard
    let X : ι → Ω → ℝ := fun i ω ↦ Z i ω - μ0
    have hX_indep : iIndepFun X P :=
      hindep.comp (fun _ x ↦ x - μ0) fun _ ↦ measurable_id.sub measurable_const
    have hX_mean : ∀ i ∈ A, ∫ ω, X i ω ∂P = 0 := fun i _ ↦ by
      change ∫ ω, X0 (Z i ω) ∂P = 0
      rw [← integral_map (hmeas i) hX0_meas.aestronglyMeasurable, hmap i, hX0_mean]
    have hX_eLp : ∀ (q : ℝ≥0∞) (i : ι), eLpNorm (X i) q P = eLpNorm X0 q ν := fun q i ↦ by
      change eLpNorm (X0 ∘ Z i) q P = eLpNorm X0 q ν
      rw [← hmap i, eLpNorm_map_measure hX0_meas.aestronglyMeasurable (hmeas i)]
    have hX_Lp : ∀ i ∈ A, MemLp (X i) (ENNReal.ofReal p) P := fun i _ ↦ by
      have hm : MemLp X0 (ENNReal.ofReal p) (P.map (Z i)) := (hmap i).symm ▸ hX0_Lp
      exact (memLp_map_measure_iff hX0_meas.aestronglyMeasurable (hmeas i)).mp hm
    have hX_L2 : ∀ i ∈ A, MemLp (X i) 2 P := fun i hi ↦ (hX_Lp i hi).mono_exponent h2le_p
    have hros := eLpNorm_sum_le_explicit_rosenthal hp2 hX_indep hX_mean hX_Lp
    have hterm1 : eLpNorm (fun ω ↦ ∑ i ∈ A, X i ω) 2 P ≤
        ENNReal.ofReal (t ^ (1 / 2 : ℝ) * M0) := by
      rw [hX_indep.eLpNorm_sum_two_eq hX_mean hX_L2]
      have hle_each : ∀ i ∈ A, (eLpNorm (X i) 2 P) ^ (2 : ℝ) ≤ ENNReal.ofReal (M0 ^ (2 : ℝ)) :=
        fun i _ ↦ by
          rw [hX_eLp, ← ENNReal.ofReal_toReal hX0_L2.eLpNorm_lt_top.ne,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow ENNReal.toReal_nonneg (le_max_left _ _) (by norm_num))
      calc (∑ i ∈ A, (eLpNorm (X i) 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
          ≤ ((A.card : ℝ≥0∞) * ENNReal.ofReal (M0 ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
            gcongr
            simpa using Finset.sum_le_card_nsmul A _ _ hle_each
        _ ≤ (ENNReal.ofReal t * ENNReal.ofReal (M0 ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
            gcongr
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hcard
        _ = ENNReal.ofReal (t ^ (1 / 2 : ℝ) * M0) := by
            rw [← ENNReal.ofReal_mul ht.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              Real.mul_rpow ht.le (Real.rpow_nonneg hM0_nn _), ← Real.rpow_mul hM0_nn]
            norm_num
    have hterm2 : (∑ i ∈ A, (eLpNorm (X i) (ENNReal.ofReal p) P) ^ p) ^ (1 / p) ≤
        ENNReal.ofReal (t ^ (1 / 2 : ℝ) * M0) := by
      have hle_each : ∀ i ∈ A,
          (eLpNorm (X i) (ENNReal.ofReal p) P) ^ p ≤ ENNReal.ofReal (M0 ^ p) := fun i _ ↦ by
        rw [hX_eLp, ← ENNReal.ofReal_toReal hX0_Lp.eLpNorm_lt_top.ne,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow ENNReal.toReal_nonneg (le_max_right _ _) hp_pos.le)
      calc (∑ i ∈ A, (eLpNorm (X i) (ENNReal.ofReal p) P) ^ p) ^ (1 / p)
          ≤ ((A.card : ℝ≥0∞) * ENNReal.ofReal (M0 ^ p)) ^ (1 / p) := by
            gcongr
            simpa using Finset.sum_le_card_nsmul A _ _ hle_each
        _ ≤ (ENNReal.ofReal t * ENNReal.ofReal (M0 ^ p)) ^ (1 / p) := by
            gcongr
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hcard
        _ = ENNReal.ofReal (t ^ (1 / p) * M0) := by
            rw [← ENNReal.ofReal_mul ht.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              Real.mul_rpow ht.le (Real.rpow_nonneg hM0_nn _), ← Real.rpow_mul hM0_nn,
              mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ ENNReal.ofReal (t ^ (1 / 2 : ℝ) * M0) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hM0_nn)
            exact Real.rpow_le_rpow_of_exponent_le ht1 (one_div_le_one_div_of_le (by norm_num) hp2)
    have heLp_le : eLpNorm (fun ω ↦ ∑ i ∈ A, X i ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (K * (t ^ (1 / 2 : ℝ) * M0)) :=
      (hros.trans (mul_le_mul_of_nonneg_left (max_le hterm1 hterm2) bot_le)).trans_eq
        (ENNReal.ofReal_mul hK_pos.le).symm
    have hS_aesm : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ A, X i ω) P :=
      (Finset.aemeasurable_fun_sum A fun i hi ↦ (hX_Lp i hi).aemeasurable).aestronglyMeasurable
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
    have hpow_le := ENNReal.rpow_le_rpow heLp_le hp_pos.le
    rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hS_aesm, eLpNorm'_eq_lintegral_eNorm,
      ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
      ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le] at hpow_le
    have hsub_ev : {ω : Ω | 2 * t * μ0 ≤ ∑ i ∈ A, Z i ω} ⊆
        {ω : Ω | t * μ0 ≤ |∑ i ∈ A, X i ω|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsum_X : ∑ i ∈ A, X i ω = (∑ i ∈ A, Z i ω) - (A.card : ℝ) * μ0 := by
        simp [X, Finset.sum_sub_distrib]
      have hcard_μ : (A.card : ℝ) * μ0 ≤ t * μ0 := mul_le_mul_of_nonneg_right hcard hμ0_pos.le
      exact le_trans (by linarith) (le_abs_self _)
    have hmarkov : ENNReal.ofReal ((t * μ0) ^ (2 * s)) *
        P {ω : Ω | t * μ0 ≤ |∑ i ∈ A, X i ω|} ≤
          ∫⁻ ω, ‖∑ i ∈ A, X i ω‖ₑ ^ p ∂P := by
      have hm_enorm : AEMeasurable (fun ω ↦ ‖∑ i ∈ A, X i ω‖ₑ ^ p) P :=
        hS_aesm.eNorm.pow_const p
      have hset_eq : {ω : Ω | t * μ0 ≤ |∑ i ∈ A, X i ω|} =
          {ω : Ω | ENNReal.ofReal ((t * μ0) ^ (2 * s)) ≤ ‖∑ i ∈ A, X i ω‖ₑ ^ p} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
        rw [ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (abs_nonneg _) p),
          ← Real.rpow_natCast (t * μ0) (2 * s), Nat.cast_mul, Nat.cast_ofNat]
        exact ⟨fun h ↦ Real.rpow_le_rpow (by positivity) h hp_pos.le,
          fun h ↦ (Real.rpow_le_rpow_iff (by positivity) (abs_nonneg _) hp_pos).mp h⟩
      rw [hset_eq]
      exact mul_meas_ge_le_lintegral₀ hm_enorm (ENNReal.ofReal ((t * μ0) ^ (2 * s)))
    have hprob_enn : ENNReal.ofReal ((t * μ0) ^ (2 * s)) *
        P {ω : Ω | 2 * t * μ0 ≤ ∑ i ∈ A, Z i ω} ≤
          ENNReal.ofReal ((K * (t ^ (1 / 2 : ℝ) * M0)) ^ p) :=
      ((mul_le_mul_of_nonneg_left (measure_mono hsub_ev) bot_le).trans hmarkov).trans hpow_le
    have hprob_real : (t * μ0) ^ (2 * s) * P.real {ω : Ω | 2 * t * μ0 ≤ ∑ i ∈ A, Z i ω} ≤
        (K * M0) ^ (2 * s) * t ^ s := by
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at htoReal
      refine htoReal.trans_eq ?_
      have hexp_eq : (K * (t ^ (1 / 2 : ℝ) * M0)) ^ p = (K * M0) ^ (2 * s) * t ^ s := by
        have h12 : (t ^ (1 / 2 : ℝ)) ^ p = t ^ s := by
          rw [← Real.rpow_mul ht.le]
          dsimp only [p]
          rw [show (1 / 2 : ℝ) * (2 * (s : ℝ)) = (s : ℝ) by ring, Real.rpow_natCast]
        rw [show K * (t ^ (1 / 2 : ℝ) * M0) = (K * M0) * t ^ (1 / 2 : ℝ) by ring,
          Real.mul_rpow (by positivity) (by positivity), h12]
        dsimp only [p]
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, Real.rpow_natCast]
      exact hexp_eq
    have hdiv : P.real {ω : Ω | 2 * t * μ0 ≤ ∑ i ∈ A, Z i ω} ≤
        (K * M0 / μ0) ^ (2 * s) / t ^ s := by
      rw [div_pow, div_div, le_div_iff₀ (mul_pos (pow_pos hμ0_pos (2 * s)) (pow_pos ht s))]
      refine le_of_mul_le_mul_right ?_ (pow_pos ht s)
      calc P.real {ω | 2 * t * μ0 ≤ ∑ i ∈ A, Z i ω} * (μ0 ^ (2 * s) * t ^ s) * t ^ s
          = (t * μ0) ^ (2 * s) * P.real {ω | 2 * t * μ0 ≤ ∑ i ∈ A, Z i ω} := by
            rw [mul_pow, pow_mul t 2 s, sq]; ring
        _ ≤ (K * M0) ^ (2 * s) * t ^ s := hprob_real
    refine hdiv.trans (div_le_div_of_nonneg_right ?_ (pow_nonneg ht.le s))
    dsimp only [C]
    linarith

/-- Chebyshev upper-tail bound for sums of mutually independent identically distributed weights
supported on `[1, ∞)` with finite second moment: for any nonempty `A : Finset ι` and mean
`μ0 = ∫ x, x ∂ν`,
`P.real {ω | 2 * (A.card : ℝ) * μ0 ≤ ∑ i ∈ A, Z i ω} ≤ (variance id ν / μ0 ^ 2) / A.card`. -/
theorem measureReal_sum_ge_two_mul_le_variance_div
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} {Z : ι → Ω → ℝ}
    (hindep : iIndepFun Z P) (hmap : ∀ i, Measure.map (Z i) P = ν)
    (hmeas : ∀ i, AEMeasurable (Z i) P) (hmem : MemLp (id : ℝ → ℝ) 2 ν)
    (h1 : ∀ᵐ x ∂ν, 1 ≤ x) {A : Finset ι} (hA : A.Nonempty) :
    P.real {ω | 2 * (A.card : ℝ) * (∫ x, x ∂ν) ≤ ∑ i ∈ A, Z i ω} ≤
      (variance (id : ℝ → ℝ) ν / (∫ x, x ∂ν) ^ 2) / (A.card : ℝ) := by
  have ⟨i₀, _⟩ := hA
  have : IsProbabilityMeasure ν :=
    hmap i₀ ▸ (Measure.isProbabilityMeasure_map_iff (hmeas i₀)).mpr inferInstance
  set μ0 : ℝ := ∫ x, x ∂ν
  have hint_ν : Integrable (id : ℝ → ℝ) ν := hmem.integrable one_le_two
  have hμ0_pos : 0 < μ0 := lt_of_lt_of_le zero_lt_one (one_le_integral_of_ae_one_le hint_ν h1)
  set q : ℝ := (A.card : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr hA.card_pos
  have hZ_L2 : ∀ i ∈ A, MemLp (Z i) 2 P := fun i _ ↦ by
    have hm : MemLp (id : ℝ → ℝ) 2 (P.map (Z i)) := (hmap i).symm ▸ hmem
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hmeas i)).mp hm
  have hZ_mean : ∀ i ∈ A, ∫ ω, Z i ω ∂P = μ0 := fun i _ ↦ by
    change ∫ ω, id (Z i ω) ∂P = μ0
    rw [← integral_map (hmeas i) aestronglyMeasurable_id, hmap i]
    rfl
  have hZ_var : ∀ i ∈ A, variance (Z i) P = variance (id : ℝ → ℝ) ν := fun i _ ↦ by
    rw [← hmap i, variance_map aemeasurable_id (hmeas i)]
    rfl
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ A, Z i ω
  have hS_L2 : MemLp S 2 P := memLp_finsetSum A hZ_L2
  have hS_mean : ∫ ω, S ω ∂P = q * μ0 := by
    rw [integral_finsetSum A fun i hi ↦ (hZ_L2 i hi).integrable one_le_two,
      Finset.sum_congr rfl hZ_mean, Finset.sum_const, nsmul_eq_mul]
  have hS_eq : S = ∑ i ∈ A, Z i := by ext ω; simp [S]
  have hS_var : variance S P = q * variance (id : ℝ → ℝ) ν := by
    rw [hS_eq, IndepFun.variance_sum hZ_L2 fun i _ j _ hij ↦ hindep.indepFun hij,
      Finset.sum_congr rfl hZ_var, Finset.sum_const, nsmul_eq_mul]
  have hsub : {ω : Ω | 2 * q * μ0 ≤ ∑ i ∈ A, Z i ω} ⊆
      {ω : Ω | q * μ0 ≤ |S ω - ∫ ω', S ω' ∂P|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    change q * μ0 ≤ |(∑ i ∈ A, Z i ω) - ∫ ω', S ω' ∂P|
    rw [hS_mean]
    exact le_trans (by linarith) (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq hS_L2 (mul_pos hq_pos hμ0_pos)
  have hle_enn : P {ω : Ω | 2 * q * μ0 ≤ ∑ i ∈ A, Z i ω} ≤
      ENNReal.ofReal (variance S P / (q * μ0) ^ 2) :=
    (measure_mono hsub).trans hcheb
  have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [← measureReal_def,
    ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)), hS_var] at hle_real
  refine hle_real.trans_eq ?_
  field_simp [hq_pos.ne', hμ0_pos.ne']

/-- Union and `s`-th moment Markov bound for the maximum of identically distributed nonnegative
random variables over a finite index set `A`: for `1 ≤ s`, `MemLp id s ν`, `0 ≤ x` a.e. under `ν`,
and `0 < M`, `P.real {ω | ∃ i ∈ A, M ≤ Z i ω} ≤ A.card * (∫ x, x ^ s ∂ν) / M ^ s`. -/
theorem measureReal_exists_ge_le_card_mul_div_pow
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} {Z : ι → Ω → ℝ}
    (hmap : ∀ i, Measure.map (Z i) P = ν) (hmeas : ∀ i, AEMeasurable (Z i) P)
    {s : ℕ} (hs : 1 ≤ s) (hmem : MemLp (id : ℝ → ℝ) (s : ℝ≥0∞) ν) (hnn : ∀ᵐ x ∂ν, 0 ≤ x)
    (A : Finset ι) {M : ℝ} (hM : 0 < M) :
    P.real {ω | ∃ i ∈ A, M ≤ Z i ω} ≤
      (A.card : ℝ) * (∫ x, x ^ s ∂ν) / M ^ s := by
  by_cases hA : A = ∅
  · subst hA
    simp
  · obtain ⟨i₀, _⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    have : IsProbabilityMeasure ν :=
      hmap i₀ ▸ (Measure.isProbabilityMeasure_map_iff (hmeas i₀)).mpr inferInstance
    have hint_pow : Integrable (fun x : ℝ ↦ x ^ s) ν :=
      (memLp_natCast_iff_integrable_pow (by omega) hnn).mp hmem
    have hM_pow : 0 < M ^ s := pow_pos hM s
    have hsingle : ∀ i ∈ A, P.real {ω | M ≤ Z i ω} ≤ (∫ x, x ^ s ∂ν) / M ^ s := fun i _ ↦ by
      have hprob_eq : P.real {ω | M ≤ Z i ω} = ν.real (Set.Ici M) := by
        rw [measureReal_def, measureReal_def, ← hmap i,
          Measure.map_apply_of_aemeasurable (hmeas i) measurableSet_Ici]
        rfl
      rw [hprob_eq, le_div_iff₀ hM_pow, mul_comm]
      have hind_le : ∀ᵐ x ∂ν, (Set.Ici M).indicator (fun _ : ℝ ↦ M ^ s) x ≤ x ^ s := by
        filter_upwards [hnn] with x hx
        by_cases hxM : x ∈ Set.Ici M
        · rw [Set.indicator_of_mem hxM]
          exact pow_le_pow_left₀ hM.le hxM s
        · rw [Set.indicator_of_notMem hxM]
          exact pow_nonneg hx s
      calc M ^ s * ν.real (Set.Ici M)
          = ∫ x, (Set.Ici M).indicator (fun _ : ℝ ↦ M ^ s) x ∂ν := by
            rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]
        _ ≤ ∫ x, x ^ s ∂ν :=
            integral_mono_ae ((integrable_const (M ^ s)).indicator measurableSet_Ici)
              hint_pow hind_le
    have hunion : {ω : Ω | ∃ i ∈ A, M ≤ Z i ω} = ⋃ i ∈ A, {ω : Ω | M ≤ Z i ω} := by
      ext ω
      simp
    rw [hunion]
    calc P.real (⋃ i ∈ A, {ω : Ω | M ≤ Z i ω})
        ≤ ∑ i ∈ A, P.real {ω : Ω | M ≤ Z i ω} := measureReal_biUnion_finset_le A _
      _ ≤ ∑ _i ∈ A, (∫ x, x ^ s ∂ν) / M ^ s := Finset.sum_le_sum hsingle
      _ = (A.card : ℝ) * (∫ x, x ^ s ∂ν) / M ^ s := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

end WeightTails

end ProbabilityTheory

end Papers.arxiv_2301_05385
