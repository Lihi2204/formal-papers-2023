module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Rotenberg, Wasim Huleihel, Ofer
   Shayevitz, "Planted Bipartite Graph Detection", arXiv:2302.03658,
   https://arxiv.org/abs/2302.03658, DOI: https://doi.org/10.1109/tit.2024.3382228. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03658.Model

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Algorithmic Upper Bounds for Planted Bipartite Subgraph Detection

This module formalizes the test statistics, concentration bounds, and finite-sample / $\delta$-level
algorithmic upper bounds of Section 3 (`Theorem 2`, eqs. (6)–(8), and Section 4.2) of
`arXiv:2302.03658` (Rotenberg, Huleihel, and Shayevitz; all declarations inside
`namespace Papers.arxiv_2302_03658`) under standard Lean axioms:

1. **Test statistics and threshold tests**: the bipartite scan statistic `scanStat` and test
   `scanTest`, total edge-count statistic `countStat` and test `countTest`, maximum degree
   statistic `maxDegStat` and test `maxDegTest`, together with the exact thresholds
   `scanThreshold`, `countThreshold`, and `maxDegThreshold`.
2. **Combinatorial and Bernstein/Chernoff bounds**: monotonicity `exp_mul_div_pow_le_of_le`,
   configuration count bound `card_bipartiteConfigs_le`, $\chi^2$-comparison inequalities under
   $|p - q| = O(q)$ and $q \le c < 1$, and edge-indicator concentration bounds under
   `binomialRandomMeasure` and `fixedPlantedBipartiteMeasure`.
3. **Finite-$n$ and $\delta$-level risk bounds**: explicit finite-$n$ tail bounds
   `testRisk_scanTest_le`, `testRisk_countTest_le`, `testRisk_maxDegTest_le` and $\delta$-level
   $\chi^2$ sufficiency guarantees `scanTest_risk_le_of_chiSq`, `countTest_risk_le_of_chiSq`,
   and `maxDegTest_risk_le_of_chiSq`.

## Main declarations

- `bipartiteEdgePairs`, `scanStat`, `scanTest`, `countStat`, `countTest`, `incidentPairs`,
  `maxDegStat`, `maxDegTest`, `scanThreshold`, `countThreshold`, `maxDegThreshold`.
- `exp_mul_div_pow_le_of_le`, `card_bipartiteConfigs_le`, `mul_le_choose_two`,
  `chiSq_div_le_sq_div`, `plantedBipartiteMeasure_real_le`,
  `binomialRandomMeasure_real_sum_edgeIndicator_ge_le`,
  `fixedPlantedBipartiteMeasure_real_sum_edgeIndicator_le_le`.
- `testRisk_scanTest_le`, `testRisk_countTest_le`, `testRisk_maxDegTest_le`.
- `scanTest_risk_le_of_chiSq`, `countTest_risk_le_of_chiSq`, `maxDegTest_risk_le_of_chiSq`.

## Source correspondence

`main.tex`:
- Section 3, eqs. (6)–(8) (lines 431–436): `scanStat`, `scanTest`, `countStat`, `countTest`,
  `maxDegStat`, `maxDegTest`, `scanThreshold`, `countThreshold`, `maxDegThreshold`.
- Section 3, Theorem 2 (`\label{thm:pdbs}`, lines 437–453) and Section 4.2 (lines 1047–1133):
  `testRisk_scanTest_le`, `testRisk_countTest_le`, `testRisk_maxDegTest_le`,
  `scanTest_risk_le_of_chiSq`, `countTest_risk_le_of_chiSq`, `maxDegTest_risk_le_of_chiSq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_03658

open scoped Finset BigOperators
open SimpleGraph MeasureTheory ProbabilityTheory

/-! ### 1. Test Statistics and Threshold Tests -/

section Statistics

variable {V : Type*} [Fintype V]

variable (V) in
/-- Finset of non-diagonal vertex pairs belonging to the planted bipartite graph on `(R, L)`. -/
noncomputable def bipartiteEdgePairs (R L : Finset V) : Finset (NonDiagPair V) :=
  let _ := Classical.propDecidable
  Finset.univ.filter (fun e : NonDiagPair V ↦ e.1 ∈ (plantedBipartiteGraph R L).edgeSet)

variable (V) in
/-- Definitional expansion of `bipartiteEdgePairs`. -/
theorem bipartiteEdgePairs_def (R L : Finset V) :
    bipartiteEdgePairs V R L =
      let _ := Classical.propDecidable
      Finset.univ.filter (fun e : NonDiagPair V ↦ e.1 ∈ (plantedBipartiteGraph R L).edgeSet) := by
  rfl

/-- Membership characterization for `bipartiteEdgePairs`. -/
@[simp, grind =]
theorem mem_bipartiteEdgePairs_iff {R L : Finset V} {e : NonDiagPair V} :
    e ∈ bipartiteEdgePairs V R L ↔ e.1 ∈ (plantedBipartiteGraph R L).edgeSet := by
  classical
  rw [bipartiteEdgePairs_def]
  simp

/-- When `R` and `L` are disjoint, `#(bipartiteEdgePairs V R L) = R.card * L.card`. -/
theorem card_bipartiteEdgePairs {R L : Finset V} (hDisj : Disjoint R L) :
    #(bipartiteEdgePairs V R L) = R.card * L.card := by
  classical
  rw [← card_edgeFinset_plantedBipartiteGraph hDisj]
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset]
    exact mem_bipartiteEdgePairs_iff.mp he
  · intro e₁ _ e₂ _ hEq
    exact Subtype.ext hEq
  · intro e he
    rw [mem_edgeFinset] at he
    have hnd : ¬ e.IsDiag := (plantedBipartiteGraph R L).not_isDiag_of_mem_edgeSet he
    exact ⟨⟨e, hnd⟩, mem_bipartiteEdgePairs_iff.mpr he, rfl⟩

variable [DecidableEq V]

variable (V) in
/-- The scan statistic `Scan(G) := max_{(R', L') ∈ bipartiteConfigs V kR kL} |E(G) ∩ E(K_{R',L'})|`
(returning `0` if `bipartiteConfigs V kR kL` is empty). -/
noncomputable def scanStat (kR kL : ℕ) (G : SimpleGraph V) : ℝ :=
  if h : (bipartiteConfigs V kR kL).Nonempty then
    (bipartiteConfigs V kR kL).sup' h
      (fun cfg ↦ ∑ e ∈ bipartiteEdgePairs V cfg.1 cfg.2, edgeIndicator e G)
  else 0

variable (V) in
/-- Definitional expansion of `scanStat`. -/
theorem scanStat_def (kR kL : ℕ) (G : SimpleGraph V) :
    scanStat V kR kL G =
      if h : (bipartiteConfigs V kR kL).Nonempty then
        (bipartiteConfigs V kR kL).sup' h
          (fun cfg ↦ ∑ e ∈ bipartiteEdgePairs V cfg.1 cfg.2, edgeIndicator e G)
      else 0 := by rfl

/-- When `kR + kL ≤ |V|`, `τ ≤ scanStat V kR kL G` holds iff some `(R', L')` achieves sum `≥ τ`.
-/
@[simp]
theorem scanStat_ge_iff {kR kL : ℕ} {τ : ℝ} {G : SimpleGraph V}
    (h : kR + kL ≤ Fintype.card V) :
    τ ≤ scanStat V kR kL G ↔
      ∃ cfg ∈ bipartiteConfigs V kR kL,
        τ ≤ ∑ e ∈ bipartiteEdgePairs V cfg.1 cfg.2, edgeIndicator e G := by
  have hne : (bipartiteConfigs V kR kL).Nonempty := (bipartiteConfigs_nonempty_iff V kR kL).mpr h
  rw [scanStat_def]
  split_ifs
  exact Finset.le_sup'_iff _

/-- Every configuration in `bipartiteConfigs V kR kL` lower-bounds `scanStat V kR kL G`. -/
theorem sum_bipartiteEdgePairs_le_scanStat {kR kL : ℕ} {G : SimpleGraph V}
    {cfg : Finset V × Finset V} (hcfg : cfg ∈ bipartiteConfigs V kR kL) :
    ∑ e ∈ bipartiteEdgePairs V cfg.1 cfg.2, edgeIndicator e G ≤ scanStat V kR kL G := by
  have hne : (bipartiteConfigs V kR kL).Nonempty := ⟨cfg, hcfg⟩
  rw [scanStat_def]
  split_ifs
  exact Finset.le_sup' (fun c ↦ ∑ e ∈ bipartiteEdgePairs V c.1 c.2, edgeIndicator e G) hcfg

variable (V) in
/-- The deterministic scan threshold test `φ_Scan(G) := 1{τ ≤ Scan(G)}`. -/
noncomputable def scanTest (kR kL : ℕ) (τ : ℝ) (G : SimpleGraph V) : Bool :=
  let _ := Classical.propDecidable (τ ≤ scanStat V kR kL G)
  decide (τ ≤ scanStat V kR kL G)

variable (V) in
/-- Definitional expansion of `scanTest`. -/
theorem scanTest_def (kR kL : ℕ) (τ : ℝ) (G : SimpleGraph V) :
    scanTest V kR kL τ G =
      let _ := Classical.propDecidable (τ ≤ scanStat V kR kL G)
      decide (τ ≤ scanStat V kR kL G) := by rfl

/-- Acceptance characterization of `scanTest`. -/
@[simp, grind =]
theorem scanTest_eq_true_iff {kR kL : ℕ} {τ : ℝ} {G : SimpleGraph V} :
    scanTest V kR kL τ G = true ↔ τ ≤ scanStat V kR kL G := by
  classical
  simp [scanTest_def]

/-- Rejection-of-alternative characterization of `scanTest`. -/
@[simp, grind =]
theorem scanTest_eq_false_iff {kR kL : ℕ} {τ : ℝ} {G : SimpleGraph V} :
    scanTest V kR kL τ G = false ↔ scanStat V kR kL G < τ := by
  classical
  simp [scanTest_def]

variable (V) in
/-- The total edge-count statistic `Count(G) := ∑_{e} 1{e ∈ E(G)}`. -/
noncomputable def countStat (G : SimpleGraph V) : ℝ :=
  ∑ e : NonDiagPair V, edgeIndicator e G

variable (V) in
/-- Definitional expansion of `countStat`. -/
theorem countStat_def (G : SimpleGraph V) :
    countStat V G = ∑ e : NonDiagPair V, edgeIndicator e G := by rfl

/-- Exact equality between `countStat V G` and `(#G.edgeFinset : ℝ)`. -/
theorem countStat_eq_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    countStat V G = (#G.edgeFinset : ℝ) := by
  classical
  rw [countStat_def]
  have hterm : ∀ e : NonDiagPair V,
      edgeIndicator e G = if e ∈ simpleGraphEquivNonDiagSubset V G then (1 : ℝ) else 0 := by
    intro e
    rw [edgeIndicator_def]
    by_cases he : e.1 ∈ G.edgeSet
    · have he' : e ∈ simpleGraphEquivNonDiagSubset V G :=
        mem_simpleGraphEquivNonDiagSubset_iff.mpr he
      simp [he, he']
    · have he' : e ∉ simpleGraphEquivNonDiagSubset V G := fun hmem ↦
        he (mem_simpleGraphEquivNonDiagSubset_iff.mp hmem)
      simp [he, he']
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcard : #(simpleGraphEquivNonDiagSubset V G) = #G.edgeFinset := by
    convert card_simpleGraphEquivNonDiagSubset G
  rw [hcard]

variable (V) in
/-- The deterministic count threshold test `φ_Count(G) := 1{τ ≤ Count(G)}`. -/
noncomputable def countTest (τ : ℝ) (G : SimpleGraph V) : Bool :=
  let _ := Classical.propDecidable (τ ≤ countStat V G)
  decide (τ ≤ countStat V G)

variable (V) in
/-- Definitional expansion of `countTest`. -/
theorem countTest_def (τ : ℝ) (G : SimpleGraph V) :
    countTest V τ G =
      let _ := Classical.propDecidable (τ ≤ countStat V G)
      decide (τ ≤ countStat V G) := by rfl

/-- Acceptance characterization of `countTest`. -/
@[simp, grind =]
theorem countTest_eq_true_iff {τ : ℝ} {G : SimpleGraph V} :
    countTest V τ G = true ↔ τ ≤ countStat V G := by
  classical
  simp [countTest_def]

/-- Rejection-of-alternative characterization of `countTest`. -/
@[simp, grind =]
theorem countTest_eq_false_iff {τ : ℝ} {G : SimpleGraph V} :
    countTest V τ G = false ↔ countStat V G < τ := by
  classical
  simp [countTest_def]

variable (V) in
/-- Finset of non-diagonal vertex pairs incident to `v : V`. -/
def incidentPairs (v : V) : Finset (NonDiagPair V) :=
  Finset.univ.filter (fun e : NonDiagPair V ↦ v ∈ e.1)

variable (V) in
/-- Definitional expansion of `incidentPairs`. -/
theorem incidentPairs_def (v : V) :
    incidentPairs V v = Finset.univ.filter (fun e : NonDiagPair V ↦ v ∈ e.1) := by rfl

/-- Membership characterization for `incidentPairs`. -/
@[simp, grind =]
theorem mem_incidentPairs_iff {v : V} {e : NonDiagPair V} :
    e ∈ incidentPairs V v ↔ v ∈ e.1 := by
  simp [incidentPairs_def]

private lemma sym2_other_mk_left {α : Type*} {v u : α} (hvu : v ≠ u) :
    Sym2.Mem.other (Sym2.mem_mk_left v u) = u := by
  have h := Sym2.other_spec (Sym2.mem_mk_left v u)
  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · exact absurd h1 hvu

/-- Every vertex `v : V` has `|V| - 1` incident non-diagonal pairs. -/
theorem card_incidentPairs (v : V) :
    #(incidentPairs V v) = Fintype.card V - 1 := by
  have hsub : #(Finset.univ.filter (fun u : V ↦ u ≠ v)) = Fintype.card V - 1 := by
    have hsplit := (Finset.univ : Finset V).card_filter_add_card_filter_not (fun u ↦ u ≠ v)
    simp only [Finset.card_univ, not_not, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.card_singleton] at hsplit
    omega
  rw [← hsub]
  refine Finset.card_bij
    (fun e he ↦ Sym2.Mem.other (mem_incidentPairs_iff.mp he)) ?_ ?_ ?_
  · intro e he
    have hv : v ∈ e.1 := mem_incidentPairs_iff.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEq ↦ e.2 ?_⟩
    have heq := Sym2.other_spec hv
    rw [← heq, hEq]
    simp
  · intro e₁ he₁ e₂ he₂ hEq
    have hv₁ := mem_incidentPairs_iff.mp he₁
    have hv₂ := mem_incidentPairs_iff.mp he₂
    apply Subtype.ext
    rw [← Sym2.other_spec hv₁, ← Sym2.other_spec hv₂, hEq]
  · intro u hu
    have huv : u ≠ v := (Finset.mem_filter.mp hu).2
    have hnd : ¬ s(v, u).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv.symm
    refine ⟨⟨s(v, u), hnd⟩, mem_incidentPairs_iff.mpr (Sym2.mem_mk_left v u), ?_⟩
    exact sym2_other_mk_left huv.symm

/-- Summing edge indicators over `incidentPairs V v` equals `(G.degree v : ℝ)`. -/
theorem sum_edgeIndicator_incidentPairs (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ e ∈ incidentPairs V v, edgeIndicator e G = (G.degree v : ℝ) := by
  classical
  have hterm : ∀ e ∈ incidentPairs V v,
      edgeIndicator e G = if e ∈ (incidentPairs V v).filter (fun e ↦ e.1 ∈ G.edgeSet) then
        (1 : ℝ) else 0 := by
    intro e he
    rw [edgeIndicator_def]
    by_cases hG : e.1 ∈ G.edgeSet
    · have hf : e ∈ (incidentPairs V v).filter (fun e ↦ e.1 ∈ G.edgeSet) :=
        Finset.mem_filter.mpr ⟨he, hG⟩
      simp [hG, hf]
    · have hf : e ∉ (incidentPairs V v).filter (fun e ↦ e.1 ∈ G.edgeSet) := fun hmem ↦
        hG (Finset.mem_filter.mp hmem).2
      simp [hG, hf]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  congr 1
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun e he ↦ Sym2.Mem.other (mem_incidentPairs_iff.mp (Finset.mem_filter.mp he).1)) ?_ ?_ ?_
  · intro e he
    have he' := Finset.mem_filter.mp he
    have hv : v ∈ e.1 := mem_incidentPairs_iff.mp he'.1
    have hadj : G.Adj v (Sym2.Mem.other hv) := by
      rw [← mem_edgeSet, Sym2.other_spec hv]
      exact he'.2
    exact (G.mem_neighborFinset v _).mpr hadj
  · intro e₁ he₁ e₂ he₂ hEq
    have hv₁ := mem_incidentPairs_iff.mp (Finset.mem_filter.mp he₁).1
    have hv₂ := mem_incidentPairs_iff.mp (Finset.mem_filter.mp he₂).1
    apply Subtype.ext
    rw [← Sym2.other_spec hv₁, ← Sym2.other_spec hv₂, hEq]
  · intro u hu
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have huv : v ≠ u := G.ne_of_adj hadj
    have hnd : ¬ s(v, u).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
    refine ⟨⟨s(v, u), hnd⟩, Finset.mem_filter.mpr
      ⟨mem_incidentPairs_iff.mpr (Sym2.mem_mk_left v u), hadj⟩, ?_⟩
    exact sym2_other_mk_left huv

/-- For disjoint `R, L` and `v ∈ R`, exactly `L.card` incident pairs lie in `K_{R,L}`. -/
theorem card_filter_incidentPairs_mem_left {R L : Finset V} (hDisj : Disjoint R L)
    {v : V} (hv : v ∈ R) :
    #((incidentPairs V v).filter (fun e ↦ e.1 ∈ (plantedBipartiteGraph R L).edgeSet)) =
      L.card := by
  classical
  refine Finset.card_bij
    (fun e he ↦ Sym2.Mem.other (mem_incidentPairs_iff.mp (Finset.mem_filter.mp he).1)) ?_ ?_ ?_
  · intro e he
    have he' := Finset.mem_filter.mp he
    have hvin : v ∈ e.1 := mem_incidentPairs_iff.mp he'.1
    have hadj : (plantedBipartiteGraph R L).Adj v (Sym2.Mem.other hvin) := by
      rw [← mem_edgeSet, Sym2.other_spec hvin]
      exact he'.2
    rw [plantedBipartiteGraph_adj] at hadj
    rcases hadj.2 with ⟨_, huL⟩ | ⟨hvL, _⟩
    · exact huL
    · exact absurd hvL (Finset.disjoint_left.mp hDisj hv)
  · intro e₁ he₁ e₂ he₂ hEq
    have hv₁ := mem_incidentPairs_iff.mp (Finset.mem_filter.mp he₁).1
    have hv₂ := mem_incidentPairs_iff.mp (Finset.mem_filter.mp he₂).1
    apply Subtype.ext
    rw [← Sym2.other_spec hv₁, ← Sym2.other_spec hv₂, hEq]
  · intro u hu
    have hvu : v ≠ u := fun hEq ↦ Finset.disjoint_left.mp hDisj hv (hEq ▸ hu)
    have hnd : ¬ s(v, u).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hvu
    have hadj : s(v, u) ∈ (plantedBipartiteGraph R L).edgeSet := by
      rw [mem_edgeSet, plantedBipartiteGraph_adj]
      exact ⟨hvu, Or.inl ⟨hv, hu⟩⟩
    refine ⟨⟨s(v, u), hnd⟩, Finset.mem_filter.mpr
      ⟨mem_incidentPairs_iff.mpr (Sym2.mem_mk_left v u), hadj⟩, ?_⟩
    exact sym2_other_mk_left hvu

/-- For disjoint `R, L` and `v ∈ L`, exactly `R.card` incident pairs lie in `K_{R,L}`. -/
theorem card_filter_incidentPairs_mem_right {R L : Finset V} (hDisj : Disjoint R L)
    {v : V} (hv : v ∈ L) :
    #((incidentPairs V v).filter (fun e ↦ e.1 ∈ (plantedBipartiteGraph R L).edgeSet)) =
      R.card := by
  have h := card_filter_incidentPairs_mem_left hDisj.symm hv
  simpa only [plantedBipartiteGraph_comm] using h

variable (V) in
/-- The maximum degree statistic `MaxDeg(G) := max_{v ∈ V} deg_G(v)` (returning `0` on empty
vertex sets). -/
noncomputable def maxDegStat (G : SimpleGraph V) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.sup' h (fun v ↦ ∑ e ∈ incidentPairs V v, edgeIndicator e G)
  else 0

variable (V) in
/-- Definitional expansion of `maxDegStat`. -/
theorem maxDegStat_def (G : SimpleGraph V) :
    maxDegStat V G =
      if h : (Finset.univ : Finset V).Nonempty then
        Finset.univ.sup' h (fun v ↦ ∑ e ∈ incidentPairs V v, edgeIndicator e G)
      else 0 := by rfl

/-- Exact equality between `maxDegStat V G` and the maximum vertex degree on nonempty graphs. -/
theorem maxDegStat_eq_sup'_degree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxDegStat V G =
      Finset.univ.sup' Finset.univ_nonempty (fun v : V ↦ (G.degree v : ℝ)) := by
  rw [maxDegStat_def]
  split_ifs with hne
  · refine Finset.sup'_congr hne rfl fun v _ ↦ sum_edgeIndicator_incidentPairs G v
  · exact absurd Finset.univ_nonempty hne

/-- Characterization of `τ ≤ maxDegStat V G` on nonempty vertex types. -/
@[simp]
theorem maxDegStat_ge_iff [Nonempty V] {τ : ℝ} {G : SimpleGraph V} :
    τ ≤ maxDegStat V G ↔ ∃ v : V, τ ≤ ∑ e ∈ incidentPairs V v, edgeIndicator e G := by
  rw [maxDegStat_def]
  split_ifs with hne
  · simp [Finset.le_sup'_iff]
  · exact absurd Finset.univ_nonempty hne

/-- For every vertex `v : V`, `∑ e ∈ incidentPairs V v, edgeIndicator e G ≤ maxDegStat V G`. -/
theorem sum_incidentPairs_le_maxDegStat {G : SimpleGraph V} (v : V) :
    ∑ e ∈ incidentPairs V v, edgeIndicator e G ≤ maxDegStat V G := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  rw [maxDegStat_def]
  split_ifs
  exact Finset.le_sup' (fun u ↦ ∑ e ∈ incidentPairs V u, edgeIndicator e G) (Finset.mem_univ v)

variable (V) in
/-- The deterministic maximum-degree threshold test `φ_Deg(G) := 1{τ ≤ MaxDeg(G)}`. -/
noncomputable def maxDegTest (τ : ℝ) (G : SimpleGraph V) : Bool :=
  let _ := Classical.propDecidable (τ ≤ maxDegStat V G)
  decide (τ ≤ maxDegStat V G)

variable (V) in
/-- Definitional expansion of `maxDegTest`. -/
theorem maxDegTest_def (τ : ℝ) (G : SimpleGraph V) :
    maxDegTest V τ G =
      let _ := Classical.propDecidable (τ ≤ maxDegStat V G)
      decide (τ ≤ maxDegStat V G) := by rfl

/-- Acceptance characterization of `maxDegTest`. -/
@[simp, grind =]
theorem maxDegTest_eq_true_iff {τ : ℝ} {G : SimpleGraph V} :
    maxDegTest V τ G = true ↔ τ ≤ maxDegStat V G := by
  classical
  simp [maxDegTest_def]

/-- Rejection-of-alternative characterization of `maxDegTest`. -/
@[simp, grind =]
theorem maxDegTest_eq_false_iff {τ : ℝ} {G : SimpleGraph V} :
    maxDegTest V τ G = false ↔ maxDegStat V G < τ := by
  classical
  simp [maxDegTest_def]

/-- Scan test threshold `τ_Scan := kR * kL * (p + q) / 2`. -/
noncomputable def scanThreshold (kR kL : ℕ) (p q : unitInterval) : ℝ :=
  (kR * kL : ℝ) * ((p : ℝ) + (q : ℝ)) / 2

/-- Definitional expansion of `scanThreshold`. -/
theorem scanThreshold_def (kR kL : ℕ) (p q : unitInterval) :
    scanThreshold kR kL p q = (kR * kL : ℝ) * ((p : ℝ) + (q : ℝ)) / 2 := by rfl

/-- Count test threshold `τ_Count := C(n, 2) * q + kR * kL * (p - q) / 2`. -/
noncomputable def countThreshold (n kR kL : ℕ) (p q : unitInterval) : ℝ :=
  ((n.choose 2 : ℝ) * (q : ℝ)) + (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 2

/-- Definitional expansion of `countThreshold`. -/
theorem countThreshold_def (n kR kL : ℕ) (p q : unitInterval) :
    countThreshold n kR kL p q =
      ((n.choose 2 : ℝ) * (q : ℝ)) + (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 2 := by rfl

/-- Maximum-degree test threshold `τ_Deg := (n - 1) * q + max kR kL * (p - q) / 2`. -/
noncomputable def maxDegThreshold (n kR kL : ℕ) (p q : unitInterval) : ℝ :=
  (((n - 1 : ℕ) : ℝ) * (q : ℝ)) + (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 2

/-- Definitional expansion of `maxDegThreshold`. -/
theorem maxDegThreshold_def (n kR kL : ℕ) (p q : unitInterval) :
    maxDegThreshold n kR kL p q =
      (((n - 1 : ℕ) : ℝ) * (q : ℝ)) + (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 2 := by rfl

end Statistics

/-! ### 2. Combinatorial, Algebraic, and Chernoff Helper Bounds -/

section Helpers

private lemma pow_div_factorial_le_exp (k : ℕ) :
    (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  exact (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum

private lemma choose_le_exp_mul_div_pow' (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfacpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdesc : (n.choose k : ℝ) * (k.factorial : ℝ) = (n.descFactorial k : ℝ) := by
    exact_mod_cast (mul_comm (n.choose k) k.factorial).trans
      (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have hpow : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow n k
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    simpa only [hexp] using pow_div_factorial_le_exp k
  have hinv : (1 : ℝ) / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    rw [div_pow, le_div_iff₀ (pow_pos hkpos k), div_mul_eq_mul_div, one_mul]
    exact hterm
  calc
    (n.choose k : ℝ) = (n.descFactorial k : ℝ) * ((1 : ℝ) / (k.factorial : ℝ)) := by
        rw [← hdesc]; field_simp [hfacpos.ne']
    _ ≤ (n : ℝ) ^ k * (Real.exp 1 / (k : ℝ)) ^ k :=
        mul_le_mul hpow hinv (by positivity) (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow]; congr 1; ring

/-- Monotonicity `(e * n / a) ^ a ≤ (e * n / b) ^ b` for `1 ≤ a ≤ b ≤ n`. -/
theorem exp_mul_div_pow_le_of_le {a b n : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    (Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a ≤ (Real.exp 1 * (n : ℝ) / (b : ℝ)) ^ b := by
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (ha.trans hab)
  have hba_eq : (b : ℝ) / (a : ℝ) = 1 + ((b - a : ℕ) : ℝ) / (a : ℝ) := by
    rw [Nat.cast_sub hab]
    field_simp [hapos.ne']
    ring
  have hstep : (b : ℝ) / (a : ℝ) ≤ Real.exp (((b - a : ℕ) : ℝ) / (a : ℝ)) := by
    rw [hba_eq, add_comm]
    exact Real.add_one_le_exp _
  have hpow1 : ((b : ℝ) / (a : ℝ)) ^ a ≤ (Real.exp 1) ^ (b - a) := by
    calc
      ((b : ℝ) / (a : ℝ)) ^ a
        ≤ (Real.exp (((b - a : ℕ) : ℝ) / (a : ℝ))) ^ a :=
          pow_le_pow_left₀ (by positivity) hstep a
      _ = Real.exp (((b - a : ℕ) : ℝ) / (a : ℝ) * a) := by
          rw [← Real.exp_nat_mul, mul_comm]
      _ = Real.exp ((b - a : ℕ) : ℝ) := by
          congr 1; field_simp [hapos.ne']
      _ = (Real.exp 1) ^ (b - a) := by
          rw [← Real.exp_nat_mul, mul_one]
  have hnb : (1 : ℝ) ≤ (n : ℝ) / (b : ℝ) := by
    rw [one_le_div hbpos]
    exact_mod_cast hbn
  have hexp_le : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) / (b : ℝ) := by
    calc
      Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
      _ ≤ Real.exp 1 * ((n : ℝ) / (b : ℝ)) := mul_le_mul_of_nonneg_left hnb (Real.exp_pos 1).le
      _ = Real.exp 1 * (n : ℝ) / (b : ℝ) := by ring
  have hpow2 : (Real.exp 1) ^ (b - a) ≤ (Real.exp 1 * (n : ℝ) / (b : ℝ)) ^ (b - a) :=
    pow_le_pow_left₀ (Real.exp_pos 1).le hexp_le (b - a)
  have hmul := mul_le_mul_of_nonneg_left (hpow1.trans hpow2)
    (pow_nonneg (by positivity : 0 ≤ Real.exp 1 * (n : ℝ) / (b : ℝ)) a)
  have hlhs : (Real.exp 1 * (n : ℝ) / (b : ℝ)) ^ a * ((b : ℝ) / (a : ℝ)) ^ a =
      (Real.exp 1 * (n : ℝ) / (a : ℝ)) ^ a := by
    rw [← mul_pow]
    congr 1
    field_simp [hapos.ne', hbpos.ne']
  have hrhs : (Real.exp 1 * (n : ℝ) / (b : ℝ)) ^ a *
      (Real.exp 1 * (n : ℝ) / (b : ℝ)) ^ (b - a) =
      (Real.exp 1 * (n : ℝ) / (b : ℝ)) ^ b := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  rwa [hlhs, hrhs] at hmul

/-- Configuration count bound `#(bipartiteConfigs (Fin n) kR kL) ≤ (e n / (kR ∨ kL))^(2(kR ∨ kL))`.
-/
theorem card_bipartiteConfigs_le (n kR kL : ℕ) (hkR : 1 ≤ kR) (hkL : 1 ≤ kL)
    (hsum : kR + kL ≤ n) :
    (#(bipartiteConfigs (Fin n) kR kL) : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (2 * max kR kL) := by
  rw [card_bipartiteConfigs, Fintype.card_fin]
  have hmax : max kR kL ≤ n := max_le (by omega) (by omega)
  have hch1 : (n.choose kR : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (max kR kL) := by
    simpa only [Nat.cast_max] using (choose_le_exp_mul_div_pow' n kR hkR).trans
      (exp_mul_div_pow_le_of_le hkR (le_max_left kR kL) hmax)
  have hch2 : ((n - kR).choose kL : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (max kR kL) := by
    have hle : (n - kR).choose kL ≤ n.choose kL := Nat.choose_le_choose kL (Nat.sub_le n kR)
    have hleR : ((n - kR).choose kL : ℝ) ≤ (n.choose kL : ℝ) := by exact_mod_cast hle
    simpa only [Nat.cast_max] using hleR.trans ((choose_le_exp_mul_div_pow' n kL hkL).trans
      (exp_mul_div_pow_le_of_le hkL (le_max_right kR kL) hmax))
  calc
    ((n.choose kR * (n - kR).choose kL : ℕ) : ℝ)
      = (n.choose kR : ℝ) * ((n - kR).choose kL : ℝ) := by push_cast; rfl
    _ ≤ (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (max kR kL) *
          (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (max kR kL) :=
        mul_le_mul hch1 hch2 (by positivity) (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (2 * max kR kL) := by
        rw [← pow_add, two_mul]

/-- Product bound `kR * kL ≤ C(n, 2)` when `kR + kL ≤ n`. -/
theorem mul_le_choose_two {kR kL n : ℕ} (h : kR + kL ≤ n) : kR * kL ≤ n.choose 2 := by
  have h1 : kR * kL ≤ (kR + kL).choose 2 := by
    rw [Nat.choose_two_right]
    rcases Nat.eq_zero_or_pos kR with rfl | hkR
    · simp
    rcases Nat.eq_zero_or_pos kL with rfl | hkL
    · simp
    let a := kR - 1
    let b := kL - 1
    have hkR' : kR = a + 1 := by omega
    have hkL' : kL = b + 1 := by omega
    have hmul : 2 * (kR * kL) ≤ (kR + kL) * (kR + kL - 1) := by
      rw [hkR', hkL']
      have hsub : (a + 1) + (b + 1) - 1 = a + b + 1 := by omega
      rw [hsub]
      nlinarith
    omega
  exact h1.trans (Nat.choose_le_choose 2 h)

/-- General algebraic reduction of a tail exponent denominator to `bernoulliChiSq p q`. -/
theorem chiSq_div_le_sq_div {p q : unitInterval} {M c S D : ℝ}
    (hc : c < 1) (hq0 : 0 < (q : ℝ)) (hqc : (q : ℝ) ≤ c)
    (hS : 0 < S) (hDpos : 0 < D) (hM : 0 ≤ M)
    (hD : D ≤ 8 * (1 + M) * S * (q : ℝ)) :
    ((1 - c) / (8 * (1 + M))) * (bernoulliChiSq (p : ℝ) (q : ℝ) / S) ≤
      ((p : ℝ) - (q : ℝ)) ^ 2 / D := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc
  have h1q : 1 - c ≤ 1 - (q : ℝ) := sub_le_sub_left hqc 1
  have h1qpos : 0 < 1 - (q : ℝ) := lt_of_lt_of_le h1c h1q
  have hMpos : 0 < 1 + M := by linarith
  have hD_chi : D * (1 - c) ≤ 8 * (1 + M) * S * ((q : ℝ) * (1 - (q : ℝ))) := by
    calc
      D * (1 - c) ≤ (8 * (1 + M) * S * (q : ℝ)) * (1 - c) :=
          mul_le_mul_of_nonneg_right hD h1c.le
      _ = 8 * (1 + M) * S * ((q : ℝ) * (1 - c)) := by ring
      _ ≤ 8 * (1 + M) * S * ((q : ℝ) * (1 - (q : ℝ))) := by
          gcongr
  rw [bernoulliChiSq_def]
  have hLHS : ((1 - c) / (8 * (1 + M))) *
      (((p : ℝ) - (q : ℝ)) ^ 2 / ((q : ℝ) * (1 - (q : ℝ))) / S) =
      ((p : ℝ) - (q : ℝ)) ^ 2 * ((1 - c) / (8 * (1 + M) * S * ((q : ℝ) * (1 - (q : ℝ))))) := by
    field_simp [hq0.ne', h1qpos.ne', hS.ne', hMpos.ne']
  have hRHS : ((p : ℝ) - (q : ℝ)) ^ 2 / D = ((p : ℝ) - (q : ℝ)) ^ 2 * (1 / D) :=
    div_eq_mul_one_div _ _
  rw [hLHS, hRHS]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [div_le_div_iff₀ (by positivity) hDpos, one_mul, mul_comm (1 - c) D]
  exact hD_chi

private lemma measureReal_biUnion_finset_le_sum {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact (measureReal_union_le _ _).trans (by gcongr)

/-- Averaging bound: if `fixedPlantedBipartiteMeasure` has `real A ≤ B` for every configuration in
`bipartiteConfigs V kR kL`, then so does `plantedBipartiteMeasure V kR kL p q`. -/
theorem plantedBipartiteMeasure_real_le {V : Type*} [Fintype V] [DecidableEq V]
    {kR kL : ℕ} (h : kR + kL ≤ Fintype.card V) (p q : unitInterval)
    (A : Set (SimpleGraph V)) {B : ℝ}
    (hB : ∀ cfg ∈ bipartiteConfigs V kR kL,
      (fixedPlantedBipartiteMeasure V cfg.1 cfg.2 p q).real A ≤ B) :
    (plantedBipartiteMeasure V kR kL p q).real A ≤ B := by
  have hReal : ∀ (μ : Measure (SimpleGraph V)), [IsFiniteMeasure μ] →
      μ.real A = ∫ G, A.indicator 1 G ∂μ := fun μ _ ↦
    (integral_indicator_one (Set.toFinite A).measurableSet).symm
  rw [hReal (plantedBipartiteMeasure V kR kL p q), integral_plantedBipartiteMeasure]
  have hpos : (0 : ℝ) < (#(bipartiteConfigs V kR kL) : ℝ) :=
    Nat.cast_pos.mpr ((card_bipartiteConfigs_pos_iff V kR kL).mpr h)
  have hsum : ∑ cfg ∈ bipartiteConfigs V kR kL,
      ∫ G, A.indicator 1 G ∂(fixedPlantedBipartiteMeasure V cfg.1 cfg.2 p q) ≤
      ∑ _cfg ∈ bipartiteConfigs V kR kL, B := by
    refine Finset.sum_le_sum fun cfg hcfg ↦ ?_
    rw [← hReal (fixedPlantedBipartiteMeasure V cfg.1 cfg.2 p q)]
    exact hB cfg hcfg
  calc
    (#(bipartiteConfigs V kR kL) : ℝ)⁻¹ * ∑ cfg ∈ bipartiteConfigs V kR kL,
        ∫ G, A.indicator 1 G ∂(fixedPlantedBipartiteMeasure V cfg.1 cfg.2 p q)
      ≤ (#(bipartiteConfigs V kR kL) : ℝ)⁻¹ * ∑ _cfg ∈ bipartiteConfigs V kR kL, B :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = (#(bipartiteConfigs V kR kL) : ℝ)⁻¹ * ((#(bipartiteConfigs V kR kL) : ℝ) * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = B := by field_simp [hpos.ne']

/-- Upper-tail Bernstein bound for any sum of edge indicators under `binomialRandomMeasure V q`. -/
theorem binomialRandomMeasure_real_sum_edgeIndicator_ge_le {V : Type*} [Finite V]
    (s : Finset (NonDiagPair V)) (q : unitInterval) {τ : ℝ}
    (hm_pos : 0 < (#s : ℝ) * (q : ℝ)) (hm_le : (#s : ℝ) * (q : ℝ) ≤ τ) :
    (binomialRandomMeasure V q).real {G | τ ≤ ∑ e ∈ s, edgeIndicator e G} ≤
      Real.exp (-((τ - (#s : ℝ) * (q : ℝ)) ^ 2) /
        (2 * (#s : ℝ) * (q : ℝ) + 2 * (τ - (#s : ℝ) * (q : ℝ)) / 3)) := by
  let _ := Fintype.ofFinite V
  let m : ℝ := (#s : ℝ) * (q : ℝ)
  let Δ : ℝ := τ - m
  let δ : ℝ := Δ / m
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hm_le
  have hδ : 0 ≤ δ := div_nonneg hΔ hm_pos.le
  have hm_eq : ∑ e ∈ s, ∫ G, edgeIndicator e G ∂(binomialRandomMeasure V q) = m := by
    simp_rw [integral_edgeIndicator_binomialRandomMeasure]
    simp [m]
  have hτ_eq : (1 + δ) * (∑ e ∈ s, ∫ G, edgeIndicator e G ∂(binomialRandomMeasure V q)) = τ := by
    rw [hm_eq, add_mul, one_mul]
    change m + (Δ / m) * m = τ
    rw [div_mul_cancel₀ _ hm_ne]
    change m + (τ - m) = τ
    ring
  have hexp_eq :
      -(∑ e ∈ s, ∫ G, edgeIndicator e G ∂(binomialRandomMeasure V q)) * δ ^ 2 / (2 + 2 * δ / 3) =
      -((τ - (#s : ℝ) * (q : ℝ)) ^ 2) /
        (2 * (#s : ℝ) * (q : ℝ) + 2 * (τ - (#s : ℝ) * (q : ℝ)) / 3) := by
    rw [hm_eq]
    have hnum : -(m * (Δ / m) ^ 2) = -(Δ ^ 2 / m) := by
      rw [div_pow, mul_div_assoc', sq m, mul_div_mul_left _ _ hm_ne]
    have hden : 2 + 2 * (Δ / m) / 3 = (2 * m + 2 * Δ / 3) / m := by
      rw [add_div, mul_div_cancel_right₀ _ hm_ne]
      congr 1
      ring
    rw [neg_mul, hnum, hden, neg_div, div_div_div_cancel_right₀ hm_ne, ← neg_div]
    ring
  have hchernoff :=
    (iIndepFun_edgeIndicator_binomialRandomMeasure (V := V) q).measureReal_sum_ge_one_add_mul_le_exp
      (s := s) (δ := δ)
      (fun e _ ↦ (measurable_edgeIndicator e).aemeasurable)
      (fun e _ ↦ Filter.Eventually.of_forall fun G ↦ edgeIndicator_mem_Icc e G) hδ
  rwa [hτ_eq, hexp_eq] at hchernoff

/-- Lower-tail multiplicative Chernoff bound for any sum of edge indicators under
`fixedPlantedBipartiteMeasure V R L p q`. -/
theorem fixedPlantedBipartiteMeasure_real_sum_edgeIndicator_le_le {V : Type*} [Fintype V]
    [DecidableEq V] (s : Finset (NonDiagPair V)) (R L : Finset V) (p q : unitInterval)
    {k₁ k₀ : ℕ} {τ : ℝ}
    (hk₁ : #(s.filter (fun e ↦ e.1 ∈ (plantedBipartiteGraph R L).edgeSet)) = k₁)
    (hk₀ : k₁ + k₀ = #s)
    (hm_pos : 0 < (k₁ : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ))
    (hm_ge : τ ≤ (k₁ : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ)) :
    (fixedPlantedBipartiteMeasure V R L p q).real {G | ∑ e ∈ s, edgeIndicator e G ≤ τ} ≤
      Real.exp (-((((k₁ : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ)) - τ) ^ 2) /
        (2 * ((k₁ : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ)))) := by
  let m₁ : ℝ := (k₁ : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ)
  let Δ : ℝ := m₁ - τ
  let δ : ℝ := Δ / m₁
  have hm_ne : m₁ ≠ 0 := hm_pos.ne'
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hm_ge
  have hδ : 0 ≤ δ := div_nonneg hΔ hm_pos.le
  have hm_eq : ∑ e ∈ s, ∫ G, edgeIndicator e G ∂(fixedPlantedBipartiteMeasure V R L p q) = m₁ := by
    rw [fixedPlantedBipartiteMeasure_def]
    simp_rw [integral_edgeIndicator_inhomogeneousRandomMeasure]
    rw [← Finset.sum_filter_add_sum_filter_not s
      (fun e ↦ e.1 ∈ (plantedBipartiteGraph R L).edgeSet)]
    have hsum1 : ∑ e ∈ s.filter (fun e ↦ e.1 ∈ (plantedBipartiteGraph R L).edgeSet),
        (plantedBipartiteEdgeProb R L p q e.1 : ℝ) = (k₁ : ℝ) * (p : ℝ) := by
      have hterm : ∀ e ∈ s.filter (fun e ↦ e.1 ∈ (plantedBipartiteGraph R L).edgeSet),
          (plantedBipartiteEdgeProb R L p q e.1 : ℝ) = (p : ℝ) := fun e he ↦ by
        rw [plantedBipartiteEdgeProb_of_mem _ _ _ _ (Finset.mem_filter.mp he).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hk₁]
    have hsum0 : ∑ e ∈ s.filter (fun e ↦ ¬ e.1 ∈ (plantedBipartiteGraph R L).edgeSet),
        (plantedBipartiteEdgeProb R L p q e.1 : ℝ) = (k₀ : ℝ) * (q : ℝ) := by
      have hterm : ∀ e ∈ s.filter (fun e ↦ ¬ e.1 ∈ (plantedBipartiteGraph R L).edgeSet),
          (plantedBipartiteEdgeProb R L p q e.1 : ℝ) = (q : ℝ) := fun e he ↦ by
        rw [plantedBipartiteEdgeProb_of_notMem _ _ _ _ (Finset.mem_filter.mp he).2]
      have hcard0 : #(s.filter (fun e ↦ ¬ e.1 ∈ (plantedBipartiteGraph R L).edgeSet)) = k₀ := by
        have hsplit := s.card_filter_add_card_filter_not
          (fun e ↦ e.1 ∈ (plantedBipartiteGraph R L).edgeSet)
        rw [hk₁] at hsplit
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard0]
    rw [hsum1, hsum0]
  have hτ_eq : (1 - δ) *
      (∑ e ∈ s, ∫ G, edgeIndicator e G ∂(fixedPlantedBipartiteMeasure V R L p q)) = τ := by
    rw [hm_eq, sub_mul, one_mul]
    change m₁ - (Δ / m₁) * m₁ = τ
    rw [div_mul_cancel₀ _ hm_ne]
    change m₁ - (m₁ - τ) = τ
    ring
  have hexp_eq :
      -(∑ e ∈ s, ∫ G, edgeIndicator e G ∂(fixedPlantedBipartiteMeasure V R L p q)) * δ ^ 2 / 2 =
      -((m₁ - τ) ^ 2) / (2 * m₁) := by
    rw [hm_eq]
    have hnum : -(m₁ * (Δ / m₁) ^ 2) = -(Δ ^ 2 / m₁) := by
      rw [div_pow, mul_div_assoc', sq m₁, mul_div_mul_left _ _ hm_ne]
    rw [neg_mul, hnum, neg_div, div_div, mul_comm m₁ 2, ← neg_div]
  have hindep : iIndepFun (fun e : NonDiagPair V ↦ edgeIndicator e)
      (fixedPlantedBipartiteMeasure V R L p q) := by
    rw [fixedPlantedBipartiteMeasure_def]
    exact iIndepFun_edgeIndicator_inhomogeneousRandomMeasure _
  have hchernoff := hindep.measureReal_sum_le_one_sub_mul_le_exp (s := s) (δ := δ)
    (fun e _ ↦ (measurable_edgeIndicator e).aemeasurable)
    (fun e _ ↦ Filter.Eventually.of_forall fun G ↦ edgeIndicator_mem_Icc e G) hδ
  rwa [hτ_eq, hexp_eq] at hchernoff

private lemma exp_neg_mul_sq_div_le {p q : unitInterval} {M c S D A : ℝ}
    (hc : c < 1) (hq0 : 0 < (q : ℝ)) (hqc : (q : ℝ) ≤ c)
    (hS : 0 < S) (hDpos : 0 < D) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hD : D ≤ 8 * (1 + M) * S * (q : ℝ)) :
    Real.exp (-(A * ((p : ℝ) - (q : ℝ)) ^ 2 / D)) ≤
      Real.exp (-((1 - c) / (8 * (1 + M))) * (A / S) * bernoulliChiSq (p : ℝ) (q : ℝ)) := by
  refine Real.exp_le_exp.mpr ?_
  have hchi := chiSq_div_le_sq_div (p := p) hc hq0 hqc hS hDpos hM hD
  have hmul := mul_le_mul_of_nonneg_left hchi hA
  have hL : A * (((1 - c) / (8 * (1 + M))) * (bernoulliChiSq (p : ℝ) (q : ℝ) / S)) =
      ((1 - c) / (8 * (1 + M))) * (A / S) * bernoulliChiSq (p : ℝ) (q : ℝ) := by ring
  have hR : A * (((p : ℝ) - (q : ℝ)) ^ 2 / D) = A * ((p : ℝ) - (q : ℝ)) ^ 2 / D := by ring
  linarith

end Helpers

/-! ### 3. Finite-`n` and `δ`-Level Risk Bounds -/

section RiskBounds

/-- Explicit finite-`n` Type I + Type II risk bound for `scanTest`. -/
theorem testRisk_scanTest_le {n kR kL : ℕ} {p q : unitInterval} {M c : ℝ}
    (hkR : 1 ≤ kR) (hkL : 1 ≤ kL) (hsum : kR + kL ≤ n)
    (hq0 : 0 < (q : ℝ)) (hqp : (q : ℝ) ≤ (p : ℝ)) (hc : c < 1) (hqc : (q : ℝ) ≤ c)
    (hM : 0 ≤ M) (hpqM : (p : ℝ) - (q : ℝ) ≤ M * (q : ℝ)) :
    testRisk (binomialRandomMeasure (Fin n) q) (plantedBipartiteMeasure (Fin n) kR kL p q)
        (scanTest (Fin n) kR kL (scanThreshold kR kL p q)) ≤
      2 * (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (2 * max kR kL) *
        Real.exp (-((1 - c) / (8 * (1 + M))) * (kR * kL : ℝ) *
          bernoulliChiSq (p : ℝ) (q : ℝ)) := by
  let c₀ : ℝ := (1 - c) / (8 * (1 + M))
  let τ : ℝ := scanThreshold kR kL p q
  have hτ : τ = (kR * kL : ℝ) * ((p : ℝ) + (q : ℝ)) / 2 := scanThreshold_def kR kL p q
  have hkRL_pos : (0 : ℝ) < (kR * kL : ℝ) := by positivity
  have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le hq0 hqp
  have hpq_nn : 0 ≤ (p : ℝ) - (q : ℝ) := sub_nonneg.mpr hqp
  have hcard_fn : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hTypeI :
      (binomialRandomMeasure (Fin n) q).real
        {G | scanTest (Fin n) kR kL τ G = true} ≤
      (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (2 * max kR kL) *
        Real.exp (-c₀ * (kR * kL : ℝ) * bernoulliChiSq (p : ℝ) (q : ℝ)) := by
    have hSet : {G : SimpleGraph (Fin n) | scanTest (Fin n) kR kL τ G = true} =
        ⋃ cfg ∈ bipartiteConfigs (Fin n) kR kL,
          {G | τ ≤ ∑ e ∈ bipartiteEdgePairs (Fin n) cfg.1 cfg.2, edgeIndicator e G} := by
      ext G
      simp only [Set.mem_ofPred_eq, scanTest_eq_true_iff, scanStat_ge_iff (hcard_fn.symm ▸ hsum),
        Set.mem_iUnion, exists_prop]
    rw [hSet]
    have hEach : ∀ cfg ∈ bipartiteConfigs (Fin n) kR kL,
        (binomialRandomMeasure (Fin n) q).real
          {G | τ ≤ ∑ e ∈ bipartiteEdgePairs (Fin n) cfg.1 cfg.2, edgeIndicator e G} ≤
          Real.exp (-c₀ * (kR * kL : ℝ) * bernoulliChiSq (p : ℝ) (q : ℝ)) := by
      intro cfg hcfg
      rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨hR, hL, hDisj⟩
      have hcard_e : #(bipartiteEdgePairs (Fin n) cfg.1 cfg.2) = kR * kL := by
        rw [card_bipartiteEdgePairs hDisj, hR, hL]
      have hm_pos : 0 < (#(bipartiteEdgePairs (Fin n) cfg.1 cfg.2) : ℝ) * (q : ℝ) := by
        rw [hcard_e]; push_cast; exact mul_pos hkRL_pos hq0
      have hm_le : (#(bipartiteEdgePairs (Fin n) cfg.1 cfg.2) : ℝ) * (q : ℝ) ≤ τ := by
        rw [hcard_e, hτ]; push_cast; nlinarith [hkRL_pos, hqp]
      have hbern := binomialRandomMeasure_real_sum_edgeIndicator_ge_le
        (bipartiteEdgePairs (Fin n) cfg.1 cfg.2) q hm_pos hm_le
      let D : ℝ := 4 * (2 * (q : ℝ) + ((p : ℝ) - (q : ℝ)) / 3)
      have hDpos : 0 < D := by dsimp only [D]; positivity
      have hDle : D ≤ 8 * (1 + M) * 1 * (q : ℝ) := by dsimp only [D]; linarith [hpqM]
      have hEq :
          -((τ - (#(bipartiteEdgePairs (Fin n) cfg.1 cfg.2) : ℝ) * (q : ℝ)) ^ 2) /
            (2 * (#(bipartiteEdgePairs (Fin n) cfg.1 cfg.2) : ℝ) * (q : ℝ) +
              2 * (τ - (#(bipartiteEdgePairs (Fin n) cfg.1 cfg.2) : ℝ) * (q : ℝ)) / 3) =
          -((kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 2 / D) := by
        have hdiff : τ - (#(bipartiteEdgePairs (Fin n) cfg.1 cfg.2) : ℝ) * (q : ℝ) =
            (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 2 := by
          rw [hcard_e, hτ]; push_cast; ring
        rw [hdiff, hcard_e]; push_cast; dsimp only [D]
        have hden_ne : 2 * ((kR : ℝ) * (kL : ℝ)) * (q : ℝ) +
            2 * ((kR : ℝ) * (kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 2) / 3 ≠ 0 := by positivity
        field_simp [hkRL_pos.ne', hden_ne]
        ring
      have hexp := exp_neg_mul_sq_div_le (p := p) hc hq0 hqc one_pos hDpos hM hkRL_pos.le hDle
      rw [div_one] at hexp
      exact hbern.trans (by rwa [hEq])
    calc
      (binomialRandomMeasure (Fin n) q).real
          (⋃ cfg ∈ bipartiteConfigs (Fin n) kR kL,
            {G | τ ≤ ∑ e ∈ bipartiteEdgePairs (Fin n) cfg.1 cfg.2, edgeIndicator e G})
        ≤ ∑ cfg ∈ bipartiteConfigs (Fin n) kR kL,
            (binomialRandomMeasure (Fin n) q).real
              {G | τ ≤ ∑ e ∈ bipartiteEdgePairs (Fin n) cfg.1 cfg.2, edgeIndicator e G} :=
            measureReal_biUnion_finset_le_sum _ _ _
      _ ≤ ∑ _cfg ∈ bipartiteConfigs (Fin n) kR kL,
            Real.exp (-c₀ * (kR * kL : ℝ) * bernoulliChiSq (p : ℝ) (q : ℝ)) :=
            Finset.sum_le_sum fun cfg hcfg ↦ hEach cfg hcfg
      _ = (#(bipartiteConfigs (Fin n) kR kL) : ℝ) *
            Real.exp (-c₀ * (kR * kL : ℝ) * bernoulliChiSq (p : ℝ) (q : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (2 * max kR kL) *
            Real.exp (-c₀ * (kR * kL : ℝ) * bernoulliChiSq (p : ℝ) (q : ℝ)) := by
            gcongr; exact card_bipartiteConfigs_le n kR kL hkR hkL hsum
  have hTypeII :
      (plantedBipartiteMeasure (Fin n) kR kL p q).real
        {G | scanTest (Fin n) kR kL τ G = false} ≤
      Real.exp (-c₀ * (kR * kL : ℝ) * bernoulliChiSq (p : ℝ) (q : ℝ)) := by
    refine plantedBipartiteMeasure_real_le (hcard_fn.symm ▸ hsum) p q _ fun cfg hcfg ↦ ?_
    rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨hR, hL, hDisj⟩
    let s := bipartiteEdgePairs (Fin n) cfg.1 cfg.2
    have hcard_s : #s = kR * kL := by rw [card_bipartiteEdgePairs hDisj, hR, hL]
    have hfilt : s.filter (fun e ↦ e.1 ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet) = s := by
      ext e; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro he
      exact mem_bipartiteEdgePairs_iff.mp he
    have hk₁ : #(s.filter (fun e ↦ e.1 ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet)) =
        kR * kL := by rw [hfilt, hcard_s]
    have hk₀ : kR * kL + 0 = #s := by rw [add_zero, hcard_s]
    have hm_pos : 0 < ((kR * kL : ℕ) : ℝ) * (p : ℝ) + ((0 : ℕ) : ℝ) * (q : ℝ) := by
      push_cast; rw [zero_mul, add_zero]; exact mul_pos hkRL_pos hp_pos
    have hm_ge : τ ≤ ((kR * kL : ℕ) : ℝ) * (p : ℝ) + ((0 : ℕ) : ℝ) * (q : ℝ) := by
      rw [hτ]; push_cast; nlinarith [hkRL_pos, hqp]
    have hsub : {G : SimpleGraph (Fin n) | scanTest (Fin n) kR kL τ G = false} ⊆
        {G | ∑ e ∈ s, edgeIndicator e G ≤ τ} := fun G hG ↦ by
      simp only [Set.mem_ofPred_eq, scanTest_eq_false_iff] at hG ⊢
      exact (sum_bipartiteEdgePairs_le_scanStat hcfg).trans hG.le
    have hchern := (measureReal_mono hsub).trans
      (fixedPlantedBipartiteMeasure_real_sum_edgeIndicator_le_le s cfg.1 cfg.2 p q
        hk₁ hk₀ hm_pos hm_ge)
    let D : ℝ := 8 * (p : ℝ)
    have hDpos : 0 < D := by dsimp only [D]; positivity
    have hDle : D ≤ 8 * (1 + M) * 1 * (q : ℝ) := by dsimp only [D]; linarith [hpqM]
    have hEq :
        -((((kR * kL : ℕ) : ℝ) * (p : ℝ) + ((0 : ℕ) : ℝ) * (q : ℝ) - τ) ^ 2) /
          (2 * (((kR * kL : ℕ) : ℝ) * (p : ℝ) + ((0 : ℕ) : ℝ) * (q : ℝ))) =
        -((kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 2 / D) := by
      rw [hτ]; push_cast; dsimp only [D]; field_simp [hkRL_pos.ne', hp_pos.ne']; ring
    have hexp := exp_neg_mul_sq_div_le (p := p) hc hq0 hqc one_pos hDpos hM hkRL_pos.le hDle
    rw [div_one] at hexp
    exact hchern.trans (by rwa [hEq])
  have hge1 : (1 : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (2 * max kR kL) := by
    refine one_le_pow₀ ?_
    have hmax_pos : (0 : ℝ) < (max kR kL : ℝ) := by
      exact_mod_cast (hkR.trans (le_max_left kR kL))
    have hmax_le : (max kR kL : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (max_le (by omega) (by omega) : max kR kL ≤ n)
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (max kR kL : ℝ) := (one_le_div hmax_pos).mpr hmax_le
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    rw [mul_div_assoc]
    exact one_le_mul_of_one_le_of_one_le he1 h1
  have hTypeII' :
      (plantedBipartiteMeasure (Fin n) kR kL p q).real
        {G | scanTest (Fin n) kR kL τ G = false} ≤
      (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (2 * max kR kL) *
        Real.exp (-c₀ * (kR * kL : ℝ) * bernoulliChiSq (p : ℝ) (q : ℝ)) :=
    hTypeII.trans (le_mul_of_one_le_left (Real.exp_pos _).le hge1)
  rw [testRisk_def]
  change (binomialRandomMeasure (Fin n) q).real {G | scanTest (Fin n) kR kL τ G = true} +
      (plantedBipartiteMeasure (Fin n) kR kL p q).real
        {G | scanTest (Fin n) kR kL τ G = false} ≤ _
  linarith [hTypeI, hTypeII']

/-- Explicit finite-`n` Type I + Type II risk bound for `countTest`. -/
theorem testRisk_countTest_le {n kR kL : ℕ} {p q : unitInterval} {M c : ℝ}
    (hkR : 1 ≤ kR) (hkL : 1 ≤ kL) (hsum : kR + kL ≤ n)
    (hq0 : 0 < (q : ℝ)) (hqp : (q : ℝ) ≤ (p : ℝ)) (hc : c < 1) (hqc : (q : ℝ) ≤ c)
    (hM : 0 ≤ M) (hpqM : (p : ℝ) - (q : ℝ) ≤ M * (q : ℝ)) :
    testRisk (binomialRandomMeasure (Fin n) q) (plantedBipartiteMeasure (Fin n) kR kL p q)
        (countTest (Fin n) (countThreshold n kR kL p q)) ≤
      2 * Real.exp (-((1 - c) / (8 * (1 + M))) * ((kR * kL : ℝ) ^ 2 / (n : ℝ) ^ 2) *
         bernoulliChiSq (p : ℝ) (q : ℝ)) := by
  let c₀ : ℝ := (1 - c) / (8 * (1 + M))
  let τ : ℝ := countThreshold n kR kL p q
  have hτ : τ = ((n.choose 2 : ℝ) * (q : ℝ)) + (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 2 :=
    countThreshold_def n kR kL p q
  let sAll : Finset (NonDiagPair (Fin n)) := Finset.univ
  have hn2 : 2 ≤ n := by omega
  have hcard_sAll : #sAll = n.choose 2 := by
    rw [Finset.card_univ, card_nonDiagPair, Fintype.card_fin]
  have hch_posR : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn2
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmul_le : kR * kL ≤ n.choose 2 := mul_le_choose_two hsum
  have h2ch_leR : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h2 : 2 * n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      have hdiv := Nat.div_mul_le_self (n * (n - 1)) 2
      have hmul : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    have h2R : ((2 * n.choose 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h2
    simpa [sq] using h2R
  have hmul_leR : (kR * kL : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have : (kR * kL : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast hmul_le
    linarith
  have hkRL_pos : (0 : ℝ) < (kR * kL : ℝ) := by positivity
  have hpq_nn : 0 ≤ (p : ℝ) - (q : ℝ) := sub_nonneg.mpr hqp
  have hMq_nn : 0 ≤ (n : ℝ) ^ 2 * (M * (q : ℝ)) := by positivity
  have hTypeI :
      (binomialRandomMeasure (Fin n) q).real {G | countTest (Fin n) τ G = true} ≤
      Real.exp (-c₀ * ((kR * kL : ℝ) ^ 2 / (n : ℝ) ^ 2) * bernoulliChiSq (p : ℝ) (q : ℝ)) := by
    have hSet : {G : SimpleGraph (Fin n) | countTest (Fin n) τ G = true} =
        {G | τ ≤ ∑ e ∈ sAll, edgeIndicator e G} := by
      ext G; simp [countTest_eq_true_iff, countStat_def, sAll]
    rw [hSet]
    have hm_pos : 0 < (#sAll : ℝ) * (q : ℝ) := by rw [hcard_sAll]; exact mul_pos hch_posR hq0
    have hm_le : (#sAll : ℝ) * (q : ℝ) ≤ τ := by
      rw [hcard_sAll, hτ]; nlinarith [hkRL_pos, hpq_nn]
    have hbern := binomialRandomMeasure_real_sum_edgeIndicator_ge_le sAll q hm_pos hm_le
    let D : ℝ := 4 * (2 * (n.choose 2 : ℝ) * (q : ℝ) + (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 3)
    have hDpos : 0 < D := by
      dsimp only [D]
      have h1 : 0 < 2 * (n.choose 2 : ℝ) * (q : ℝ) := by positivity
      have h2 : 0 ≤ (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 3 := by positivity
      linarith
    have hDle : D ≤ 8 * (1 + M) * (n : ℝ) ^ 2 * (q : ℝ) := by
      dsimp only [D]
      have h1 : 2 * (n.choose 2 : ℝ) * (q : ℝ) ≤ (n : ℝ) ^ 2 * (q : ℝ) :=
        mul_le_mul_of_nonneg_right h2ch_leR hq0.le
      have h2 : (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) ≤ ((n : ℝ) ^ 2 / 2) * (M * (q : ℝ)) :=
        mul_le_mul hmul_leR hpqM hpq_nn (by positivity)
      linarith
    have hEq :
        -((τ - (#sAll : ℝ) * (q : ℝ)) ^ 2) /
          (2 * (#sAll : ℝ) * (q : ℝ) + 2 * (τ - (#sAll : ℝ) * (q : ℝ)) / 3) =
        -((kR * kL : ℝ) ^ 2 * ((p : ℝ) - (q : ℝ)) ^ 2 / D) := by
      rw [hcard_sAll, hτ]
      have hnum : -(((n.choose 2 : ℝ) * (q : ℝ) + (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 2 -
          (n.choose 2 : ℝ) * (q : ℝ)) ^ 2) =
          -((kR * kL : ℝ) ^ 2 * ((p : ℝ) - (q : ℝ)) ^ 2) / 4 := by ring
      have hden : 2 * (n.choose 2 : ℝ) * (q : ℝ) +
          2 * ((n.choose 2 : ℝ) * (q : ℝ) + (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 2 -
            (n.choose 2 : ℝ) * (q : ℝ)) / 3 = D / 4 := by
        dsimp only [D]; ring
      rw [hnum, hden, div_div, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), ← neg_div]
    have hexp := exp_neg_mul_sq_div_le (p := p) (A := (kR * kL : ℝ) ^ 2)
      hc hq0 hqc (sq_pos_of_pos hn_posR) hDpos hM (sq_nonneg _) hDle
    refine hbern.trans (by rw [hEq]; convert hexp using 2)
  have hTypeII :
      (plantedBipartiteMeasure (Fin n) kR kL p q).real {G | countTest (Fin n) τ G = false} ≤
      Real.exp (-c₀ * ((kR * kL : ℝ) ^ 2 / (n : ℝ) ^ 2) * bernoulliChiSq (p : ℝ) (q : ℝ)) := by
    refine plantedBipartiteMeasure_real_le
      ((Fintype.card_fin n).symm ▸ hsum) p q _ fun cfg hcfg ↦ ?_
    rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨hR, hL, hDisj⟩
    have hfilt : sAll.filter (fun e ↦ e.1 ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet) =
        bipartiteEdgePairs (Fin n) cfg.1 cfg.2 := by ext e; simp [sAll]
    have hk₁ : #(sAll.filter (fun e ↦ e.1 ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet)) =
        kR * kL := by rw [hfilt, card_bipartiteEdgePairs hDisj, hR, hL]
    let k₀ := n.choose 2 - kR * kL
    have hk₀ : kR * kL + k₀ = #sAll := by rw [hcard_sAll]; omega
    have hm_pos : 0 < ((kR * kL : ℕ) : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ) := by
      have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le hq0 hqp
      have hk0_nn : (0 : ℝ) ≤ (k₀ : ℝ) * (q : ℝ) := by positivity
      push_cast; linarith [mul_pos hkRL_pos hp_pos]
    have hm_eq_real : ((kR * kL : ℕ) : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ) =
        (n.choose 2 : ℝ) * (q : ℝ) + (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) := by
      have hk0R : (k₀ : ℝ) = (n.choose 2 : ℝ) - ((kR * kL : ℕ) : ℝ) := by
        exact_mod_cast (rfl : k₀ = n.choose 2 - kR * kL)
      rw [hk0R]; push_cast; ring
    have hm_ge : τ ≤ ((kR * kL : ℕ) : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ) := by
      rw [hm_eq_real, hτ]; nlinarith [hkRL_pos, hpq_nn]
    have hSet : {G : SimpleGraph (Fin n) | countTest (Fin n) τ G = false} ⊆
        {G | ∑ e ∈ sAll, edgeIndicator e G ≤ τ} := fun G hG ↦ by
      simp only [Set.mem_ofPred_eq, countTest_eq_false_iff, countStat_def] at hG ⊢; exact hG.le
    have hchern := (measureReal_mono hSet).trans
      (fixedPlantedBipartiteMeasure_real_sum_edgeIndicator_le_le sAll cfg.1 cfg.2 p q
        hk₁ hk₀ hm_pos hm_ge)
    let D : ℝ := 8 * ((n.choose 2 : ℝ) * (q : ℝ) + (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)))
    have hDpos : 0 < D := by
      dsimp only [D]
      have h1 : 0 < (n.choose 2 : ℝ) * (q : ℝ) := mul_pos hch_posR hq0
      have h2 : 0 ≤ (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) := mul_nonneg hkRL_pos.le hpq_nn
      linarith
    have hDle : D ≤ 8 * (1 + M) * (n : ℝ) ^ 2 * (q : ℝ) := by
      dsimp only [D]
      have h1 : (n.choose 2 : ℝ) * (q : ℝ) ≤ ((n : ℝ) ^ 2 / 2) * (q : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hq0.le
      have h2 : (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) ≤ ((n : ℝ) ^ 2 / 2) * (M * (q : ℝ)) :=
        mul_le_mul hmul_leR hpqM hpq_nn (by positivity)
      linarith
    have hEq :
        -((((kR * kL : ℕ) : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ) - τ) ^ 2) /
          (2 * (((kR * kL : ℕ) : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ))) =
        -((kR * kL : ℝ) ^ 2 * ((p : ℝ) - (q : ℝ)) ^ 2 / D) := by
      rw [hm_eq_real, hτ]; dsimp only [D]
      have hden : 2 * ((n.choose 2 : ℝ) * (q : ℝ) + (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ))) ≠ 0 := by
        have h1 : 0 < (n.choose 2 : ℝ) * (q : ℝ) := mul_pos hch_posR hq0
        have h2 : 0 ≤ (kR * kL : ℝ) * ((p : ℝ) - (q : ℝ)) := mul_nonneg hkRL_pos.le hpq_nn
        linarith
      field_simp [hDpos.ne', hden]
      ring
    have hexp := exp_neg_mul_sq_div_le (p := p) (A := (kR * kL : ℝ) ^ 2)
      hc hq0 hqc (sq_pos_of_pos hn_posR) hDpos hM (sq_nonneg _) hDle
    refine hchern.trans (by rw [hEq]; convert hexp using 2)
  rw [testRisk_def]
  change (binomialRandomMeasure (Fin n) q).real {G | countTest (Fin n) τ G = true} +
      (plantedBipartiteMeasure (Fin n) kR kL p q).real
        {G | countTest (Fin n) τ G = false} ≤ _
  linarith [hTypeI, hTypeII]

/-- Explicit finite-`n` Type I + Type II risk bound for `maxDegTest`. -/
theorem testRisk_maxDegTest_le {n kR kL : ℕ} {p q : unitInterval} {M c : ℝ}
    (hkR : 1 ≤ kR) (hkL : 1 ≤ kL) (hsum : kR + kL ≤ n)
    (hq0 : 0 < (q : ℝ)) (hqp : (q : ℝ) ≤ (p : ℝ)) (hc : c < 1) (hqc : (q : ℝ) ≤ c)
    (hM : 0 ≤ M) (hpqM : (p : ℝ) - (q : ℝ) ≤ M * (q : ℝ)) :
    testRisk (binomialRandomMeasure (Fin n) q) (plantedBipartiteMeasure (Fin n) kR kL p q)
        (maxDegTest (Fin n) (maxDegThreshold n kR kL p q)) ≤
      2 * (n : ℝ) * Real.exp (-((1 - c) / (8 * (1 + M))) *
        ((max kR kL : ℝ) ^ 2 / (n : ℝ)) * bernoulliChiSq (p : ℝ) (q : ℝ)) := by
  let c₀ : ℝ := (1 - c) / (8 * (1 + M))
  let τ : ℝ := maxDegThreshold n kR kL p q
  have hτ : τ = (((n - 1 : ℕ) : ℝ) * (q : ℝ)) + (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 2 :=
    maxDegThreshold_def n kR kL p q
  have hn2 : 2 ≤ n := by omega
  have hneV : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_posR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hm_posR : (0 : ℝ) < (max kR kL : ℝ) := by
    exact_mod_cast (hkR.trans (le_max_left kR kL))
  have hmax_le_n1 : max kR kL ≤ n - 1 := max_le (by omega) (by omega)
  have hmax_le_nR : (max kR kL : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : max kR kL ≤ n)
  have hn1_le_nR : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hpq_nn : 0 ≤ (p : ℝ) - (q : ℝ) := sub_nonneg.mpr hqp
  have hMq_nn : 0 ≤ (n : ℝ) * (M * (q : ℝ)) := by positivity
  have hTypeI :
      (binomialRandomMeasure (Fin n) q).real {G | maxDegTest (Fin n) τ G = true} ≤
      (n : ℝ) * Real.exp (-c₀ * ((max kR kL : ℝ) ^ 2 / (n : ℝ)) *
        bernoulliChiSq (p : ℝ) (q : ℝ)) := by
    have hSet : {G : SimpleGraph (Fin n) | maxDegTest (Fin n) τ G = true} =
        ⋃ v ∈ (Finset.univ : Finset (Fin n)),
          {G | τ ≤ ∑ e ∈ incidentPairs (Fin n) v, edgeIndicator e G} := by
      ext G; simp [maxDegTest_eq_true_iff, maxDegStat_ge_iff]
    rw [hSet]
    have hEach : ∀ v ∈ (Finset.univ : Finset (Fin n)),
        (binomialRandomMeasure (Fin n) q).real
          {G | τ ≤ ∑ e ∈ incidentPairs (Fin n) v, edgeIndicator e G} ≤
          Real.exp (-c₀ * ((max kR kL : ℝ) ^ 2 / (n : ℝ)) * bernoulliChiSq (p : ℝ) (q : ℝ)) := by
      intro v _
      have hcard_v : #(incidentPairs (Fin n) v) = n - 1 := by
        rw [card_incidentPairs, Fintype.card_fin]
      have hm_pos : 0 < (#(incidentPairs (Fin n) v) : ℝ) * (q : ℝ) := by
        rw [hcard_v]; exact mul_pos hn1_posR hq0
      have hm_le : (#(incidentPairs (Fin n) v) : ℝ) * (q : ℝ) ≤ τ := by
        rw [hcard_v, hτ]; nlinarith [hm_posR, hpq_nn]
      have hbern := binomialRandomMeasure_real_sum_edgeIndicator_ge_le
        (incidentPairs (Fin n) v) q hm_pos hm_le
      let D : ℝ := 4 * (2 * ((n - 1 : ℕ) : ℝ) * (q : ℝ) +
        (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 3)
      have hDpos : 0 < D := by
        dsimp only [D]
        have h1 : 0 < 2 * ((n - 1 : ℕ) : ℝ) * (q : ℝ) := by positivity
        have h2 : 0 ≤ (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 3 := by positivity
        linarith
      have hDle : D ≤ 8 * (1 + M) * (n : ℝ) * (q : ℝ) := by
        dsimp only [D]
        have h1 : ((n - 1 : ℕ) : ℝ) * (q : ℝ) ≤ (n : ℝ) * (q : ℝ) :=
          mul_le_mul_of_nonneg_right hn1_le_nR hq0.le
        have h2 : (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)) ≤ (n : ℝ) * (M * (q : ℝ)) :=
          mul_le_mul hmax_le_nR hpqM hpq_nn (by positivity)
        linarith
      have hEq :
          -((τ - (#(incidentPairs (Fin n) v) : ℝ) * (q : ℝ)) ^ 2) /
            (2 * (#(incidentPairs (Fin n) v) : ℝ) * (q : ℝ) +
              2 * (τ - (#(incidentPairs (Fin n) v) : ℝ) * (q : ℝ)) / 3) =
          -((max kR kL : ℝ) ^ 2 * ((p : ℝ) - (q : ℝ)) ^ 2 / D) := by
        rw [hcard_v, hτ]
        have hnum : -((((n - 1 : ℕ) : ℝ) * (q : ℝ) + (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 2 -
            ((n - 1 : ℕ) : ℝ) * (q : ℝ)) ^ 2) =
            -((max kR kL : ℝ) ^ 2 * ((p : ℝ) - (q : ℝ)) ^ 2) / 4 := by ring
        have hden : 2 * ((n - 1 : ℕ) : ℝ) * (q : ℝ) +
            2 * (((n - 1 : ℕ) : ℝ) * (q : ℝ) + (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)) / 2 -
              ((n - 1 : ℕ) : ℝ) * (q : ℝ)) / 3 = D / 4 := by
          dsimp only [D]; ring
        rw [hnum, hden, div_div, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), ← neg_div]
      have hexp := exp_neg_mul_sq_div_le (p := p) (A := (max kR kL : ℝ) ^ 2)
        hc hq0 hqc hn_posR hDpos hM (sq_nonneg _) hDle
      refine hbern.trans (by rw [hEq]; convert hexp using 2)
    calc
      (binomialRandomMeasure (Fin n) q).real
          (⋃ v ∈ (Finset.univ : Finset (Fin n)),
            {G | τ ≤ ∑ e ∈ incidentPairs (Fin n) v, edgeIndicator e G})
        ≤ ∑ v ∈ (Finset.univ : Finset (Fin n)),
            (binomialRandomMeasure (Fin n) q).real
              {G | τ ≤ ∑ e ∈ incidentPairs (Fin n) v, edgeIndicator e G} :=
            measureReal_biUnion_finset_le_sum _ _ _
      _ ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)),
            Real.exp (-c₀ * ((max kR kL : ℝ) ^ 2 / (n : ℝ)) *
              bernoulliChiSq (p : ℝ) (q : ℝ)) :=
            Finset.sum_le_sum fun v hv ↦ hEach v hv
      _ = (n : ℝ) * Real.exp (-c₀ * ((max kR kL : ℝ) ^ 2 / (n : ℝ)) *
            bernoulliChiSq (p : ℝ) (q : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hTypeII :
      (plantedBipartiteMeasure (Fin n) kR kL p q).real {G | maxDegTest (Fin n) τ G = false} ≤
      Real.exp (-c₀ * ((max kR kL : ℝ) ^ 2 / (n : ℝ)) * bernoulliChiSq (p : ℝ) (q : ℝ)) := by
    refine plantedBipartiteMeasure_real_le
      ((Fintype.card_fin n).symm ▸ hsum) p q _ fun cfg hcfg ↦ ?_
    rcases mem_bipartiteConfigs_iff.mp hcfg with ⟨hR, hL, hDisj⟩
    have hex : ∃ v : Fin n,
        #((incidentPairs (Fin n) v).filter
          (fun e ↦ e.1 ∈ (plantedBipartiteGraph cfg.1 cfg.2).edgeSet)) = max kR kL := by
      rcases le_total kR kL with hle | hle
      · rcases Finset.card_pos.mp (hR ▸ hkR) with ⟨v, hv⟩
        exact ⟨v, by rw [card_filter_incidentPairs_mem_left hDisj hv, hL, max_eq_right hle]⟩
      · rcases Finset.card_pos.mp (hL ▸ hkL) with ⟨v, hv⟩
        exact ⟨v, by rw [card_filter_incidentPairs_mem_right hDisj hv, hR, max_eq_left hle]⟩
    rcases hex with ⟨v, hk₁⟩
    let s := incidentPairs (Fin n) v
    have hcard_s : #s = n - 1 := by rw [card_incidentPairs, Fintype.card_fin]
    let k₀ := (n - 1) - max kR kL
    have hk₀ : max kR kL + k₀ = #s := by rw [hcard_s]; omega
    have hm_pos : 0 < ((max kR kL : ℕ) : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ) := by
      have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le hq0 hqp
      have hk0_nn : (0 : ℝ) ≤ (k₀ : ℝ) * (q : ℝ) := by positivity
      push_cast; linarith [mul_pos hm_posR hp_pos]
    have hm_eq_real : ((max kR kL : ℕ) : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ) =
        ((n - 1 : ℕ) : ℝ) * (q : ℝ) + (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)) := by
      have hk0R : (k₀ : ℝ) = ((n - 1 : ℕ) : ℝ) - ((max kR kL : ℕ) : ℝ) := by
        exact_mod_cast (rfl : k₀ = (n - 1) - max kR kL)
      rw [hk0R]; push_cast; ring
    have hm_ge : τ ≤ ((max kR kL : ℕ) : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ) := by
      rw [hm_eq_real, hτ]; nlinarith [hm_posR, hpq_nn]
    have hSet : {G : SimpleGraph (Fin n) | maxDegTest (Fin n) τ G = false} ⊆
        {G | ∑ e ∈ s, edgeIndicator e G ≤ τ} := fun G hG ↦ by
      simp only [Set.mem_ofPred_eq, maxDegTest_eq_false_iff] at hG ⊢
      exact (sum_incidentPairs_le_maxDegStat v).trans hG.le
    have hchern := (measureReal_mono hSet).trans
      (fixedPlantedBipartiteMeasure_real_sum_edgeIndicator_le_le s cfg.1 cfg.2 p q
        hk₁ hk₀ hm_pos hm_ge)
    let D : ℝ := 8 * (((n - 1 : ℕ) : ℝ) * (q : ℝ) + (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)))
    have hDpos : 0 < D := by
      dsimp only [D]
      have h1 : 0 < ((n - 1 : ℕ) : ℝ) * (q : ℝ) := mul_pos hn1_posR hq0
      have h2 : 0 ≤ (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)) := mul_nonneg hm_posR.le hpq_nn
      linarith
    have hDle : D ≤ 8 * (1 + M) * (n : ℝ) * (q : ℝ) := by
      dsimp only [D]
      have h1 : ((n - 1 : ℕ) : ℝ) * (q : ℝ) ≤ (n : ℝ) * (q : ℝ) :=
        mul_le_mul_of_nonneg_right hn1_le_nR hq0.le
      have h2 : (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)) ≤ (n : ℝ) * (M * (q : ℝ)) :=
        mul_le_mul hmax_le_nR hpqM hpq_nn (by positivity)
      linarith
    have hEq :
        -((((max kR kL : ℕ) : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ) - τ) ^ 2) /
          (2 * (((max kR kL : ℕ) : ℝ) * (p : ℝ) + (k₀ : ℝ) * (q : ℝ))) =
        -((max kR kL : ℝ) ^ 2 * ((p : ℝ) - (q : ℝ)) ^ 2 / D) := by
      rw [hm_eq_real, hτ]; dsimp only [D]
      have hden : 2 * (((n - 1 : ℕ) : ℝ) * (q : ℝ) +
          (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ))) ≠ 0 := by
        have h1 : 0 < ((n - 1 : ℕ) : ℝ) * (q : ℝ) := mul_pos hn1_posR hq0
        have h2 : 0 ≤ (max kR kL : ℝ) * ((p : ℝ) - (q : ℝ)) := mul_nonneg hm_posR.le hpq_nn
        linarith
      field_simp [hDpos.ne', hden]
      ring
    have hexp := exp_neg_mul_sq_div_le (p := p) (A := (max kR kL : ℝ) ^ 2)
      hc hq0 hqc hn_posR hDpos hM (sq_nonneg _) hDle
    refine hchern.trans (by rw [hEq]; convert hexp using 2)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hTypeII' :
      (plantedBipartiteMeasure (Fin n) kR kL p q).real {G | maxDegTest (Fin n) τ G = false} ≤
      (n : ℝ) * Real.exp (-c₀ * ((max kR kL : ℝ) ^ 2 / (n : ℝ)) *
        bernoulliChiSq (p : ℝ) (q : ℝ)) :=
    hTypeII.trans (le_mul_of_one_le_left (Real.exp_pos _).le hn1)
  rw [testRisk_def]
  change (binomialRandomMeasure (Fin n) q).real {G | maxDegTest (Fin n) τ G = true} +
      (plantedBipartiteMeasure (Fin n) kR kL p q).real
        {G | maxDegTest (Fin n) τ G = false} ≤ _
  linarith [hTypeI, hTypeII']

private lemma max_mul_min_nat_cast (a b : ℕ) :
    (max a b : ℝ) * (min a b : ℝ) = (a : ℝ) * (b : ℝ) := by
  rcases le_total (a : ℝ) (b : ℝ) with h | h
  · rw [max_eq_right h, min_eq_left h, mul_comm]
  · rw [max_eq_left h, min_eq_right h]

/-- Non-asymptotic `δ`-level risk guarantee for `scanTest` under a `bernoulliChiSq` lower bound:
for `δ ∈ (0, 1)`, `1 ≤ kR, kL`, and `3 * max kR kL ≤ n`, the scan test achieves risk at most `δ`.
-/
theorem scanTest_risk_le_of_chiSq {n kR kL : ℕ} {p q : unitInterval} {M c δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hkR : 1 ≤ kR) (hkL : 1 ≤ kL) (h3max : 3 * max kR kL ≤ n)
    (hq0 : 0 < (q : ℝ)) (hqp : (q : ℝ) ≤ (p : ℝ)) (hc : c < 1) (hqc : (q : ℝ) ≤ c)
    (hM : 0 ≤ M) (hpqM : (p : ℝ) - (q : ℝ) ≤ M * (q : ℝ))
    (hChiSq : ((32 * (1 + M)) / (1 - c)) *
      ((Real.log ((n : ℝ) / (max kR kL : ℝ)) + Real.log (2 / δ) / (max kR kL : ℝ)) /
        (min kR kL : ℝ)) ≤ bernoulliChiSq (p : ℝ) (q : ℝ)) :
    testRisk (binomialRandomMeasure (Fin n) q) (plantedBipartiteMeasure (Fin n) kR kL p q)
        (scanTest (Fin n) kR kL (scanThreshold kR kL p q)) ≤ δ := by
  have hsum : kR + kL ≤ n := by omega
  have hm_pos : (0 : ℝ) < (max kR kL : ℝ) := by exact_mod_cast (hkR.trans (le_max_left kR kL))
  have hs_pos : (0 : ℝ) < (min kR kL : ℝ) := by exact_mod_cast (lt_min hkR hkL)
  have h1c : 0 < 1 - c := sub_pos.mpr hc
  have h1M : 0 < 1 + M := by linarith
  have h2δ_gt1 : 1 < 2 / δ := (one_lt_div hδ.1).mpr (by linarith [hδ.2])
  have hlog2δ_pos : 0 < Real.log (2 / δ) := Real.log_pos h2δ_gt1
  have hnm_ge3 : 3 ≤ (n : ℝ) / (max kR kL : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have h3R : ((3 * max kR kL : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3max
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_max] using h3R
  have hnm_pos : 0 < (n : ℝ) / (max kR kL : ℝ) := by linarith
  have he_le : Real.exp 1 ≤ (n : ℝ) / (max kR kL : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hPowBound : (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (2 * max kR kL) ≤
      Real.exp (4 * (max kR kL : ℝ) * Real.log ((n : ℝ) / (max kR kL : ℝ))) := by
    have hbase : Real.exp 1 * (n : ℝ) / (max kR kL : ℝ) ≤
        ((n : ℝ) / (max kR kL : ℝ)) ^ 2 := by
      rw [mul_div_assoc, sq]
      exact mul_le_mul_of_nonneg_right he_le hnm_pos.le
    calc
      (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (2 * max kR kL)
        ≤ (((n : ℝ) / (max kR kL : ℝ)) ^ 2) ^ (2 * max kR kL) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = (Real.exp (Real.log ((n : ℝ) / (max kR kL : ℝ)))) ^ (4 * max kR kL) := by
          rw [Real.exp_log hnm_pos, ← pow_mul]
          congr 1; omega
      _ = Real.exp (4 * (max kR kL : ℝ) * Real.log ((n : ℝ) / (max kR kL : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast [Nat.cast_max]
          ring
  have hExpLower :
      4 * (max kR kL : ℝ) * Real.log ((n : ℝ) / (max kR kL : ℝ)) + Real.log (2 / δ) ≤
        ((1 - c) / (8 * (1 + M))) * (kR * kL : ℝ) * bernoulliChiSq (p : ℝ) (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hChiSq
      (show 0 ≤ ((1 - c) / (8 * (1 + M))) * (kR * kL : ℝ) by positivity)
    have hSimp :
        ((1 - c) / (8 * (1 + M))) * ((kR : ℝ) * (kL : ℝ)) *
          (((32 * (1 + M)) / (1 - c)) *
            ((Real.log ((n : ℝ) / (max kR kL : ℝ)) + Real.log (2 / δ) / (max kR kL : ℝ)) /
              (min kR kL : ℝ))) =
          4 * (max kR kL : ℝ) * Real.log ((n : ℝ) / (max kR kL : ℝ)) + 4 * Real.log (2 / δ) := by
      rw [← max_mul_min_nat_cast kR kL]
      field_simp [h1c.ne', h1M.ne', hm_pos.ne', hs_pos.ne']
      ring
    linarith
  calc
    testRisk (binomialRandomMeasure (Fin n) q) (plantedBipartiteMeasure (Fin n) kR kL p q)
        (scanTest (Fin n) kR kL (scanThreshold kR kL p q))
      ≤ 2 * (Real.exp 1 * (n : ℝ) / (max kR kL : ℝ)) ^ (2 * max kR kL) *
          Real.exp (-((1 - c) / (8 * (1 + M))) * (kR * kL : ℝ) *
            bernoulliChiSq (p : ℝ) (q : ℝ)) :=
        testRisk_scanTest_le hkR hkL hsum hq0 hqp hc hqc hM hpqM
    _ ≤ 2 * Real.exp (4 * (max kR kL : ℝ) * Real.log ((n : ℝ) / (max kR kL : ℝ))) *
          Real.exp (-(4 * (max kR kL : ℝ) * Real.log ((n : ℝ) / (max kR kL : ℝ)) +
            Real.log (2 / δ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hPowBound zero_le_two) ?_
          (Real.exp_pos _).le (by positivity)
        exact Real.exp_le_exp.mpr (by linarith)
    _ = 2 * Real.exp (-Real.log (2 / δ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ.1), inv_div,
          mul_div_cancel₀ _ two_ne_zero]

/-- Non-asymptotic `δ`-level risk guarantee for `countTest` under a `bernoulliChiSq` lower bound:
for `δ ∈ (0, 1)`, `1 ≤ kR, kL`, and `kR + kL ≤ n`, the count test achieves risk at most `δ`. -/
theorem countTest_risk_le_of_chiSq {n kR kL : ℕ} {p q : unitInterval} {M c δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hkR : 1 ≤ kR) (hkL : 1 ≤ kL) (hsum : kR + kL ≤ n)
    (hq0 : 0 < (q : ℝ)) (hqp : (q : ℝ) ≤ (p : ℝ)) (hc : c < 1) (hqc : (q : ℝ) ≤ c)
    (hM : 0 ≤ M) (hpqM : (p : ℝ) - (q : ℝ) ≤ M * (q : ℝ))
    (hChiSq : ((8 * (1 + M)) / (1 - c)) *
      (((n : ℝ) ^ 2 / ((kR : ℝ) ^ 2 * (kL : ℝ) ^ 2)) * Real.log (2 / δ)) ≤
        bernoulliChiSq (p : ℝ) (q : ℝ)) :
    testRisk (binomialRandomMeasure (Fin n) q) (plantedBipartiteMeasure (Fin n) kR kL p q)
        (countTest (Fin n) (countThreshold n kR kL p q)) ≤ δ := by
  have hkR_pos : (0 : ℝ) < (kR : ℝ) := by exact_mod_cast hkR
  have hkL_pos : (0 : ℝ) < (kL : ℝ) := by exact_mod_cast hkL
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1c : 0 < 1 - c := sub_pos.mpr hc
  have h1M : 0 < 1 + M := by linarith
  have hExpLower :
      Real.log (2 / δ) ≤
        ((1 - c) / (8 * (1 + M))) * ((kR * kL : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          bernoulliChiSq (p : ℝ) (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hChiSq
      (show 0 ≤ ((1 - c) / (8 * (1 + M))) * ((kR * kL : ℝ) ^ 2 / (n : ℝ) ^ 2) by positivity)
    have hSimp :
        ((1 - c) / (8 * (1 + M))) * (((kR : ℝ) * (kL : ℝ)) ^ 2 / (n : ℝ) ^ 2) *
          (((8 * (1 + M)) / (1 - c)) *
            (((n : ℝ) ^ 2 / ((kR : ℝ) ^ 2 * (kL : ℝ) ^ 2)) * Real.log (2 / δ))) =
          Real.log (2 / δ) := by
      field_simp [h1c.ne', h1M.ne', hn_pos.ne', hkR_pos.ne', hkL_pos.ne']
    linarith
  calc
    testRisk (binomialRandomMeasure (Fin n) q) (plantedBipartiteMeasure (Fin n) kR kL p q)
        (countTest (Fin n) (countThreshold n kR kL p q))
      ≤ 2 * Real.exp (-((1 - c) / (8 * (1 + M))) * ((kR * kL : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          bernoulliChiSq (p : ℝ) (q : ℝ)) :=
        testRisk_countTest_le hkR hkL hsum hq0 hqp hc hqc hM hpqM
    _ ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ.1), inv_div,
          mul_div_cancel₀ _ two_ne_zero]

/-- Non-asymptotic `δ`-level risk guarantee for `maxDegTest` under a `bernoulliChiSq` lower bound:
for `δ ∈ (0, 1)`, `1 ≤ kR, kL`, and `kR + kL ≤ n`, the maximum-degree test achieves risk `≤ δ`. -/
theorem maxDegTest_risk_le_of_chiSq {n kR kL : ℕ} {p q : unitInterval} {M c δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hkR : 1 ≤ kR) (hkL : 1 ≤ kL) (hsum : kR + kL ≤ n)
    (hq0 : 0 < (q : ℝ)) (hqp : (q : ℝ) ≤ (p : ℝ)) (hc : c < 1) (hqc : (q : ℝ) ≤ c)
    (hM : 0 ≤ M) (hpqM : (p : ℝ) - (q : ℝ) ≤ M * (q : ℝ))
    (hChiSq : ((8 * (1 + M)) / (1 - c)) *
      (((n : ℝ) / (max kR kL : ℝ) ^ 2) * (Real.log (n : ℝ) + Real.log (2 / δ))) ≤
        bernoulliChiSq (p : ℝ) (q : ℝ)) :
    testRisk (binomialRandomMeasure (Fin n) q) (plantedBipartiteMeasure (Fin n) kR kL p q)
        (maxDegTest (Fin n) (maxDegThreshold n kR kL p q)) ≤ δ := by
  have hm_pos : (0 : ℝ) < (max kR kL : ℝ) := by exact_mod_cast (hkR.trans (le_max_left kR kL))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1c : 0 < 1 - c := sub_pos.mpr hc
  have h1M : 0 < 1 + M := by linarith
  have hExpLower :
      Real.log (n : ℝ) + Real.log (2 / δ) ≤
        ((1 - c) / (8 * (1 + M))) * ((max kR kL : ℝ) ^ 2 / (n : ℝ)) *
          bernoulliChiSq (p : ℝ) (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hChiSq
      (show 0 ≤ ((1 - c) / (8 * (1 + M))) * ((max kR kL : ℝ) ^ 2 / (n : ℝ)) by positivity)
    have hSimp :
        ((1 - c) / (8 * (1 + M))) * ((max kR kL : ℝ) ^ 2 / (n : ℝ)) *
          (((8 * (1 + M)) / (1 - c)) *
            (((n : ℝ) / (max kR kL : ℝ) ^ 2) * (Real.log (n : ℝ) + Real.log (2 / δ)))) =
          Real.log (n : ℝ) + Real.log (2 / δ) := by
      field_simp [h1c.ne', h1M.ne', hn_pos.ne', hm_pos.ne']
    linarith
  calc
    testRisk (binomialRandomMeasure (Fin n) q) (plantedBipartiteMeasure (Fin n) kR kL p q)
        (maxDegTest (Fin n) (maxDegThreshold n kR kL p q))
      ≤ 2 * (n : ℝ) * Real.exp (-((1 - c) / (8 * (1 + M))) *
          ((max kR kL : ℝ) ^ 2 / (n : ℝ)) * bernoulliChiSq (p : ℝ) (q : ℝ)) :=
        testRisk_maxDegTest_le hkR hkL hsum hq0 hqp hc hqc hM hpqM
    _ ≤ 2 * (n : ℝ) * Real.exp (-(Real.log (n : ℝ) + Real.log (2 / δ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = δ := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hn_pos,
          Real.exp_log (div_pos two_pos hδ.1), inv_div]
        field_simp [hn_pos.ne']

end RiskBounds

end Papers.arxiv_2302_03658
