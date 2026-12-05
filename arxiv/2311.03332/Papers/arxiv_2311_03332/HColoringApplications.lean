module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Alkis Kalavasis, Anthimos
   Vardis Kandiros, "Learning Hard-Constrained Models with One Sample", arXiv:2311.03332 (v1),
   https://arxiv.org/abs/2311.03332. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.SequentialDominance
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2311_03332.HColoringNegative
public import Papers.arxiv_2311_03332.HColoringPositive

import Mathlib.Data.Fintype.Prod

/-!
# Applications to Proper $q$-Colorings and Permissive $H$-Coloring Models (`arXiv:2311.03332v1`)

This module formalizes the applications of the general 2-Rainbow parameter-estimation theorem from
Andreas Galanis, Alkis Kalavasis, and Anthimos Vardis Kandiros,
*"Learning Hard-Constrained Models with One Sample"* (`arXiv:2311.03332v1`), under standard Lean
axioms:

## Main declarations

- `Papers.«arxiv-2311.03332».IsTwoHopIndependent`,
  `Papers.«arxiv-2311.03332».exists_twoHopIndependent_card_ge`: greedy construction of a maximal
  2-hop independent set (pairwise disjoint closed neighborhoods) of size at least $|V| / (d + 1)^2$.
- `Papers.«arxiv-2311.03332».openNeighborhood_coupling_counterexample_k2`: $K_2$ counterexample to
  the literal parenthetical wording of Lemma 12 (`lemma:coupling-lower bound`, "mutually disjoint
  neighborhoods" without non-adjacency).
- `Papers.«arxiv-2311.03332».properColoring_coupling_lower_bound`: repaired coupling conditional
  lower bound (Lemma 12) under `IsTwoHopIndependent` for $q \ge d + 2$.
- `Papers.«arxiv-2311.03332».properColoring_satisfiesTwoRainbow`,
  `Papers.«arxiv-2311.03332».proper_coloring_nonidentifiable_of_le`,
  `Papers.«arxiv-2311.03332».proper_coloring_parameter_estimation`: sharp phase transition
  (Corollary 4) for single-sample proper $q$-coloring learning at $q = d + 1$ vs. $q \ge d + 2$.
- `Papers.«arxiv-2311.03332».exists_isHColoring_of_hasUnconstrainedColor`,
  `Papers.«arxiv-2311.03332».permissive_site_cond_ge`,
  `Papers.«arxiv-2311.03332».permissive_nhd_cond_ge`,
  `Papers.«arxiv-2311.03332».permissive_satisfiesTwoRainbow`,
  `Papers.«arxiv-2311.03332».permissive_parameter_estimation`: single-sample parameter estimation
  for permissive $H$-coloring models (Corollary 5).

## Source correspondence

- `output.tex` (`arXiv:2311.03332v1`):
  - Greedy 2-hop independent set (`output.tex:859`, `1744`, `1812`): `IsTwoHopIndependent`,
    `exists_twoHopIndependent_card_ge`.
  - Lemma 12 (`lemma:coupling-lower bound`, `output.tex:862-869`, `1746-1785`):
    `openNeighborhood_coupling_counterexample_k2`, `properColoring_coupling_lower_bound`.
  - Corollary 4 (`t:q_coloring`, `output.tex:578-593`, `1788-1800`):
    `properColoring_satisfiesTwoRainbow`, `proper_coloring_nonidentifiable_of_le`,
    `proper_coloring_parameter_estimation`.
  - Corollary 5 (`cor:permissive`, `output.tex:602-612`, `1805-1845`):
    `exists_isHColoring_of_hasUnconstrainedColor`, `permissive_site_cond_ge`,
    `permissive_nhd_cond_ge`, `permissive_satisfiesTwoRainbow`,
    `permissive_parameter_estimation`.
-/

public section

open Finset Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_03332

/-! ### 1. Greedy 2-Hop Independent Sets -/

section TwoHopIndependent

/-- A vertex set `R : Finset V` is *2-hop independent* in `G` if distinct vertices in `R` are
neither adjacent nor share a common neighbor (equivalently, their closed neighborhoods are pairwise
disjoint). -/
def IsTwoHopIndependent {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Finset V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ R → v ∈ R → u ≠ v →
    ¬ G.Adj u v ∧ Disjoint (G.neighborFinset u) (G.neighborFinset v)

@[simp]
theorem isTwoHopIndependent_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : Finset V} :
    IsTwoHopIndependent G R ↔
      ∀ ⦃u v : V⦄, u ∈ R → v ∈ R → u ≠ v →
        ¬ G.Adj u v ∧ Disjoint (G.neighborFinset u) (G.neighborFinset v) := Iff.rfl

private def closedTwoBall {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : Finset V :=
  insert u (G.neighborFinset u ∪ (G.neighborFinset u).biUnion fun w ↦ G.neighborFinset w)

private lemma mem_closedTwoBall_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} :
    v ∈ closedTwoBall G u ↔
      v = u ∨ G.Adj u v ∨ ¬ Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  simp only [closedTwoBall, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
    G.mem_neighborFinset, Finset.not_disjoint_iff]
  constructor
  · rintro (rfl | huv | ⟨w, huw, hwv⟩)
    · exact .inl rfl
    · exact .inr (.inl huv)
    · exact .inr (.inr ⟨w, huw, hwv.symm⟩)
  · rintro (rfl | huv | ⟨w, huw, hvw⟩)
    · exact .inl rfl
    · exact .inr (.inl huv)
    · exact .inr (.inr ⟨w, huw, hvw.symm⟩)

private lemma card_closedTwoBall_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ d) (u : V) :
    (closedTwoBall G u).card ≤ (d + 1) ^ 2 := by
  have hdeg_le : ∀ w : V, (G.neighborFinset w).card ≤ d := fun w ↦ by
    rw [G.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree w).trans hdeg
  have h1 : (closedTwoBall G u).card ≤
      1 + ((G.neighborFinset u).card +
        ((G.neighborFinset u).biUnion fun w ↦ G.neighborFinset w).card) :=
    (Finset.card_insert_le _ _).trans
      (by rw [Nat.add_comm 1]; exact Nat.add_le_add_right (Finset.card_union_le _ _) 1)
  have h2 : ((G.neighborFinset u).biUnion fun w ↦ G.neighborFinset w).card ≤ d * d := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun w _ ↦ hdeg_le w).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact Nat.mul_le_mul_right d (hdeg_le u)
  have h3 : (closedTwoBall G u).card ≤ 1 + d + d * d := by linarith [hdeg_le u]
  exact h3.trans (by nlinarith)

private lemma exists_maximal_twoHopIndependent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ R : Finset V, IsTwoHopIndependent G R ∧ Finset.univ ⊆ R.biUnion (closedTwoBall G) := by
  classical
  let indSets : Finset (Finset V) :=
    Finset.univ.filter fun R : Finset V ↦ IsTwoHopIndependent G R
  have hne : indSets.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h ↦ absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨R, hR_mem, hR_max⟩ := indSets.exists_max_image Finset.card hne
  have hR_ind : IsTwoHopIndependent G R := (Finset.mem_filter.mp hR_mem).2
  refine ⟨R, hR_ind, fun u _ ↦ ?_⟩
  by_contra hu_not
  have hu_not_R : u ∉ R := fun huR ↦
    hu_not (Finset.mem_biUnion.mpr ⟨u, huR, mem_closedTwoBall_iff.mpr (.inl rfl)⟩)
  have h_all : ∀ v ∈ R,
      u ≠ v ∧ ¬ G.Adj u v ∧ Disjoint (G.neighborFinset u) (G.neighborFinset v) := fun v hv ↦ by
    have hnv : u ∉ closedTwoBall G v := fun h ↦ hu_not (Finset.mem_biUnion.mpr ⟨v, hv, h⟩)
    rw [mem_closedTwoBall_iff, not_or, not_or] at hnv
    exact ⟨hnv.1, fun hadj ↦ hnv.2.1 hadj.symm, (not_not.mp hnv.2.2).symm⟩
  have hRu_ind : IsTwoHopIndependent G (insert u R) := by
    intro a b ha hb hab
    rcases Finset.mem_insert.mp ha with rfl | haR
    · rcases Finset.mem_insert.mp hb with rfl | hbR
      · exact absurd rfl hab
      · exact (h_all b hbR).2
    · rcases Finset.mem_insert.mp hb with rfl | hbR
      · refine ⟨fun h ↦ (h_all a haR).2.1 h.symm, (h_all a haR).2.2.symm⟩
      · exact hR_ind haR hbR hab
  have hRu_mem : insert u R ∈ indSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRu_ind⟩
  have hle := hR_max (insert u R) hRu_mem
  rw [Finset.card_insert_of_notMem hu_not_R] at hle
  omega

/-- Every finite graph `G` of maximum degree at most `d` contains a 2-hop independent set `R` of
size at least `|V| / (d + 1)^2` (`output.tex:859`, `1744`, `1812`). -/
theorem exists_twoHopIndependent_card_ge {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ d) :
    ∃ R : Finset V, IsTwoHopIndependent G R ∧
      (Fintype.card V : ℝ) / ((d : ℝ) + 1) ^ 2 ≤ (R.card : ℝ) := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨R, hR_ind, hR_cov⟩ := exists_maximal_twoHopIndependent G
  have hnat : Fintype.card V ≤ R.card * (d + 1) ^ 2 := by
    calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
      _ ≤ (R.biUnion (closedTwoBall G)).card := Finset.card_le_card hR_cov
      _ ≤ ∑ u ∈ R, (closedTwoBall G u).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ R, (d + 1) ^ 2 := Finset.sum_le_sum fun u _ ↦ card_closedTwoBall_le G hdeg u
      _ = R.card * (d + 1) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
  refine ⟨R, hR_ind, ?_⟩
  have hpos : (0 : ℝ) < ((d : ℝ) + 1) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  exact_mod_cast hnat

end TwoHopIndependent

/-! ### 2. Proper $q$-Coloring Coupling Lower Bound & $K_2$ Errata Counterexample -/

section CouplingLowerBound

private lemma hcolMeasure_real_eq_filter_sum {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : SimpleGraph V} {H : Digraph (Fin q)} (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ)
    (S : Set (V → Fin q)) :
    (hcolMeasure G H hΩ β).real S =
      (∑ σ ∈ (@Finset.filter _ (fun σ ↦ IsHColoring G H σ ∧ σ ∈ S)
        (Classical.decPred _) Finset.univ),
        Real.exp (∑ i : Fin q, β i * (colorCount σ i : ℝ))) / hcolZ G H β := by
  classical
  have hZ : 0 < hcolZ G H β := hcolZ_pos hΩ β
  have hS : MeasurableSet S := S.toFinite.measurableSet
  rw [measureReal_def, hcolMeasure_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS,
    PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun σ _ ↦
      ((Set.indicator_le_self _ _ σ).trans_lt ((hcolPMF G H hΩ β).apply_lt_top σ)).ne]
  have heq_set : (@Finset.filter _ (fun σ ↦ IsHColoring G H σ ∧ σ ∈ S)
      (Classical.decPred _) Finset.univ) =
      Finset.univ.filter (fun σ ↦ IsHColoring G H σ ∧ σ ∈ S) := by ext σ; simp
  rw [heq_set, Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hP : σ ∈ S
  · by_cases hσ : IsHColoring G H σ
    · simp only [hP, Set.indicator_of_mem, hσ, and_self, ↓reduceIte,
        hcolPMF_apply_of_isHColoring hΩ β hσ,
        ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le)]
    · simp only [hP, Set.indicator_of_mem, hσ, false_and, ↓reduceIte,
        hcolPMF_apply_of_not_isHColoring hΩ β hσ, ENNReal.toReal_zero]
  · simp [hP]

private lemma cond_measureReal_hcol_eq_div {V : Type*} [Fintype V] {q : ℕ}
    {G : SimpleGraph V} {H : Digraph (Fin q)} (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ)
    (F E : Set (V → Fin q)) :
    ((hcolMeasure G H hΩ β)[|F]).real E =
      (hcolMeasure G H hΩ β).real (F ∩ E) / (hcolMeasure G H hΩ β).real F := by
  have hF_meas : MeasurableSet F := F.toFinite.measurableSet
  rw [measureReal_def, cond_apply hF_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, inv_mul_eq_div]

private lemma canRecolor_properColoring_iff {V : Type*} {q : ℕ} {G : SimpleGraph V}
    {σ : V → Fin q} (hσ : IsHColoring G (properColoringDigraph q) σ) {v : V} {s : Fin q} :
    CanRecolor G (properColoringDigraph q) σ v s ↔ ∀ w : V, G.Adj v w → σ w ≠ s := by
  rw [canRecolor_iff_forall_adj (isSymmetric_properColoringDigraph q) hσ]
  refine ⟨fun h w hvw hw ↦ ?_, fun h w hvw ↦ ?_⟩
  · have hadj := h w hvw
    rw [properColoringDigraph_adj] at hadj
    exact hadj hw.symm
  · rw [properColoringDigraph_adj]
    exact fun hsw ↦ h w hvw hsw.symm

/-- **Errata Counterexample for `lemma:coupling-lower bound` (`K_2`, `d = 1`, `q = 3`, `r = 0`)**:
If one only requires pairwise disjoint *open* neighborhoods $\mathcal{N}_G(u) \cap \mathcal{N}_G(v)
= \emptyset$ (as stated parenthetically in `output.tex:864, 1744, 1812`), adjacent vertices `0` and
`1` in $K_2$ satisfy `Disjoint (K₂.neighborFinset 0) (K₂.neighborFinset 1)` and the positive
prefix condition at `0`, yet the conditional probability at `1` is `0 < 1 / (1 + 3^2 * exp 0)`. -/
theorem openNeighborhood_coupling_counterexample_k2 :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : Digraph (Fin 3) := properColoringDigraph 3
    let hΩ : ∃ σ, IsHColoring G H σ := ⟨fun i ↦ ⟨i.1, by omega⟩, by
      rw [isHColoring_properColoringDigraph_iff]
      intro u v huv h
      exact huv (Fin.ext (by
        have hv := congrArg Fin.val h
        simpa using hv))⟩
    let F : Set (Fin 2 → Fin 3) :=
      {σ | CanRecolor G H σ 0 0 ∧ CanRecolor G H σ 0 2}
    let E : Set (Fin 2 → Fin 3) :=
      {σ | CanRecolor G H σ 1 0 ∧ CanRecolor G H σ 1 2}
    G.maxDegree ≤ 1 ∧
      Disjoint (G.neighborFinset 0) (G.neighborFinset 1) ∧
      0 < (hcolMeasure G H hΩ 0).real F ∧
      ((hcolMeasure G H hΩ 0)[|F]).real E = 0 ∧
      ((hcolMeasure G H hΩ 0)[|F]).real E <
        1 / (1 + (3 : ℝ) ^ (1 + 1) * Real.exp ((∑ s : Fin 3, |(0 : Fin 3 → ℝ) s|) * 1)) := by
  intro G H hΩ F E
  have hdeg : G.maxDegree ≤ 1 := by
    rw [SimpleGraph.maxDegree_top]; norm_num
  have hdisj : Disjoint (G.neighborFinset 0) (G.neighborFinset 1) := by
    rw [Finset.disjoint_left]
    intro w hw0 hw1
    simp only [G, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj] at hw0 hw1
    omega
  let σ₀ : Fin 2 → Fin 3 := ![0, 1]
  have hσ₀ : IsHColoring G H σ₀ := by
    rw [isHColoring_properColoringDigraph_iff]
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [G, σ₀]
  have hσ₀F : σ₀ ∈ F := by
    refine ⟨?_, ?_⟩ <;>
      rw [canRecolor_properColoring_iff hσ₀] <;>
      intro w hw <;> fin_cases w <;> simp_all [G, σ₀]
  have hF_pos : 0 < (hcolMeasure G H hΩ 0).real F := by
    have hsingle_pos : 0 < (hcolMeasure G H hΩ 0).real {σ₀} := by
      rw [measureReal_def, hcolMeasure_def,
        PMF.toMeasure_apply_singleton _ σ₀ (MeasurableSet.singleton σ₀),
        hcolPMF_apply_of_isHColoring hΩ 0 hσ₀,
        ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (hcolZ_pos hΩ 0).le)]
      exact div_pos (Real.exp_pos _) (hcolZ_pos hΩ 0)
    exact lt_of_lt_of_le hsingle_pos
      (measureReal_mono (Set.singleton_subset_iff.mpr hσ₀F))
  have hFE_disj : ∀ σ : Fin 2 → Fin 3, σ ∈ F ∩ E → ¬ IsHColoring G H σ := by
    rintro σ ⟨⟨h00, h02⟩, ⟨h10, h12⟩⟩ hσ
    have h01 : G.Adj (0 : Fin 2) 1 := by simp [G]
    have h10_adj : G.Adj (1 : Fin 2) 0 := by simp [G]
    have hσ1_ne0 : σ 1 ≠ 0 := (canRecolor_properColoring_iff hσ).mp h00 1 h01
    have hσ1_ne2 : σ 1 ≠ 2 := (canRecolor_properColoring_iff hσ).mp h02 1 h01
    have hσ0_ne0 : σ 0 ≠ 0 := (canRecolor_properColoring_iff hσ).mp h10 0 h10_adj
    have hσ0_ne2 : σ 0 ≠ 2 := (canRecolor_properColoring_iff hσ).mp h12 0 h10_adj
    have hσ01 : σ 0 ≠ σ 1 := (isHColoring_properColoringDigraph_iff.mp hσ) h01
    have h0_eq : σ 0 = 1 := by omega
    have h1_eq : σ 1 = 1 := by omega
    exact hσ01 (h0_eq.trans h1_eq.symm)
  have hFE0 : (hcolMeasure G H hΩ 0).real (F ∩ E) = 0 := by
    rw [hcolMeasure_real_eq_filter_sum hΩ 0 (F ∩ E)]
    have hsum0 : (∑ σ ∈ (@Finset.filter _ (fun σ ↦ IsHColoring G H σ ∧ σ ∈ F ∩ E)
        (Classical.decPred _) Finset.univ),
        Real.exp (∑ i : Fin 3, (0 : Fin 3 → ℝ) i * (colorCount σ i : ℝ))) = 0 :=
      Finset.sum_eq_zero fun σ hσ ↦ by
        rcases (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ σ).1 hσ with
          ⟨_, hcol, hmem⟩
        exact absurd hcol (hFE_disj σ hmem)
    rw [hsum0, zero_div]
  have hcond0 : ((hcolMeasure G H hΩ 0)[|F]).real E = 0 := by
    rw [cond_measureReal_hcol_eq_div hΩ 0 F E, hFE0, zero_div]
  refine ⟨hdeg, hdisj, hF_pos, hcond0, ?_⟩
  rw [hcond0]
  positivity

private lemma exists_greedy_recolor_off_two_colors {V : Type*} [Fintype V]
    {q d : ℕ} (hq : d + 2 ≤ q) (hd : 1 ≤ d) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ d) {v : V} {r q0 : Fin q} {σ : V → Fin q}
    (hσ : IsHColoring G (properColoringDigraph q) σ) :
    ∃ τ : V → Fin q,
      IsHColoring G (properColoringDigraph q) τ ∧
      τ v = q0 ∧
      (∀ w : V, G.Adj v w → τ w ≠ r ∧ τ w ≠ q0) ∧
      (∀ u : V, ¬ G.Adj v u → u ≠ v → τ u = σ u) ∧
      (∀ u : V, G.Adj v u → σ u ≠ r → σ u ≠ q0 → τ u = σ u) := by
  classical
  let B0 : Finset V := (G.neighborFinset v).filter fun u ↦ σ u = r ∨ σ u = q0
  have hv_not_B0 : v ∉ B0 := fun hv ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp
    (Finset.mem_filter.mp hv).1)
  have hstep : ∀ S : Finset V, S ⊆ B0 →
      ∃ τ : V → Fin q,
        (∀ a b : V, G.Adj a b → a ≠ v → b ≠ v → (a ∈ S ∨ a ∉ B0) → (b ∈ S ∨ b ∉ B0) →
          τ a ≠ τ b) ∧
        (∀ u ∉ S, τ u = σ u) ∧
        (∀ u ∈ S, τ u ≠ r ∧ τ u ≠ q0) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      refine ⟨σ, fun a b hab _ _ _ _ ↦ (isHColoring_properColoringDigraph_iff.mp hσ) hab,
        fun _ _ ↦ rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | insert j S' hjS' ih =>
      intro hsub
      obtain ⟨τ', hτ'_adj, hτ'_out, hτ'_in⟩ := ih ((Finset.subset_insert j S').trans hsub)
      have hjB0 : j ∈ B0 := hsub (Finset.mem_insert_self j S')
      have hvj : G.Adj v j := (G.mem_neighborFinset v j).mp (Finset.mem_filter.mp hjB0).1
      let N_act : Finset V := (G.neighborFinset j).filter fun w ↦ w ≠ v ∧ (w ∈ S' ∨ w ∉ B0)
      have hv_mem_Nj : v ∈ G.neighborFinset j := (G.mem_neighborFinset j v).mpr hvj.symm
      have hNj_le : (G.neighborFinset j).card ≤ d := by
        rw [G.card_neighborFinset_eq_degree]
        exact (G.degree_le_maxDegree j).trans hdeg
      have hNact_le : N_act.card ≤ d - 1 := by
        have hsub_erase : N_act ⊆ (G.neighborFinset j).erase v := fun w hw ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).1⟩
        exact (Finset.card_le_card hsub_erase).trans
          (by rw [Finset.card_erase_of_mem hv_mem_Nj]; omega)
      let forbidden : Finset (Fin q) := insert r (insert q0 (N_act.image τ'))
      have hforb_lt : forbidden.card < q := by
        have h1 : forbidden.card ≤ 2 + N_act.card :=
          (Finset.card_insert_le _ _).trans
            ((Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right Finset.card_image_le 1)) 1).trans (by omega))
        omega
      have havail : (Finset.univ \ forbidden).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨c, hc⟩ := havail
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, not_or, not_or] at hc
      rcases hc.2 with ⟨hcr, hcq0, hcimg⟩
      refine ⟨updateCoord τ' j c, ?_, ?_, ?_⟩
      · intro a b hab hav hbv ha_mem hb_mem
        rcases eq_or_ne a j with rfl | haj
        · have hbj : b ≠ a := G.ne_of_adj hab.symm
          rw [updateCoord_same, updateCoord_of_ne hbj]
          have hb_act : b ∈ N_act := Finset.mem_filter.mpr
            ⟨(G.mem_neighborFinset a b).mpr hab, hbv, by
              rcases hb_mem with hbin | hbout
              · rcases Finset.mem_insert.mp hbin with rfl | hbin'
                · exact absurd rfl hbj
                · exact .inl hbin'
              · exact .inr hbout⟩
          intro heq
          exact hcimg (Finset.mem_image.mpr ⟨b, hb_act, heq.symm⟩)
        · rcases eq_or_ne b j with rfl | hbj
          · rw [updateCoord_of_ne haj, updateCoord_same]
            have ha_act : a ∈ N_act := Finset.mem_filter.mpr
              ⟨(G.mem_neighborFinset b a).mpr hab.symm, hav, by
                rcases ha_mem with hain | haout
                · rcases Finset.mem_insert.mp hain with rfl | hain'
                  · exact absurd rfl haj
                  · exact .inl hain'
                · exact .inr haout⟩
            intro heq
            exact hcimg (Finset.mem_image.mpr ⟨a, ha_act, heq⟩)
          · rw [updateCoord_of_ne haj, updateCoord_of_ne hbj]
            have ha' : a ∈ S' ∨ a ∉ B0 := by
              rcases ha_mem with h | h
              · rcases Finset.mem_insert.mp h with rfl | h'
                · exact absurd rfl haj
                · exact .inl h'
              · exact .inr h
            have hb' : b ∈ S' ∨ b ∉ B0 := by
              rcases hb_mem with h | h
              · rcases Finset.mem_insert.mp h with rfl | h'
                · exact absurd rfl hbj
                · exact .inl h'
              · exact .inr h
            exact hτ'_adj a b hab hav hbv ha' hb'
      · intro u hu
        have huj : u ≠ j := fun h ↦ hu (h ▸ Finset.mem_insert_self j S')
        have huS' : u ∉ S' := fun h ↦ hu (Finset.mem_insert_of_mem h)
        rw [updateCoord_of_ne huj, hτ'_out u huS']
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huS'
        · rw [updateCoord_same]; exact ⟨hcr, hcq0⟩
        · have huj : u ≠ j := fun h ↦ hjS' (h ▸ huS')
          rw [updateCoord_of_ne huj]; exact hτ'_in u huS'
  obtain ⟨τ0, hτ0_adj, hτ0_out, hτ0_in⟩ := hstep B0 Finset.Subset.rfl
  refine ⟨updateCoord τ0 v q0, ?_, updateCoord_same τ0 v q0, ?_, ?_, ?_⟩
  · rw [isHColoring_properColoringDigraph_iff]
    intro a b hab
    rcases eq_or_ne a v with rfl | hav
    · have hbv : b ≠ a := G.ne_of_adj hab.symm
      rw [updateCoord_same, updateCoord_of_ne hbv]
      by_cases hbB0 : b ∈ B0
      · exact (hτ0_in b hbB0).2.symm
      · rw [hτ0_out b hbB0]
        intro hq_eq
        exact hbB0 (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, .inr hq_eq.symm⟩)
    · rcases eq_or_ne b v with rfl | hbv
      · rw [updateCoord_of_ne hav, updateCoord_same]
        by_cases haB0 : a ∈ B0
        · exact (hτ0_in a haB0).2
        · rw [hτ0_out a haB0]
          intro hq_eq
          exact haB0 (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, .inr hq_eq⟩)
      · rw [updateCoord_of_ne hav, updateCoord_of_ne hbv]
        exact hτ0_adj a b hab hav hbv (by tauto) (by tauto)
  · intro w hvw
    have hwv : w ≠ v := G.ne_of_adj hvw.symm
    rw [updateCoord_of_ne hwv]
    by_cases hwB0 : w ∈ B0
    · exact hτ0_in w hwB0
    · rw [hτ0_out w hwB0]
      simp only [B0, Finset.mem_filter, G.mem_neighborFinset, hvw, true_and, not_or] at hwB0
      exact hwB0
  · intro u hnadj huv
    have huB0 : u ∉ B0 := fun h ↦ hnadj ((G.mem_neighborFinset v u).mp (Finset.mem_filter.mp h).1)
    rw [updateCoord_of_ne huv, hτ0_out u huB0]
  · intro u hvu hnr hnq
    have huv : u ≠ v := G.ne_of_adj hvu.symm
    have huB0 : u ∉ B0 := by
      simp [B0, (G.mem_neighborFinset v u).mpr hvu, hnr, hnq]
    rw [updateCoord_of_ne huv, hτ0_out u huB0]

private lemma colorCount_diff_bound_of_recolor_nhd {V : Type*} [Fintype V]
    {q d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ d)
    {v : V} {r q0 : Fin q} (hrq : r ≠ q0) {σ τ : V → Fin q}
    (hσ : IsHColoring G (properColoringDigraph q) σ)
    (hτ_v : τ v = q0) (hτ_adj : ∀ w : V, G.Adj v w → τ w ≠ r ∧ τ w ≠ q0)
    (hτ_out : ∀ u : V, ¬ G.Adj v u → u ≠ v → τ u = σ u)
    (hτ_keep : ∀ u : V, G.Adj v u → σ u ≠ r → σ u ≠ q0 → τ u = σ u)
    (s : Fin q) :
    |(colorCount σ s : ℝ) - (colorCount τ s : ℝ)| ≤ (d : ℝ) := by
  classical
  let f : V → ℝ := fun u ↦ (if σ u = s then (1 : ℝ) else 0) - (if τ u = s then 1 else 0)
  have hf_ge0 : ∀ u, τ u ≠ s → 0 ≤ f u := fun u h ↦ by
    dsimp [f]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, sub_zero]; split_ifs <;> norm_num
  have hf_le0 : ∀ u, σ u ≠ s → f u ≤ 0 := fun u h ↦ by
    dsimp [f]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, zero_sub]; split_ifs <;> norm_num
  have hf_le1 : ∀ u, f u ≤ 1 := fun u ↦ by dsimp [f]; split_ifs <;> norm_num
  have hf_ge_neg1 : ∀ u, -1 ≤ f u := fun u ↦ by dsimp [f]; split_ifs <;> norm_num
  have hcast : ∀ g : V → Fin q,
      (colorCount g s : ℝ) = ∑ u : V, if g u = s then (1 : ℝ) else 0 := fun g ↦ by
    rw [colorCount_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
  let B : Finset V := (G.neighborFinset v).filter fun u ↦ σ u = r ∨ σ u = q0
  have hv_not_B : v ∉ B := fun h ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp
    (Finset.mem_filter.mp h).1)
  have hsplit : (colorCount σ s : ℝ) - (colorCount τ s : ℝ) = f v + ∑ u ∈ B, f u := by
    rw [hcast σ, hcast τ, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
    congr 1; symm
    refine Finset.sum_subset (fun u hu ↦ Finset.mem_erase.mpr
      ⟨fun huv ↦ hv_not_B (huv ▸ hu), Finset.mem_univ u⟩) fun u hu huB ↦ ?_
    have hτu : τ u = σ u := by
      by_cases hvu : G.Adj v u
      · simp only [B, Finset.mem_filter, G.mem_neighborFinset, hvu, true_and, not_or] at huB
        exact hτ_keep u hvu huB.1 huB.2
      · exact hτ_out u hvu (Finset.mem_erase.mp hu).1
    dsimp [f]; rw [hτu, sub_self]
  have hB_le : (B.card : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (by rw [G.card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree v).trans hdeg)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [hsplit]
  by_cases hs_r : s = r
  · subst hs_r
    have hτv : τ v ≠ s := hτ_v ▸ hrq.symm
    have hτB : ∀ u ∈ B, τ u ≠ s := fun u hu ↦
      (hτ_adj u ((G.mem_neighborFinset v u).mp (Finset.mem_filter.mp hu).1)).1
    have hnn : 0 ≤ f v + ∑ u ∈ B, f u :=
      add_nonneg (hf_ge0 v hτv) (Finset.sum_nonneg fun u hu ↦ hf_ge0 u (hτB u hu))
    rw [abs_of_nonneg hnn]
    by_cases hσv : σ v = s
    · have hB0 : ∑ u ∈ B, f u = 0 := Finset.sum_eq_zero fun u hu ↦ by
        have hσu : σ u ≠ s := fun hsu ↦ (isHColoring_properColoringDigraph_iff.mp hσ)
          ((G.mem_neighborFinset v u).mp (Finset.mem_filter.mp hu).1) (hσv.trans hsu.symm)
        dsimp [f]; simp [hσu, hτB u hu]
      rw [hB0, add_zero]; exact (hf_le1 v).trans hd_ge1
    · have hv0 : f v = 0 := by dsimp [f]; simp [hσv, hτv]
      rw [hv0, zero_add]
      exact ((Finset.sum_le_sum fun u _ ↦ hf_le1 u).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])).trans hB_le
  · by_cases hs_q0 : s = q0
    · subst hs_q0
      have hτB : ∀ u ∈ B, τ u ≠ s := fun u hu ↦
        (hτ_adj u ((G.mem_neighborFinset v u).mp (Finset.mem_filter.mp hu).1)).2
      have hB_ge0 : 0 ≤ ∑ u ∈ B, f u := Finset.sum_nonneg fun u hu ↦ hf_ge0 u (hτB u hu)
      have hB_le_d : ∑ u ∈ B, f u ≤ (d : ℝ) :=
        ((Finset.sum_le_sum fun u _ ↦ hf_le1 u).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])).trans hB_le
      have hv_ge : -1 ≤ f v := hf_ge_neg1 v
      have hv_le0 : f v ≤ 0 := by
        dsimp [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ_v h]; split_ifs <;> norm_num
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · have hτv : τ v ≠ s := fun h ↦ hs_q0 (hτ_v ▸ h.symm)
      have hv_ge0 : 0 ≤ f v := hf_ge0 v hτv
      have hv_le1 : f v ≤ 1 := hf_le1 v
      have hσB : ∀ u ∈ B, σ u ≠ s := fun u hu hsu ↦ by
        rcases (Finset.mem_filter.mp hu).2 with h1 | h2
        · exact hs_r (hsu.symm.trans h1)
        · exact hs_q0 (hsu.symm.trans h2)
      have hB_le0 : ∑ u ∈ B, f u ≤ 0 := Finset.sum_nonpos fun u hu ↦ hf_le0 u (hσB u hu)
      have hB_ge_neg : -(d : ℝ) ≤ ∑ u ∈ B, f u := by
        have h1 : ∑ u ∈ B, (-1 : ℝ) ≤ ∑ u ∈ B, f u := Finset.sum_le_sum fun u _ ↦ hf_ge_neg1 u
        rw [Finset.sum_const, nsmul_eq_mul] at h1; linarith
      rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma exp_sum_colorCount_diff_le {V : Type*} [Fintype V]
    {q d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ d)
    {v : V} {r q0 : Fin q} (hrq : r ≠ q0) {σ τ : V → Fin q}
    (hσ : IsHColoring G (properColoringDigraph q) σ)
    (hτ_v : τ v = q0) (hτ_adj : ∀ w : V, G.Adj v w → τ w ≠ r ∧ τ w ≠ q0)
    (hτ_out : ∀ u : V, ¬ G.Adj v u → u ≠ v → τ u = σ u)
    (hτ_keep : ∀ u : V, G.Adj v u → σ u ≠ r → σ u ≠ q0 → τ u = σ u)
    (β : Fin q → ℝ) :
    Real.exp (∑ s : Fin q, β s * (colorCount σ s : ℝ)) ≤
      Real.exp ((∑ s : Fin q, |β s|) * (d : ℝ)) *
        Real.exp (∑ s : Fin q, β s * (colorCount τ s : ℝ)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hdiff : (∑ s : Fin q, β s * (colorCount σ s : ℝ)) -
      (∑ s : Fin q, β s * (colorCount τ s : ℝ)) ≤ (∑ s : Fin q, |β s|) * (d : ℝ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← mul_sub]
    calc β s * ((colorCount σ s : ℝ) - (colorCount τ s : ℝ))
        ≤ |β s * ((colorCount σ s : ℝ) - (colorCount τ s : ℝ))| := le_abs_self _
      _ = |β s| * |(colorCount σ s : ℝ) - (colorCount τ s : ℝ)| := abs_mul _ _
      _ ≤ |β s| * (d : ℝ) := mul_le_mul_of_nonneg_left
          (colorCount_diff_bound_of_recolor_nhd hd G hdeg hrq hσ hτ_v hτ_adj hτ_out hτ_keep s)
          (abs_nonneg _)
  linarith

/-- **Repaired Coupling Lower Bound (`\label{lemma:coupling-lower bound}`)**:
For $q \ge d + 2$, a color $r \in [q - 1]$, and an injective tuple $v : \mathrm{Fin}\,t \to V$
whose image is 2-hop independent (`IsTwoHopIndependent`, i.e. pairwise disjoint closed
neighborhoods), the conditional probability that $e_{v_k}^{r q}(\sigma) = 1$ given any consistent
prefix on $v_0, \dots, v_{k-1}$ is at least $\frac{1}{1 + q^{d + 1} \exp(\|\bm\beta^\star\|_1 d)}$.
-/
theorem properColoring_coupling_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {q d t : ℕ} (hq : d + 2 ≤ q) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ d) (hΩ : ∃ σ, IsHColoring G (properColoringDigraph q) σ)
    (βStar : Fin q → ℝ) (r : Fin (q - 1)) (v : Fin t → V) (hv_inj : Function.Injective v)
    (hv_ind : IsTwoHopIndependent G (Finset.univ.image v)) (k : Fin t) (x : Fin k.1 → Bool)
    (hx_pos : 0 < (hcolMeasure G (properColoringDigraph q) hΩ βStar).real
      {σ | ∀ i : Fin k.1,
        @decide (CanRecolor G (properColoringDigraph q) σ (v ⟨i.1, i.2.trans k.2⟩)
            ⟨r.1, by omega⟩ ∧
          CanRecolor G (properColoringDigraph q) σ (v ⟨i.1, i.2.trans k.2⟩) ⟨q - 1, by omega⟩)
          (Classical.propDecidable _) = x i}) :
    1 / (1 + (q : ℝ) ^ (d + 1) * Real.exp ((∑ s : Fin q, |βStar s|) * (d : ℝ))) ≤
      ((hcolMeasure G (properColoringDigraph q) hΩ βStar)[|
        {σ | ∀ i : Fin k.1,
          @decide (CanRecolor G (properColoringDigraph q) σ (v ⟨i.1, i.2.trans k.2⟩)
              ⟨r.1, by omega⟩ ∧
            CanRecolor G (properColoringDigraph q) σ (v ⟨i.1, i.2.trans k.2⟩) ⟨q - 1, by omega⟩)
            (Classical.propDecidable _) = x i}]).real
        {σ | CanRecolor G (properColoringDigraph q) σ (v k) ⟨r.1, by omega⟩ ∧
          CanRecolor G (properColoringDigraph q) σ (v k) ⟨q - 1, by omega⟩} := by
  classical
  let H : Digraph (Fin q) := properColoringDigraph q
  let r' : Fin q := ⟨r.1, by omega⟩
  let q0 : Fin q := ⟨q - 1, by omega⟩
  have hrq : r' ≠ q0 := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [r', q0] at hv; omega
  let ev : V → (V → Fin q) → Prop := fun u σ ↦ CanRecolor G H σ u r' ∧ CanRecolor G H σ u q0
  let F : Set (V → Fin q) := {σ | ∀ i : Fin k.1,
    @decide (ev (v ⟨i.1, i.2.trans k.2⟩) σ) (Classical.propDecidable _) = x i}
  let E : Set (V → Fin q) := {σ | ev (v k) σ}
  rw [cond_measureReal_hcol_eq_div hΩ βStar F E]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hGbot : G = ⊥ := SimpleGraph.maxDegree_eq_zero_iff.mp (Nat.le_zero.mp hdeg)
    have hE_all : ∀ σ : V → Fin q, IsHColoring G H σ → ev (v k) σ := fun σ hσ ↦ by
      refine ⟨(canRecolor_properColoring_iff hσ).mpr ?_,
        (canRecolor_properColoring_iff hσ).mpr ?_⟩ <;>
        intro w hvw <;> exact absurd hvw (by rw [hGbot]; simp)
    have hnum_eq : (hcolMeasure G H hΩ βStar).real (F ∩ E) =
        (hcolMeasure G H hΩ βStar).real F := by
      rw [hcolMeasure_real_eq_filter_sum hΩ βStar (F ∩ E),
        hcolMeasure_real_eq_filter_sum hΩ βStar F]
      congr 1
      exact Finset.sum_congr (by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff]
        exact ⟨fun ⟨hσ, hF, _⟩ ↦ ⟨hσ, hF⟩, fun ⟨hσ, hF⟩ ↦ ⟨hσ, hF, hE_all σ hσ⟩⟩)
        (fun _ _ ↦ rfl)
    rw [hnum_eq, div_self hx_pos.ne']
    exact (div_le_one (by positivity)).mpr (by
      have : 0 ≤ (q : ℝ) ^ (0 + 1) * Real.exp ((∑ s : Fin q, |βStar s|) * ((0 : ℕ) : ℝ)) := by
        positivity
      linarith)
  · let Ω_pos : Finset (V → Fin q) := Finset.univ.filter fun σ ↦
      IsHColoring G H σ ∧ σ ∈ F ∧ ev (v k) σ
    let Ω_neg : Finset (V → Fin q) := Finset.univ.filter fun σ ↦
      IsHColoring G H σ ∧ σ ∈ F ∧ ¬ ev (v k) σ
    let W : (V → Fin q) → ℝ := fun σ ↦ Real.exp (∑ s : Fin q, βStar s * (colorCount σ s : ℝ))
    have hW_pos : ∀ σ, 0 < W σ := fun σ ↦ Real.exp_pos _
    have hF_sum : (hcolMeasure G H hΩ βStar).real F =
        ((∑ σ ∈ Ω_pos, W σ) + ∑ σ ∈ Ω_neg, W σ) / hcolZ G H βStar := by
      rw [hcolMeasure_real_eq_filter_sum hΩ βStar F]
      congr 1
      have hpart := Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun σ ↦ IsHColoring G H σ ∧ σ ∈ F) (fun σ ↦ ev (v k) σ) W
      rw [show (Finset.univ.filter fun σ ↦ IsHColoring G H σ ∧ σ ∈ F).filter
          (fun σ ↦ ev (v k) σ) = Ω_pos by ext σ; simp [Ω_pos, and_assoc],
        show (Finset.univ.filter fun σ ↦ IsHColoring G H σ ∧ σ ∈ F).filter
          (fun σ ↦ ¬ ev (v k) σ) = Ω_neg by ext σ; simp [Ω_neg, and_assoc]] at hpart
      rw [hpart]
      exact Finset.sum_congr (by ext σ; simp [H]) fun _ _ ↦ rfl
    have hFE_sum : (hcolMeasure G H hΩ βStar).real (F ∩ E) =
        (∑ σ ∈ Ω_pos, W σ) / hcolZ G H βStar := by
      rw [hcolMeasure_real_eq_filter_sum hΩ βStar (F ∩ E)]
      congr 1
      exact Finset.sum_congr (by
        ext σ; simp [Ω_pos, E, H]) fun _ _ ↦ rfl
    have hZ_pos : 0 < hcolZ G H βStar := hcolZ_pos hΩ βStar
    have hpos_sum_pos : 0 < (∑ σ ∈ Ω_pos, W σ) + ∑ σ ∈ Ω_neg, W σ := by
      have h := hx_pos
      rwa [hF_sum, lt_div_iff₀ hZ_pos, zero_mul] at h
    let g_choice : ∀ σ : V → Fin q, σ ∈ Ω_neg →
        {τ : V → Fin q //
          IsHColoring G H τ ∧ τ (v k) = q0 ∧
          (∀ w : V, G.Adj (v k) w → τ w ≠ r' ∧ τ w ≠ q0) ∧
          (∀ u : V, ¬ G.Adj (v k) u → u ≠ v k → τ u = σ u) ∧
          (∀ u : V, G.Adj (v k) u → σ u ≠ r' → σ u ≠ q0 → τ u = σ u)} := fun σ hσ ↦
      Classical.indefiniteDescription _ (exists_greedy_recolor_off_two_colors hq hd hdeg
        (v := v k) (r := r') (q0 := q0) (Finset.mem_filter.mp hσ).2.1)
    let g : (V → Fin q) → (V → Fin q) := fun σ ↦
      if hσ : σ ∈ Ω_neg then (g_choice σ hσ).1 else σ
    have hg_def : ∀ σ (hσ : σ ∈ Ω_neg), g σ = (g_choice σ hσ).1 := fun σ hσ ↦ by
      simp [g, hσ]
    have hg_mem : ∀ σ ∈ Ω_neg, g σ ∈ Ω_pos := fun σ hσ ↦ by
      rw [hg_def σ hσ]
      rcases (g_choice σ hσ).2 with ⟨hτ_col, hτ_v, hτ_adj, hτ_out, hτ_keep⟩
      set τ : V → Fin q := (g_choice σ hσ).1
      have hσ_col : IsHColoring G H σ := (Finset.mem_filter.mp hσ).2.1
      have hσF : σ ∈ F := (Finset.mem_filter.mp hσ).2.2.1
      have hτ_ev : ev (v k) τ :=
        ⟨(canRecolor_properColoring_iff hτ_col).mpr fun w hvw ↦ (hτ_adj w hvw).1,
         (canRecolor_properColoring_iff hτ_col).mpr fun w hvw ↦ (hτ_adj w hvw).2⟩
      have hτ_F : τ ∈ F := fun i ↦ by
        let vi : V := v ⟨i.1, i.2.trans k.2⟩
        have hne_vk : vi ≠ v k := fun h ↦ by
          have hv := congrArg Fin.val (hv_inj h); dsimp at hv; omega
        have h2hop := hv_ind (Finset.mem_image_of_mem v (Finset.mem_univ _))
          (Finset.mem_image_of_mem v (Finset.mem_univ k)) hne_vk
        have hnhd_eq : ∀ w : V, G.Adj vi w → τ w = σ w := fun w hviw ↦
          hτ_out w (fun hvk_w ↦ Finset.disjoint_left.mp h2hop.2
            ((G.mem_neighborFinset vi w).mpr hviw) ((G.mem_neighborFinset (v k) w).mpr hvk_w))
            (fun hw ↦ h2hop.1 (hw ▸ hviw))
        have hev_iff : ev vi τ ↔ ev vi σ := by
          dsimp [ev]
          rw [canRecolor_properColoring_iff hτ_col, canRecolor_properColoring_iff hτ_col,
            canRecolor_properColoring_iff hσ_col, canRecolor_properColoring_iff hσ_col]
          constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
          · rw [← hnhd_eq w hw]; exact h1 w hw
          · rw [← hnhd_eq w hw]; exact h2 w hw
          · rw [hnhd_eq w hw]; exact h1 w hw
          · rw [hnhd_eq w hw]; exact h2 w hw
        have hd_eq :
            @decide (ev vi τ) (Classical.propDecidable _) =
              @decide (ev vi σ) (Classical.propDecidable _) := by
          by_cases hτe : ev vi τ
          · simp [hτe, hev_iff.mp hτe]
          · simp [hτe, mt hev_iff.mpr hτe]
        exact hd_eq.trans (hσF i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_col, hτ_F, hτ_ev⟩
    have hfiber_card : ∀ τ ∈ Ω_pos,
        (Ω_neg.filter fun σ ↦ g σ = τ).card ≤ q ^ (d + 1) := fun τ _ ↦ by
      let S : Finset V := insert (v k) (G.neighborFinset (v k))
      have hS_le : S.card ≤ d + 1 := (Finset.card_insert_le _ _).trans (by
        rw [G.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right ((G.degree_le_maxDegree (v k)).trans hdeg) 1)
      have hinj : Set.InjOn (fun (σ : V → Fin q) (x : S) ↦ σ x.1)
          (Ω_neg.filter fun σ ↦ g σ = τ) := by
        rintro σ₁ hσ₁ σ₂ hσ₂ hres
        rcases Finset.mem_filter.mp hσ₁ with ⟨hσ₁_neg, hg₁⟩
        rcases Finset.mem_filter.mp hσ₂ with ⟨hσ₂_neg, hg₂⟩
        ext u
        by_cases huS : u ∈ S
        · exact Fin.ext_iff.mp (congrFun hres ⟨u, huS⟩)
        · simp only [S, Finset.mem_insert, G.mem_neighborFinset, not_or] at huS
          have h1 := (g_choice σ₁ hσ₁_neg).2.2.2.2.1 u huS.2 huS.1
          have h2 := (g_choice σ₂ hσ₂_neg).2.2.2.2.1 u huS.2 huS.1
          rw [← h1, ← h2, (hg_def σ₁ hσ₁_neg).symm.trans hg₁, (hg_def σ₂ hσ₂_neg).symm.trans hg₂]
      refine ((by rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_univ _ :
          _ ≤ (Finset.univ : Finset (S → Fin q)).card)).trans ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by omega : 0 < q) hS_le
    let C : ℝ := Real.exp ((∑ s : Fin q, |βStar s|) * (d : ℝ))
    have hneg_le : (∑ σ ∈ Ω_neg, W σ) ≤ (q : ℝ) ^ (d + 1) * C * ∑ τ ∈ Ω_pos, W τ := by
      have hfiber_sum : (∑ σ ∈ Ω_neg, W σ) =
          ∑ τ ∈ Ω_pos, ∑ σ ∈ Ω_neg.filter (fun σ ↦ g σ = τ), W σ := by
        simpa only [Finset.sum_filter] using (Finset.sum_fiberwise_of_maps_to hg_mem W).symm
      rw [hfiber_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun τ hτ ↦ ?_
      have hterm : ∀ σ ∈ Ω_neg.filter (fun σ ↦ g σ = τ), W σ ≤ C * W τ := fun σ hσ ↦ by
        rcases Finset.mem_filter.mp hσ with ⟨hσ_neg, hgσ⟩
        rcases (g_choice σ hσ_neg).2 with ⟨_, hτ_v, hτ_adj, hτ_out, hτ_keep⟩
        rw [(hg_def σ hσ_neg).symm.trans hgσ] at hτ_v hτ_adj hτ_out hτ_keep
        exact exp_sum_colorCount_diff_le hd G hdeg hrq (Finset.mem_filter.mp hσ_neg).2.1
          hτ_v hτ_adj hτ_out hτ_keep βStar
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hfc : ((Ω_neg.filter fun σ ↦ g σ = τ).card : ℝ) ≤ (q : ℝ) ^ (d + 1) := by
        exact_mod_cast hfiber_card τ hτ
      calc ((Ω_neg.filter fun σ ↦ g σ = τ).card : ℝ) * (C * W τ)
          ≤ (q : ℝ) ^ (d + 1) * (C * W τ) :=
            mul_le_mul_of_nonneg_right hfc (mul_nonneg (Real.exp_pos _).le (hW_pos τ).le)
        _ = (q : ℝ) ^ (d + 1) * C * W τ := by ring
    have hpos_sum_pos' : 0 < ∑ τ ∈ Ω_pos, W τ := by
      by_contra hle0
      have hzero : ∑ τ ∈ Ω_pos, W τ = 0 :=
        le_antisymm (not_lt.mp hle0) (Finset.sum_nonneg fun τ _ ↦ (hW_pos τ).le)
      rw [hzero, mul_zero] at hneg_le
      linarith [le_antisymm hneg_le (Finset.sum_nonneg fun σ _ ↦ (hW_pos σ).le)]
    rw [hFE_sum, hF_sum, div_div_div_cancel_right₀ hZ_pos.ne']
    have hden_le : (∑ σ ∈ Ω_pos, W σ) + ∑ σ ∈ Ω_neg, W σ ≤
        (1 + (q : ℝ) ^ (d + 1) * C) * ∑ τ ∈ Ω_pos, W τ := by linarith
    change 1 / (1 + (q : ℝ) ^ (d + 1) * C) ≤
      (∑ σ ∈ Ω_pos, W σ) / ((∑ σ ∈ Ω_pos, W σ) + ∑ σ ∈ Ω_neg, W σ)
    rw [div_le_div_iff₀ (by positivity) hpos_sum_pos]
    linarith [hden_le, show (∑ σ ∈ Ω_pos, W σ) * (1 + (q : ℝ) ^ (d + 1) * C) =
      (1 + (q : ℝ) ^ (d + 1) * C) * ∑ σ ∈ Ω_pos, W σ from mul_comm _ _]

end CouplingLowerBound

/-! ### 3. Sharp Phase Transition for Proper $q$-Colorings (`\label{t:q_coloring}`) -/

section ProperColoringPhaseTransition

private lemma hcolMeasure_real_valid_eq_one {V : Type*} [Fintype V] {q : ℕ}
    {G : SimpleGraph V} {H : Digraph (Fin q)} (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ) :
    (hcolMeasure G H hΩ β).real {σ : V → Fin q | IsHColoring G H σ} = 1 := by
  classical
  have hmeas : ∀ s : Set (V → Fin q), MeasurableSet s := fun s ↦ s.toFinite.measurableSet
  have hcompl0 : (hcolMeasure G H hΩ β).real {σ : V → Fin q | ¬ IsHColoring G H σ} = 0 := by
    rw [measureReal_def, hcolMeasure_def,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hmeas _),
      PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum fun σ _ ↦
        ((Set.indicator_le_self _ _ σ).trans_lt ((hcolPMF G H hΩ β).apply_lt_top σ)).ne]
    exact Finset.sum_eq_zero fun σ _ ↦ by
      by_cases hσ : IsHColoring G H σ <;> simp [hσ, hcolPMF_apply_of_not_isHColoring]
  have hc : {σ : V → Fin q | IsHColoring G H σ} = {σ : V → Fin q | ¬ IsHColoring G H σ}ᶜ := by
    ext σ; simp
  rw [hc, probReal_compl_eq_one_sub (hmeas _), hcompl0, sub_zero]

private lemma hcolPMF_toReal_sum_eq_measureReal {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : SimpleGraph V} {H : Digraph (Fin q)} (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ)
    (P : (V → Fin q) → Prop) [DecidablePred P] :
    (∑ σ with P σ, ((hcolPMF G H hΩ β) σ).toReal) =
      (hcolMeasure G H hΩ β).real {σ | P σ} := by
  classical
  have hS : MeasurableSet {σ : V → Fin q | P σ} := Set.toFinite _ |>.measurableSet
  rw [measureReal_def, hcolMeasure_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS,
    PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun σ _ ↦
      ((Set.indicator_le_self _ _ σ).trans_lt ((hcolPMF G H hΩ β).apply_lt_top σ)).ne,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : P σ <;> simp [hσ]

private lemma hcolMeasure_pmf_chernoff_tail {V : Type*} [Fintype V] {q t : ℕ}
    {G : SimpleGraph V} {H : Digraph (Fin q)} (hΩ : ∃ σ, IsHColoring G H σ) (β : Fin q → ℝ)
    (X : Fin t → (V → Fin q) → Bool) (pu : unitInterval)
    (hdom : ∀ (k : Fin t) (b : Fin k.1 → Bool),
      0 < (hcolMeasure G H hΩ β).real
        {σ | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ σ = b j} →
      (pu : ℝ) ≤ ((hcolMeasure G H hΩ β)[|
        {σ | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ σ = b j}]).real {σ | X k σ = true}) :
    (hcolMeasure G H hΩ β).real
        {σ | (∑ i : Fin t, ((X i σ).toNat : ℝ)) < (1 - (1 / 2 : ℝ)) * ((pu : ℝ) * (t : ℝ))} ≤
      Real.exp (-((pu : ℝ) * (t : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2) := by
  let _ : DecidableEq V := Classical.decEq V
  classical
  let A : Set (V → Fin q) :=
    {σ | (∑ i : Fin t, ((X i σ).toNat : ℝ)) < (1 - (1 / 2 : ℝ)) * ((pu : ℝ) * (t : ℝ))}
  rw [measureReal_def, hcolMeasure_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ A.toFinite.measurableSet]
  refine pmf_sum_bool_lt_le_exp_of_prefix_cond_ge (hcolPMF G H hΩ β) (fun k b hb_pos ↦ ?_)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hcolPMF_toReal_sum_eq_measureReal] at hb_pos
  have h1 := hdom k b hb_pos
  rw [cond_measureReal_hcol_eq_div, le_div_iff₀ hb_pos] at h1
  rw [hcolPMF_toReal_sum_eq_measureReal, hcolPMF_toReal_sum_eq_measureReal]
  simpa [Set.inter_def, Set.mem_ofPred_eq] using h1

private lemma exp_chernoff_tail_le {n d t : ℕ} {p_val η K : ℝ}
    (hp_pos : 0 < p_val) (hη : 0 < η) (hK_pos : 0 < K)
    (ht_ge : (n : ℝ) / ((d : ℝ) + 1) ^ 2 ≤ (t : ℝ))
    (hnN₀ : (Nat.ceil (K / η) + 1 : ℕ) / (p_val / (8 * ((d : ℝ) + 1) ^ 2)) ≤ (n : ℝ)) :
    Real.exp (-(p_val * (t : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2) ≤ η / K := by
  let a : ℝ := p_val / (8 * ((d : ℝ) + 1) ^ 2)
  let M_nat : ℕ := Nat.ceil (K / η) + 1
  have harg_ge : (M_nat : ℝ) ≤ (p_val * (t : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2 := by
    have ha_pos : 0 < a := by positivity
    calc (M_nat : ℝ) = a * ((M_nat : ℝ) / a) := by field_simp [ha_pos.ne']
      _ ≤ a * (n : ℝ) := mul_le_mul_of_nonneg_left hnN₀ ha_pos.le
      _ = (p_val * ((n : ℝ) / ((d : ℝ) + 1) ^ 2)) * (1 / 2 : ℝ) ^ 2 / 2 := by
          dsimp [a]; field_simp [show ((d : ℝ) + 1) ≠ 0 by positivity]; ring
      _ ≤ (p_val * (t : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2 := by
          have hle := mul_le_mul_of_nonneg_left ht_ge hp_pos.le
          linarith [mul_le_mul_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2)]
  have hexp1 : Real.exp (-(p_val * (t : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2) ≤
      Real.exp (-(M_nat : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hM_gt : K / η < (M_nat : ℝ) :=
    (Nat.le_ceil _).trans_lt (by dsimp [M_nat]; push_cast; linarith)
  have h1_le_exp : 1 + (M_nat : ℝ) ≤ Real.exp (M_nat : ℝ) := by
    linarith [Real.add_one_le_exp (M_nat : ℝ)]
  have hexp2 : Real.exp (-(M_nat : ℝ)) ≤ η / K := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hK_pos]
    calc (1 : ℝ) * K = K := one_mul _
      _ ≤ η * (M_nat : ℝ) := by linarith [(div_lt_iff₀ hη).mp hM_gt]
      _ ≤ η * Real.exp (M_nat : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hη.le
  exact hexp1.trans hexp2

private lemma chernoff_thresh_le {n d t : ℕ} {c p_val : ℝ} (hc : 4 ≤ c) (hd : 2 ≤ d)
    (hp_pos : 0 < p_val) (ht_ge : (n : ℝ) / ((d : ℝ) + 1) ^ 2 ≤ (t : ℝ)) :
    (p_val / (c * (d : ℝ)) ^ 2) * (n : ℝ) ≤ (1 - (1 / 2 : ℝ)) * (p_val * (t : ℝ)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hinv : 1 / (c * (d : ℝ)) ^ 2 ≤ (1 / 2) / ((d : ℝ) + 1) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcd : 16 * (d : ℝ) ^ 2 ≤ (c * (d : ℝ)) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith
  calc (p_val / (c * (d : ℝ)) ^ 2) * (n : ℝ)
      = p_val * (n : ℝ) * (1 / (c * (d : ℝ)) ^ 2) := by ring
    _ ≤ p_val * (n : ℝ) * ((1 / 2) / ((d : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (1 - (1 / 2 : ℝ)) * (p_val * ((n : ℝ) / ((d : ℝ) + 1) ^ 2)) := by ring
    _ ≤ (1 - (1 / 2 : ℝ)) * (p_val * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_ge hp_pos.le) (by norm_num)

private lemma sum_twoHop_eq_univ_recolor_le {n t q : ℕ} (G : SimpleGraph (Fin n))
    (H : Digraph (Fin q)) (σ : Fin n → Fin q) (r' q0 : Fin q) {v : Fin t → Fin n}
    (hv_inj : Function.Injective v) (X : Fin t → (Fin n → Fin q) → Bool)
    (hX : ∀ i, ((X i σ).toNat : ℝ) ≤ recolorInd G H σ (v i) r' * recolorInd G H σ (v i) q0) :
    (∑ i : Fin t, ((X i σ).toNat : ℝ)) ≤ (twoRainbowCount G H σ r' q0 : ℝ) := by
  rw [twoRainbowCount_cast_eq_sum]
  calc (∑ i : Fin t, ((X i σ).toNat : ℝ))
      ≤ ∑ i : Fin t, recolorInd G H σ (v i) r' * recolorInd G H σ (v i) q0 :=
          Finset.sum_le_sum fun i _ ↦ hX i
    _ = ∑ u ∈ Finset.univ.image v, recolorInd G H σ u r' * recolorInd G H σ u q0 :=
        (Finset.sum_image (f := fun u ↦ recolorInd G H σ u r' * recolorInd G H σ u q0)
          (fun _ _ _ _ h ↦ hv_inj h)).symm
    _ ≤ ∑ u : Fin n, recolorInd G H σ u r' * recolorInd G H σ u q0 :=
        Finset.sum_le_univ_sum_of_nonneg fun u ↦
          mul_nonneg (recolorInd_nonneg _ _ _ _ _) (recolorInd_nonneg _ _ _ _ _)

private lemma properColoring_twoRainbow_prob_ge {q d n : ℕ} (hq : d + 2 ≤ q) (hd : 2 ≤ d)
    {p_lo η : ℝ} (hp_pos : 0 < p_lo) (hp_le1 : p_lo ≤ 1) (hη : 0 < η)
    (βStar : Fin q → ℝ)
    (hp_le : p_lo ≤
      1 / (1 + (q : ℝ) ^ (d + 1) * Real.exp ((∑ s : Fin q, |βStar s|) * (d : ℝ))))
    (hnN₀ : ((Nat.ceil (((q - 1 : ℕ) : ℝ) / η) + 1 : ℕ) : ℝ) /
      (p_lo / (8 * ((d : ℝ) + 1) ^ 2)) ≤ (n : ℝ))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΩ : ∃ σ, IsHColoring G (properColoringDigraph q) σ) (hdeg : G.maxDegree ≤ d) :
    1 - η ≤ (hcolMeasure G (properColoringDigraph q) hΩ βStar).real
      {σ : Fin n → Fin q | ∀ r : Fin (q - 1),
        (p_lo / (4 * (d : ℝ)) ^ 2) * (n : ℝ) ≤
          (twoRainbowCount G (properColoringDigraph q) σ ⟨r.1, by omega⟩
            ⟨q - 1, by omega⟩ : ℝ)} := by
  classical
  let pu : unitInterval := ⟨p_lo, hp_pos.le, hp_le1⟩
  obtain ⟨R, hR_ind, hR_card⟩ := exists_twoHopIndependent_card_ge G hdeg
  let t : ℕ := R.card
  let e : R ≃ Fin t := R.equivFin
  let v : Fin t → Fin n := fun i ↦ (e.symm i).1
  have hv_inj : Function.Injective v := fun i j hij ↦ e.symm.injective (Subtype.ext hij)
  have hv_img : Finset.univ.image v = R := by
    ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hu ↦ ⟨e ⟨u, hu⟩, by simp [v]⟩⟩
  let μ : Measure (Fin n → Fin q) := hcolMeasure G (properColoringDigraph q) hΩ βStar
  let bad : Fin (q - 1) → Set (Fin n → Fin q) := fun r ↦
    {σ : Fin n → Fin q |
      (twoRainbowCount G (properColoringDigraph q) σ ⟨r.1, by omega⟩ ⟨q - 1, by omega⟩ : ℝ) <
        (p_lo / (4 * (d : ℝ)) ^ 2) * (n : ℝ)}
  have hbad_le : ∀ r : Fin (q - 1), μ.real (bad r) ≤ η / ((q - 1 : ℕ) : ℝ) := fun r ↦ by
    let r' : Fin q := ⟨r.1, by omega⟩
    let q0 : Fin q := ⟨q - 1, by omega⟩
    let X : Fin t → (Fin n → Fin q) → Bool := fun i σ ↦
      @decide (CanRecolor G (properColoringDigraph q) σ (v i) r' ∧
        CanRecolor G (properColoringDigraph q) σ (v i) q0) (Classical.propDecidable _)
    have hdom : ∀ (k : Fin t) (b : Fin k.1 → Bool),
        0 < μ.real {σ | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ σ = b j} →
        (pu : ℝ) ≤
          (μ[|{σ | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ σ = b j}]).real {σ | X k σ = true} :=
      fun k b hb_pos ↦ (hp_le.trans (properColoring_coupling_lower_bound hq hdeg hΩ βStar r v
        hv_inj (hv_img ▸ hR_ind) k b hb_pos)).trans_eq
        (congrArg _ (by ext σ; simp [X, r', q0]))
    have hpt_le : ∀ σ : Fin n → Fin q,
        (∑ i : Fin t, ((X i σ).toNat : ℝ)) ≤
          (twoRainbowCount G (properColoringDigraph q) σ r' q0 : ℝ) := fun σ ↦
      sum_twoHop_eq_univ_recolor_le G (properColoringDigraph q) σ r' q0 hv_inj X fun i ↦ by
        dsimp [X]
        by_cases h1 : CanRecolor G (properColoringDigraph q) σ (v i) r' <;>
          by_cases h2 : CanRecolor G (properColoringDigraph q) σ (v i) q0 <;>
          simp [h1, h2]
    have hbad_sub : bad r ⊆
        {σ : Fin n → Fin q |
          (∑ i : Fin t, ((X i σ).toNat : ℝ)) < (1 - (1 / 2 : ℝ)) * ((pu : ℝ) * (t : ℝ))} :=
      fun σ hσ ↦ (hpt_le σ).trans_lt
        (hσ.trans_le (chernoff_thresh_le (by norm_num) hd hp_pos (by simpa [t] using hR_card)))
    exact ((measureReal_mono hbad_sub).trans
      (hcolMeasure_pmf_chernoff_tail hΩ βStar X pu hdom)).trans
      (exp_chernoff_tail_le hp_pos hη (by exact_mod_cast (by omega : 0 < q - 1))
        (by simpa [t] using hR_card) hnN₀)
  have hunion_le : μ.real (⋃ r : Fin (q - 1), bad r) ≤ η := by
    refine (measureReal_iUnion_fintype_le bad).trans
      ((Finset.sum_le_sum fun r _ ↦ hbad_le r).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast (by omega : q - 1 ≠ 0))]
  have hcompl_ge : 1 - η ≤ μ.real (⋃ r : Fin (q - 1), bad r)ᶜ := by
    rw [probReal_compl_eq_one_sub (Set.toFinite _ |>.measurableSet)]; linarith
  exact hcompl_ge.trans (measureReal_mono fun σ hσ r ↦ by
    rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hσ
    simpa [bad] using hσ r)

/-- **2-Rainbow Condition for proper $q$-colorings (`q ≥ d + 2`)**: for any `d ≥ 2`, `q ≥ d + 2`,
and `βStar : Fin q → ℝ`, `properColoringDigraph q` satisfies `SatisfiesTwoRainbow` with constant
`δ = p / (4 * d) ^ 2`, where `p = 1 / (1 + q ^ (d + 1) * exp (‖βStar‖_1 * d))`
(`output.tex:1788-1800`). -/
theorem properColoring_satisfiesTwoRainbow {q d : ℕ} (hq : d + 2 ≤ q) (hd : 2 ≤ d)
    (βStar : Fin q → ℝ) :
    let p : ℝ :=
      1 / (1 + (q : ℝ) ^ (d + 1) * Real.exp ((∑ s : Fin q, |βStar s|) * (d : ℝ)))
    SatisfiesTwoRainbow (properColoringDigraph q) (by omega : 2 ≤ q) d βStar
      (p / (4 * (d : ℝ)) ^ 2) := by
  intro p
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le1 : p ≤ 1 := div_le_one_of_le₀
    (by have : 0 ≤ (q : ℝ) ^ (d + 1) * Real.exp ((∑ s : Fin q, |βStar s|) * (d : ℝ)) := by
          positivity
        linarith) (by positivity)
  rw [satisfiesTwoRainbow_iff]
  intro η hη
  let a : ℝ := p / (8 * ((d : ℝ) + 1) ^ 2)
  let N₀ : ℕ := Nat.ceil (((Nat.ceil (((q - 1 : ℕ) : ℝ) / η) + 1 : ℕ) : ℝ) / a) + 1
  refine ⟨max 1 N₀, fun n hn G _ hΩ hdeg ↦ ?_⟩
  have hnN₀ : ((Nat.ceil (((q - 1 : ℕ) : ℝ) / η) + 1 : ℕ) : ℝ) / a ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast
      ((Nat.le_succ _).trans ((le_max_right 1 N₀).trans hn)))
  exact properColoring_twoRainbow_prob_ge hq hd hp_pos hp_le1 hη βStar le_rfl hnN₀ G hΩ hdeg

/-- **Proper $q$-Coloring Phase Transition Part 1 (`\label{t:q_coloring}`, `q ≤ d + 1`)**:
for any `q, d ≥ 2` with `q ≤ d + 1`, the sequence of disjoint $K_q$-clique graphs `(G m)` has
max degree at most `d`, is properly $q$-colorable, and satisfies `klDiv = 0` between any two
parameters `β₁, β₂ : Fin q → ℝ` (`output.tex:583-586`). -/
theorem proper_coloring_nonidentifiable_of_le {q d : ℕ} (hq : 2 ≤ q) (hd : q ≤ d + 1) :
    let G : ∀ m : ℕ, SimpleGraph (Fin ((m + 1) * q)) := disjointCliquesGraph q
    let H : Digraph (Fin q) := properColoringDigraph q
    ∃ hΩ : ∀ m : ℕ, ∃ σ, IsHColoring (G m) H σ,
      (∀ m : ℕ, (G m).maxDegree ≤ d) ∧
      (∀ (m : ℕ) (β₁ β₂ : Fin q → ℝ),
        hcolMeasure (G m) H (hΩ m) β₁ = hcolMeasure (G m) H (hΩ m) β₂ ∧
        InformationTheory.klDiv (hcolMeasure (G m) H (hΩ m) β₁)
          (hcolMeasure (G m) H (hΩ m) β₂) = 0) := by
  rcases proper_coloring_rainbow_insufficient q d hq hd with ⟨hmax, _, hkl⟩
  exact ⟨fun m ↦ disjointCliquesGraph_colorable q m (by omega), hmax, hkl⟩

/-- **Proper $q$-Coloring Phase Transition Part 2 (`\label{t:q_coloring}`, `q > d + 1`)**:
for any `d ≥ 2`, `d + 1 < q`, and `B, ε > 0`, there exists a uniform constant `M > 0` depending
only on `q, d, B, ε` such that for every `βStar ∈ hcolParamBox q B`, every `n ≥ 1`, and every
proper-`q`-colorable max-degree-`d` graph `G` on `Fin n`, `hcolMPLEstimator` achieves `M / √n`
parameter estimation error with probability at least `1 - ε` (`output.tex:586-592`). -/
theorem proper_coloring_parameter_estimation {q d : ℕ} (hd : 2 ≤ d) (hqd : d + 1 < q)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ M > 0, ∀ {βStar : Fin q → ℝ}, βStar ∈ hcolParamBox q B →
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (hΩ : ∃ σ, IsHColoring G (properColoringDigraph q) σ),
          G.maxDegree ≤ d →
            1 - ε ≤ (hcolMeasure G (properColoringDigraph q) hΩ βStar).real
              {σ : Fin n → Fin q |
                ‖WithLp.toLp 2
                  (hcolMPLEstimator B G (properColoringDigraph q) σ - βStar)‖ ≤
                  M / Real.sqrt n} := by
  have hq : 2 ≤ q := by omega
  have hq' : d + 2 ≤ q := by omega
  let p_min : ℝ := 1 / (1 + (q : ℝ) ^ (d + 1) * Real.exp ((q : ℝ) * B * (d : ℝ)))
  have hp_pos : 0 < p_min := by dsimp [p_min]; positivity
  have hp_le1 : p_min ≤ 1 := div_le_one_of_le₀
    (by have : 0 ≤ (q : ℝ) ^ (d + 1) * Real.exp ((q : ℝ) * B * (d : ℝ)) := by positivity
        linarith) (by positivity)
  let δ : ℝ := p_min / (4 * (d : ℝ)) ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let a : ℝ := p_min / (8 * ((d : ℝ) + 1) ^ 2)
  let N₀ : ℕ := max 1 (Nat.ceil (((Nat.ceil (((q - 1 : ℕ) : ℝ) / (ε / 2)) + 1 : ℕ) : ℝ) / a) + 1)
  let L : ℝ := ((q - 1 : ℕ) * ((d : ℝ) + 1)) / 2 + 1
  let cB : ℝ := Real.exp (-B) / ((q : ℝ) * Real.exp B)
  let M₁ : ℝ := Real.sqrt (2 * L / ε) / (δ * cB ^ 2)
  let M₂ : ℝ := 2 * B * Real.sqrt ((q : ℝ) * ((N₀ : ℝ) + 1)) + 1
  let M : ℝ := max M₁ M₂
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < M₂) (le_max_right M₁ M₂)
  refine ⟨M, hM_pos, fun {βStar} hβStar n hn G _ hΩ hdeg ↦ ?_⟩
  by_cases hn_large : N₀ ≤ n
  · have hsum_abs : (∑ s : Fin q, |βStar s|) ≤ (q : ℝ) * B := by
      have hterm : ∀ s : Fin q, |βStar s| ≤ B := fun s ↦
        abs_le.mpr ((mem_hcolParamBox_iff.mp hβStar).1 s)
      exact (Finset.sum_le_sum fun s _ ↦ hterm s).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hp_le : p_min ≤
        1 / (1 + (q : ℝ) ^ (d + 1) * Real.exp ((∑ s : Fin q, |βStar s|) * (d : ℝ))) := by
      dsimp [p_min]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hexp : Real.exp ((∑ s : Fin q, |βStar s|) * (d : ℝ)) ≤
          Real.exp ((q : ℝ) * B * (d : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum_abs (Nat.cast_nonneg d))
      linarith [mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (d + 1))]
    have hnN₀ : ((Nat.ceil (((q - 1 : ℕ) : ℝ) / (ε / 2)) + 1 : ℕ) : ℝ) / a ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast
        ((Nat.le_succ _).trans ((le_max_right 1 _).trans hn_large)))
    have h2R := properColoring_twoRainbow_prob_ge hq' hd hp_pos hp_le1 (half_pos hε) βStar
      hp_le hnN₀ G hΩ hdeg
    have hest := hcol_parameter_estimation_of_twoRainbow_prob hq hn hB hε hδ hΩ hdeg hβStar h2R
    exact hest.trans (measureReal_mono fun σ hσ ↦ hσ.trans
      (div_le_div_of_nonneg_right (le_max_left M₁ M₂) (Real.sqrt_nonneg _)))
  · exact hcol_parameter_estimation_of_small_n hn (lt_of_not_ge hn_large) hB hε hΩ hβStar
      (le_max_right M₁ M₂)

end ProperColoringPhaseTransition

/-! ### 4. Parameter Estimation for Permissive $H$-Coloring Models (`\label{cor:permissive}`) -/

section PermissiveModels

/-- Every finite graph `G` admits a valid $H$-coloring whenever `H` has an unconstrained color
(take the constant assignment to the unconstrained color). -/
theorem exists_isHColoring_of_hasUnconstrainedColor {V : Type*} {q : ℕ} (G : SimpleGraph V)
    {H : Digraph (Fin q)} (hH : HasUnconstrainedColor H) : ∃ σ, IsHColoring G H σ := by
  rw [hasUnconstrainedColor_iff] at hH
  rcases hH with ⟨j, hj⟩
  exact ⟨fun _ ↦ j, isHColoring_iff.mpr fun _ _ _ ↦ (hj j).1⟩

/-- **Single-site unconstrained-color conditional lower bound (`eq:keyHcol`)**: if `j` is an
unconstrained color in `H` and `F` depends only on coordinates outside `w` (is invariant under
updating `w` to any color `s`), with positive probability under `hcolMeasure G H hΩ βStar`, then
`exp (βStar j) / ∑ s, exp (βStar s) ≤ ((hcolMeasure G H hΩ βStar)[|F]).real {σ | σ w = j}`. -/
theorem permissive_site_cond_ge {V : Type*} [Fintype V] {q : ℕ}
    {G : SimpleGraph V} {H : Digraph (Fin q)} (hΩ : ∃ σ, IsHColoring G H σ)
    (βStar : Fin q → ℝ) {j : Fin q} (hj : ∀ s : Fin q, H.Adj j s ∧ H.Adj s j) (w : V)
    (F : Set (V → Fin q))
    (hF_inv : ∀ ⦃σ : V → Fin q⦄, σ ∈ F → ∀ s : Fin q, updateCoord σ w s ∈ F)
    (hF_pos : 0 < (hcolMeasure G H hΩ βStar).real F) :
    Real.exp (βStar j) / (∑ s : Fin q, Real.exp (βStar s)) ≤
      ((hcolMeasure G H hΩ βStar)[|F]).real {σ : V → Fin q | σ w = j} := by
  let _ : DecidableEq V := Classical.decEq V
  classical
  rw [cond_measureReal_hcol_eq_div hΩ βStar F {σ | σ w = j}]
  let W : (V → Fin q) → ℝ := fun σ ↦ Real.exp (∑ i : Fin q, βStar i * (colorCount σ i : ℝ))
  let Ω_F : Finset (V → Fin q) := Finset.univ.filter fun σ ↦ IsHColoring G H σ ∧ σ ∈ F
  let Ω_s : Fin q → Finset (V → Fin q) := fun s ↦ Ω_F.filter fun σ ↦ σ w = s
  have hF_sum : (hcolMeasure G H hΩ βStar).real F =
      (∑ s : Fin q, ∑ σ ∈ Ω_s s, W σ) / hcolZ G H βStar := by
    rw [hcolMeasure_real_eq_filter_sum hΩ βStar F]
    congr 1
    have hsplit : (∑ σ ∈ Ω_F, W σ) = ∑ s : Fin q, ∑ σ ∈ Ω_s s, W σ :=
      (Finset.sum_fiberwise_of_maps_to (fun σ _ ↦ Finset.mem_univ (σ w)) W).symm
    rw [← hsplit]
    exact Finset.sum_congr (by ext σ; simp [Ω_F]) fun _ _ ↦ rfl
  have hFj_sum : (hcolMeasure G H hΩ βStar).real (F ∩ {σ | σ w = j}) =
      (∑ σ ∈ Ω_s j, W σ) / hcolZ G H βStar := by
    rw [hcolMeasure_real_eq_filter_sum hΩ βStar (F ∩ {σ | σ w = j})]
    congr 1
    exact Finset.sum_congr (by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Ω_s, Ω_F, and_assoc]) fun _ _ ↦ rfl
  have hstep : ∀ s : Fin q,
      ∑ σ ∈ Ω_s s, W σ ≤ Real.exp (βStar s - βStar j) * ∑ σ ∈ Ω_s j, W σ := fun s ↦ by
    let g : (V → Fin q) → (V → Fin q) := fun σ ↦ updateCoord σ w j
    have hg_maps : ∀ σ ∈ Ω_s s, g σ ∈ Ω_s j := fun σ hσ ↦ by
      simp only [Ω_s, Ω_F, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rcases hσ with ⟨⟨hcol, hF⟩, _⟩
      refine ⟨⟨isHColoring_iff.mpr fun a b hab ↦ ?_, hF_inv hF j⟩, updateCoord_same σ w j⟩
      rcases eq_or_ne a w with rfl | haw
      · simp only [g, updateCoord_same, updateCoord_of_ne (G.ne_of_adj hab.symm)]
        exact (hj _).1
      · rcases eq_or_ne b w with rfl | hbw
        · simp only [g, updateCoord_of_ne haw, updateCoord_same]
          exact (hj _).2
        · simp only [g, updateCoord_of_ne haw, updateCoord_of_ne hbw]
          exact isHColoring_iff.mp hcol hab
    have hg_inj : Set.InjOn g (Ω_s s) := fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ by
      have h1 : σ₁ w = s := (Finset.mem_filter.mp hσ₁).2
      have h2 : σ₂ w = s := (Finset.mem_filter.mp hσ₂).2
      ext u
      by_cases hu : u = w
      · subst hu; exact congrArg Fin.val (h1.trans h2.symm)
      · have hgu : g σ₁ u = g σ₂ u := congrFun heq u
        dsimp [g] at hgu
        rw [updateCoord_of_ne hu, updateCoord_of_ne hu] at hgu
        exact congrArg Fin.val hgu
    have hg_ratio : ∀ σ ∈ Ω_s s, W σ = Real.exp (βStar s - βStar j) * W (g σ) := fun σ hσ ↦ by
      have hσw : σ w = s := (Finset.mem_filter.mp hσ).2
      dsimp only [W]
      rw [← Real.exp_add]
      congr 1
      rw [sum_mul_colorCount, sum_mul_colorCount,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ w),
        ← Finset.add_sum_erase _ (fun v ↦ βStar (g σ v)) (Finset.mem_univ w), hσw]
      have hg_w : g σ w = j := updateCoord_same σ w j
      have hrest : ∑ v ∈ Finset.univ.erase w, βStar (g σ v) =
          ∑ v ∈ Finset.univ.erase w, βStar (σ v) :=
        Finset.sum_congr rfl fun v hv ↦ by
          dsimp [g]; rw [updateCoord_of_ne (Finset.mem_erase.mp hv).1]
      rw [hg_w, hrest]; ring
    have hsum_eq : ∑ σ ∈ Ω_s s, W σ = Real.exp (βStar s - βStar j) *
        ∑ σ ∈ Ω_s s, W (g σ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl hg_ratio
    rw [hsum_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← Finset.sum_image (f := W) hg_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr hg_maps) fun _ _ _ ↦ (Real.exp_pos _).le
  have hZ_pos : 0 < hcolZ G H βStar := hcolZ_pos hΩ βStar
  have hden_pos : 0 < ∑ s : Fin q, ∑ σ ∈ Ω_s s, W σ := by
    have h := hF_pos
    rw [hF_sum, lt_div_iff₀ hZ_pos, zero_mul] at h; exact h
  have htot_le : ∑ s : Fin q, ∑ σ ∈ Ω_s s, W σ ≤
      (∑ s : Fin q, Real.exp (βStar s - βStar j)) * ∑ σ ∈ Ω_s j, W σ := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun s _ ↦ hstep s
  rw [hFj_sum, hF_sum, div_div_div_cancel_right₀ hZ_pos.ne']
  have hsum_exp_pos : 0 < ∑ s : Fin q, Real.exp (βStar s) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  rw [div_le_div_iff₀ hsum_exp_pos hden_pos]
  calc Real.exp (βStar j) * (∑ s : Fin q, ∑ σ ∈ Ω_s s, W σ)
      ≤ Real.exp (βStar j) *
          ((∑ s : Fin q, Real.exp (βStar s - βStar j)) * ∑ σ ∈ Ω_s j, W σ) :=
        mul_le_mul_of_nonneg_left htot_le (Real.exp_pos _).le
    _ = (∑ s : Fin q, Real.exp (βStar s)) * ∑ σ ∈ Ω_s j, W σ := by
        have hfactor : Real.exp (βStar j) * ∑ s : Fin q, Real.exp (βStar s - βStar j) =
            ∑ s : Fin q, Real.exp (βStar s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Real.exp_add]; congr 1; ring
        rw [← mul_assoc, hfactor]
    _ = (∑ σ ∈ Ω_s j, W σ) * ∑ s : Fin q, Real.exp (βStar s) := mul_comm _ _

/-- **Permissive neighborhood-all-unconstrained conditional lower bound (`eq:4ttg4tgwq`)**: if `j`
is unconstrained in `H`, `G.maxDegree ≤ d`, and `v : Fin t → V` is an injective tuple whose image
is 2-hop independent, then conditioned on any positive-probability prefix of the neighborhood events
`e_{v_i}(\sigma) = 1\{\forall w \in \mathcal{N}_G(v_i), \sigma_w = j\}` for `i < k`, the conditional
probability that all neighbors of `v_k` take color `j` is at least `p ^ d`, where
`p = exp (βStar j) / ∑ s, exp (βStar s)`. -/
theorem permissive_nhd_cond_ge {V : Type*} [Fintype V] [DecidableEq V] {q d t : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ d) {H : Digraph (Fin q)}
    (hΩ : ∃ σ, IsHColoring G H σ) (βStar : Fin q → ℝ) {j : Fin q}
    (hj : ∀ s : Fin q, H.Adj j s ∧ H.Adj s j) (v : Fin t → V) (hv_inj : Function.Injective v)
    (hv_ind : IsTwoHopIndependent G (Finset.univ.image v)) (k : Fin t) (x : Fin k.1 → Bool)
    (hx_pos : 0 < (hcolMeasure G H hΩ βStar).real
      {σ | ∀ i : Fin k.1,
        @decide (∀ w ∈ G.neighborFinset (v ⟨i.1, i.2.trans k.2⟩), σ w = j)
          (Classical.propDecidable _) = x i}) :
    (Real.exp (βStar j) / (∑ s : Fin q, Real.exp (βStar s))) ^ d ≤
      ((hcolMeasure G H hΩ βStar)[|
        {σ | ∀ i : Fin k.1,
          @decide (∀ w ∈ G.neighborFinset (v ⟨i.1, i.2.trans k.2⟩), σ w = j)
            (Classical.propDecidable _) = x i}]).real
        {σ | ∀ w ∈ G.neighborFinset (v k), σ w = j} := by
  classical
  let μ : Measure (V → Fin q) := hcolMeasure G H hΩ βStar
  let F : Set (V → Fin q) := {σ | ∀ i : Fin k.1,
    @decide (∀ w ∈ G.neighborFinset (v ⟨i.1, i.2.trans k.2⟩), σ w = j)
      (Classical.propDecidable _) = x i}
  let p : ℝ := Real.exp (βStar j) / (∑ s : Fin q, Real.exp (βStar s))
  have hp_pos : 0 < p := div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩)
  have hp_le1 : p ≤ 1 := div_le_one_of_le₀
    (Finset.single_le_sum (fun s _ ↦ (Real.exp_pos (βStar s)).le) (Finset.mem_univ j))
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hF_inv_nhd : ∀ w ∈ G.neighborFinset (v k),
      ∀ ⦃σ : V → Fin q⦄, σ ∈ F → ∀ s : Fin q, updateCoord σ w s ∈ F := by
    intro w hwk σ hσF s i
    let vi : V := v ⟨i.1, i.2.trans k.2⟩
    have hne_vk : vi ≠ v k := fun h ↦ by
      have hk_eq := congrArg Fin.val (hv_inj h); dsimp at hk_eq; omega
    have hdisj := (hv_ind (Finset.mem_image_of_mem v (Finset.mem_univ _))
      (Finset.mem_image_of_mem v (Finset.mem_univ k)) hne_vk).2
    have hw_not_vi : w ∉ G.neighborFinset vi := Finset.disjoint_right.mp hdisj hwk
    have hall_eq : (∀ u ∈ G.neighborFinset vi, updateCoord σ w s u = j) ↔
        (∀ u ∈ G.neighborFinset vi, σ u = j) :=
      forall₂_congr fun u hu ↦ by
        have huw : u ≠ w := fun heq ↦ hw_not_vi (heq ▸ hu)
        rw [updateCoord_of_ne huw]
    have hd_eq :
        @decide (∀ u ∈ G.neighborFinset vi, updateCoord σ w s u = j) (Classical.propDecidable _) =
          @decide (∀ u ∈ G.neighborFinset vi, σ u = j) (Classical.propDecidable _) := by
      by_cases h1 : ∀ u ∈ G.neighborFinset vi, updateCoord σ w s u = j
      · rw [@decide_eq_true _ (Classical.propDecidable _) h1,
          @decide_eq_true _ (Classical.propDecidable _) (hall_eq.mp h1)]
      · rw [@decide_eq_false _ (Classical.propDecidable _) h1,
          @decide_eq_false _ (Classical.propDecidable _) (mt hall_eq.mpr h1)]
    exact hd_eq.trans (hσF i)
  have hsubset_chain : ∀ T : Finset V, T ⊆ G.neighborFinset (v k) →
      p ^ T.card ≤ (μ[|F]).real {σ : V → Fin q | ∀ w ∈ T, σ w = j} := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      have hcond1 : (μ[|F]).real Set.univ = 1 := by
        rw [measureReal_def, cond_apply F.toFinite.measurableSet, Set.inter_univ,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, inv_mul_cancel₀ hx_pos.ne']
      simpa using hcond1.ge
    | insert w T' hwT' ih =>
      intro hsub
      have hT'_sub : T' ⊆ G.neighborFinset (v k) := (Finset.subset_insert w T').trans hsub
      have hT'_pos : 0 < (μ[|F]).real {σ | ∀ u ∈ T', σ u = j} :=
        lt_of_lt_of_le (pow_pos hp_pos _) (ih hT'_sub)
      have hFT'_pos : 0 < μ.real (F ∩ {σ | ∀ u ∈ T', σ u = j}) := by
        rwa [cond_measureReal_hcol_eq_div hΩ βStar F {σ | ∀ u ∈ T', σ u = j},
          lt_div_iff₀ hx_pos, zero_mul] at hT'_pos
      have hFT'_inv : ∀ ⦃σ : V → Fin q⦄, σ ∈ F ∩ {σ | ∀ u ∈ T', σ u = j} →
          ∀ s : Fin q, updateCoord σ w s ∈ F ∩ {σ | ∀ u ∈ T', σ u = j} := by
        rintro σ ⟨hF, hT'⟩ s
        refine ⟨hF_inv_nhd w (hsub (Finset.mem_insert_self w T')) hF s, fun u hu ↦ ?_⟩
        have huw : u ≠ w := fun h ↦ hwT' (h ▸ hu)
        rw [updateCoord_of_ne huw]; exact hT' u hu
      have hstep := permissive_site_cond_ge hΩ βStar hj w (F ∩ {σ | ∀ u ∈ T', σ u = j})
        hFT'_inv hFT'_pos
      have hsplit : {σ : V → Fin q | ∀ u ∈ insert w T', σ u = j} =
          {σ | ∀ u ∈ T', σ u = j} ∩ {σ | σ w = j} := by ext σ; simp [and_comm]
      have hcond_mul : (μ[|F]).real ({σ | ∀ u ∈ T', σ u = j} ∩ {σ | σ w = j}) =
          (μ[|F]).real {σ | ∀ u ∈ T', σ u = j} *
            (μ[|F ∩ {σ | ∀ u ∈ T', σ u = j}]).real {σ | σ w = j} := by
        rw [cond_measureReal_hcol_eq_div hΩ βStar F ({σ | ∀ u ∈ T', σ u = j} ∩ {σ | σ w = j}),
          cond_measureReal_hcol_eq_div hΩ βStar F {σ | ∀ u ∈ T', σ u = j},
          cond_measureReal_hcol_eq_div hΩ βStar (F ∩ {σ | ∀ u ∈ T', σ u = j}) {σ | σ w = j}]
        change μ.real (F ∩ ({σ | ∀ u ∈ T', σ u = j} ∩ {σ | σ w = j})) / μ.real F =
          (μ.real (F ∩ {σ | ∀ u ∈ T', σ u = j}) / μ.real F) *
            (μ.real ((F ∩ {σ | ∀ u ∈ T', σ u = j}) ∩ {σ | σ w = j}) /
              μ.real (F ∩ {σ | ∀ u ∈ T', σ u = j}))
        rw [← Set.inter_assoc]; field_simp [hx_pos.ne', hFT'_pos.ne']
      rw [Finset.card_insert_of_notMem hwT', pow_succ, hsplit, hcond_mul]
      exact mul_le_mul (ih hT'_sub) hstep hp_pos.le measureReal_nonneg
  have hcard_le : (G.neighborFinset (v k)).card ≤ d := by
    rw [G.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree (v k)).trans hdeg
  exact (pow_le_pow_of_le_one hp_pos.le hp_le1 hcard_le).trans
    (hsubset_chain (G.neighborFinset (v k)) Finset.Subset.rfl)

private lemma permissive_twoRainbow_prob_ge {q d n : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    {H : Digraph (Fin q)} {j : Fin q} (hj : ∀ s : Fin q, H.Adj j s ∧ H.Adj s j)
    {p_lo η : ℝ} (hp_pos : 0 < p_lo) (hp_le1 : p_lo ≤ 1) (hη : 0 < η)
    (βStar : Fin q → ℝ)
    (hp_le : p_lo ≤ Real.exp (βStar j) / (∑ s : Fin q, Real.exp (βStar s)))
    (hnN₀ : ((Nat.ceil (1 / η) + 1 : ℕ) : ℝ) /
      (p_lo ^ d / (8 * ((d : ℝ) + 1) ^ 2)) ≤ (n : ℝ))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΩ : ∃ σ, IsHColoring G H σ) (hdeg : G.maxDegree ≤ d) :
    1 - η ≤ (hcolMeasure G H hΩ βStar).real
      {σ : Fin n → Fin q | ∀ r : Fin (q - 1),
        (p_lo ^ d / (8 * (d : ℝ)) ^ 2) * (n : ℝ) ≤
          (twoRainbowCount G H σ ⟨r.1, by omega⟩ ⟨q - 1, by omega⟩ : ℝ)} := by
  classical
  let q_p : ℝ := p_lo ^ d
  have hqp_pos : 0 < q_p := pow_pos hp_pos d
  let pu : unitInterval := ⟨q_p, hqp_pos.le, pow_le_one₀ hp_pos.le hp_le1⟩
  obtain ⟨R, hR_ind, hR_card⟩ := exists_twoHopIndependent_card_ge G hdeg
  let t : ℕ := R.card
  let e : R ≃ Fin t := R.equivFin
  let v : Fin t → Fin n := fun i ↦ (e.symm i).1
  have hv_inj : Function.Injective v := fun i j hij ↦ e.symm.injective (Subtype.ext hij)
  have hv_img : Finset.univ.image v = R := by
    ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hu ↦ ⟨e ⟨u, hu⟩, by simp [v]⟩⟩
  let μ : Measure (Fin n → Fin q) := hcolMeasure G H hΩ βStar
  let X : Fin t → (Fin n → Fin q) → Bool := fun i σ ↦
    @decide (∀ w ∈ G.neighborFinset (v i), σ w = j) (Classical.propDecidable _)
  have hdom : ∀ (k : Fin t) (b : Fin k.1 → Bool),
      0 < μ.real {σ | ∀ j0 : Fin k.1, X ⟨j0.1, j0.2.trans k.2⟩ σ = b j0} →
      (pu : ℝ) ≤
        (μ[|{σ | ∀ j0 : Fin k.1, X ⟨j0.1, j0.2.trans k.2⟩ σ = b j0}]).real {σ | X k σ = true} :=
    fun k b hb_pos ↦ ((pow_le_pow_left₀ hp_pos.le hp_le d).trans
      (permissive_nhd_cond_ge hdeg hΩ βStar hj v hv_inj (hv_img ▸ hR_ind) k b hb_pos)).trans_eq
      (congrArg _ (by ext σ; simp [X]))
  have hnhd_recolor : ∀ (σ : Fin n → Fin q) (u : Fin n) (s : Fin q),
      IsHColoring G H σ → (∀ w ∈ G.neighborFinset u, σ w = j) → CanRecolor G H σ u s :=
    fun σ u s hσ hall ↦ (canRecolor_iff).mpr (isHColoring_iff.mpr fun a b hab ↦ by
      rcases eq_or_ne a u with rfl | hau
      · rw [updateCoord_same, updateCoord_of_ne (G.ne_of_adj hab.symm),
          hall b ((G.mem_neighborFinset a b).mpr hab)]; exact (hj s).2
      · rcases eq_or_ne b u with rfl | hbu
        · rw [updateCoord_of_ne hau, updateCoord_same,
            hall a ((G.mem_neighborFinset b a).mpr hab.symm)]; exact (hj s).1
        · rw [updateCoord_of_ne hau, updateCoord_of_ne hbu]; exact isHColoring_iff.mp hσ hab)
  have hpt_le : ∀ σ : Fin n → Fin q, IsHColoring G H σ → ∀ r : Fin (q - 1),
      (∑ i : Fin t, ((X i σ).toNat : ℝ)) ≤
        (twoRainbowCount G H σ ⟨r.1, by omega⟩ ⟨q - 1, by omega⟩ : ℝ) := fun σ hσ r ↦
    sum_twoHop_eq_univ_recolor_le G H σ ⟨r.1, by omega⟩ ⟨q - 1, by omega⟩ hv_inj X fun i ↦ by
      dsimp [X]
      by_cases hi : ∀ w ∈ G.neighborFinset (v i), σ w = j
      · rw [@decide_eq_true _ (Classical.propDecidable _) hi]
        simp only [Bool.toNat_true, Nat.cast_one]
        rw [recolorInd_of_canRecolor (hnhd_recolor σ (v i) ⟨r.1, by omega⟩ hσ hi),
          recolorInd_of_canRecolor (hnhd_recolor σ (v i) ⟨q - 1, by omega⟩ hσ hi), mul_one]
      · rw [@decide_eq_false _ (Classical.propDecidable _) hi]
        simp only [Bool.toNat_false, Nat.cast_zero]
        exact mul_nonneg (recolorInd_nonneg _ _ _ _ _) (recolorInd_nonneg _ _ _ _ _)
  have hthresh_le := chernoff_thresh_le (by norm_num : (4 : ℝ) ≤ 8) hd hqp_pos
    (by simpa [t] using hR_card)
  have hexp_le := exp_chernoff_tail_le hqp_pos hη one_pos (by simpa [t] using hR_card) hnN₀
  rw [div_one] at hexp_le
  let A_sum : Set (Fin n → Fin q) :=
    {σ | (1 - (1 / 2 : ℝ)) * ((pu : ℝ) * (t : ℝ)) ≤ ∑ i : Fin t, ((X i σ).toNat : ℝ)}
  let A_col : Set (Fin n → Fin q) := {σ | IsHColoring G H σ}
  have hAsum_compl : μ.real A_sumᶜ ≤ η := by
    have heq : A_sumᶜ = {σ | ∑ i : Fin t, ((X i σ).toNat : ℝ) <
        (1 - (1 / 2 : ℝ)) * ((pu : ℝ) * (t : ℝ))} := by ext σ; simp [A_sum]
    rw [heq]; exact (hcolMeasure_pmf_chernoff_tail hΩ βStar X pu hdom).trans hexp_le
  have hAcol_compl : μ.real A_colᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (Set.toFinite _ |>.measurableSet),
      hcolMeasure_real_valid_eq_one hΩ βStar, sub_self]
  have hinter_ge : 1 - η ≤ μ.real (A_sum ∩ A_col) := by
    have hcomp_le : μ.real (A_sum ∩ A_col)ᶜ ≤ η := by
      rw [show (A_sum ∩ A_col)ᶜ = A_sumᶜ ∪ A_colᶜ by ext σ; simp]
      exact (measureReal_union_le A_sumᶜ A_colᶜ).trans (by linarith)
    rw [probReal_compl_eq_one_sub (Set.toFinite _ |>.measurableSet)] at hcomp_le; linarith
  exact hinter_ge.trans (measureReal_mono fun σ ⟨hsum, hcol⟩ r ↦
    hthresh_le.trans (hsum.trans (hpt_le σ hcol r)))

/-- **2-Rainbow Condition for permissive $H$-coloring models**: for any `q, d ≥ 2`, `βStar`, and
constraint digraph `H` having an unconstrained color `j`, `SatisfiesTwoRainbow H hq d βStar
(p ^ d / (8 * d) ^ 2)` holds with `p = exp (βStar j) / ∑ s, exp (βStar s)` (`output.tex:1808-1816`).
-/
theorem permissive_satisfiesTwoRainbow {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    {H : Digraph (Fin q)} {j : Fin q} (hj : ∀ s : Fin q, H.Adj j s ∧ H.Adj s j)
    (βStar : Fin q → ℝ) :
    let p : ℝ := Real.exp (βStar j) / (∑ s : Fin q, Real.exp (βStar s))
    SatisfiesTwoRainbow H hq d βStar (p ^ d / (8 * (d : ℝ)) ^ 2) := by
  intro p
  have hp_pos : 0 < p := div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩)
  have hp_le1 : p ≤ 1 := div_le_one_of_le₀
    (Finset.single_le_sum (fun s _ ↦ (Real.exp_pos (βStar s)).le) (Finset.mem_univ j))
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  rw [satisfiesTwoRainbow_iff]
  intro η hη
  let a : ℝ := p ^ d / (8 * ((d : ℝ) + 1) ^ 2)
  let N₀ : ℕ := Nat.ceil (((Nat.ceil (1 / η) + 1 : ℕ) : ℝ) / a) + 1
  refine ⟨max 1 N₀, fun n hn G _ hΩ hdeg ↦ ?_⟩
  have hnN₀ : ((Nat.ceil (1 / η) + 1 : ℕ) : ℝ) / a ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast
      ((Nat.le_succ _).trans ((le_max_right 1 N₀).trans hn)))
  exact permissive_twoRainbow_prob_ge hq hd hj hp_pos hp_le1 hη βStar le_rfl hnN₀ G hΩ hdeg

/-- **Parameter Estimation for Permissive $H$-Coloring Models (`\label{cor:permissive}`)**:
for any `q, d ≥ 2` and `B, ε > 0`, there exists a uniform constant `M > 0` depending only on
`q, d, B, ε` such that for every constraint digraph `H` with an unconstrained color (in particular
any connected permissive graph), every `βStar ∈ hcolParamBox q B`, every `n ≥ 1`, and every
max-degree-`d` graph `G` on `Fin n`, `hcolMPLEstimator` achieves `M / √n` error with probability
at least `1 - ε` (`output.tex:602-612`). -/
theorem permissive_parameter_estimation {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ M > 0, ∀ {H : Digraph (Fin q)} (hH : HasUnconstrainedColor H) {βStar : Fin q → ℝ},
      βStar ∈ hcolParamBox q B → ∀ (n : ℕ), 1 ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.maxDegree ≤ d →
            1 - ε ≤ (hcolMeasure G H (exists_isHColoring_of_hasUnconstrainedColor G hH) βStar).real
              {σ : Fin n → Fin q |
                ‖WithLp.toLp 2 (hcolMPLEstimator B G H σ - βStar)‖ ≤ M / Real.sqrt n} := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let p_min : ℝ := Real.exp (-B) / ((q : ℝ) * Real.exp B)
  have hp_pos : 0 < p_min := div_pos (Real.exp_pos _) (mul_pos hq_pos (Real.exp_pos _))
  have hp_le1 : p_min ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (mul_pos hq_pos (Real.exp_pos _)).le
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    calc Real.exp (-B) ≤ Real.exp B := Real.exp_le_exp.mpr (by linarith)
      _ = 1 * Real.exp B := (one_mul _).symm
      _ ≤ (q : ℝ) * Real.exp B := mul_le_mul_of_nonneg_right hq1 (Real.exp_pos B).le
  let δ : ℝ := p_min ^ d / (8 * (d : ℝ)) ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let a : ℝ := p_min ^ d / (8 * ((d : ℝ) + 1) ^ 2)
  let N₀ : ℕ := max 1 (Nat.ceil (((Nat.ceil (1 / (ε / 2)) + 1 : ℕ) : ℝ) / a) + 1)
  let L : ℝ := ((q - 1 : ℕ) * ((d : ℝ) + 1)) / 2 + 1
  let cB : ℝ := Real.exp (-B) / ((q : ℝ) * Real.exp B)
  let M₁ : ℝ := Real.sqrt (2 * L / ε) / (δ * cB ^ 2)
  let M₂ : ℝ := 2 * B * Real.sqrt ((q : ℝ) * ((N₀ : ℝ) + 1)) + 1
  let M : ℝ := max M₁ M₂
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < M₂) (le_max_right M₁ M₂)
  refine ⟨M, hM_pos, fun {H} hH {βStar} hβStar n hn G _ hdeg ↦ ?_⟩
  let hΩ : ∃ σ, IsHColoring G H σ := exists_isHColoring_of_hasUnconstrainedColor G hH
  by_cases hn_large : N₀ ≤ n
  · obtain ⟨j, hj⟩ := (hasUnconstrainedColor_iff).mp hH
    have hp_le : p_min ≤ Real.exp (βStar j) / (∑ s : Fin q, Real.exp (βStar s)) := by
      have hnum : Real.exp (-B) ≤ Real.exp (βStar j) :=
        Real.exp_le_exp.mpr ((mem_hcolParamBox_iff.mp hβStar).1 j).1
      have hden : (∑ s : Fin q, Real.exp (βStar s)) ≤ (q : ℝ) * Real.exp B :=
        (Finset.sum_le_sum fun s _ ↦
          Real.exp_le_exp.mpr ((mem_hcolParamBox_iff.mp hβStar).1 s).2).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hsum_pos : 0 < ∑ s : Fin q, Real.exp (βStar s) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
      exact (div_le_div_iff₀ (mul_pos hq_pos (Real.exp_pos _)) hsum_pos).mpr
        (mul_le_mul hnum hden hsum_pos.le (Real.exp_pos _).le)
    have hnN₀ : ((Nat.ceil (1 / (ε / 2)) + 1 : ℕ) : ℝ) / a ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast
        ((Nat.le_succ _).trans ((le_max_right 1 _).trans hn_large)))
    have h2R := permissive_twoRainbow_prob_ge hq hd hj hp_pos hp_le1 (half_pos hε) βStar
      hp_le hnN₀ G hΩ hdeg
    have hest := hcol_parameter_estimation_of_twoRainbow_prob hq hn hB hε hδ hΩ hdeg hβStar h2R
    exact hest.trans (measureReal_mono fun σ hσ ↦ hσ.trans
      (div_le_div_of_nonneg_right (le_max_left M₁ M₂) (Real.sqrt_nonneg _)))
  · exact hcol_parameter_estimation_of_small_n hn (lt_of_not_ge hn_large) hB hε hΩ hβStar
      (le_max_right M₁ M₂)

end PermissiveModels

end Papers.arxiv_2311_03332
