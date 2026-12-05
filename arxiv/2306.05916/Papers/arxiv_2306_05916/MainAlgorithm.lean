module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad B. Ebrahimi, Alireza Tofighi
   Mohammadi, Fatemeh Kermani, "Differentially Private All-Pairs Shortest Distances for Low
   Tree-Width Graphs", arXiv:2306.05916, https://arxiv.org/abs/2306.05916. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2306_05916.ShortcutGraph

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Differentially Private APSD Algorithm, Utility, and Time Complexity (Algorithm 3,
Theorem 1, Lemma 6, Theorem 2)

This module formalizes Algorithm 3 (`alg:apsd-low-tree-width-main`), Theorem 1 (`theorem:main`),
Lemma 6 (`lemma:construct-intermediate-graph-compleixy`), and Theorem 2 (`theorem:complexity`)
from Sections 5 and 5.1 of Ebrahimi, Tofighi Mohammadi, and Kermani, *Differentially Private
All-Pairs Shortest Distances for Low Tree-Width Graphs* (`arXiv:2306.05916`):

* `hopBudget` and `sensitivityBound`: the hop parameter `L = 2 * max 2 ⌊log_{1.5} |V|⌋` and
  `ℓ₁`-sensitivity bound `Δ = 725 * p² * (log |V|)²`.
* `apsdMechanism`: **Algorithm 3** (`alg:apsd-low-tree-width-main`), composing Stage 1
  (`ConstructGraph`), Stage 2 (`Lap(Δ / ε)` noise on `E(G')`), and Stage 3 (`L`-hop APSD
  post-processing).
* `main_theorem` and `main_theorem_of_hasTreewidthLe` (**Theorem 1**, `theorem:main`):
  proves `ε`-differential privacy, the paper's exact high-probability additive error bound
  `O(log(|V|/γ) * p² * log³(|V|) / ε)` for all `γ ∈ (0, 1)`, and the repaired
  `O(log(1/γ) * p² * log⁴(|V|) / ε)` bound for all `γ ∈ (0, 1 / 2]` (see `README.md`
  Formalization Notes and `dp_gamma_uniform_impossibility_pathThree` for why the latter cannot
  hold uniformly as `γ → 1⁻`).
* `computeEdgesTimeM`, `constructGraphTimeM`, and `constructGraph_time_complexity` (**Lemma 6**,
  `lemma:construct-intermediate-graph-compleixy`): `Cslib.Algorithms.Lean.TimeM ℕ` Stage-1
  implementation proving `O(|V|³)` (and hence `O(|V|³ log |V|)`) time complexity.
* `hopDistDPTimeM`, `apsdTimeM`, and `apsd_time_complexity` (**Theorem 2**, `theorem:complexity`):
  complete `TimeM ℕ` implementation of Algorithm 3 proving exact `hopDist` computation and
  `O(|V|³ log |V|)` running time.
-/

public section

namespace Papers.arxiv_2306_05916

open SimpleGraph MeasureTheory ProbabilityTheory Cslib.Algorithms.Lean
open scoped ENNReal BigOperators

section MainMechanism

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Hop budget `L = 2 * max 2 ⌊log_{1.5} n⌋` used in Stage 3 of Algorithm 3 (matching Lemma 5). -/
noncomputable def hopBudget (n : ℕ) : ℕ :=
  2 * max 2 (Nat.floor (Real.logb (3 / 2) (n : ℝ)))

/-- Explicit sensitivity scale `Δ(p, n) = 725 * p² * (log n)²` used in Stage 2 of Algorithm 3. -/
noncomputable def sensitivityBound (p n : ℕ) : ℝ :=
  725 * (p : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2

lemma hopBudget_le_eight_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (hopBudget n : ℝ) ≤ 8 * Real.log (n : ℝ) := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) := by
    have h1 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith
  have hlog32 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  have hlogb : Real.logb (3 / 2) (n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    rw [Real.logb]
    calc Real.log (n : ℝ) / Real.log (3 / 2)
        ≤ Real.log (n : ℝ) / (1 / 3) :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog32
      _ = 3 * Real.log (n : ℝ) := by ring
  have hfloor : (Nat.floor (Real.logb (3 / 2) (n : ℝ)) : ℝ) ≤ 3 * Real.log (n : ℝ) :=
    (Nat.floor_le (by
      rw [Real.logb]
      exact div_nonneg (by linarith) (Real.log_nonneg (by norm_num)))).trans hlogb
  have hmax : ((max 2 (Nat.floor (Real.logb (3 / 2) (n : ℝ))) : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    rw [Nat.cast_max, Nat.cast_ofNat]
    exact max_le (by linarith) (by linarith)
  rw [hopBudget, Nat.cast_mul, Nat.cast_ofNat]
  linarith

omit [DecidableEq V] in
private lemma edgeFinset_card_le_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ (Fintype.card V) ^ 2 := by
  classical
  have hsub : G.edgeFinset ⊆ (Finset.univ ×ˢ Finset.univ).image (fun p : V × V => s(p.1, p.2)) := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      exact Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ v⟩, rfl⟩
  calc G.edgeFinset.card
      ≤ ((Finset.univ ×ˢ Finset.univ).image fun p : V × V => s(p.1, p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ ×ˢ Finset.univ : Finset (V × V)).card := Finset.card_image_le
    _ = Fintype.card V * Fintype.card V := by simp
    _ = (Fintype.card V) ^ 2 := (sq _).symm

/-- **Algorithm 3** (`alg:apsd-low-tree-width-main`): Differentially private all-pairs shortest
distances mechanism for a graph `G` with width-`≤ p` tree decomposition `D` and privacy budget
`ε > 0`. When `p ≥ 1` and `|V| ≥ 2`, it executes all three stages:
1. `ConstructGraph(G, w, D, ∅)` producing `(G', w')`,
2. independent `Lap(725 * p² * (log |V|)² / ε)` noise on every edge `e ∈ E(G')`,
3. `hopBudget |V|`-hop shortest distances on `(G', w' + X)`.
In the degenerate edgeless cases (`p = 0` or `|V| < 2`), every reachable pair has `u = v` and exact
distance `0`, so the mechanism outputs the constant zero matrix (`Measure.dirac`). -/
noncomputable def apsdMechanism (G : SimpleGraph V) {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) (ε : ℝ) (w : Sym2 V → ℝ) : Measure (V × V → ℝ) :=
  if _ : 0 < p ∧ 2 ≤ Fintype.card V then
    let plan := buildShortcutPlan Finset.univ G D ∅
    let G' := plan.graphTopology
    let q : (Sym2 V → ℝ) → graphEdgeFinset G' → ℝ := fun w' e => plan.constructGraphWeight w' e.1
    let Δ := sensitivityBound p (Fintype.card V)
    let L := hopBudget (Fintype.card V)
    let post : (graphEdgeFinset G' → ℝ) → (V × V → ℝ) :=
      fun w_noisy uv => hopDistReal G' (extendEdgeWeight G' w_noisy) L uv.1 uv.2
    Measure.map post (laplaceMechanism q Δ ε w)
  else
    Measure.dirac (fun _ : V × V => (0 : ℝ))

omit [DecidableEq V] in
private lemma edgeless_of_p_zero_or_lt_two {G : SimpleGraph V} {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) (hdeg : ¬ (0 < p ∧ 2 ≤ Fintype.card V))
    {u v : V} (hr : G.Reachable u v) : u = v := by
  classical
  have hno_edge : ∀ a b : V, ¬ G.Adj a b := by
    intro a b hab
    by_cases hp : p = 0
    · subst hp
      have hcard0 : G.edgeFinset.card ≤ 0 := by
        have := D.card_edgeFinset_le (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        simpa using this
      have hmem : s(a, b) ∈ G.edgeFinset := mem_edgeFinset.mpr hab
      have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    · have hlt : Fintype.card V < 2 := by omega
      have hle : Fintype.card V ≤ 1 := by omega
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle
      exact hab.ne (Subsingleton.elim a b)
  obtain ⟨q⟩ := hr
  cases q with
  | nil => rfl
  | cons hadj _ => exact (hno_edge _ _ hadj).elim

private lemma sensitivityBound_pos {p n : ℕ} (hp : 0 < p) (hn : 2 ≤ n) :
    0 < sensitivityBound p n := by
  unfold sensitivityBound
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  positivity

private lemma constructGraph_sensitivity_le_bound {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) (hn : 2 ≤ Fintype.card V) :
    let plan := buildShortcutPlan Finset.univ G D ∅
    HasL1Sensitivity (NeighboringWeights G)
      (fun w (e : graphEdgeFinset plan.graphTopology) => plan.constructGraphWeight w e.1)
      (sensitivityBound p (Fintype.card V)) := by
  have hsens := constructGraph_l1_sensitivity D ∅ hn
  refine hasL1Sensitivity_of_le hsens ?_
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log (Fintype.card V : ℝ) := by
    have h1 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h2 : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith
  have h1_le : (1 : ℝ) ≤ 4 * (Real.log (Fintype.card V : ℝ)) ^ 2 := by nlinarith
  simp only [Finset.card_empty, Nat.cast_zero, zero_add, sensitivityBound]
  have hp2 : 0 ≤ (p : ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-- Privacy half of **Theorem 1** (`theorem:main`): Algorithm 3 (`apsdMechanism`) is pure
`ε`-differentially private with respect to `NeighboringWeights G` for every `ε > 0`. -/
theorem apsdMechanism_isPureDP (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) {ε : ℝ} (hε : 0 < ε) :
    IsPureDP (NeighboringWeights G) (apsdMechanism G D ε) ε := by
  unfold apsdMechanism
  split_ifs with hcond
  · obtain ⟨hp, hn⟩ := hcond
    have hΔpos : 0 < sensitivityBound p (Fintype.card V) := sensitivityBound_pos hp hn
    have hsens : HasL1Sensitivity (NeighboringWeights G)
        (fun w (e : graphEdgeFinset (buildShortcutPlan Finset.univ G D ∅).graphTopology) =>
          (buildShortcutPlan Finset.univ G D ∅).constructGraphWeight w e.1)
        (sensitivityBound p (Fintype.card V)) := constructGraph_sensitivity_le_bound D hn
    have hlap : IsPureDP (NeighboringWeights G)
        (laplaceMechanism
          (fun w (e : graphEdgeFinset (buildShortcutPlan Finset.univ G D ∅).graphTopology) =>
            (buildShortcutPlan Finset.univ G D ∅).constructGraphWeight w e.1)
          (sensitivityBound p (Fintype.card V)) ε) ε :=
      laplaceMechanism_isDifferentiallyPrivate hΔpos hε hsens
    exact postProcessing_measurable hlap (measurable_hopDistReal _ _)
  · change IsDifferentiallyPrivate (NeighboringWeights G) _ ε 0
    rw [isDifferentiallyPrivate_iff]
    refine ⟨fun _ => Measure.dirac.isProbabilityMeasure, fun _ _ _ S _ => ?_⟩
    have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)
    calc Measure.dirac (fun _ : V × V => (0 : ℝ)) S
        = 1 * Measure.dirac (fun _ : V × V => (0 : ℝ)) S := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac (fun _ : V × V => (0 : ℝ)) S :=
          mul_le_mul' hexp le_rfl
      _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac (fun _ : V × V => (0 : ℝ)) S +
            ENNReal.ofReal 0 := le_self_add

/-- **Theorem 1** (`theorem:main`): For any finite graph `G = (V, E)` with a width-`≤ p` tree
decomposition `D` and any `ε > 0`, Algorithm 3 (`apsdMechanism G D ε`) satisfies:
1. pure `ε`-differential privacy with respect to `NeighboringWeights G`;
2. the paper's exact proof accuracy bound (`main.tex:854`): for every `γ ∈ (0, 1)` and every
   non-negative weight function `w`, with probability at least `1 - γ`, every reachable pair
   `(u, v)` has additive error at most
   `11600 * log(|V| / γ) * p² * (log |V|)³ / ε`;
3. the repaired literal asymptotic bound (`main.tex:765`): for every `γ ∈ (0, 1 / 2]` and every
   non-negative weight function `w`, with probability at least `1 - γ`, every reachable pair
   `(u, v)` has additive error at most
   `46400 * log(1 / γ) * p² * (log |V|)⁴ / ε`. -/
theorem main_theorem (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) {ε : ℝ} (hε : 0 < ε) :
    IsPureDP (NeighboringWeights G) (apsdMechanism G D ε) ε ∧
    (∀ {γ : ℝ}, 0 < γ → γ < 1 → ∀ {w : Sym2 V → ℝ}, (∀ e ∈ G.edgeSet, 0 ≤ w e) →
      ENNReal.ofReal (1 - γ) ≤
        apsdMechanism G D ε w
          {d : V × V → ℝ | ∀ u v : V, G.Reachable u v →
            |d (u, v) - G.vertexDist w u v| ≤
              11600 * Real.log ((Fintype.card V : ℝ) / γ) * (p : ℝ) ^ 2 *
                (Real.log (Fintype.card V : ℝ)) ^ 3 / ε}) ∧
    (∀ {γ : ℝ}, 0 < γ → γ ≤ 1 / 2 → ∀ {w : Sym2 V → ℝ}, (∀ e ∈ G.edgeSet, 0 ≤ w e) →
      ENNReal.ofReal (1 - γ) ≤
        apsdMechanism G D ε w
          {d : V × V → ℝ | ∀ u v : V, G.Reachable u v →
            |d (u, v) - G.vertexDist w u v| ≤
              46400 * Real.log (1 / γ) * (p : ℝ) ^ 2 *
                (Real.log (Fintype.card V : ℝ)) ^ 4 / ε}) := by
  have hDP := apsdMechanism_isPureDP G D hε
  have hexact : ∀ {γ : ℝ}, 0 < γ → γ < 1 → ∀ {w : Sym2 V → ℝ}, (∀ e ∈ G.edgeSet, 0 ≤ w e) →
      ENNReal.ofReal (1 - γ) ≤
        apsdMechanism G D ε w
          {d : V × V → ℝ | ∀ u v : V, G.Reachable u v →
            |d (u, v) - G.vertexDist w u v| ≤
              11600 * Real.log ((Fintype.card V : ℝ) / γ) * (p : ℝ) ^ 2 *
                (Real.log (Fintype.card V : ℝ)) ^ 3 / ε} := by
    intro γ hγ0 hγ1 w hw
    have hw_adj : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ h => hw _ h
    unfold apsdMechanism
    split_ifs with hcond
    · classical
      obtain ⟨hp, hn⟩ := hcond
      set plan := buildShortcutPlan Finset.univ G D ∅
      set G' := plan.graphTopology
      set q : (Sym2 V → ℝ) → graphEdgeFinset G' → ℝ := fun w' e => plan.constructGraphWeight w' e.1
      set Δ := sensitivityBound p (Fintype.card V)
      set L := hopBudget (Fintype.card V)
      set post : (graphEdgeFinset G' → ℝ) → (V × V → ℝ) :=
        fun w_noisy uv => hopDistReal G' (extendEdgeWeight G' w_noisy) L uv.1 uv.2
      have hval : plan.Valid p := buildShortcutPlan_valid Finset.univ G D ∅
        (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (Finset.subset_univ ∅)
      obtain ⟨hrootA, hrootG, _⟩ := buildShortcutPlan_roots Finset.univ G D ∅
      change plan.activeVerts = Finset.univ at hrootA
      change plan.graph = G at hrootG
      have hΔpos : 0 < Δ := sensitivityBound_pos hp hn
      have hbpos : 0 < Δ / ε := div_pos hΔpos hε
      set errBound : ℝ :=
        11600 * Real.log ((Fintype.card V : ℝ) / γ) * (p : ℝ) ^ 2 *
          (Real.log (Fintype.card V : ℝ)) ^ 3 / ε
      set E : Set (V × V → ℝ) :=
        {d : V × V → ℝ | ∀ u v : V, G.Reachable u v → |d (u, v) - G.vertexDist w u v| ≤ errBound}
      have hE_meas : MeasurableSet E := by
        have hEq : E = ⋂ (u : V) (v : V) (_ : G.Reachable u v),
            {d : V × V → ℝ | |d (u, v) - G.vertexDist w u v| ≤ errBound} := by
          ext d; simp [E]
        rw [hEq]
        refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
          MeasurableSet.iInter fun _ => ?_
        exact measurableSet_le (by fun_prop) measurable_const
      rw [Measure.map_apply (measurable_hopDistReal G' L) hE_meas, laplaceMechanism_apply]
      have := isProbabilityMeasure_piLaplaceMeasure (q w) hbpos
      by_cases hne : Nonempty (graphEdgeFinset G')
      · have hgood := piLaplaceMeasure_good_event_ge (q w) hbpos hγ0 hγ1
        refine hgood.trans (measure_mono ?_)
        intro w_noisy hwn
        change post w_noisy ∈ E
        intro u v hr
        have hL5 := distance_preservation_all_pairs hval
          (by rw [hrootG]; exact hw_adj)
          (by rw [hrootA]; exact Finset.mem_univ u)
          (by rw [hrootA]; exact Finset.mem_univ v)
          (by rw [hrootG]; exact hr)
        have hL_eq : 2 * max 2 (Nat.floor (Real.logb (3 / 2) (plan.activeVerts.card : ℝ))) = L := by
          simp [L, hopBudget, hrootA]
        rw [hL_eq, hrootG] at hL5
        have hwalk : ∃ path : G'.Walk u v, path.length ≤ L :=
          (hopDist_ne_top_iff G' (plan.constructGraphWeight w) L u v).mp
            (by rw [hL5]; exact WithTop.coe_ne_top)
        have hclean_eq : hopDistReal G' (plan.constructGraphWeight w) L u v =
            G.vertexDist w u v :=
          WithTop.coe_injective
            ((hopDist_eq_coe_hopDistReal G' (plan.constructGraphWeight w) hwalk).symm.trans hL5)
        set M : ℝ := (Δ / ε) * Real.log ((Fintype.card (graphEdgeFinset G') : ℝ) / γ)
        have hcard_pos : 1 ≤ Fintype.card (graphEdgeFinset G') := Fintype.card_pos
        have hM_nn : 0 ≤ M := by
          refine mul_nonneg hbpos.le (Real.log_nonneg ?_)
          rw [one_le_div hγ0]
          have : (1 : ℝ) ≤ Fintype.card (graphEdgeFinset G') := by exact_mod_cast hcard_pos
          linarith
        have hM_edge : ∀ ⦃a b : V⦄, G'.Adj a b →
            |extendEdgeWeight G' w_noisy s(a, b) - plan.constructGraphWeight w s(a, b)| ≤ M := by
          intro a b hab
          rw [extendEdgeWeight_of_adj w_noisy hab]
          exact hwn ⟨s(a, b), mem_graphEdgeFinset.mpr hab⟩
        have hstab := abs_hopDistReal_sub_le G' hM_nn hM_edge hwalk
        rw [hclean_eq] at hstab
        refine hstab.trans ?_
        have hL_bound : (L : ℝ) ≤ 8 * Real.log (Fintype.card V : ℝ) := hopBudget_le_eight_mul_log hn
        have hE_card : (Fintype.card (graphEdgeFinset G') : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
          rw [Fintype.card_coe, graphEdgeFinset_eq_edgeFinset]
          exact_mod_cast edgeFinset_card_le_sq G'
        have hlog_card : Real.log ((Fintype.card (graphEdgeFinset G') : ℝ) / γ) ≤
            2 * Real.log ((Fintype.card V : ℝ) / γ) := by
          have hcard_pos_r : (0 : ℝ) < Fintype.card (graphEdgeFinset G') := by
            exact_mod_cast hcard_pos
          have hn_pos : (0 : ℝ) < Fintype.card V := by
            exact_mod_cast (show 0 < Fintype.card V by omega)
          have hsq : (Fintype.card (graphEdgeFinset G') : ℝ) / γ ≤
              ((Fintype.card V : ℝ) / γ) ^ 2 := by
            rw [div_pow]
            have hγ2 : γ ^ 2 ≤ γ := by nlinarith
            calc (Fintype.card (graphEdgeFinset G') : ℝ) / γ
                ≤ (Fintype.card V : ℝ) ^ 2 / γ := div_le_div_of_nonneg_right hE_card hγ0.le
              _ ≤ (Fintype.card V : ℝ) ^ 2 / γ ^ 2 :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hγ0) hγ2
          calc Real.log ((Fintype.card (graphEdgeFinset G') : ℝ) / γ)
              ≤ Real.log (((Fintype.card V : ℝ) / γ) ^ 2) :=
                Real.log_le_log (div_pos hcard_pos_r hγ0) hsq
            _ = 2 * Real.log ((Fintype.card V : ℝ) / γ) := by rw [Real.log_pow]; ring
        have hM_bound : M ≤
            1450 * Real.log ((Fintype.card V : ℝ) / γ) * (p : ℝ) ^ 2 *
              (Real.log (Fintype.card V : ℝ)) ^ 2 / ε := by
          have h1 : M ≤ (Δ / ε) * (2 * Real.log ((Fintype.card V : ℝ) / γ)) :=
            mul_le_mul_of_nonneg_left hlog_card hbpos.le
          refine h1.trans_eq ?_
          simp only [Δ, sensitivityBound]
          ring
        have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card V by omega))
        calc (L : ℝ) * M
            ≤ (8 * Real.log (Fintype.card V : ℝ)) *
                (1450 * Real.log ((Fintype.card V : ℝ) / γ) * (p : ℝ) ^ 2 *
                  (Real.log (Fintype.card V : ℝ)) ^ 2 / ε) :=
              mul_le_mul hL_bound hM_bound hM_nn (by positivity)
          _ = errBound := by simp only [errBound]; ring
      · -- `G'` (hence `G`) has no edges at all, so every reachable pair has `u = v` and zero error.
        have huniv : post ⁻¹' E = Set.univ := by
          ext w_noisy
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          intro u v hr
          have huv : u = v := by
            obtain ⟨path⟩ := hr
            cases path with
            | nil => rfl
            | cons hadj _ =>
              have hadj' : G'.Adj _ _ := plan.graph_le_graphTopology (by rwa [hrootG])
              exact (hne ⟨⟨s(_, _), mem_graphEdgeFinset.mpr hadj'⟩⟩).elim
          subst huv
          have hL5 := distance_preservation_all_pairs hval
            (by rw [hrootG]; exact hw_adj)
            (by rw [hrootA]; exact Finset.mem_univ u)
            (by rw [hrootA]; exact Finset.mem_univ u)
            (Reachable.refl u)
          have hL_eq :
              2 * max 2 (Nat.floor (Real.logb (3 / 2) (plan.activeVerts.card : ℝ))) = L := by
            simp [L, hopBudget, hrootA]
          rw [hL_eq, hrootG] at hL5
          have hwalk : ∃ path : G'.Walk u u, path.length ≤ L := ⟨Walk.nil, Nat.zero_le L⟩
          have hclean_eq : hopDistReal G' (plan.constructGraphWeight w) L u u =
              G.vertexDist w u u :=
            WithTop.coe_injective
              ((hopDist_eq_coe_hopDistReal G' (plan.constructGraphWeight w) hwalk).symm.trans hL5)
          have hM0 : ∀ ⦃a b : V⦄, G'.Adj a b →
              |extendEdgeWeight G' w_noisy s(a, b) - plan.constructGraphWeight w s(a, b)| ≤ 0 :=
            fun a b hab => (hne ⟨⟨s(a, b), mem_graphEdgeFinset.mpr hab⟩⟩).elim
          have hstab := abs_hopDistReal_sub_le G' le_rfl hM0 hwalk
          rw [hclean_eq, mul_zero] at hstab
          have herr_nn : 0 ≤ errBound := by
            have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
            have hlog1 : 0 ≤ Real.log ((Fintype.card V : ℝ) / γ) :=
              Real.log_nonneg (by rw [one_le_div hγ0]; linarith)
            have hlog2 : 0 ≤ Real.log (Fintype.card V : ℝ) := Real.log_nonneg (by linarith)
            positivity
          exact hstab.trans herr_nn
        rw [huniv, measure_univ]
        exact ENNReal.ofReal_le_one.mpr (by linarith)
    · -- Degenerate edgeless case (`p = 0` or `|V| < 2`): `Measure.dirac 0` has exact `0` error.
      have hmem : (fun _ : V × V => (0 : ℝ)) ∈
          {d : V × V → ℝ | ∀ u v : V, G.Reachable u v →
            |d (u, v) - G.vertexDist w u v| ≤
              11600 * Real.log ((Fintype.card V : ℝ) / γ) * (p : ℝ) ^ 2 *
                (Real.log (Fintype.card V : ℝ)) ^ 3 / ε} := by
        intro u v hr
        have huv : u = v := edgeless_of_p_zero_or_lt_two D hcond hr
        subst huv
        rw [SimpleGraph.vertexDist_self hw_adj, sub_self, abs_zero]
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hlt : Fintype.card V < 2 := by omega
          have hlog0 : Real.log (Fintype.card V : ℝ) = 0 := by
            rcases (show Fintype.card V = 0 ∨ Fintype.card V = 1 by omega) with h0 | h1
            · simp [h0]
            · simp [h1]
          simp [hlog0]
      rw [Measure.dirac_apply' _ (by
        have hEq : {d : V × V → ℝ | ∀ u v : V, G.Reachable u v →
            |d (u, v) - G.vertexDist w u v| ≤
              11600 * Real.log ((Fintype.card V : ℝ) / γ) * (p : ℝ) ^ 2 *
                (Real.log (Fintype.card V : ℝ)) ^ 3 / ε} =
            ⋂ (u : V) (v : V) (_ : G.Reachable u v),
              {d : V × V → ℝ | |d (u, v) - G.vertexDist w u v| ≤
                11600 * Real.log ((Fintype.card V : ℝ) / γ) * (p : ℝ) ^ 2 *
                  (Real.log (Fintype.card V : ℝ)) ^ 3 / ε} := by ext d; simp
        rw [hEq]
        exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
          MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const)]
      simp only [Set.indicator_of_mem hmem, Pi.one_apply]
      exact ENNReal.ofReal_le_one.mpr (by linarith)
  refine ⟨hDP, hexact, ?_⟩
  intro γ hγ0 hγhalf w hw
  have hγ1 : γ < 1 := by linarith
  refine (hexact hγ0 hγ1 hw).trans (measure_mono ?_)
  intro d hd u v hr
  refine (hd u v hr).trans ?_
  by_cases hn : 2 ≤ Fintype.card V
  · have hlogn : (1 : ℝ) / 2 ≤ Real.log (Fintype.card V : ℝ) := by
      have h1 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have h2 : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      linarith
    have hlogγ : (1 : ℝ) / 2 ≤ Real.log (1 / γ) := by
      have h1 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have h2 : Real.log 2 ≤ Real.log (1 / γ) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hγ0]; linarith)
      linarith
    have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
    have hlog_div : Real.log ((Fintype.card V : ℝ) / γ) =
        Real.log (Fintype.card V : ℝ) + Real.log (1 / γ) := by
      rw [div_eq_mul_one_div, Real.log_mul hn_pos.ne' (one_div_pos.mpr hγ0).ne']
    have hsum_le : Real.log ((Fintype.card V : ℝ) / γ) ≤
        4 * Real.log (1 / γ) * Real.log (Fintype.card V : ℝ) := by
      rw [hlog_div]
      nlinarith
    have hfac_nn : 0 ≤ (p : ℝ) ^ 2 * (Real.log (Fintype.card V : ℝ)) ^ 3 / ε := by
      have : 0 ≤ Real.log (Fintype.card V : ℝ) := by linarith
      positivity
    calc 11600 * Real.log ((Fintype.card V : ℝ) / γ) * (p : ℝ) ^ 2 *
            (Real.log (Fintype.card V : ℝ)) ^ 3 / ε
        = 11600 * Real.log ((Fintype.card V : ℝ) / γ) *
            ((p : ℝ) ^ 2 * (Real.log (Fintype.card V : ℝ)) ^ 3 / ε) := by ring
      _ ≤ 11600 * (4 * Real.log (1 / γ) * Real.log (Fintype.card V : ℝ)) *
            ((p : ℝ) ^ 2 * (Real.log (Fintype.card V : ℝ)) ^ 3 / ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) hfac_nn
      _ = 46400 * Real.log (1 / γ) * (p : ℝ) ^ 2 * (Real.log (Fintype.card V : ℝ)) ^ 4 / ε := by
          ring
  · have hlog0 : Real.log (Fintype.card V : ℝ) = 0 := by
      rcases (show Fintype.card V = 0 ∨ Fintype.card V = 1 by omega) with h0 | h1
      · simp [h0]
      · simp [h1]
    simp [hlog0]

omit [DecidableEq V] in
/-- **Theorem 1** (`theorem:main`) stated directly in terms of `HasTreewidthLe G p` (without
requiring the caller to pass a `TreeDecompOn` explicitly). -/
theorem main_theorem_of_hasTreewidthLe (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ}
    (htw : HasTreewidthLe G p) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : (Sym2 V → ℝ) → Measure (V × V → ℝ),
      IsPureDP (NeighboringWeights G) M ε ∧
      (∀ {γ : ℝ}, 0 < γ → γ < 1 → ∀ {w : Sym2 V → ℝ}, (∀ e ∈ G.edgeSet, 0 ≤ w e) →
        ENNReal.ofReal (1 - γ) ≤
          M w {d : V × V → ℝ | ∀ u v : V, G.Reachable u v →
            |d (u, v) - G.vertexDist w u v| ≤
              11600 * Real.log ((Fintype.card V : ℝ) / γ) * (p : ℝ) ^ 2 *
                (Real.log (Fintype.card V : ℝ)) ^ 3 / ε}) ∧
      (∀ {γ : ℝ}, 0 < γ → γ ≤ 1 / 2 → ∀ {w : Sym2 V → ℝ}, (∀ e ∈ G.edgeSet, 0 ≤ w e) →
        ENNReal.ofReal (1 - γ) ≤
          M w {d : V × V → ℝ | ∀ u v : V, G.Reachable u v →
            |d (u, v) - G.vertexDist w u v| ≤
              46400 * Real.log (1 / γ) * (p : ℝ) ^ 2 *
                (Real.log (Fintype.card V : ℝ)) ^ 4 / ε}) := by
  classical
  obtain ⟨k, T, X, hTD⟩ := htw
  let D : TreeDecompOn G Finset.univ p := TreeDecompOn.ofIsTreeDecompositionOfWidthLe hTD
  exact ⟨apsdMechanism G D ε, main_theorem G D hε⟩

end MainMechanism

section TimeComplexity

variable {V : Type*} [DecidableEq V]

mutual

/-- `Cslib.Algorithms.Lean.TimeM ℕ`-instrumented execution of Algorithm 1 (`ComputeEdges`).
At a base-case leaf with internal component `C = A \ S_par`, APSD runs `|C|` Dijkstra searches on
`A` and bridges `S_par × S_par` through `C` (`3 * |C| * |A|²` steps). At a branch node, it runs
`findSeparatorBagTimeM` (`≤ 3 * |A|² + 1`), decomposes components (`2 * |A|²`), runs `|S|`
Dijkstra searches (`|S| * |A|²`), emits local shortcuts (`|A|²`), and recurses on children. -/
noncomputable def computeEdgesTimeM (w : Sym2 V → ℝ) (S_par : Finset V) :
    ShortcutPlan V → TimeM ℕ (List (V × V × ℝ))
  | .leaf A H _ => do
        TimeM.tick (3 * (A \ S_par).card * A.card ^ 2)
        pure ((reachablePairs A A H).toList.map fun p => (p.1, p.2, H.vertexDist w p.1 p.2))
  | .branch A H V₀ S children => do
        TimeM.tick ((6 + S.card) * A.card ^ 2 + 1)
        let localList :=
          (reachablePairs (V₀ ∪ S) S H).toList.map fun p => (p.1, p.2, H.vertexDist w p.1 p.2)
        let childList ← computeEdgesListTimeM w S children
        pure (localList ++ childList)

/-- Sequential `TimeM ℕ` traversal over the child subproblems of a branch node. -/
noncomputable def computeEdgesListTimeM (w : Sym2 V → ℝ) (S : Finset V) :
    List (ShortcutPlan V) → TimeM ℕ (List (V × V × ℝ))
  | [] => pure []
  | ch :: rest => do
      let xs ← computeEdgesTimeM w S ch
      let ys ← computeEdgesListTimeM w S rest
      pure (xs ++ ys)

end

private lemma computeEdgesTimeM_ret_plan (w : Sym2 V → ℝ) :
    ∀ (plan : ShortcutPlan V) (S_par : Finset V),
      (computeEdgesTimeM w S_par plan).ret = plan.computeEdges w
  | .leaf A H V₀, S_par => by simp [computeEdgesTimeM]
  | .branch A H V₀ S children, S_par => by
    have hlist : ∀ (l : List (ShortcutPlan V)),
        (∀ ch ∈ l, (computeEdgesTimeM w S ch).ret = ch.computeEdges w) →
        (computeEdgesListTimeM w S l).ret = l.flatMap (ShortcutPlan.computeEdges w) := by
      intro l hl
      induction l with
      | nil => simp [computeEdgesListTimeM]
      | cons c t iht =>
        simp only [computeEdgesListTimeM, TimeM.ret_bind, TimeM.ret_pure, List.flatMap_cons]
        rw [hl c List.mem_cons_self, iht fun ch hmem => hl ch (List.mem_cons_of_mem c hmem)]
    simp only [computeEdgesTimeM, TimeM.ret_bind, TimeM.ret_pure, ShortcutPlan.computeEdges_branch]
    rw [hlist children fun ch _ => computeEdgesTimeM_ret_plan w ch S]

private lemma computeEdgesListTimeM_time (w : Sym2 V → ℝ) (S : Finset V) :
    ∀ l : List (ShortcutPlan V),
      (computeEdgesListTimeM w S l).time =
        (l.map fun ch => (computeEdgesTimeM w S ch).time).sum
  | [] => by simp [computeEdgesListTimeM]
  | c :: t => by
    simp only [computeEdgesListTimeM, TimeM.time_bind, TimeM.time_pure, add_zero, List.map_cons,
      List.sum_cons, computeEdgesListTimeM_time w S t]

/-- Functional correctness of `computeEdgesTimeM`: it returns exactly `plan.computeEdges w`. -/
theorem computeEdgesTimeM_ret (w : Sym2 V → ℝ) (S_par : Finset V) (plan : ShortcutPlan V) :
    (computeEdgesTimeM w S_par plan).ret = plan.computeEdges w :=
  computeEdgesTimeM_ret_plan w plan S_par

private lemma list_map_sum_le {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma mul_list_map_sum {α : Type*} (c : ℕ) (l : List α) (f : α → ℕ) :
    c * (l.map f).sum = (l.map fun x => c * f x).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma computeEdgesTimeM_time_and_length {p : ℕ} (w : Sym2 V → ℝ) :
    ∀ {plan : ShortcutPlan V}, plan.Valid p → plan.NonemptyComponents →
      ∀ (S_par : Finset V),
        ((plan.activeVerts \ S_par).Nonempty ∨ plan.activeVerts = ∅) →
        (plan.computeEdges w).length ≤ (computeEdgesTimeM w S_par plan).time ∧
        (computeEdgesTimeM w S_par plan).time ≤ 10 * plan.activeVerts.card ^ 3
  | .leaf A H V₀, _, _, S_par, hne => by
    simp only [ShortcutPlan.activeVerts_leaf] at hne ⊢
    have htime : (computeEdgesTimeM w S_par (.leaf A H V₀)).time =
        3 * (A \ S_par).card * A.card ^ 2 := by
      simp [computeEdgesTimeM]
    rw [htime]
    have hlen_le : ((ShortcutPlan.leaf A H V₀).computeEdges w).length ≤ A.card ^ 2 := by
      rw [ShortcutPlan.computeEdges_leaf, List.length_map, Finset.length_toList]
      calc (reachablePairs A A H).card
          ≤ A.card * A.card := card_reachablePairs_le A A H
        _ = A.card ^ 2 := (sq _).symm
    have hdiff_le : (A \ S_par).card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
    constructor
    · rcases hne with hnon | hemp
      · have h1 : 1 ≤ (A \ S_par).card := Finset.card_pos.mpr hnon
        have h2 : A.card ^ 2 ≤ (A \ S_par).card * A.card ^ 2 := by
          simpa using Nat.mul_le_mul_right (A.card ^ 2) h1
        have h3 : (A \ S_par).card * A.card ^ 2 ≤ 3 * (A \ S_par).card * A.card ^ 2 := by
          nlinarith
        exact hlen_le.trans (h2.trans h3)
      · subst hemp
        simpa using hlen_le
    · calc 3 * (A \ S_par).card * A.card ^ 2
          ≤ 3 * A.card * A.card ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hdiff_le)
        _ = 3 * A.card ^ 3 := by ring
        _ ≤ 10 * A.card ^ 3 := Nat.mul_le_mul_right _ (by decide)
  | .branch A H V₀ S children, hval, hnc, S_par, _ => by
    rw [ShortcutPlan.valid_branch_iff] at hval
    rw [ShortcutPlan.nonemptyComponents_branch_iff] at hnc
    obtain ⟨hbig, _, hV0sub, hSsub, hScard, hch, _, _, hsum_diff⟩ := hval
    have htime : (computeEdgesTimeM w S_par (.branch A H V₀ S children)).time =
        ((6 + S.card) * A.card ^ 2 + 1) +
        (children.map fun ch => (computeEdgesTimeM w S ch).time).sum := by
      simp only [computeEdgesTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        computeEdgesListTimeM_time]
    have hlen_branch : ((ShortcutPlan.branch A H V₀ S children).computeEdges w).length ≤
        A.card ^ 2 + (children.map fun ch => (ch.computeEdges w).length).sum := by
      rw [ShortcutPlan.computeEdges_branch, List.length_append, List.length_map,
        Finset.length_toList, List.length_flatMap]
      refine Nat.add_le_add_right ?_ _
      have hunion_sub : V₀ ∪ S ⊆ A := Finset.union_subset hV0sub hSsub
      calc (reachablePairs (V₀ ∪ S) S H).card
          ≤ (V₀ ∪ S).card * S.card := card_reachablePairs_le (V₀ ∪ S) S H
        _ ≤ A.card * A.card :=
            Nat.mul_le_mul (Finset.card_le_card hunion_sub) (Finset.card_le_card hSsub)
        _ = A.card ^ 2 := (sq _).symm
    have hch_rec : ∀ ch ∈ children,
        (ch.computeEdges w).length ≤ (computeEdgesTimeM w S ch).time ∧
        (computeEdgesTimeM w S ch).time ≤ 10 * ch.activeVerts.card ^ 3 := fun ch hmem =>
      computeEdgesTimeM_time_and_length w (hch ch hmem).1 (hnc ch hmem).2 S
        (Or.inl (hnc ch hmem).1)
    have hchild_len : (children.map fun ch => (ch.computeEdges w).length).sum ≤
        (children.map fun ch => (computeEdgesTimeM w S ch).time).sum :=
      list_map_sum_le children _ _ fun ch hmem => (hch_rec ch hmem).1
    have h15_child : ∀ ch ∈ children,
        15 * (computeEdgesTimeM w S ch).time ≤ 80 * A.card ^ 2 * (ch.activeVerts \ S).card := by
      intro ch hmem
      have hch_info := hch ch hmem
      have hch_ih := (hch_rec ch hmem).2
      have h32 : 3 * ch.activeVerts.card ≤ 2 * A.card := hch_info.2.1
      have hsq : 9 * ch.activeVerts.card ^ 2 ≤ 4 * A.card ^ 2 := by
        have := Nat.mul_le_mul h32 h32
        nlinarith
      cases ch with
      | leaf Ac Hc Vc =>
        simp only [computeEdgesTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
          ShortcutPlan.activeVerts_leaf] at hsq ⊢
        calc 15 * (3 * (Ac \ S).card * Ac.card ^ 2)
            = 5 * (Ac \ S).card * (9 * Ac.card ^ 2) := by ring
          _ ≤ 5 * (Ac \ S).card * (4 * A.card ^ 2) := Nat.mul_le_mul_left _ hsq
          _ = 20 * A.card ^ 2 * (Ac \ S).card := by ring
          _ ≤ 80 * A.card ^ 2 * (Ac \ S).card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      | branch Ac Hc Vc Sc chs =>
        have hch_big : 6 * (p + 1) < Ac.card :=
          (ShortcutPlan.valid_branch_iff ..).mp hch_info.1 |>.1
        have hS_sub_Ac : S ⊆ Ac := by simpa using hch_info.2.2.2.1
        have hAc_split : (Ac \ S).card + S.card = Ac.card :=
          Finset.card_sdiff_add_card_eq_card hS_sub_Ac
        have h56 : 5 * Ac.card ≤ 6 * (Ac \ S).card := by omega
        simp only [ShortcutPlan.activeVerts_branch] at hsq hch_ih ⊢
        have h45 : 45 * Ac.card ^ 3 ≤ 24 * A.card ^ 2 * (Ac \ S).card := by
          calc 45 * Ac.card ^ 3
              = (9 * Ac.card ^ 2) * (5 * Ac.card) := by ring
            _ ≤ (4 * A.card ^ 2) * (6 * (Ac \ S).card) := Nat.mul_le_mul hsq h56
            _ = 24 * A.card ^ 2 * (Ac \ S).card := by ring
        have h15_cube : 15 * Ac.card ^ 3 ≤ 8 * A.card ^ 2 * (Ac \ S).card := by
          have h3eq : 24 * A.card ^ 2 * (Ac \ S).card = 3 * (8 * A.card ^ 2 * (Ac \ S).card) := by
            ring
          omega
        calc 15 * (computeEdgesTimeM w S (.branch Ac Hc Vc Sc chs)).time
            ≤ 15 * (10 * Ac.card ^ 3) := Nat.mul_le_mul_left 15 hch_ih
          _ = 10 * (15 * Ac.card ^ 3) := by ring
          _ ≤ 10 * (8 * A.card ^ 2 * (Ac \ S).card) := Nat.mul_le_mul_left 10 h15_cube
          _ = 80 * A.card ^ 2 * (Ac \ S).card := by ring
    have h15_sum : 15 * (children.map fun ch => (computeEdgesTimeM w S ch).time).sum ≤
        80 * A.card ^ 2 * (children.map fun ch => (ch.activeVerts \ S).card).sum := by
      rw [mul_list_map_sum, mul_list_map_sum]
      exact list_map_sum_le children _ _ h15_child
    have hroot : (6 + S.card) * A.card ^ 2 + 1 ≤ 2 * A.card ^ 3 := by
      have hA7 : 7 ≤ A.card := by omega
      have hSA : S.card ≤ A.card := by omega
      nlinarith
    have h15_tot : 15 * (computeEdgesTimeM w S_par (.branch A H V₀ S children)).time ≤
        150 * A.card ^ 3 := by
      rw [htime, mul_add]
      have h80 : 80 * A.card ^ 2 * (children.map fun ch => (ch.activeVerts \ S).card).sum ≤
          80 * A.card ^ 3 := by
        calc 80 * A.card ^ 2 * (children.map fun ch => (ch.activeVerts \ S).card).sum
            ≤ 80 * A.card ^ 2 * A.card := Nat.mul_le_mul_left _ hsum_diff
          _ = 80 * A.card ^ 3 := by ring
      omega
    rw [ShortcutPlan.activeVerts_branch]
    refine ⟨?_, by omega⟩
    rw [htime]
    have hA2_le : A.card ^ 2 ≤ (6 + S.card) * A.card ^ 2 + 1 := by nlinarith
    omega

/-- `TimeM ℕ`-instrumented Stage 1 (**Algorithm 2**, `ConstructGraph`): executes
`computeEdgesTimeM`, initializes `G'` in `|V|²` steps, and scans all returned shortcut triples to
build `(G', w')`. -/
noncomputable def constructGraphTimeM [Fintype V] (G : SimpleGraph V) {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) (V₀ : Finset V) (w : Sym2 V → ℝ) :
    TimeM ℕ (SimpleGraph V × (Sym2 V → ℝ)) :=
  let plan := buildShortcutPlan Finset.univ G D V₀
  do
    let R ← computeEdgesTimeM w ∅ plan
    TimeM.tick ((Fintype.card V) ^ 2 + R.length)
    pure (plan.graphTopology, plan.constructGraphWeight w)

/-- Functional correctness of `constructGraphTimeM`. -/
theorem constructGraphTimeM_ret [Fintype V] (G : SimpleGraph V) {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) (V₀ : Finset V) (w : Sym2 V → ℝ) :
    let plan := buildShortcutPlan Finset.univ G D V₀
    (constructGraphTimeM G D V₀ w).ret = (plan.graphTopology, plan.constructGraphWeight w) := by
  simp [constructGraphTimeM]

/-- Cubic upper bound for Stage 1 (`ConstructGraph`): at most `21 * |V|³` operations for all
`V`, `p`, `V₀`, and `w`. -/
theorem constructGraph_time_complexity_cubic [Fintype V] (G : SimpleGraph V) {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) (V₀ : Finset V) (w : Sym2 V → ℝ) :
    (constructGraphTimeM G D V₀ w).time ≤ 21 * (Fintype.card V) ^ 3 := by
  set plan := buildShortcutPlan Finset.univ G D V₀
  have hval : plan.Valid p := buildShortcutPlan_valid Finset.univ G D V₀
    (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (Finset.subset_univ V₀)
  have hnc : plan.NonemptyComponents := buildShortcutPlan_nonemptyComponents Finset.univ G D V₀
  have hrootA : plan.activeVerts = Finset.univ := (buildShortcutPlan_roots Finset.univ G D V₀).1
  have hne : (plan.activeVerts \ ∅).Nonempty ∨ plan.activeVerts = ∅ := by
    rw [Finset.sdiff_empty]
    exact plan.activeVerts.eq_empty_or_nonempty.symm
  have hce := computeEdgesTimeM_time_and_length w hval hnc ∅ hne
  have hret := computeEdgesTimeM_ret w ∅ plan
  simp only [constructGraphTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  change (computeEdgesTimeM w ∅ plan).time +
      ((Fintype.card V) ^ 2 + (computeEdgesTimeM w ∅ plan).ret.length) ≤ 21 * (Fintype.card V) ^ 3
  rw [hret]
  have hcard : plan.activeVerts.card = Fintype.card V := by simp [hrootA]
  rw [hcard] at hce
  have hsq_le : (Fintype.card V) ^ 2 ≤ (Fintype.card V) ^ 3 := by
    cases h : Fintype.card V with
    | zero => simp
    | succ k => nlinarith
  omega

/-- **Lemma 6** (`lemma:construct-intermediate-graph-compleixy`): Algorithm 2 (`ConstructGraph`)
runs in `O(|V|³ log |V|)` time (with explicit constant `42`, and in fact `≤ 21 * |V|³`). -/
theorem constructGraph_time_complexity [Fintype V] (G : SimpleGraph V) {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) (V₀ : Finset V) (w : Sym2 V → ℝ)
    (hn : 2 ≤ Fintype.card V) :
    ((constructGraphTimeM G D V₀ w).time : ℝ) ≤
      42 * (Fintype.card V : ℝ) ^ 3 * Real.log (Fintype.card V : ℝ) := by
  have hcub : ((constructGraphTimeM G D V₀ w).time : ℝ) ≤ 21 * (Fintype.card V : ℝ) ^ 3 := by
    exact_mod_cast constructGraph_time_complexity_cubic G D V₀ w
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log (Fintype.card V : ℝ) := by
    have h1 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h2 : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith
  have hn3 : 0 ≤ (Fintype.card V : ℝ) ^ 3 := by positivity
  nlinarith

/-- `TimeM ℕ`-instrumented Stage 3 dynamic program from `main.tex:882`: computes the exact `k`-hop
shortest-distance table `V → V → WithTop ℝ` on `(G', w')` in `|V|² + k * |V|³` operations. -/
noncomputable def hopDistDPTimeM [Fintype V] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (w' : Sym2 V → ℝ) : ℕ → TimeM ℕ (V → V → WithTop ℝ)
  | 0 => do
      TimeM.tick ((Fintype.card V) ^ 2)
      pure (fun u v => if u = v then ((0 : ℝ) : WithTop ℝ) else ⊤)
  | k + 1 => do
      let prev ← hopDistDPTimeM G' w' k
      TimeM.tick ((Fintype.card V) ^ 3)
      pure (fun u v =>
        min (prev u v)
          (Finset.univ.inf fun z : V =>
            if G'.Adj z v then prev u z + (w' s(z, v) : WithTop ℝ) else ⊤))

/-- Functional correctness of `hopDistDPTimeM`: it returns exactly `hopDist G' w' k`. -/
theorem hopDistDPTimeM_ret [Fintype V] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (w' : Sym2 V → ℝ) : ∀ k : ℕ, (hopDistDPTimeM G' w' k).ret = hopDist G' w' k
  | 0 => by
    funext u v
    simp [hopDistDPTimeM, hopDist_zero]
  | k + 1 => by
    funext u v
    simp only [hopDistDPTimeM, TimeM.ret_bind, TimeM.ret_pure,
      hopDistDPTimeM_ret G' w' k]
    rw [hopDist_succ]

/-- Exact operation count of `hopDistDPTimeM`: `|V|² + k * |V|³`. -/
theorem hopDistDPTimeM_time [Fintype V] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (w' : Sym2 V → ℝ) :
    ∀ k : ℕ, (hopDistDPTimeM G' w' k).time = (Fintype.card V) ^ 2 + k * (Fintype.card V) ^ 3
  | 0 => by simp [hopDistDPTimeM]
  | k + 1 => by
    simp only [hopDistDPTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      hopDistDPTimeM_time G' w' k]
    ring

/-- Complete `TimeM ℕ`-instrumented implementation of Algorithm 3 (`alg:apsd-low-tree-width-main`)
given the sampled Stage-2 edge noise vector `η : E(G') → ℝ`:
1. Stage 1 (`constructGraphTimeM`): build `(G', w')`,
2. Stage 2 (loop over `E(G')`): add `η e` to `w' e` in `|E(G')|` steps,
3. Stage 3 (`hopDistDPTimeM`): compute exact `hopBudget |V|`-hop APSD on `(G', w' + η)`. -/
noncomputable def apsdTimeM [Fintype V] (G : SimpleGraph V) {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) (w : Sym2 V → ℝ)
    (η : graphEdgeFinset (buildShortcutPlan Finset.univ G D ∅).graphTopology → ℝ) :
    TimeM ℕ (V → V → WithTop ℝ) := by
  classical
  let plan := buildShortcutPlan Finset.univ G D ∅
  exact do
    let res₁ ← constructGraphTimeM G D ∅ w
    TimeM.tick (graphEdgeFinset plan.graphTopology).card
    let w_noisy : Sym2 V → ℝ :=
      extendEdgeWeight plan.graphTopology fun e => res₁.2 e.1 + η e
    hopDistDPTimeM plan.graphTopology w_noisy (hopBudget (Fintype.card V))

/-- Functional correctness of `apsdTimeM`: it returns the exact `hopBudget |V|`-hop shortest
distances on `(G', w' + η)`. -/
theorem apsdTimeM_ret [Fintype V] (G : SimpleGraph V) {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) (w : Sym2 V → ℝ)
    (η : graphEdgeFinset (buildShortcutPlan Finset.univ G D ∅).graphTopology → ℝ) :
    let plan := buildShortcutPlan Finset.univ G D ∅
    (apsdTimeM G D w η).ret =
      hopDist plan.graphTopology
        (extendEdgeWeight plan.graphTopology fun e => plan.constructGraphWeight w e.1 + η e)
        (hopBudget (Fintype.card V)) := by
  classical
  dsimp only
  simp only [apsdTimeM, TimeM.ret_bind, hopDistDPTimeM_ret]
  have hret := constructGraphTimeM_ret G D ∅ w
  dsimp only at hret
  rw [hret]

/-- **Theorem 2** (`theorem:complexity`): The complete three-stage Algorithm 3 (`apsdTimeM`) runs
in `O(|V|³ log |V|)` time (explicitly at most `54 * |V|³ * log |V|` operations for `|V| ≥ 2`). -/
theorem apsd_time_complexity [Fintype V] (G : SimpleGraph V) {p : ℕ}
    (D : TreeDecompOn G Finset.univ p) (w : Sym2 V → ℝ)
    (η : graphEdgeFinset (buildShortcutPlan Finset.univ G D ∅).graphTopology → ℝ)
    (hn : 2 ≤ Fintype.card V) :
    ((apsdTimeM G D w η).time : ℝ) ≤
      54 * (Fintype.card V : ℝ) ^ 3 * Real.log (Fintype.card V : ℝ) := by
  classical
  have htime : (apsdTimeM G D w η).time =
      (constructGraphTimeM G D ∅ w).time +
        (graphEdgeFinset (buildShortcutPlan Finset.univ G D ∅).graphTopology).card +
        ((Fintype.card V) ^ 2 + hopBudget (Fintype.card V) * (Fintype.card V) ^ 3) := by
    simp only [apsdTimeM, TimeM.time_bind, TimeM.time_tick, hopDistDPTimeM_time]
    ring
  have h1 := constructGraph_time_complexity_cubic G D ∅ w
  have h2 : (graphEdgeFinset (buildShortcutPlan Finset.univ G D ∅).graphTopology).card ≤
      (Fintype.card V) ^ 2 := by
    rw [graphEdgeFinset_eq_edgeFinset]
    exact edgeFinset_card_le_sq (buildShortcutPlan Finset.univ G D ∅).graphTopology
  have hsq_le : (Fintype.card V) ^ 2 ≤ (Fintype.card V) ^ 3 := by
    have : 1 ≤ Fintype.card V := by omega
    nlinarith
  have hnat : (apsdTimeM G D w η).time ≤
      23 * (Fintype.card V) ^ 3 + hopBudget (Fintype.card V) * (Fintype.card V) ^ 3 := by
    omega
  have hreal : ((apsdTimeM G D w η).time : ℝ) ≤
      23 * (Fintype.card V : ℝ) ^ 3 +
        (hopBudget (Fintype.card V) : ℝ) * (Fintype.card V : ℝ) ^ 3 := by
    exact_mod_cast hnat
  have hL : (hopBudget (Fintype.card V) : ℝ) ≤ 8 * Real.log (Fintype.card V : ℝ) :=
    hopBudget_le_eight_mul_log hn
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log (Fintype.card V : ℝ) := by
    have h1' : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h2' : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith
  have hn3 : 0 ≤ (Fintype.card V : ℝ) ^ 3 := by positivity
  have hLmul : (hopBudget (Fintype.card V) : ℝ) * (Fintype.card V : ℝ) ^ 3 ≤
      8 * Real.log (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hL hn3
  nlinarith

end TimeComplexity

end Papers.arxiv_2306_05916
