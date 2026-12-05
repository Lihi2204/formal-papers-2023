/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Wei Jiang, Themistoklis
   Charalambous, Karl H. Johansson, "Distributed Optimization via Gradient Descent with
   Event-Triggered Zooming over Quantized Communication", arXiv:2309.04588 (v1),
   https://arxiv.org/abs/2309.04588. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.QuadraticLyapunov
public import Papers.arxiv_2309_04588.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standing Assumptions, Cost Aggregation, and FiTQuAC/GraDeZoQuC Well-Posedness

This module establishes the foundational consequences of Assumptions 1--3, the transition
probabilities and finite-time convergence of Algorithm 2 (FiTQuAC), the global well-posedness and
synchronization invariants of Algorithm 1 (GraDeZoQuC), and the step-size / contraction parameter
properties for `arXiv:2309.04588v1` inside `namespace Papers.arxiv_2309_04588`.

## Main declarations

- **Network digraphs and FiTQuAC transition probabilities**:
  `isLooplessStronglyConnectedNetwork_diag_isNetworkDigraph`,
  `exists_isLooplessStronglyConnectedNetwork_of_stronglyConnected`,
  `closedOutNeighbors_sup_diagDigraph`, `fitquacTransitionProb_sup_diagDigraph`,
  `fitquacTransitionProb_nonneg`, `sum_fitquacTransitionProb_eq_one`,
  `isNetworkDigraph_directedThreeCycle`.
- **Objective convexity, smoothness, and unique Problem P1 minimizer**:
  `nodeMean_add`, `nodeMean_sub`, `nodeMean_smul`, `globalConvexConst_pos`,
  `globalSmoothConst_pos`, `globalConvexConst_le_globalSmoothConst`, `avgCost_strongConvexOn`,
  `avgCost_hasLipschitzGrad`, `globalCost_strongConvexOn`, `globalCost_hasLipschitzGrad`,
  `existsUnique_problemP1_minimizer`.
- **FiTQuAC accuracy and GraDeZoQuC synchronization / existence**:
  `isFtqacConsensusOutput_consensus_and_accuracy`, `exists_ftqacConsensusOutput`,
  `step3_cond_equiv_per_node`, `graDeZoQuCRun_invariant`, `graDeZoQuCRun_termination_voting`,
  `exists_graDeZoQuCRun`.
- **Step-size intervals and contraction parameters**:
  `repairedTheta`, `repairedDeltaUpperBound`, `IsRepairedValidStepSize`,
  `alphaInterval_nonempty_iff`, `deltaUpperBound_pos`, `theta_pos_and_lt_one`,
  `repairedTheta_pos_and_lt_one`.

## Source correspondence

Corresponds to `arXiv:2309.04588v1`:
- Section II and Algorithm 2 (Initialization Step 1):
  `exists_isLooplessStronglyConnectedNetwork_of_stronglyConnected`,
  `fitquacTransitionProb_nonneg`, `sum_fitquacTransitionProb_eq_one`.
- Sections III–IV (Problem P1 Eq. (2a) and Assumptions 1–3, Eqs. (3)–(4)):
  `avgCost_strongConvexOn`, `avgCost_hasLipschitzGrad`, `globalCost_strongConvexOn`,
  `globalCost_hasLipschitzGrad`, `existsUnique_problemP1_minimizer`.
- Section IV (Algorithms 1–2, Theorem 1, and Eq. (8a)):
  `isFtqacConsensusOutput_consensus_and_accuracy`, `exists_ftqacConsensusOutput`,
  `graDeZoQuCRun_invariant`, `exists_graDeZoQuCRun`, `alphaInterval_nonempty_iff`,
  `theta_pos_and_lt_one`, `repairedTheta_pos_and_lt_one`. See `README.md#formalization-notes`
  for formalization notes.
-/

public section

namespace Papers.arxiv_2309_04588

/-! ### Network Digraphs and FiTQuAC Transition Probabilities -/

section NetworkProperties

/-- A loopless strongly connected network induces a reflexive network digraph on
`G₀ ⊔ Digraph.diagDigraph V`. -/
theorem isLooplessStronglyConnectedNetwork_diag_isNetworkDigraph
    {V : Type*} [Fintype V] {G₀ : Digraph V} {D : ℕ}
    (h : IsLooplessStronglyConnectedNetwork G₀ D) :
    IsNetworkDigraph (G₀ ⊔ Digraph.diagDigraph V) D := by
  rw [isLooplessStronglyConnectedNetwork_def] at h
  rw [isNetworkDigraph_iff]
  exact ⟨h.1, h.2.2.2⟩

/-- Any finite loopless strongly connected digraph with `|V| ≥ 2` satisfies
`IsLooplessStronglyConnectedNetwork` with diameter bound `max 1 (Fintype.card V - 1)`. -/
theorem exists_isLooplessStronglyConnectedNetwork_of_stronglyConnected
    {V : Type*} [Fintype V] (G₀ : Digraph V) (hn : 2 ≤ Fintype.card V)
    (hloop : G₀.IsLoopless) (hconn : ∀ u v : V, Relation.ReflTransGen G₀.Adj u v) :
    IsLooplessStronglyConnectedNetwork G₀ (max 1 (Fintype.card V - 1)) := by
  rw [isLooplessStronglyConnectedNetwork_def]
  refine ⟨hn, hloop, hconn, ?_⟩
  have hrefl : ∀ i : V, (G₀ ⊔ Digraph.diagDigraph V).Adj i i :=
    fun i ↦ Or.inr (Digraph.diagDigraph_adj.2 rfl)
  have hconnG : ∀ u v : V, Relation.ReflTransGen (G₀ ⊔ Digraph.diagDigraph V).Adj u v := by
    intro u v
    induction hconn u v with
    | refl => exact .refl
    | tail _ hab ih => exact ih.tail (Or.inl hab)
  exact Digraph.exists_isStronglyConnectedWithin_of_stronglyConnected hrefl hconnG

/-- Adding self-loops does not change `closedOutNeighbors`. -/
theorem closedOutNeighbors_sup_diagDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ : Digraph V) [DecidableRel G₀.Adj] [DecidableRel (G₀ ⊔ Digraph.diagDigraph V).Adj]
    (i : V) :
    (G₀ ⊔ Digraph.diagDigraph V).closedOutNeighbors i = G₀.closedOutNeighbors i := by
  ext l
  simp only [Digraph.mem_closedOutNeighbors_iff]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (Digraph.diagDigraph_adj.1 h).symm
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h)

/-- Transition probabilities `b_{li}` coincide on `G₀` and `G₀ ⊔ Digraph.diagDigraph V`. -/
theorem fitquacTransitionProb_sup_diagDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ : Digraph V) [DecidableRel G₀.Adj] [DecidableRel (G₀ ⊔ Digraph.diagDigraph V).Adj]
    (i l : V) :
    fitquacTransitionProb (G₀ ⊔ Digraph.diagDigraph V) i l = fitquacTransitionProb G₀ i l := by
  have hmem : (l = i ∨ (G₀ ⊔ Digraph.diagDigraph V).Adj i l) ↔ (l = i ∨ G₀.Adj i l) := by
    rw [← Digraph.mem_closedOutNeighbors_iff, ← Digraph.mem_closedOutNeighbors_iff,
      closedOutNeighbors_sup_diagDigraph]
  by_cases hl : l = i ∨ G₀.Adj i l
  · have hl' : l = i ∨ (G₀ ⊔ Digraph.diagDigraph V).Adj i l := hmem.2 hl
    rw [fitquacTransitionProb_of_mem _ hl', fitquacTransitionProb_of_mem _ hl,
      closedOutNeighbors_sup_diagDigraph]
  · have hl' : ¬ (l = i ∨ (G₀ ⊔ Digraph.diagDigraph V).Adj i l) := fun h ↦ hl (hmem.1 h)
    rw [fitquacTransitionProb_of_not_mem _ hl', fitquacTransitionProb_of_not_mem _ hl]

/-- FiTQuAC transition probabilities `fitquacTransitionProb G i l` are always nonnegative. -/
theorem fitquacTransitionProb_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (i l : V) :
    0 ≤ fitquacTransitionProb G i l := by
  rw [fitquacTransitionProb_def]
  split_ifs <;> positivity

/-- On closed out-neighbors `l = i ∨ G.Adj i l`, `fitquacTransitionProb G i l` equals
`1 / (1 + d_i^+)` where `d_i^+ = G.loopless.outDegree i`. -/
theorem fitquacTransitionProb_eq_div_add_one_loopless_outDegree
    {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {i l : V} (hl : l = i ∨ G.Adj i l) :
    fitquacTransitionProb G i l = (1 : ℝ) / (1 + (G.loopless.outDegree i : ℝ)) := by
  rw [fitquacTransitionProb_of_mem G hl, G.card_closedOutNeighbors_eq_add_one_loopless_outDegree]
  norm_cast

/-- Each node's FiTQuAC transition weights `fitquacTransitionProb G i l` sum to `1` over
`l : V` (column stochasticity across closed out-neighbors). -/
theorem sum_fitquacTransitionProb_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (i : V) :
    ∑ l : V, fitquacTransitionProb G i l = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (G.closedOutNeighbors i))]
  · rw [Finset.sum_congr rfl fun l hl ↦ fitquacTransitionProb_of_mem G
        ((G.mem_closedOutNeighbors_iff i l).1 hl), Finset.sum_const, nsmul_eq_mul]
    have hcard : ((G.closedOutNeighbors i).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_pos.2 (G.closedOutNeighbors_nonempty i)).ne'
    field_simp [hcard]
  · intro l _ hl
    exact fitquacTransitionProb_of_not_mem G (mt (G.mem_closedOutNeighbors_iff i l).2 hl)

/-- The asymmetric directed `3`-cycle `Digraph.directedThreeCycle` satisfies `IsNetworkDigraph`
with diameter bound `D = 2`. -/
theorem isNetworkDigraph_directedThreeCycle :
    IsNetworkDigraph Digraph.directedThreeCycle 2 := by
  rw [isNetworkDigraph_iff]
  exact ⟨by simp, Digraph.isStronglyConnectedWithin_directedThreeCycle⟩

end NetworkProperties

/-! ### Cost Aggregation, Smoothness, Strong Convexity, and Minimizers -/

section CostProperties

private lemma sum_euclideanSpace_apply {V ι : Type*} (s : Finset V)
    (f : V → EuclideanSpace ℝ ι) (r : ι) :
    (∑ i ∈ s, f i) r = ∑ i ∈ s, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, PiLp.add_apply, ih]

/-- Linearity of `nodeMean` under vector addition. -/
theorem nodeMean_add {V ι : Type*} [Fintype V]
    (x y : V → EuclideanSpace ℝ ι) :
    nodeMean (fun i ↦ x i + y i) = nodeMean x + nodeMean y := by
  simp only [nodeMean_def, Finset.sum_add_distrib, smul_add]

/-- Linearity of `nodeMean` under vector subtraction. -/
theorem nodeMean_sub {V ι : Type*} [Fintype V]
    (x y : V → EuclideanSpace ℝ ι) :
    nodeMean (fun i ↦ x i - y i) = nodeMean x - nodeMean y := by
  simp only [nodeMean_def, Finset.sum_sub_distrib, smul_sub]

/-- Linearity of `nodeMean` under scalar multiplication. -/
theorem nodeMean_smul {V ι : Type*} [Fintype V]
    (c : ℝ) (x : V → EuclideanSpace ℝ ι) :
    nodeMean (fun i ↦ c • x i) = c • nodeMean x := by
  rw [nodeMean_def, nodeMean_def, ← Finset.smul_sum, smul_comm]

/-- Under `HasSmoothStronglyConvexCosts f g μ L`, `globalConvexConst μ > 0`. -/
theorem globalConvexConst_pos {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L) :
    0 < globalConvexConst μ := by
  rw [hasSmoothStronglyConvexCosts_iff] at hf
  rw [globalConvexConst_def]
  exact Optimization.pos_inf'_of_forall_pos fun i ↦ (hf.2 i).1

/-- Under `HasSmoothStronglyConvexCosts f g μ L`, `globalSmoothConst L > 0`. -/
theorem globalSmoothConst_pos {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L) :
    0 < globalSmoothConst L := by
  rw [hasSmoothStronglyConvexCosts_iff] at hf
  rw [globalSmoothConst_def]
  have i₀ := Classical.arbitrary V
  exact lt_of_lt_of_le (hf.1 i₀).1 (Finset.le_sup' L (Finset.mem_univ i₀))

/-- On any nonempty ambient dimension (`[Nonempty ι]`) and nonempty network (`[Nonempty V]`),
`HasSmoothStronglyConvexCosts f g μ L` implies `globalConvexConst μ ≤ globalSmoothConst L`. -/
theorem globalConvexConst_le_globalSmoothConst {V ι : Type*} [Fintype V] [Nonempty V]
    [Fintype ι] [Nonempty ι] {f : V → EuclideanSpace ℝ ι → ℝ}
    {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {μ L : V → ℝ}
    (hf : HasSmoothStronglyConvexCosts f g μ L) :
    globalConvexConst μ ≤ globalSmoothConst L := by
  rw [hasSmoothStronglyConvexCosts_iff] at hf
  rw [globalConvexConst_def, globalSmoothConst_def]
  have i₀ := Classical.arbitrary V
  have hle : μ i₀ ≤ L i₀ := (hf.2 i₀).2.le_of_hasLipschitzGrad (hf.1 i₀).2
  exact (Finset.inf'_le μ (Finset.mem_univ i₀)).trans
    (hle.trans (Finset.le_sup' L (Finset.mem_univ i₀)))

/-- Under `HasSmoothStronglyConvexCosts f g μ L`, the empirical average cost `avgCost f` is
`globalConvexConst μ`-strongly convex on `Set.univ`. -/
theorem avgCost_strongConvexOn {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L) :
    StrongConvexOn Set.univ (globalConvexConst μ) (avgCost f) := by
  rw [hasSmoothStronglyConvexCosts_iff] at hf
  rw [globalConvexConst_def]
  have havg := Optimization.strongConvexOn_finset_avg fun i ↦ (hf.2 i).2
  simpa only [← avgCost_def] using havg

/-- Under `HasSmoothStronglyConvexCosts f g μ L`, the empirical average cost `avgCost f` has
`globalSmoothConst L`-Lipschitz gradient `avgGrad g`. -/
theorem avgCost_hasLipschitzGrad {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L) :
    TauCeti.HasLipschitzGrad (globalSmoothConst L) (avgCost f) (avgGrad g) := by
  rw [hasSmoothStronglyConvexCosts_iff] at hf
  have havg0 := Optimization.hasLipschitzGrad_finset_avg fun i ↦ (hf.1 i).2
  have havg :
      TauCeti.HasLipschitzGrad (((1 : ℝ) / Fintype.card V) * ∑ i : V, L i)
        (avgCost f) (avgGrad g) := by
    simpa only [← avgCost_def, ← avgGrad_def] using havg0
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hsum_le : ∑ i : V, L i ≤ (Fintype.card V : ℝ) * globalSmoothConst L := by
    rw [globalSmoothConst_def]
    calc ∑ i : V, L i
        ≤ ∑ _i : V, Finset.univ.sup' Finset.univ_nonempty L :=
          Finset.sum_le_sum fun i _ ↦ Finset.le_sup' L (Finset.mem_univ i)
      _ = (Fintype.card V : ℝ) * Finset.univ.sup' Finset.univ_nonempty L := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hle : ((1 : ℝ) / Fintype.card V) * ∑ i : V, L i ≤ globalSmoothConst L := by
    calc ((1 : ℝ) / Fintype.card V) * ∑ i : V, L i
        ≤ ((1 : ℝ) / Fintype.card V) * ((Fintype.card V : ℝ) * globalSmoothConst L) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = globalSmoothConst L := by field_simp [hn.ne']
  exact havg.mono hle

/-- Under `HasSmoothStronglyConvexCosts f g μ L`, `globalCost f` is
`(n * globalConvexConst μ)`-strongly convex on `Set.univ`. -/
theorem globalCost_strongConvexOn {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L) :
    StrongConvexOn Set.univ ((Fintype.card V : ℝ) * globalConvexConst μ) (globalCost f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have havg := (avgCost_strongConvexOn hf).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left havg hn
  calc globalCost f (a • x + b • y)
      = (Fintype.card V : ℝ) * avgCost f (a • x + b • y) :=
        globalCost_eq_card_mul_avgCost f (a • x + b • y)
    _ ≤ (Fintype.card V : ℝ) *
          (a • avgCost f x + b • avgCost f y - a * b * (globalConvexConst μ / 2 * ‖x - y‖ ^ 2)) :=
        hmul
    _ = a • globalCost f x + b • globalCost f y -
          a * b * ((Fintype.card V : ℝ) * globalConvexConst μ / 2 * ‖x - y‖ ^ 2) := by
        simp only [smul_eq_mul, globalCost_eq_card_mul_avgCost]
        ring

/-- Under `HasSmoothStronglyConvexCosts f g μ L`, `globalCost f` has
`(n * globalSmoothConst L)`-Lipschitz gradient `x ↦ ∑ i, g i x` (reflecting the `n`-fold sum
scaling relative to `avgCost`). -/
theorem globalCost_hasLipschitzGrad {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L) :
    TauCeti.HasLipschitzGrad ((Fintype.card V : ℝ) * globalSmoothConst L)
      (globalCost f) (fun x ↦ ∑ i : V, g i x) := by
  have hLpos : 0 < globalSmoothConst L := globalSmoothConst_pos hf
  rw [hasSmoothStronglyConvexCosts_iff] at hf
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum0 : HasFDerivAt (∑ i : V, f i) (∑ i : V, innerSL ℝ (g i x)) x :=
      HasFDerivAt.sum fun i _ ↦ (hf.1 i).2.hasFDerivAt x
    have hsum : HasFDerivAt (globalCost f) (∑ i : V, innerSL ℝ (g i x)) x :=
      hsum0.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by rw [globalCost_def, Finset.sum_apply])
    refine hsum.congr_fderiv ?_
    ext v
    simp [map_sum]
  · calc ‖(∑ i : V, g i x) - ∑ i : V, g i y‖
        = ‖∑ i : V, (g i x - g i y)‖ := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i : V, ‖g i x - g i y‖ := norm_sum_le _ _
      _ ≤ ∑ i : V, L i * ‖x - y‖ :=
          Finset.sum_le_sum fun i _ ↦ (hf.1 i).2.lipschitz x y
      _ ≤ ∑ _i : V, globalSmoothConst L * ‖x - y‖ := by
          rw [globalSmoothConst_def]
          exact Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' L (Finset.mem_univ i)) (norm_nonneg _)
      _ = ((Fintype.card V : ℝ) * globalSmoothConst L) * ‖x - y‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Under `HasSmoothStronglyConvexCosts f g μ L`, `globalCost f` (equivalently `avgCost f`) admits
a unique global minimizer `xStar : EuclideanSpace ℝ ι`, which defines the unique
`IsProblemP1Minimizer` and satisfies `avgGrad g xStar = 0`. -/
theorem existsUnique_problemP1_minimizer {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} (hf : HasSmoothStronglyConvexCosts f g μ L) :
    ∃! xStar : EuclideanSpace ℝ ι,
      IsMinOn (globalCost f) Set.univ xStar ∧
        IsMinOn (avgCost f) Set.univ xStar ∧
        IsProblemP1Minimizer f (fun _ ↦ xStar) ∧
        avgGrad g xStar = 0 := by
  have hmin_equiv : ∀ x : EuclideanSpace ℝ ι,
      IsMinOn (globalCost f) Set.univ x ↔ IsMinOn (avgCost f) Set.univ x := by
    intro x
    have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
    simp only [isMinOn_univ_iff, globalCost_eq_card_mul_avgCost]
    exact ⟨fun h y ↦ le_of_mul_le_mul_left (h y) hn,
      fun h y ↦ mul_le_mul_of_nonneg_left (h y) hn.le⟩
  obtain ⟨xStar, hxStar, huniq⟩ :=
    PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn
      (globalConvexConst_pos hf) (avgCost_strongConvexOn hf)
  refine ⟨xStar, ⟨(hmin_equiv xStar).2 hxStar, hxStar, ?_, ?_⟩, fun y hy ↦ huniq y hy.2.1⟩
  · rw [isProblemP1Minimizer_def]
    exact ⟨fun _ _ ↦ rfl, fun _ ↦ (hmin_equiv xStar).2 hxStar⟩
  · exact (avgCost_hasLipschitzGrad hf).grad_eq_zero_of_isMin hxStar

end CostProperties

/-! ### FiTQuAC Consensus Accuracy and GraDeZoQuC Trajectory Existence -/

section AlgorithmWellPosedness

/-- Any valid FiTQuAC stopping output `xOut` on a strongly connected digraph `G` within `D`
satisfies exact inter-node consensus, equals `nodeMean xOut`, and lies within non-strict `2 √|ι| Δ`
(and strict `< 2 √|ι| Δ` when `[Nonempty ι]`) of `nodeMean zVec`. -/
theorem isFtqacConsensusOutput_consensus_and_accuracy
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {Δ : ℝ} (hΔ : 0 < Δ) {zVec xOut : V → EuclideanSpace ℝ ι}
    (hout : IsFtqacConsensusOutput G D Δ zVec xOut) :
    (∀ i j : V, xOut i = xOut j) ∧
      (∀ i : V, nodeMean xOut = xOut i) ∧
      (∀ i : V, ‖xOut i - nodeMean zVec‖ ≤ 2 * Real.sqrt (Fintype.card ι) * Δ) ∧
      (Nonempty ι → ∀ i : V, ‖xOut i - nodeMean zVec‖ < 2 * Real.sqrt (Fintype.card ι) * Δ) := by
  rw [isFtqacConsensusOutput_def] at hout
  rcases hout with ⟨R, dest, _, hstop, hxOut⟩
  set ρ : V → ι → ℤ := fun j r ↦ Int.floor (zVec j r / Δ)
  set s := Optimization.ftqacGraphRun G D ρ dest (R + 1)
  let i₀ := Classical.arbitrary V
  have hstop_spec := Optimization.ftqacGraphRun_stopping_consensus_and_accuracy
    G hG hΔ zVec dest R ⟨i₀, fun r ↦ by simpa [ρ, asymQuantCode_def] using hstop i₀ r⟩
  have hxEq : ∀ i : V, xOut i = WithLp.toLp 2 (fun r ↦ (s.lower i r : ℝ) * Δ) :=
    fun i ↦ by simpa [s, ρ, asymQuantCode_def] using hxOut i
  have hsame : ∀ i j : V, xOut i = xOut j := by
    intro i j
    rw [hxEq i, hxEq j]
    exact hstop_spec.1 i j
  have hmean : ∀ i : V, nodeMean xOut = xOut i := by
    intro i
    have hfun : xOut = fun _ : V ↦ xOut i := funext fun j ↦ hsame j i
    conv_lhs => rw [hfun, nodeMean_const]
  have hle : ∀ i : V, ‖xOut i - nodeMean zVec‖ ≤ 2 * Real.sqrt (Fintype.card ι) * Δ := by
    intro i
    rw [hxEq i, nodeMean_def]
    exact hstop_spec.2.2 i
  refine ⟨hsame, hmean, hle, fun _ i ↦ ?_⟩
  let qAvg : EuclideanSpace ℝ ι :=
    ((1 : ℝ) / Fintype.card V) • ∑ j : V, Optimization.midTreadQuantVec Δ (zVec j)
  let err : EuclideanSpace ℝ ι := qAvg - xOut i₀
  have herr_abs : ∀ r : ι, |err r| ≤ Δ := by
    intro r
    have hcoord :
        qAvg r = ((1 : ℝ) / Fintype.card V) * ∑ j : V, Optimization.midTreadQuant Δ (zVec j r) := by
      simp [qAvg, PiLp.smul_apply, smul_eq_mul, sum_euclideanSpace_apply,
        Optimization.midTreadQuantVec_apply]
    have hacc := hstop_spec.2.1 i₀ r
    have hx_coord : xOut i₀ r = (s.lower i₀ r : ℝ) * Δ := by
      rw [hxEq i₀]
    have hx_lp :
        (WithLp.toLp 2 (fun r' ↦ (s.lower i₀ r' : ℝ) * Δ)) r = xOut i₀ r := by
      rw [hx_coord]
    rw [show (WithLp.toLp 2 (fun r' ↦
      ((Optimization.ftqacGraphRun G D (fun j r'' ↦ Int.floor (zVec j r'' / Δ))
        dest (R + 1)).lower i₀ r' : ℝ) * Δ)) r = xOut i₀ r from hx_lp] at hacc
    have herr_eq : err r = qAvg r - xOut i₀ r := rfl
    rw [herr_eq, hcoord]
    exact abs_le.2 ⟨by linarith [hacc.1], hacc.2⟩
  have hx_repr : xOut i = qAvg - err := by
    rw [hsame i i₀]
    simp [err]
  simpa [nodeMean_def] using
    Optimization.norm_perturbed_finset_avg_midTreadQuantVec_sub_lt hΔ zVec (xOut i) err
      hx_repr herr_abs

/-- Existence of a valid finite-time FiTQuAC consensus output `xOut` for arbitrary real node
inputs `zVec` on any strongly connected digraph `G` with diameter bound `D`. -/
theorem exists_ftqacConsensusOutput
    {V ι : Type*} [Fintype V] [Nonempty V] [Finite ι] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    (Δ : ℝ) (zVec : V → EuclideanSpace ℝ ι) :
    ∃ xOut : V → EuclideanSpace ℝ ι, IsFtqacConsensusOutput G D Δ zVec xOut := by
  cases nonempty_fintype ι
  obtain ⟨R, dest, hdest, hstop⟩ :=
    Optimization.exists_ftqacGraphRun_stopping G hG (fun j r ↦ asymQuantCode Δ (zVec j r))
  refine ⟨fun i ↦ WithLp.toLp 2 (fun r ↦
    ((Optimization.ftqacGraphRun G D (fun j r ↦ asymQuantCode Δ (zVec j r)) dest (R + 1)).lower
      i r : ℝ) * Δ), ?_⟩
  rw [isFtqacConsensusOutput_def]
  exact ⟨R, dest, hdest, hstop, fun _ ↦ rfl⟩

/-- On consensus iterates (`∀ i j, stx i = stx j` and `∀ i j, xNext i = xNext j`), the
network-wide fixed-point condition `∀ j, xNext j = stx j` coincides with the single-node condition
`xNext i = stx i`. -/
theorem step3_cond_equiv_per_node {V α : Type*} {stx xNext : V → α}
    (hst : ∀ i j : V, stx i = stx j) (hnext : ∀ i j : V, xNext i = xNext j) (i : V) :
    (∀ j : V, xNext j = stx j) ↔ xNext i = stx i :=
  ⟨fun h ↦ h i, fun h j ↦ (hnext j i).trans (h.trans (hst i j))⟩

private def GraDeZoQuCValidState {V ι : Type*} (st : GraDeZoQuCState V ι) : Prop :=
  (∀ i : V, st.terminated i = true) ∨
    ((∀ i : V, st.terminated i = false) ∧ ∃ Δ : ℝ, (∀ i : V, st.delta i = Δ) ∧ 0 < Δ)

/-- Invariant preservation along any GraDeZoQuC trajectory: termination status and positive
quantization levels remain synchronized across all nodes, and every iterate `k ≥ 1` (as well as
`k = 0` under initial consensus) has `∀ i j, (tr k).x i = (tr k).x j` and `nodeMeanDev = 0`. -/
theorem graDeZoQuCRun_invariant
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {α εs : ℝ} {cr : ℕ} (hcr : 0 < cr)
    {f : V → EuclideanSpace ℝ ι → ℝ} {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x₀ : V → EuclideanSpace ℝ ι} {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    {tr : ℕ → GraDeZoQuCState V ι}
    (htr : IsGraDeZoQuCRun G D α εs cr f g x₀ Δ₀ tr) :
    ∀ k : ℕ,
      ((∀ i : V, (tr k).terminated i = true) ∨
        ((∀ i : V, (tr k).terminated i = false) ∧
          ∃ Δ : ℝ, (∀ i : V, (tr k).delta i = Δ) ∧ 0 < Δ)) ∧
      (1 ≤ k → ∀ i j : V, (tr k).x i = (tr k).x j) ∧
      (1 ≤ k → nodeMeanDev (tr k).x = 0) ∧
      ((∀ i j : V, x₀ i = x₀ j) →
        (∀ i j : V, (tr k).x i = (tr k).x j) ∧ nodeMeanDev (tr k).x = 0) := by
  rw [isGraDeZoQuCRun_def] at htr
  have hvalid : ∀ k : ℕ, GraDeZoQuCValidState (tr k) := by
    intro k
    induction k with
    | zero =>
      rw [htr.1]
      exact Or.inr ⟨fun i ↦ graDeZoQuCInit_terminated x₀ Δ₀ i, Δ₀,
        fun i ↦ graDeZoQuCInit_delta x₀ Δ₀ i, hΔ₀⟩
    | succ k _ =>
      have hkstep := htr.2 k
      rw [isGraDeZoQuCStep_def] at hkstep
      rcases hkstep with ⟨hterm, heq⟩ | ⟨_, Δ, hdelta, hΔpos, xNext, _, _, hstep3⟩
      · rw [heq]
        exact Or.inl hterm
      · rcases hstep3 with ⟨_, _, hflag, hupd⟩ | ⟨_, hnoop⟩
        · have i₀ := Classical.arbitrary V
          have hflag_const : ∀ i : V, (tr (k + 1)).flag i = (tr (k + 1)).flag i₀ := by
            intro i
            rw [hflag i, hflag i₀, G.iterate_maxFloodStep_eq_sup' hG,
              G.iterate_maxFloodStep_eq_sup' hG]
          by_cases hzero : (tr (k + 1)).flag i₀ = 0
          · refine Or.inl fun i ↦ ?_
            rcases (hupd i).2.2.2.2 with ⟨_, hti, _⟩ | ⟨hne, _⟩
            · exact hti
            · exact False.elim (hne ((hflag_const i).trans hzero))
          · refine Or.inr ⟨fun i ↦ ?_, Δ / (cr : ℝ), fun i ↦ ?_, div_pos hΔpos (Nat.cast_pos.2 hcr)⟩
            · rcases (hupd i).2.2.2.2 with ⟨heq, _⟩ | ⟨_, hti, _⟩
              · exact False.elim (hzero ((hflag_const i).symm.trans heq))
              · exact hti
            · rcases (hupd i).2.2.2.2 with ⟨heq, _⟩ | ⟨_, _, hdi⟩
              · exact False.elim (hzero ((hflag_const i).symm.trans heq))
              · rw [hdi, hdelta i]
        · exact Or.inr ⟨fun i ↦ (hnoop i).2.2.2.2.2.2.1, Δ,
            fun i ↦ (hnoop i).2.2.2.2.2.2.2.trans (hdelta i), hΔpos⟩
  have hcons : ∀ k : ℕ, 1 ≤ k → ∀ i j : V, (tr k).x i = (tr k).x j := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have hkstep := htr.2 k
      rw [isGraDeZoQuCStep_def] at hkstep
      rcases hkstep with ⟨hterm, heq⟩ | ⟨_, Δ, _, hΔpos, xNext, hout, hxNext, _⟩
      · have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · have h0 := hterm (Classical.arbitrary V)
            rw [htr.1, graDeZoQuCInit_terminated] at h0
            simp at h0
          · exact hkpos
        intro i j
        rw [heq]
        exact ih hk1 i j
      · have hsame := (isFtqacConsensusOutput_consensus_and_accuracy hG hΔpos hout).1
        intro i j
        rw [hxNext i, hxNext j]
        exact hsame i j
  intro k
  refine ⟨hvalid k, hcons k, fun hk ↦ ?_, fun hx0 ↦ ?_⟩
  · have hfun : (tr k).x = fun _ : V ↦ (tr k).x (Classical.arbitrary V) :=
      funext fun i ↦ hcons k hk i (Classical.arbitrary V)
    rw [hfun, nodeMeanDev_const]
  · have hsamek : ∀ i j : V, (tr k).x i = (tr k).x j := by
      rcases k with _ | k
      · rw [htr.1, graDeZoQuCInit_x]
        exact hx0
      · exact hcons (k + 1) (Nat.succ_pos k)
    refine ⟨hsamek, ?_⟩
    have hfun : (tr k).x = fun _ : V ↦ (tr k).x (Classical.arbitrary V) :=
      funext fun i ↦ hsamek i (Classical.arbitrary V)
    rw [hfun, nodeMeanDev_const]

/-- Whenever a GraDeZoQuC trajectory terminates at step `k` (via `flag_i = 0`), every node's
convergence-point cost change satisfies `|f i (tr k .xPrevConv i) - f i (tr (k+1) .x i)| ≤ εs`. -/
theorem graDeZoQuCRun_termination_voting
    {V ι : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    {α εs : ℝ} {cr : ℕ} {f : V → EuclideanSpace ℝ ι → ℝ}
    {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x₀ : V → EuclideanSpace ℝ ι} {Δ₀ : ℝ} {tr : ℕ → GraDeZoQuCState V ι}
    (htr : IsGraDeZoQuCRun G D α εs cr f g x₀ Δ₀ tr) (k : ℕ)
    (hact : ∀ i : V, (tr k).terminated i = false)
    (hterm : ∃ i₀ : V, (tr (k + 1)).terminated i₀ = true) :
    ∀ i : V, |f i ((tr k).xPrevConv i) - f i ((tr (k + 1)).x i)| ≤ εs := by
  rw [isGraDeZoQuCRun_def] at htr
  rcases hterm with ⟨i₀, hi₀⟩
  have hkstep := htr.2 k
  rw [isGraDeZoQuCStep_def] at hkstep
  rcases hkstep with ⟨ht0, _⟩ | ⟨_, Δ, _, _, xNext, _, hxNext, hstep3⟩
  · have h1 := ht0 i₀
    have h2 := hact i₀
    simp_all
  · rcases hstep3 with ⟨_, hvot, hflag, hupd⟩ | ⟨_, hnoop⟩
    · have hflag0 : (tr (k + 1)).flag i₀ = 0 := by
        rcases (hupd i₀).2.2.2.2 with ⟨hf0, _⟩ | ⟨_, hti, _⟩
        · exact hf0
        · simp_all
      intro i
      have hvot_le : (tr (k + 1)).vot i ≤ (tr (k + 1)).flag i₀ := by
        rw [hflag i₀, G.iterate_maxFloodStep_eq_sup' hG]
        exact Finset.le_sup' (tr (k + 1)).vot (Finset.mem_univ i)
      rw [hflag0] at hvot_le
      rcases hvot i with ⟨hacc, _⟩ | ⟨_, hv1⟩
      · rwa [hxNext i]
      · omega
    · have h1 := (hnoop i₀).2.2.2.2.2.2.1
      simp_all

/-- Existence of a full GraDeZoQuC execution trajectory for any strongly connected digraph `G`
with diameter bound `D`, positive initial quantization level `0 < Δ₀`, and positive refinement
constant `0 < cr`. -/
theorem exists_graDeZoQuCRun
    {V ι : Type*} [Fintype V] [Nonempty V] [Finite ι] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {D : ℕ} (hG : G.IsStronglyConnectedWithin D)
    (α εs : ℝ) {cr : ℕ} (hcr : 0 < cr)
    (f : V → EuclideanSpace ℝ ι → ℝ) (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x₀ : V → EuclideanSpace ℝ ι) {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) :
    ∃ tr : ℕ → GraDeZoQuCState V ι, IsGraDeZoQuCRun G D α εs cr f g x₀ Δ₀ tr := by
  classical
  cases nonempty_fintype ι
  have hstep : ∀ (k : ℕ) (st : {s : GraDeZoQuCState V ι // GraDeZoQuCValidState s}),
      ∃ st' : {s : GraDeZoQuCState V ι // GraDeZoQuCValidState s},
        IsGraDeZoQuCStep G D α εs cr f g k st.1 st'.1 := by
    intro k ⟨st, hvalid⟩
    rcases hvalid with hterm | ⟨hact, Δ, hdelta, hΔpos⟩
    · refine ⟨⟨st, Or.inl hterm⟩, ?_⟩
      rw [isGraDeZoQuCStep_def]
      exact Or.inl ⟨hterm, rfl⟩
    · obtain ⟨xNext, hout⟩ := exists_ftqacConsensusOutput hG Δ (gradHalfStep α g st.x)
      by_cases hfix : ∀ j : V, xNext j = st.x j
      · let vot' : V → ℤ := fun i ↦ if |f i (st.xPrevConv i) - f i (xNext i)| ≤ εs then 0 else 1
        let flag' : V → ℤ := fun i ↦ (G.maxFloodStep^[D]) vot' i
        have hflag_const : ∀ i j : V, flag' i = flag' j := fun i j ↦ by
          simp only [flag', G.iterate_maxFloodStep_eq_sup' hG]
        have i₀ := Classical.arbitrary V
        by_cases hf0 : flag' i₀ = 0
        · let st' : GraDeZoQuCState V ι :=
            { x := xNext
              xPrevConv := xNext
              ind := fun i ↦ st.ind i + 1
              gamma := fun i ↦ Function.update (st.gamma i) (st.ind i + 1) k
              S := fun i ↦ insert k (st.S i)
              delta := st.delta
              vot := vot'
              flag := flag'
              terminated := fun _ ↦ true }
          refine ⟨⟨st', Or.inl fun _ ↦ rfl⟩, ?_⟩
          rw [isGraDeZoQuCStep_def]
          refine Or.inr ⟨hact, Δ, hdelta, hΔpos, xNext, hout, fun _ ↦ rfl,
            Or.inl ⟨hfix, fun i ↦ ?_, fun _ ↦ rfl, fun i ↦ ?_⟩⟩
          · dsimp only [st', vot']
            split_ifs with hc
            · exact Or.inl ⟨hc, rfl⟩
            · exact Or.inr ⟨hc, rfl⟩
          · refine ⟨rfl, rfl, rfl, rfl, Or.inl ⟨(hflag_const i i₀).trans hf0, rfl, rfl⟩⟩
        · let st' : GraDeZoQuCState V ι :=
            { x := xNext
              xPrevConv := xNext
              ind := fun i ↦ st.ind i + 1
              gamma := fun i ↦ Function.update (st.gamma i) (st.ind i + 1) k
              S := fun i ↦ insert k (st.S i)
              delta := fun i ↦ st.delta i / (cr : ℝ)
              vot := vot'
              flag := flag'
              terminated := fun _ ↦ false }
          have hvalid' : GraDeZoQuCValidState st' := Or.inr ⟨fun _ ↦ rfl, Δ / (cr : ℝ),
            fun i ↦ by simp [st', hdelta i], div_pos hΔpos (Nat.cast_pos.2 hcr)⟩
          refine ⟨⟨st', hvalid'⟩, ?_⟩
          rw [isGraDeZoQuCStep_def]
          refine Or.inr ⟨hact, Δ, hdelta, hΔpos, xNext, hout, fun _ ↦ rfl,
            Or.inl ⟨hfix, fun i ↦ ?_, fun _ ↦ rfl, fun i ↦ ?_⟩⟩
          · dsimp only [st', vot']
            split_ifs with hc
            · exact Or.inl ⟨hc, rfl⟩
            · exact Or.inr ⟨hc, rfl⟩
          · refine ⟨rfl, rfl, rfl, rfl, Or.inr ⟨fun h ↦ hf0 ((hflag_const i₀ i).trans h), rfl, rfl⟩⟩
      · let st' : GraDeZoQuCState V ι :=
          { st with x := xNext, terminated := fun _ ↦ false }
        have hvalid' : GraDeZoQuCValidState st' :=
          Or.inr ⟨fun _ ↦ rfl, Δ, fun i ↦ hdelta i, hΔpos⟩
        refine ⟨⟨st', hvalid'⟩, ?_⟩
        rw [isGraDeZoQuCStep_def]
        exact Or.inr ⟨hact, Δ, hdelta, hΔpos, xNext, hout,
          fun _ ↦ rfl, Or.inr ⟨hfix, fun i ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  let seq : ℕ → {s : GraDeZoQuCState V ι // GraDeZoQuCValidState s} :=
    Nat.rec ⟨graDeZoQuCInit x₀ Δ₀, Or.inr ⟨fun i ↦ graDeZoQuCInit_terminated x₀ Δ₀ i, Δ₀,
        fun i ↦ graDeZoQuCInit_delta x₀ Δ₀ i, hΔ₀⟩⟩
      fun k acc ↦ Classical.choose (hstep k acc)
  refine ⟨fun k ↦ (seq k).1, ?_⟩
  rw [isGraDeZoQuCRun_def]
  exact ⟨rfl, fun k ↦ Classical.choose_spec (hstep k (seq k))⟩

end AlgorithmWellPosedness

/-! ### Repaired Contraction Parameters and Step-Size Interval Algebra -/

section StepSizeAlgebra

/-- Repaired contraction factor `2 * (1 + α * δ) * (1 - 2 * α * μ * L / (μ + L))` obtained by
restoring the `1 / n` scaling matching `avgCost` (`theta 1 μ L α δ`). -/
noncomputable def repairedTheta (μ L α δ : ℝ) : ℝ :=
  theta 1 μ L α δ

/-- Definitional unfolding of `repairedTheta`. -/
theorem repairedTheta_def (μ L α δ : ℝ) :
    repairedTheta μ L α δ =
      2 * (1 + α * δ) * (1 - 2 * α * μ * L / (μ + L)) := by
  simp [repairedTheta, theta_def]

/-- Repaired upper endpoint `(4 * α * μ * L - (μ + L)) / (2 * α * ((μ + L) - 2 * α * μ * L))`
for the auxiliary Young parameter `δ` (`deltaUpperBound 1 μ L α`). -/
noncomputable def repairedDeltaUpperBound (μ L α : ℝ) : ℝ :=
  deltaUpperBound 1 μ L α

/-- Definitional unfolding of `repairedDeltaUpperBound`. -/
theorem repairedDeltaUpperBound_def (μ L α : ℝ) :
    repairedDeltaUpperBound μ L α =
      (4 * α * μ * L - (μ + L)) / (2 * α * ((μ + L) - 2 * α * μ * L)) := by
  simp [repairedDeltaUpperBound, deltaUpperBound_def]

/-- Repaired step-size and Young-parameter validity predicate:
`α ∈ ((μ + L) / (4 μ L), 2 / (μ + L))` and `δ ∈ (0, repairedDeltaUpperBound μ L α)`. -/
def IsRepairedValidStepSize (μ L α δ : ℝ) : Prop :=
  IsValidStepSize 1 μ L α δ

/-- Logical characterization of `IsRepairedValidStepSize`. -/
@[simp, grind =]
theorem isRepairedValidStepSize_iff {μ L α δ : ℝ} :
    IsRepairedValidStepSize μ L α δ ↔
      (μ + L) / (4 * μ * L) < α ∧
        α < 2 / (μ + L) ∧
        0 < δ ∧
        δ < repairedDeltaUpperBound μ L α := by
  simp [IsRepairedValidStepSize, isValidStepSize_iff, repairedDeltaUpperBound]

/-- The open step-size interval `((n * (μ + L)) / (4 * μ * L), 2 * n / (μ + L))` is nonempty
if and only if `L^2 - 6 * μ * L + μ^2 < 0` (i.e., `L / μ < 3 + 2 * √2` when `μ ≤ L`). -/
theorem alphaInterval_nonempty_iff {n : ℕ} (hn : 1 ≤ n) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    (n : ℝ) * (μ + L) / (4 * μ * L) < 2 * (n : ℝ) / (μ + L) ↔
      L ^ 2 - 6 * μ * L + μ ^ 2 < 0 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hden1 : 0 < 4 * μ * L := by positivity
  have hden2 : 0 < μ + L := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Whenever `1 ≤ n`, `0 < μ`, `0 < L`, and `α ∈ (n(μ+L)/(4μL), 2n/(μ+L))`, both
`0 < n*(μ+L) - 2*α*μ*L` and `0 < deltaUpperBound n μ L α` hold. -/
theorem deltaUpperBound_pos {n : ℕ} (hn : 1 ≤ n) {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα_low : (n : ℝ) * (μ + L) / (4 * μ * L) < α) (hα_high : α < 2 * (n : ℝ) / (μ + L)) :
    0 < (n : ℝ) * (μ + L) - 2 * α * μ * L ∧ 0 < deltaUpperBound n μ L α := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hαpos : 0 < α := lt_trans (by positivity) hα_low
  have hnum : 0 < 4 * α * μ * L - (n : ℝ) * (μ + L) := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < 4 * μ * L)).1 hα_low
    linarith
  have hmul2 : α * (μ + L) < 2 * (n : ℝ) := (lt_div_iff₀ (by positivity : 0 < μ + L)).1 hα_high
  have hquad : 4 * μ * L ≤ (μ + L) ^ 2 := by
    have hsq : 0 ≤ (μ - L) ^ 2 := sq_nonneg (μ - L)
    linarith
  have hden_sub : 0 < (n : ℝ) * (μ + L) - 2 * α * μ * L := by
    have h1 : 2 * α * μ * L * (μ + L) < 4 * (n : ℝ) * μ * L := by
      have := mul_lt_mul_of_pos_right hmul2 (by positivity : 0 < 2 * μ * L)
      linarith
    have h2 : 4 * (n : ℝ) * μ * L ≤ (n : ℝ) * (μ + L) ^ 2 := by nlinarith
    have h3 : (2 * α * μ * L) * (μ + L) < ((n : ℝ) * (μ + L)) * (μ + L) := by linarith
    have := lt_of_mul_lt_mul_right h3 (by positivity : 0 ≤ μ + L)
    linarith
  refine ⟨hden_sub, ?_⟩
  rw [deltaUpperBound_def]
  exact div_pos (mul_pos hnpos hnum) (mul_pos (by positivity) hden_sub)

/-- Under `IsValidStepSize n μ L α δ` with `1 ≤ n` and `0 < μ, 0 < L`,
`0 < theta n μ L α δ < 1`. -/
theorem theta_pos_and_lt_one {n : ℕ} (hn : 1 ≤ n) {μ L α δ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hvalid : IsValidStepSize n μ L α δ) :
    0 < theta n μ L α δ ∧ theta n μ L α δ < 1 := by
  rw [isValidStepSize_iff] at hvalid
  rcases hvalid with ⟨hα_low, hα_high, hδ_low, hδ_high⟩
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hαpos : 0 < α := lt_trans (by positivity) hα_low
  obtain ⟨hsub, hdub⟩ := deltaUpperBound_pos hn hμ hL hα_low hα_high
  have hr : 1 - 2 * α * μ * L / ((n : ℝ) * (μ + L)) =
      ((n : ℝ) * (μ + L) - 2 * α * μ * L) / ((n : ℝ) * (μ + L)) := by
    field_simp [hnpos.ne', (by positivity : μ + L ≠ 0)]
  have hr_pos : 0 < 1 - 2 * α * μ * L / ((n : ℝ) * (μ + L)) := by
    rw [hr]
    exact div_pos hsub (by positivity)
  have hs_pos : 0 < 1 + α * δ / (n : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [theta_def]
    positivity
  · rw [theta_def]
    have hδ_mul :=
      (lt_div_iff₀ (by positivity : 0 < 2 * α * ((n : ℝ) * (μ + L) - 2 * α * μ * L))).1
        (by simpa [deltaUpperBound_def] using hδ_high)
    have h_lhs : 2 * (1 + α * δ / (n : ℝ)) * (1 - 2 * α * μ * L / ((n : ℝ) * (μ + L))) =
        (2 * ((n : ℝ) + α * δ) * ((n : ℝ) * (μ + L) - 2 * α * μ * L)) /
          ((n : ℝ) ^ 2 * (μ + L)) := by
      field_simp [hnpos.ne', (by positivity : μ + L ≠ 0)]
    rw [h_lhs, div_lt_one (by positivity)]
    nlinarith

/-- Under `IsRepairedValidStepSize μ L α δ` with `0 < μ, 0 < L`,
`0 < repairedTheta μ L α δ < 1`. -/
theorem repairedTheta_pos_and_lt_one {μ L α δ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hvalid : IsRepairedValidStepSize μ L α δ) :
    0 < repairedTheta μ L α δ ∧ repairedTheta μ L α δ < 1 :=
  theta_pos_and_lt_one le_rfl hμ hL hvalid

end StepSizeAlgebra

end Papers.arxiv_2309_04588

end
