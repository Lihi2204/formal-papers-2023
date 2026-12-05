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

public import PaperLib.Optimization.FirstOrder.QuantizedConsensusTermination
public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for GraDeZoQuC and FiTQuAC (`arXiv:2309.04588v1`)

This module defines the network, quantization, objective, and algorithmic state primitives for
"Distributed Optimization via Gradient Descent with Event-Triggered Zooming over Quantized
Communication" (`arXiv:2309.04588v1`) inside `namespace Papers.arxiv_2309_04588`, building
directly on `PaperLib.Combinatorics.Digraph.MaxMinFlooding`,
`PaperLib.Optimization.Compression.MidTreadQuantizer`,
`PaperLib.Optimization.FirstOrder.QuantizedConsensus`,
`PaperLib.Optimization.FirstOrder.QuantizedConsensusTermination`, and
`PaperLib.Optimization.FirstOrder.Smoothness`.

## Main declarations

- **Network digraphs and quantizers**: `IsNetworkDigraph`,
  `IsLooplessStronglyConnectedNetwork`, `fitquacTransitionProb`, `asymQuantCode`,
  `IsRationalNonnegVec`.
- **Objectives and Problem P1**: `globalCost`, `avgCost`, `avgGrad`, `nodeMean`, `nodeMeanDev`,
  `HasSmoothStronglyConvexCosts`, `globalSmoothConst`, `globalConvexConst`,
  `IsProblemP1Minimizer`.
- **Algorithm 2 (FiTQuAC) and Algorithm 1 (GraDeZoQuC)**: `IsFtqacConsensusOutput`,
  `GraDeZoQuCState`, `graDeZoQuCInit`, `gradHalfStep`, `IsGraDeZoQuCStep`, `IsGraDeZoQuCRun`.
- **Theorem 1 rate and error-floor parameters**: `theta`, `deltaUpperBound`, `IsValidStepSize`,
  `quantErrorBound`, `quantErrorBoundDim`, `zoomedQuantLevel`.

## Source correspondence

Corresponds to `arXiv:2309.04588v1`:
- Section II (Notation and Preliminaries, Eq. (1)): `IsNetworkDigraph`,
  `IsLooplessStronglyConnectedNetwork`, `fitquacTransitionProb`, and `asymQuantCode`.
- Section III (Problem P1, Eqs. (2a)–(2e)): `globalCost`, `avgCost`, `IsRationalNonnegVec`,
  `IsProblemP1Minimizer`.
- Section IV (Assumptions 1–3, Eqs. (3)–(4), Algorithms 1–2, Eqs. (8a)–(8b)):
  `HasSmoothStronglyConvexCosts`, `globalSmoothConst`, `globalConvexConst`;
  Algorithm 1 (`GraDeZoQuCState`, `graDeZoQuCInit`, `gradHalfStep`, `IsGraDeZoQuCStep`,
  `IsGraDeZoQuCRun`); Algorithm 2 (`IsFtqacConsensusOutput`, `fitquacTransitionProb`);
  Theorem 1 parameters (`theta`, `deltaUpperBound`, `IsValidStepSize`, `quantErrorBound`,
  `quantErrorBoundDim`). See `README.md#formalization-notes` for formalization notes.
-/

public section

namespace Papers.arxiv_2309_04588

/-! ### Network Digraphs, Transition Probabilities, and Quantizers -/

section NetworkAndQuantizer

/-- Network communication digraph predicate: at least two nodes (`n ≥ 2`) and reflexive strong
connectivity within diameter bound `D ≥ 1`. -/
def IsNetworkDigraph {V : Type*} [Fintype V] (G : Digraph V) (D : ℕ) : Prop :=
  2 ≤ Fintype.card V ∧ G.IsStronglyConnectedWithin D

/-- Definitional unfolding of `IsNetworkDigraph`. -/
theorem isNetworkDigraph_def {V : Type*} [Fintype V] (G : Digraph V) (D : ℕ) :
    IsNetworkDigraph G D = (2 ≤ Fintype.card V ∧ G.IsStronglyConnectedWithin D) := by
  rfl

/-- Logical characterization of `IsNetworkDigraph`. -/
@[simp, grind =]
theorem isNetworkDigraph_iff {V : Type*} [Fintype V] {G : Digraph V} {D : ℕ} :
    IsNetworkDigraph G D ↔ 2 ≤ Fintype.card V ∧ G.IsStronglyConnectedWithin D :=
  Iff.rfl

/-- Loopless strongly connected digraph network predicate: `n ≥ 2`, `G₀` is loopless, strongly
connected under `Relation.ReflTransGen`, and `G₀ ⊔ diagDigraph` is strongly connected within
diameter bound `D`. -/
def IsLooplessStronglyConnectedNetwork {V : Type*} [Fintype V]
    (G₀ : Digraph V) (D : ℕ) : Prop :=
  2 ≤ Fintype.card V ∧ G₀.IsLoopless ∧
    (∀ u v : V, Relation.ReflTransGen G₀.Adj u v) ∧
    (G₀ ⊔ Digraph.diagDigraph V).IsStronglyConnectedWithin D

/-- Definitional unfolding of `IsLooplessStronglyConnectedNetwork`. -/
theorem isLooplessStronglyConnectedNetwork_def {V : Type*} [Fintype V]
    (G₀ : Digraph V) (D : ℕ) :
    IsLooplessStronglyConnectedNetwork G₀ D =
      (2 ≤ Fintype.card V ∧ G₀.IsLoopless ∧
        (∀ u v : V, Relation.ReflTransGen G₀.Adj u v) ∧
        (G₀ ⊔ Digraph.diagDigraph V).IsStronglyConnectedWithin D) := by
  rfl

/-- Out-neighbor selection probability `b_{li}` for FiTQuAC mass splitting: uniform
`1 / (1 + d_i^+)` over closed out-neighbors `l ∈ N_i^+ ∪ {i}`, and `0` otherwise. -/
noncomputable def fitquacTransitionProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (i l : V) : ℝ :=
  if l = i ∨ G.Adj i l then (1 : ℝ) / (G.closedOutNeighbors i).card else 0

/-- Definitional unfolding of `fitquacTransitionProb`. -/
theorem fitquacTransitionProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (i l : V) :
    fitquacTransitionProb G i l =
      if l = i ∨ G.Adj i l then (1 : ℝ) / (G.closedOutNeighbors i).card else 0 := by
  rfl

/-- Value of `fitquacTransitionProb G i l` on a closed out-neighbor `l ∈ N_i^+ ∪ {i}`. -/
@[simp]
theorem fitquacTransitionProb_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {i l : V} (hl : l = i ∨ G.Adj i l) :
    fitquacTransitionProb G i l = (1 : ℝ) / (G.closedOutNeighbors i).card := by
  simp [fitquacTransitionProb_def, hl]

/-- Value of `fitquacTransitionProb G i l` outside the closed out-neighborhood. -/
@[simp]
theorem fitquacTransitionProb_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {i l : V} (hl : ¬ (l = i ∨ G.Adj i l)) :
    fitquacTransitionProb G i l = 0 := by
  simp [fitquacTransitionProb_def, hl]

/-- Integer asymmetric quantizer code `q_Δ^a(ξ) = ⌊ξ / Δ⌋`. The reconstructed real value
`Δ * ⌊ξ / Δ⌋` is `Optimization.midTreadQuant Δ ξ`. -/
noncomputable def asymQuantCode (Δ ξ : ℝ) : ℤ :=
  Int.floor (ξ / Δ)

/-- Definitional unfolding of `asymQuantCode`. -/
theorem asymQuantCode_def (Δ ξ : ℝ) :
    asymQuantCode Δ ξ = Int.floor (ξ / Δ) := by
  rfl

/-- Nonnegative rational vector membership (`x r ∈ ℚ_{≥ 0}` for every coordinate `r`). -/
def IsRationalNonnegVec {ι : Type*} (x : EuclideanSpace ℝ ι) : Prop :=
  ∀ r : ι, ∃ q : ℚ, 0 ≤ q ∧ x r = (q : ℝ)

/-- Definitional unfolding of `IsRationalNonnegVec`. -/
theorem isRationalNonnegVec_def {ι : Type*} (x : EuclideanSpace ℝ ι) :
    IsRationalNonnegVec x = ∀ r : ι, ∃ q : ℚ, 0 ≤ q ∧ x r = (q : ℝ) := by
  rfl

/-- Logical characterization of `IsRationalNonnegVec`. -/
@[simp, grind =]
theorem isRationalNonnegVec_iff {ι : Type*} {x : EuclideanSpace ℝ ι} :
    IsRationalNonnegVec x ↔ ∀ r : ι, ∃ q : ℚ, 0 ≤ q ∧ x r = (q : ℝ) :=
  Iff.rfl

end NetworkAndQuantizer

/-! ### Cost Functions, Problem P1, and Smoothness / Strong Convexity -/

section ObjectivesAndProblemP1

/-- Global cost function `F(x) = ∑ i, f_i(x)` evaluated at a consensus vector `x`. -/
noncomputable def globalCost {V ι : Type*} [Fintype V]
    (f : V → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : V, f i x

/-- Definitional unfolding of `globalCost`. -/
theorem globalCost_def {V ι : Type*} [Fintype V]
    (f : V → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    globalCost f x = ∑ i : V, f i x := by
  rfl

/-- Average cost function `f̄(x) = (1 / |V|) * ∑ i, f_i(x)`. -/
noncomputable def avgCost {V ι : Type*} [Fintype V]
    (f : V → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ((1 : ℝ) / Fintype.card V) * ∑ i : V, f i x

/-- Definitional unfolding of `avgCost`. -/
theorem avgCost_def {V ι : Type*} [Fintype V]
    (f : V → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    avgCost f x = ((1 : ℝ) / Fintype.card V) * ∑ i : V, f i x := by
  rfl

/-- Relation `globalCost f x = |V| * avgCost f x` for nonempty finite `V`. -/
theorem globalCost_eq_card_mul_avgCost {V ι : Type*} [Fintype V] [Nonempty V]
    (f : V → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    globalCost f x = (Fintype.card V : ℝ) * avgCost f x := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [globalCost_def, avgCost_def, ← mul_assoc, mul_one_div_cancel hn, one_mul]

/-- Average gradient field `ḡ(x) = (1 / |V|) • ∑ i, g_i(x)`. -/
noncomputable def avgGrad {V ι : Type*} [Fintype V]
    (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((1 : ℝ) / Fintype.card V) • ∑ i : V, g i x

/-- Definitional unfolding of `avgGrad`. -/
theorem avgGrad_def {V ι : Type*} [Fintype V]
    (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    avgGrad g x = ((1 : ℝ) / Fintype.card V) • ∑ i : V, g i x := by
  rfl

/-- Network mean `x̂ = (1 / |V|) • ∑ i, x_i` of node estimates `x : V → EuclideanSpace ℝ ι`. -/
noncomputable def nodeMean {V ι : Type*} [Fintype V]
    (x : V → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((1 : ℝ) / Fintype.card V) • ∑ i : V, x i

/-- Definitional unfolding of `nodeMean`. -/
theorem nodeMean_def {V ι : Type*} [Fintype V]
    (x : V → EuclideanSpace ℝ ι) :
    nodeMean x = ((1 : ℝ) / Fintype.card V) • ∑ i : V, x i := by
  rfl

/-- Network mean of a constant node profile equals that constant vector when `V` is nonempty. -/
@[simp]
theorem nodeMean_const {V ι : Type*} [Fintype V] [Nonempty V]
    (c : EuclideanSpace ℝ ι) :
    nodeMean (fun _ : V ↦ c) = c := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [nodeMean_def, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, one_div_mul_cancel hn, one_smul]

/-- Average Euclidean deviation `(1 / |V|) * ∑ i, ‖x_i - nodeMean x‖` across all nodes. -/
noncomputable def nodeMeanDev {V ι : Type*} [Fintype V] [Fintype ι]
    (x : V → EuclideanSpace ℝ ι) : ℝ :=
  ((1 : ℝ) / Fintype.card V) * ∑ i : V, ‖x i - nodeMean x‖

/-- Definitional unfolding of `nodeMeanDev`. -/
theorem nodeMeanDev_def {V ι : Type*} [Fintype V] [Fintype ι]
    (x : V → EuclideanSpace ℝ ι) :
    nodeMeanDev x = ((1 : ℝ) / Fintype.card V) * ∑ i : V, ‖x i - nodeMean x‖ := by
  rfl

/-- Node deviation vanishes identically on a constant profile. -/
@[simp]
theorem nodeMeanDev_const {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    (c : EuclideanSpace ℝ ι) :
    nodeMeanDev (fun _ : V ↦ c) = 0 := by
  simp [nodeMeanDev_def]

/-- Smoothness and strong convexity predicate: every local cost function `f i` is `L i`-smooth
with gradient `g i` (`L i > 0`) and `μ i`-strongly convex (`μ i > 0`) on `Set.univ`. -/
def HasSmoothStronglyConvexCosts {V ι : Type*} [Fintype ι]
    (f : V → EuclideanSpace ℝ ι → ℝ)
    (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (μ L : V → ℝ) : Prop :=
  (∀ i : V, 0 < L i ∧ TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧
    (∀ i : V, 0 < μ i ∧ StrongConvexOn Set.univ (μ i) (f i))

/-- Definitional unfolding of `HasSmoothStronglyConvexCosts`. -/
theorem hasSmoothStronglyConvexCosts_def {V ι : Type*} [Fintype ι]
    (f : V → EuclideanSpace ℝ ι → ℝ)
    (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (μ L : V → ℝ) :
    HasSmoothStronglyConvexCosts f g μ L =
      ((∀ i : V, 0 < L i ∧ TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧
        (∀ i : V, 0 < μ i ∧ StrongConvexOn Set.univ (μ i) (f i))) := by
  rfl

/-- Logical characterization of `HasSmoothStronglyConvexCosts`. -/
@[simp, grind =]
theorem hasSmoothStronglyConvexCosts_iff {V ι : Type*} [Fintype ι]
    {f : V → EuclideanSpace ℝ ι → ℝ}
    {g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ L : V → ℝ} :
    HasSmoothStronglyConvexCosts f g μ L ↔
      (∀ i : V, 0 < L i ∧ TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧
        (∀ i : V, 0 < μ i ∧ StrongConvexOn Set.univ (μ i) (f i)) :=
  Iff.rfl

/-- Maximum local gradient Lipschitz constant `L = max_i L_i` across the network. -/
noncomputable def globalSmoothConst {V : Type*} [Fintype V] [Nonempty V]
    (L : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty L

/-- Definitional unfolding of `globalSmoothConst`. -/
theorem globalSmoothConst_def {V : Type*} [Fintype V] [Nonempty V] (L : V → ℝ) :
    globalSmoothConst L = Finset.univ.sup' Finset.univ_nonempty L := by
  rfl

/-- Minimum local strong convexity constant `μ = min_i μ_i` across the network. -/
noncomputable def globalConvexConst {V : Type*} [Fintype V] [Nonempty V]
    (μ : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty μ

/-- Definitional unfolding of `globalConvexConst`. -/
theorem globalConvexConst_def {V : Type*} [Fintype V] [Nonempty V] (μ : V → ℝ) :
    globalConvexConst μ = Finset.univ.inf' Finset.univ_nonempty μ := by
  rfl

/-- Consensus optimal solution predicate: all nodes hold a common vector that globally minimizes
`globalCost f` on `Set.univ`. -/
def IsProblemP1Minimizer {V ι : Type*} [Fintype V]
    (f : V → EuclideanSpace ℝ ι → ℝ) (x : V → EuclideanSpace ℝ ι) : Prop :=
  (∀ i j : V, x i = x j) ∧ ∀ i : V, IsMinOn (globalCost f) Set.univ (x i)

/-- Definitional unfolding of `IsProblemP1Minimizer`. -/
theorem isProblemP1Minimizer_def {V ι : Type*} [Fintype V]
    (f : V → EuclideanSpace ℝ ι → ℝ) (x : V → EuclideanSpace ℝ ι) :
    IsProblemP1Minimizer f x =
      ((∀ i j : V, x i = x j) ∧ ∀ i : V, IsMinOn (globalCost f) Set.univ (x i)) := by
  rfl

end ObjectivesAndProblemP1

/-! ### FiTQuAC Consensus and GraDeZoQuC Iteration Primitives -/

section Algorithms

/-- Valid finite-time FiTQuAC consensus stopping output `xOut` on digraph `G` with diameter
bound `D`, quantization level `Δ`, and node input vectors `zVec`: there exist a round index `R`
and graph-respecting out-neighbor routing maps `dest` reaching stopping criterion
`upper - lower ≤ 1` in `Optimization.ftqacGraphRun G D ρ dest (R + 1)` with output
`xOut i = (lower i ·) * Δ`. -/
def IsFtqacConsensusOutput {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (D : ℕ) (Δ : ℝ)
    (zVec xOut : V → EuclideanSpace ℝ ι) : Prop :=
  ∃ (R : ℕ) (dest : ℕ → ℕ → V → ℕ → V),
    (∀ m t i k, dest m t i k = i ∨ G.Adj i (dest m t i k)) ∧
      let ρ : V → ι → ℤ := fun j r ↦ asymQuantCode Δ (zVec j r)
      let s := Optimization.ftqacGraphRun G D ρ dest (R + 1)
      (∀ (i : V) (r : ι), s.upper i r - s.lower i r ≤ 1) ∧
        ∀ i : V, xOut i = WithLp.toLp 2 (fun r ↦ (s.lower i r : ℝ) * Δ)

/-- Definitional unfolding of `IsFtqacConsensusOutput`. -/
theorem isFtqacConsensusOutput_def {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (D : ℕ) (Δ : ℝ)
    (zVec xOut : V → EuclideanSpace ℝ ι) :
    IsFtqacConsensusOutput G D Δ zVec xOut =
      (∃ (R : ℕ) (dest : ℕ → ℕ → V → ℕ → V),
        (∀ m t i k, dest m t i k = i ∨ G.Adj i (dest m t i k)) ∧
          let ρ : V → ι → ℤ := fun j r ↦ asymQuantCode Δ (zVec j r)
          let s := Optimization.ftqacGraphRun G D ρ dest (R + 1)
          (∀ (i : V) (r : ι), s.upper i r - s.lower i r ≤ 1) ∧
            ∀ i : V, xOut i = WithLp.toLp 2 (fun r ↦ (s.lower i r : ℝ) * Δ)) := by
  rfl

/-- Per-node state of the GraDeZoQuC quantized gradient-descent iteration across optimization steps
`k`. -/
@[ext]
structure GraDeZoQuCState (V ι : Type*) where
  /-- Current local estimate `x_i^{[k]}`. -/
  x : V → EuclideanSpace ℝ ι
  /-- Estimate at the previous convergence point `x_i^{[γ_{β-1}]}`. -/
  xPrevConv : V → EuclideanSpace ℝ ι
  /-- Convergence-point counter `ind_i`. -/
  ind : V → ℕ
  /-- Recorded convergence time steps `γ_β` per node. -/
  gamma : V → ℕ → ℕ
  /-- Repository set `S_i` of convergence time steps. -/
  S : V → Finset ℕ
  /-- Active quantization level `Δ` at each node. -/
  delta : V → ℝ
  /-- Local termination vote `vot_i ∈ {0, 1}`. -/
  vot : V → ℤ
  /-- Max-consensus termination flag `flag_i ∈ {0, 1}`. -/
  flag : V → ℤ
  /-- Termination status of each node. -/
  terminated : V → Bool

/-- Initial GraDeZoQuC state: `x_i^{[0]} = x₀ i`, `ind_i = 0`, `γ_0 = 0`, `S_i = {0}`, `Δ = Δ₀`,
and `terminated = false`. -/
def graDeZoQuCInit {V ι : Type*}
    (x₀ : V → EuclideanSpace ℝ ι) (Δ₀ : ℝ) : GraDeZoQuCState V ι where
  x := x₀
  xPrevConv := x₀
  ind := fun _ ↦ 0
  gamma := fun _ _ ↦ 0
  S := fun _ ↦ {0}
  delta := fun _ ↦ Δ₀
  vot := fun _ ↦ 1
  flag := fun _ ↦ 1
  terminated := fun _ ↦ false

/-- Definitional unfolding of `graDeZoQuCInit`. -/
theorem graDeZoQuCInit_def {V ι : Type*}
    (x₀ : V → EuclideanSpace ℝ ι) (Δ₀ : ℝ) :
    graDeZoQuCInit x₀ Δ₀ =
      { x := x₀
        xPrevConv := x₀
        ind := fun _ ↦ 0
        gamma := fun _ _ ↦ 0
        S := fun _ ↦ {0}
        delta := fun _ ↦ Δ₀
        vot := fun _ ↦ 1
        flag := fun _ ↦ 1
        terminated := fun _ ↦ false } := by
  rfl

/-- Initial node estimate `(graDeZoQuCInit x₀ Δ₀).x = x₀`. -/
@[simp, grind =]
theorem graDeZoQuCInit_x {V ι : Type*}
    (x₀ : V → EuclideanSpace ℝ ι) (Δ₀ : ℝ) :
    (graDeZoQuCInit x₀ Δ₀).x = x₀ := by
  rfl

/-- Initial convergence-point estimate `(graDeZoQuCInit x₀ Δ₀).xPrevConv = x₀`. -/
@[simp, grind =]
theorem graDeZoQuCInit_xPrevConv {V ι : Type*}
    (x₀ : V → EuclideanSpace ℝ ι) (Δ₀ : ℝ) :
    (graDeZoQuCInit x₀ Δ₀).xPrevConv = x₀ := by
  rfl

/-- Initial convergence counter `(graDeZoQuCInit x₀ Δ₀).ind i = 0`. -/
@[simp, grind =]
theorem graDeZoQuCInit_ind {V ι : Type*}
    (x₀ : V → EuclideanSpace ℝ ι) (Δ₀ : ℝ) (i : V) :
    (graDeZoQuCInit x₀ Δ₀).ind i = 0 := by
  rfl

/-- Initial quantization level `(graDeZoQuCInit x₀ Δ₀).delta i = Δ₀`. -/
@[simp, grind =]
theorem graDeZoQuCInit_delta {V ι : Type*}
    (x₀ : V → EuclideanSpace ℝ ι) (Δ₀ : ℝ) (i : V) :
    (graDeZoQuCInit x₀ Δ₀).delta i = Δ₀ := by
  rfl

/-- Initial termination status `(graDeZoQuCInit x₀ Δ₀).terminated i = false`. -/
@[simp, grind =]
theorem graDeZoQuCInit_terminated {V ι : Type*}
    (x₀ : V → EuclideanSpace ℝ ι) (Δ₀ : ℝ) (i : V) :
    (graDeZoQuCInit x₀ Δ₀).terminated i = false := by
  rfl

/-- Local gradient descent half-step `x_i^{[k + 1/2]} = x_i^{[k]} - α • g_i(x_i^{[k]})`. -/
noncomputable def gradHalfStep {V ι : Type*} (α : ℝ)
    (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : V → EuclideanSpace ℝ ι) (i : V) : EuclideanSpace ℝ ι :=
  x i - α • g i (x i)

/-- Definitional unfolding of `gradHalfStep`. -/
theorem gradHalfStep_def {V ι : Type*} (α : ℝ)
    (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : V → EuclideanSpace ℝ ι) (i : V) :
    gradHalfStep α g x i = x i - α • g i (x i) := by
  rfl

/-- Pointwise evaluation of `gradHalfStep`. -/
@[simp, grind =]
theorem gradHalfStep_apply {V ι : Type*} (α : ℝ)
    (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : V → EuclideanSpace ℝ ι) (i : V) :
    gradHalfStep α g x i = x i - α • g i (x i) := by
  rfl

/-- One iteration transition `st ↦ st'` of GraDeZoQuC at step `k`: either all nodes have already
terminated (and the state stays frozen), or all nodes are active with a common positive
quantization level `Δ`, perform local gradient half-step `gradHalfStep`, compute `xNext` via
FiTQuAC (`IsFtqacConsensusOutput`), and when `∀ j, xNext j = st.x j` (equivalent to
`xNext i = st.x i` at every consensus step `k ≥ 1`) record convergence points, vote on
`|f_i(x_i^{[γ_{β-1}]}) - f_i(x_i^{[k+1]})| ≤ ε_s`, flood `max-Consensus` for `D` steps, and
either terminate or zoom `Δ ← Δ / c_r`. -/
def IsGraDeZoQuCStep {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (D : ℕ) (α εs : ℝ) (cr : ℕ)
    (f : V → EuclideanSpace ℝ ι → ℝ)
    (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (k : ℕ) (st st' : GraDeZoQuCState V ι) : Prop :=
  ((∀ i : V, st.terminated i = true) ∧ st' = st) ∨
    ((∀ i : V, st.terminated i = false) ∧
      ∃ Δ : ℝ, (∀ i : V, st.delta i = Δ) ∧ 0 < Δ ∧
        ∃ xNext : V → EuclideanSpace ℝ ι,
          IsFtqacConsensusOutput G D Δ (gradHalfStep α g st.x) xNext ∧
            (∀ i : V, st'.x i = xNext i) ∧
              (((∀ j : V, xNext j = st.x j) ∧
                (∀ i : V,
                  (|f i (st.xPrevConv i) - f i (xNext i)| ≤ εs ∧ st'.vot i = 0) ∨
                    (¬ |f i (st.xPrevConv i) - f i (xNext i)| ≤ εs ∧ st'.vot i = 1)) ∧
                (∀ i : V, st'.flag i = (G.maxFloodStep^[D]) st'.vot i) ∧
                ∀ i : V,
                  st'.ind i = st.ind i + 1 ∧
                    st'.gamma i = Function.update (st.gamma i) (st.ind i + 1) k ∧
                    st'.S i = insert k (st.S i) ∧
                    st'.xPrevConv i = xNext i ∧
                    ((st'.flag i = 0 ∧ st'.terminated i = true ∧
                        st'.delta i = st.delta i) ∨
                      (st'.flag i ≠ 0 ∧ st'.terminated i = false ∧
                        st'.delta i = st.delta i / (cr : ℝ)))) ∨
               (¬ (∀ j : V, xNext j = st.x j) ∧
                ∀ i : V,
                  st'.ind i = st.ind i ∧
                    st'.gamma i = st.gamma i ∧
                    st'.S i = st.S i ∧
                    st'.xPrevConv i = st.xPrevConv i ∧
                    st'.vot i = st.vot i ∧
                    st'.flag i = st.flag i ∧
                    st'.terminated i = false ∧
                    st'.delta i = st.delta i)))

/-- Definitional unfolding of `IsGraDeZoQuCStep`. -/
theorem isGraDeZoQuCStep_def {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (D : ℕ) (α εs : ℝ) (cr : ℕ)
    (f : V → EuclideanSpace ℝ ι → ℝ)
    (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (k : ℕ) (st st' : GraDeZoQuCState V ι) :
    IsGraDeZoQuCStep G D α εs cr f g k st st' =
      (((∀ i : V, st.terminated i = true) ∧ st' = st) ∨
        ((∀ i : V, st.terminated i = false) ∧
          ∃ Δ : ℝ, (∀ i : V, st.delta i = Δ) ∧ 0 < Δ ∧
            ∃ xNext : V → EuclideanSpace ℝ ι,
              IsFtqacConsensusOutput G D Δ (gradHalfStep α g st.x) xNext ∧
                (∀ i : V, st'.x i = xNext i) ∧
                  (((∀ j : V, xNext j = st.x j) ∧
                    (∀ i : V,
                      (|f i (st.xPrevConv i) - f i (xNext i)| ≤ εs ∧ st'.vot i = 0) ∨
                        (¬ |f i (st.xPrevConv i) - f i (xNext i)| ≤ εs ∧ st'.vot i = 1)) ∧
                    (∀ i : V, st'.flag i = (G.maxFloodStep^[D]) st'.vot i) ∧
                    ∀ i : V,
                      st'.ind i = st.ind i + 1 ∧
                        st'.gamma i = Function.update (st.gamma i) (st.ind i + 1) k ∧
                        st'.S i = insert k (st.S i) ∧
                        st'.xPrevConv i = xNext i ∧
                        ((st'.flag i = 0 ∧ st'.terminated i = true ∧
                            st'.delta i = st.delta i) ∨
                          (st'.flag i ≠ 0 ∧ st'.terminated i = false ∧
                            st'.delta i = st.delta i / (cr : ℝ)))) ∨
                   (¬ (∀ j : V, xNext j = st.x j) ∧
                    ∀ i : V,
                      st'.ind i = st.ind i ∧
                        st'.gamma i = st.gamma i ∧
                        st'.S i = st.S i ∧
                        st'.xPrevConv i = st.xPrevConv i ∧
                        st'.vot i = st.vot i ∧
                        st'.flag i = st.flag i ∧
                        st'.terminated i = false ∧
                        st'.delta i = st.delta i)))) := by
  rfl

/-- Full GraDeZoQuC execution trajectory `tr : ℕ → GraDeZoQuCState V ι` starting from
`graDeZoQuCInit x₀ Δ₀`. -/
def IsGraDeZoQuCRun {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (D : ℕ) (α εs : ℝ) (cr : ℕ)
    (f : V → EuclideanSpace ℝ ι → ℝ)
    (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x₀ : V → EuclideanSpace ℝ ι) (Δ₀ : ℝ)
    (tr : ℕ → GraDeZoQuCState V ι) : Prop :=
  tr 0 = graDeZoQuCInit x₀ Δ₀ ∧
    ∀ k : ℕ, IsGraDeZoQuCStep G D α εs cr f g k (tr k) (tr (k + 1))

/-- Definitional unfolding of `IsGraDeZoQuCRun`. -/
theorem isGraDeZoQuCRun_def {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (D : ℕ) (α εs : ℝ) (cr : ℕ)
    (f : V → EuclideanSpace ℝ ι → ℝ)
    (g : V → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x₀ : V → EuclideanSpace ℝ ι) (Δ₀ : ℝ)
    (tr : ℕ → GraDeZoQuCState V ι) :
    IsGraDeZoQuCRun G D α εs cr f g x₀ Δ₀ tr =
      (tr 0 = graDeZoQuCInit x₀ Δ₀ ∧
        ∀ k : ℕ, IsGraDeZoQuCStep G D α εs cr f g k (tr k) (tr (k + 1))) := by
  rfl

end Algorithms

/-! ### Contraction Parameters and Quantization Error Floors -/

section Theorem1Parameters

/-- Contraction factor `ϑ := 2 * (1 + α * δ / n) * (1 - 2 * α * μ * L / (n * (μ + L)))`. -/
noncomputable def theta (n : ℕ) (μ L α δ : ℝ) : ℝ :=
  2 * (1 + α * δ / (n : ℝ)) * (1 - 2 * α * μ * L / ((n : ℝ) * (μ + L)))

/-- Definitional unfolding of `theta`. -/
theorem theta_def (n : ℕ) (μ L α δ : ℝ) :
    theta n μ L α δ =
      2 * (1 + α * δ / (n : ℝ)) * (1 - 2 * α * μ * L / ((n : ℝ) * (μ + L))) := by
  rfl

/-- Upper endpoint `n * (4 * α * μ * L - n * (μ + L)) / (2 * α * (n * (μ + L) - 2 * α * μ * L))`
for the auxiliary Young parameter `δ`. -/
noncomputable def deltaUpperBound (n : ℕ) (μ L α : ℝ) : ℝ :=
  (n : ℝ) * (4 * α * μ * L - (n : ℝ) * (μ + L)) /
    (2 * α * ((n : ℝ) * (μ + L) - 2 * α * μ * L))

/-- Definitional unfolding of `deltaUpperBound`. -/
theorem deltaUpperBound_def (n : ℕ) (μ L α : ℝ) :
    deltaUpperBound n μ L α =
      (n : ℝ) * (4 * α * μ * L - (n : ℝ) * (μ + L)) /
        (2 * α * ((n : ℝ) * (μ + L) - 2 * α * μ * L)) := by
  rfl

/-- Step-size and Young-parameter validity predicate:
`α ∈ (n (μ + L) / (4 μ L), 2 n / (μ + L))` and `δ ∈ (0, deltaUpperBound n μ L α)`. -/
def IsValidStepSize (n : ℕ) (μ L α δ : ℝ) : Prop :=
  (n : ℝ) * (μ + L) / (4 * μ * L) < α ∧
    α < 2 * (n : ℝ) / (μ + L) ∧
    0 < δ ∧
    δ < deltaUpperBound n μ L α

/-- Definitional unfolding of `IsValidStepSize`. -/
theorem isValidStepSize_def (n : ℕ) (μ L α δ : ℝ) :
    IsValidStepSize n μ L α δ =
      ((n : ℝ) * (μ + L) / (4 * μ * L) < α ∧
        α < 2 * (n : ℝ) / (μ + L) ∧
        0 < δ ∧
        δ < deltaUpperBound n μ L α) := by
  rfl

/-- Logical characterization of `IsValidStepSize`. -/
@[simp, grind =]
theorem isValidStepSize_iff {n : ℕ} {μ L α δ : ℝ} :
    IsValidStepSize n μ L α δ ↔
      (n : ℝ) * (μ + L) / (4 * μ * L) < α ∧
        α < 2 * (n : ℝ) / (μ + L) ∧
        0 < δ ∧
        δ < deltaUpperBound n μ L α :=
  Iff.rfl

/-- Dimension-independent quantization error floor `(8 + 32 n² α̂² L² + 32 n² α̂ L² / δ) Δ²`. -/
noncomputable def quantErrorBound (n : ℕ) (αHat L δ Δ : ℝ) : ℝ :=
  (8 + 32 * (n : ℝ) ^ 2 * αHat ^ 2 * L ^ 2 +
    32 * (n : ℝ) ^ 2 * αHat * L ^ 2 / δ) * Δ ^ 2

/-- Definitional unfolding of `quantErrorBound`. -/
theorem quantErrorBound_def (n : ℕ) (αHat L δ Δ : ℝ) :
    quantErrorBound n αHat L δ Δ =
      (8 + 32 * (n : ℝ) ^ 2 * αHat ^ 2 * L ^ 2 +
        32 * (n : ℝ) ^ 2 * αHat * L ^ 2 / δ) * Δ ^ 2 := by
  rfl

/-- Dimension-corrected quantization error floor `(8 p + 32 n² α̂² L² + 32 n² α̂ L² / δ) Δ²`
accounting for the `p`-dimensional Euclidean ambient space `ℝ^p`. -/
noncomputable def quantErrorBoundDim (p n : ℕ) (αHat L δ Δ : ℝ) : ℝ :=
  (8 * (p : ℝ) + 32 * (n : ℝ) ^ 2 * αHat ^ 2 * L ^ 2 +
    32 * (n : ℝ) ^ 2 * αHat * L ^ 2 / δ) * Δ ^ 2

/-- Definitional unfolding of `quantErrorBoundDim`. -/
theorem quantErrorBoundDim_def (p n : ℕ) (αHat L δ Δ : ℝ) :
    quantErrorBoundDim p n αHat L δ Δ =
      (8 * (p : ℝ) + 32 * (n : ℝ) ^ 2 * αHat ^ 2 * L ^ 2 +
        32 * (n : ℝ) ^ 2 * αHat * L ^ 2 / δ) * Δ ^ 2 := by
  rfl

/-- At dimension `p = 1`, `quantErrorBoundDim 1` coincides with `quantErrorBound`. -/
@[simp]
theorem quantErrorBoundDim_one (n : ℕ) (αHat L δ Δ : ℝ) :
    quantErrorBoundDim 1 n αHat L δ Δ = quantErrorBound n αHat L δ Δ := by
  simp [quantErrorBoundDim_def, quantErrorBound_def]

/-- Zoomed quantization level `Δ_β = Δ₀ / c_r^β` after `β` refinement steps. -/
noncomputable def zoomedQuantLevel (Δ₀ : ℝ) (cr β : ℕ) : ℝ :=
  Δ₀ / (cr : ℝ) ^ β

/-- Definitional unfolding of `zoomedQuantLevel`. -/
theorem zoomedQuantLevel_def (Δ₀ : ℝ) (cr β : ℕ) :
    zoomedQuantLevel Δ₀ cr β = Δ₀ / (cr : ℝ) ^ β := by
  rfl

/-- Initial quantization level `zoomedQuantLevel Δ₀ cr 0 = Δ₀`. -/
@[simp]
theorem zoomedQuantLevel_zero (Δ₀ : ℝ) (cr : ℕ) :
    zoomedQuantLevel Δ₀ cr 0 = Δ₀ := by
  simp [zoomedQuantLevel_def]

end Theorem1Parameters

end Papers.arxiv_2309_04588

end
