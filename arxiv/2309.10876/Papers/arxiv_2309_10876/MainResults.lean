

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross J. Kang, Matthieu Rosenfeld, "On
   Vizing's problem for triangle-free graphs", arXiv:2309.10876,
   https://arxiv.org/abs/2309.10876. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10876.CountingBound
public import Papers.arxiv_2309_10876.PropertyP

import PaperLib.Combinatorics.SimpleGraph.AlonTarsi

/-!
# Vizing's Problem for Triangle-Free Graphs: Main Local, List, and Chromatic Bounds

Formalization (under standard Lean axioms) of the main counting lemma under Property `(P)`, the
local
`(⌈(deg + 1) / 2⌉ + 1)`-list-colouring theorem for minimum degree at least `524`, the list-chromatic
and chromatic resolution of Vizing's triangle-free conjecture for maximum degree `Δ ≥ 524`,
Vizing's triangle-free extremal chromatic function `χ_{ω = 2}(Δ)` and Molloy's asymptotic
`(1 + o(1)) Δ / log Δ` theorem via Hurley and Pirot's method, the Alon--Tarsi bipartite local
list-colouring bound, the `5`-regular (`Δ = 5`) and `C₄`-free open conjectures, and a joint
intended-domain non-vacuity witness on `K_{524, 524}`, from Ross J. Kang and Matthieu Rosenfeld,
*On Vizing's problem for triangle-free graphs* (`arXiv:2309.10876`,
`vizingq.tex`).

## Main declarations

- **Counting lemma under `HasPropertyP` and nominal-degree `HasPropertyPAt` bridges**:
  - `SimpleGraph.HasPropertyP.listColoringCount_induce_compl_mul_le`,
    `SimpleGraph.HasPropertyP.listColoringCount_induce_compl_pos`,
    `SimpleGraph.HasPropertyP.le_div_listColoringCount_induce_compl`,
    `SimpleGraph.HasPropertyP.le_div_listColoringCount_induce_compl_of_minDegree`,
    `SimpleGraph.HasPropertyP.hasListColoring`,
    `SimpleGraph.HasPropertyPAt.hasListColoring_of_maxDegree_le`,
    `SimpleGraph.HasPropertyPAt.isImproperChoosable_zero_of_maxDegree_le`.
- **Local `(k ∘ deg)`-list-colouring for minimum degree `≥ 524`**:
  - `SimpleGraph.hasListColoring_of_cliqueFree_three_of_forall_524_le_degree`,
    `SimpleGraph.hasListColoring_of_cliqueFree_three_of_524_le_minDegree`.
- **Main maximum-degree list-colouring, choosability, and chromatic bounds (`Δ ≥ 524`)**:
  - `SimpleGraph.hasListColoring_of_cliqueFree_three_of_maxDegree_le_of_524_le`,
    `SimpleGraph.isImproperChoosable_zero_ceil_half_add_one_of_cliqueFree_three_of_524_le`,
    `SimpleGraph.chromaticNumber_le_ceil_half_add_one_of_cliqueFree_three_of_524_le`,
    `SimpleGraph.satisfiesVizingTriangleFreeBound_of_524_le_maxDegree`.
- **Extremal function `maxChromaticTriangleFree` and Molloy's `(1 + o(1)) Δ / log Δ` bound**:
  - `SimpleGraph.maxChromaticTriangleFree`, `SimpleGraph.maxChromaticTriangleFree_def`,
    `SimpleGraph.chromaticNumber_toNat_le_maxChromaticTriangleFree`,
    `SimpleGraph.chromaticNumber_le_maxChromaticTriangleFree`,
    `SimpleGraph.maxChromaticTriangleFree_le_add_one`,
    `SimpleGraph.maxChromaticTriangleFree_zero`,
    `SimpleGraph.maxChromaticTriangleFree_one`,
    `SimpleGraph.maxChromaticTriangleFree_two`,
    `SimpleGraph.maxChromaticTriangleFree_three`,
    `SimpleGraph.maxChromaticTriangleFree_le_vizingTriangleFreeBound_of_524_le`,
    `SimpleGraph.eventually_isImproperChoosable_molloy`,
    `SimpleGraph.eventually_chromaticNumber_le_molloy`,
    `SimpleGraph.exists_isLittleO_chromaticNumber_le_molloy`.
- **Bipartite local `(⌈deg / 2⌉ + 1)`-list-colouring bound**:
  - `SimpleGraph.IsBipartite.hasListColoring_of_isLocalListAssignment_ceil_half_add_one`.
- **`5`-regular (`Δ = 5`) and `C₄`-free Vizing conjectures, reductions, and sharpness**:
  - `SimpleGraph.VizingTriangleFreeFiveRegularConjecture`,
    `SimpleGraph.vizingTriangleFreeFiveRegularConjecture_def`,
    `SimpleGraph.vizingTriangleFreeFiveRegularConjecture_iff_forall_fintype`,
    `SimpleGraph.VizingTriangleFreeConjecture.vizingTriangleFreeFiveRegularConjecture`,
  - `SimpleGraph.SatisfiesC4FreeVizingBound`, `SimpleGraph.satisfiesC4FreeVizingBound_def`,
    `SimpleGraph.satisfiesC4FreeVizingBound_iff`,
    `SimpleGraph.Iso.satisfiesC4FreeVizingBound_iff`,
    `SimpleGraph.C4FreeVizingConjecture`, `SimpleGraph.c4FreeVizingConjecture_def`,
    `SimpleGraph.c4FreeVizingConjecture_iff_forall_fintype`,
    `SimpleGraph.satisfiesC4FreeVizingBound_of_isBipartite`,
    `SimpleGraph.satisfiesC4FreeVizingBound_of_maxDegree_le_four`,
    `SimpleGraph.free_cycleGraph_four_cycleGraph_five`,
    `SimpleGraph.satisfiesC4FreeVizingBound_cycleGraph_five`,
    `SimpleGraph.not_free_cycleGraph_four_top_fin_four`.
- **Joint intended-domain non-vacuity witness on `K_{524, 524}`**:
  - `SimpleGraph.joint_nonvacuity_completeBipartiteGraph_524`.

## Source correspondence

Corresponds to `vizingq.tex`:
- `\label{thm:molloy}` (lines 46–48) and Footnote 1 (`\chi_{\omega=2}(\Delta)`, lines 56–57):
  `SimpleGraph.maxChromaticTriangleFree`, `SimpleGraph.maxChromaticTriangleFree_def`,
  `SimpleGraph.chromaticNumber_toNat_le_maxChromaticTriangleFree`,
  `SimpleGraph.chromaticNumber_le_maxChromaticTriangleFree`,
  `SimpleGraph.maxChromaticTriangleFree_zero`, `SimpleGraph.maxChromaticTriangleFree_one`,
  `SimpleGraph.maxChromaticTriangleFree_two`, `SimpleGraph.maxChromaticTriangleFree_three`,
  `SimpleGraph.eventually_isImproperChoosable_molloy`,
  `SimpleGraph.eventually_chromaticNumber_le_molloy`,
  `SimpleGraph.exists_isLittleO_chromaticNumber_le_molloy`.
- `\label{conj:exact}` (lines 59–61): imported canonically from
  `PaperLib.Combinatorics.SimpleGraph.ReedConjecture` as
  `SimpleGraph.SatisfiesVizingTriangleFreeBound` and `SimpleGraph.VizingTriangleFreeConjecture`.
- `\label{conj:exactsmallest}` (lines 72–74):
  `SimpleGraph.VizingTriangleFreeFiveRegularConjecture`,
  `SimpleGraph.vizingTriangleFreeFiveRegularConjecture_def`,
  `SimpleGraph.vizingTriangleFreeFiveRegularConjecture_iff_forall_fintype`,
  `SimpleGraph.VizingTriangleFreeConjecture.vizingTriangleFreeFiveRegularConjecture`.
- `\label{thm:main}` (lines 28, 81–83, and list-chromatic strengthening on line 144):
  `SimpleGraph.hasListColoring_of_cliqueFree_three_of_maxDegree_le_of_524_le`,
  `SimpleGraph.isImproperChoosable_zero_ceil_half_add_one_of_cliqueFree_three_of_524_le`,
  `SimpleGraph.chromaticNumber_le_ceil_half_add_one_of_cliqueFree_three_of_524_le`,
  `SimpleGraph.satisfiesVizingTriangleFreeBound_of_524_le_maxDegree`,
  `SimpleGraph.maxChromaticTriangleFree_le_vizingTriangleFreeBound_of_524_le`.
- `\label{thm:mainlocal}` (lines 138–142):
  `SimpleGraph.hasListColoring_of_cliqueFree_three_of_forall_524_le_degree`,
  `SimpleGraph.hasListColoring_of_cliqueFree_three_of_524_le_minDegree`.
- Section 2 counting lemma under Property `(P)` (`\label{sec:main}`, lines 159–164, strictly
  generalized without `Monotone k`):
  `SimpleGraph.HasPropertyP.listColoringCount_induce_compl_mul_le`,
  `SimpleGraph.HasPropertyP.listColoringCount_induce_compl_pos`,
  `SimpleGraph.HasPropertyP.le_div_listColoringCount_induce_compl`,
  `SimpleGraph.HasPropertyP.le_div_listColoringCount_induce_compl_of_minDegree`,
  `SimpleGraph.HasPropertyP.hasListColoring`.
- `\label{thm:zdenekobs}` (lines 250–257, via
  `SimpleGraph.IsBipartite.hasListColoring_of_ceil_half_degree_add_one_le` from
  `PaperLib.Combinatorics.SimpleGraph.AlonTarsi`):
  `SimpleGraph.IsBipartite.hasListColoring_of_isLocalListAssignment_ceil_half_add_one`.
- `\label{conj:C4}` (lines 506–508):
  `SimpleGraph.SatisfiesC4FreeVizingBound`, `SimpleGraph.C4FreeVizingConjecture`,
  `SimpleGraph.c4FreeVizingConjecture_iff_forall_fintype`,
  `SimpleGraph.satisfiesC4FreeVizingBound_of_isBipartite`,
  `SimpleGraph.satisfiesC4FreeVizingBound_of_maxDegree_le_four`,
  `SimpleGraph.free_cycleGraph_four_cycleGraph_five`,
  `SimpleGraph.satisfiesC4FreeVizingBound_cycleGraph_five`,
  `SimpleGraph.not_free_cycleGraph_four_top_fin_four`.
-/

@[expose] public section

open scoped Finset Asymptotics

namespace Papers.arxiv_2309_10876

open SimpleGraph

/-! ### 1. Counting Lemma under Property `(P)` and Nominal-Degree Bridges -/

section PropertyPCounting

variable {V α : Type*}

/-- **Multiplicative vertex-deletion counting bound under `HasPropertyP`.**
For any finite triangle-free graph `G` whose vertices all have degree at least `Δ₀` and any local
`(k ∘ deg)`-list-assignment `L`, if `(Δ₀, ℓ, t, k)` satisfies Property `(P)` (without requiring
monotonicity of `k`), then deleting any vertex `v` shrinks the proper `L`-colouring count by at
least a factor of `ℓ`: `ℓ * |C_L(G - v)| ≤ |C_L(G)|`. -/
theorem HasPropertyP.listColoringCount_induce_compl_mul_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ₀ ℓ t : ℕ} {k : ℕ → ℕ} {L : V → Finset α}
    (hP : HasPropertyP Δ₀ ℓ t k) (hcf : G.CliqueFree 3) (hmin : ∀ w : V, Δ₀ ≤ G.degree w)
    (hL : IsLocalListAssignment G k L) (v : V) :
    ℓ * listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) ≤
      listColoringCount G L :=
  listColoringCount_induce_compl_mul_le_of_isLocalListAssignment hcf hmin hL hP.t_pos
    (hP.hasPropertyPAt le_rfl).t_lt_ell
    (fun _ hδ ↦ (hP.hasPropertyPAt hδ).ell_lt_k)
    (fun _ hδ ↦ (hP.hasPropertyPAt hδ).k_lt_delta)
    (fun _ hδ ↦ hP.le_hurleyPirotConvexFn hδ) v

/-- Under `HasPropertyP Δ₀ ℓ t k`, for any finite triangle-free graph `G` with degrees at least
`Δ₀` and any local `(k ∘ deg)`-list-assignment `L`, the vertex-deleted subgraph `G - v` admits
strictly positively many proper `L`-colourings (`0 < |C_L(G - v)|`). -/
theorem HasPropertyP.listColoringCount_induce_compl_pos [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ₀ ℓ t : ℕ} {k : ℕ → ℕ} {L : V → Finset α}
    (hP : HasPropertyP Δ₀ ℓ t k) (hcf : G.CliqueFree 3) (hmin : ∀ w : V, Δ₀ ≤ G.degree w)
    (hL : IsLocalListAssignment G k L) (v : V) :
    0 < listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) := by
  classical
  exact listColoringCount_pos_of_nominalDegree
    ((G.cliqueFree_induce_iff ({v}ᶜ : Set V) 3).mpr hcf.cliqueFreeOn)
    (fun u ↦ (Copy.induce G ({v}ᶜ : Set V)).degree_le u)
    (fun u ↦ isLocalListAssignment_iff.mp hL u.1)
    hP.t_pos (hP.hasPropertyPAt le_rfl).t_lt_ell
    (fun u ↦ (hP.hasPropertyPAt (hmin u.1)).ell_lt_k)
    (fun u ↦ (hP.hasPropertyPAt (hmin u.1)).k_lt_delta)
    (fun u ↦ hP.le_hurleyPirotConvexFn (hmin u.1))

/-- **Ratio counting bound under `HasPropertyP`.**
For any finite triangle-free graph `G` whose vertices all have degree at least `Δ₀`, any local
`(k ∘ deg)`-list-assignment `L`, and any `v : V`, `HasPropertyP Δ₀ ℓ t k` implies
`(ℓ : ℝ) ≤ |C_L(G)| / |C_L(G - v)|` with strictly positive denominator. -/
theorem HasPropertyP.le_div_listColoringCount_induce_compl [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ₀ ℓ t : ℕ} {k : ℕ → ℕ} {L : V → Finset α}
    (hP : HasPropertyP Δ₀ ℓ t k) (hcf : G.CliqueFree 3) (hmin : ∀ w : V, Δ₀ ≤ G.degree w)
    (hL : IsLocalListAssignment G k L) (v : V) :
    (ℓ : ℝ) ≤ (listColoringCount G L : ℝ) /
      (listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) : ℝ) := by
  have hden : 0 < (listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) : ℝ) :=
    Nat.cast_pos.mpr (hP.listColoringCount_induce_compl_pos hcf hmin hL v)
  rw [le_div_iff₀ hden]
  exact_mod_cast hP.listColoringCount_induce_compl_mul_le hcf hmin hL v

/-- Minimum-degree form of `HasPropertyP.le_div_listColoringCount_induce_compl`: if
`Δ₀ ≤ G.minDegree`, then for every vertex `v : V`, `(ℓ : ℝ) ≤ |C_L(G)| / |C_L(G - v)|`. -/
theorem HasPropertyP.le_div_listColoringCount_induce_compl_of_minDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ₀ ℓ t : ℕ} {k : ℕ → ℕ} {L : V → Finset α}
    (hP : HasPropertyP Δ₀ ℓ t k) (hcf : G.CliqueFree 3) (hmin : Δ₀ ≤ G.minDegree)
    (hL : IsLocalListAssignment G k L) (v : V) :
    (ℓ : ℝ) ≤ (listColoringCount G L : ℝ) /
      (listColoringCount (G.induce ({v}ᶜ : Set V)) (fun u ↦ L u.1) : ℝ) :=
  hP.le_div_listColoringCount_induce_compl hcf
    (fun w ↦ hmin.trans (G.minDegree_le_degree w)) hL v

/-- Under `HasPropertyP Δ₀ ℓ t k`, every finite triangle-free graph `G` whose vertices all have
degree at least `Δ₀` admits a proper `L`-list colouring for any local `(k ∘ deg)`-list-assignment
`L`. -/
theorem HasPropertyP.hasListColoring [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ₀ ℓ t : ℕ} {k : ℕ → ℕ} {L : V → Finset α} (hP : HasPropertyP Δ₀ ℓ t k)
    (hcf : G.CliqueFree 3) (hmin : ∀ w : V, Δ₀ ≤ G.degree w)
    (hL : IsLocalListAssignment G k L) :
    G.HasListColoring L :=
  hasListColoring_of_isLocalListAssignment hcf hmin hL hP.t_pos
    (hP.hasPropertyPAt le_rfl).t_lt_ell
    (fun _ hδ ↦ (hP.hasPropertyPAt hδ).ell_lt_k)
    (fun _ hδ ↦ (hP.hasPropertyPAt hδ).k_lt_delta)
    (fun _ hδ ↦ hP.le_hurleyPirotConvexFn hδ)

/-- Pointwise nominal-degree bridge: if `HasPropertyPAt Δ ℓ t K` holds, then every finite
triangle-free graph `G` of maximum degree at most `Δ` admits a proper `L`-list colouring whenever
`K ≤ #(L v)` at every vertex `v : V`. -/
theorem HasPropertyPAt.hasListColoring_of_maxDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ ℓ t K : ℕ} {L : V → Finset α} (hP : HasPropertyPAt Δ ℓ t K)
    (hcf : G.CliqueFree 3) (hΔ : G.maxDegree ≤ Δ) (hL : ∀ v : V, K ≤ #(L v)) :
    G.HasListColoring L :=
  hasListColoring_of_nominalDegree (d := fun _ : V ↦ Δ) (k := fun _ : ℕ ↦ K) hcf
    (fun w ↦ (G.degree_le_maxDegree w).trans hΔ) hL hP.t_pos hP.t_lt_ell
    (fun _ ↦ hP.ell_lt_k) (fun _ ↦ hP.k_lt_delta) (fun _ ↦ hP.le_hurleyPirotConvexFn)

/-- Pointwise choosability bridge: if `HasPropertyPAt Δ ℓ t K` holds, then every finite
triangle-free graph `G` of maximum degree at most `Δ` is properly `K`-choosable
(`G.IsImproperChoosable 0 K`). -/
theorem HasPropertyPAt.isImproperChoosable_zero_of_maxDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ ℓ t K : ℕ} (hP : HasPropertyPAt Δ ℓ t K)
    (hcf : G.CliqueFree 3) (hΔ : G.maxDegree ≤ Δ) :
    G.IsImproperChoosable 0 K := by
  rw [isImproperChoosable_iff]
  intro L hL
  obtain ⟨c, hc⟩ := hasListColoring_iff.mp
    (hP.hasListColoring_of_maxDegree_le hcf hΔ fun v ↦ (hL v).ge)
  exact ⟨c, isImproperListColoring_iff.mpr
    ⟨hc, isImproperColoring_zero_iff.mpr fun _ _ hadj ↦ c.valid hadj⟩⟩

private lemma colorable_of_isImproperChoosable_zero {G : SimpleGraph V} {K : ℕ}
    (h : G.IsImproperChoosable 0 K) : G.Colorable K := by
  obtain ⟨c, hc⟩ := isImproperChoosable_iff.mp h (fun _ ↦ Finset.range K)
    (fun _ ↦ Finset.card_range K)
  obtain ⟨hcL, hc0⟩ := isImproperListColoring_iff.mp hc
  have hvalid := isImproperColoring_zero_iff.mp hc0
  refine ⟨Coloring.mk (fun v ↦ ⟨c v, Finset.mem_range.mp (hcL v)⟩) ?_⟩
  intro u w hadj heq
  exact hvalid hadj (congrArg Fin.val heq)

private lemma chromaticNumber_le_of_isImproperChoosable_zero {G : SimpleGraph V} {K : ℕ}
    (h : G.IsImproperChoosable 0 K) : G.chromaticNumber ≤ (K : ℕ) :=
  chromaticNumber_le_iff_colorable.mpr (colorable_of_isImproperChoosable_zero h)

private lemma chromaticNumber_toNat_le_of_isImproperChoosable_zero [Finite V]
    {G : SimpleGraph V} {K : ℕ} (h : G.IsImproperChoosable 0 K) :
    G.chromaticNumber.toNat ≤ K := by
  have := Fintype.ofFinite V
  have hle : G.chromaticNumber ≤ (K : ℕ) := chromaticNumber_le_of_isImproperChoosable_zero h
  have hne : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, G.colorable_of_fintype⟩
  rw [← ENat.natCast_toNat hne] at hle
  exact_mod_cast hle

end PropertyPCounting

/-! ### 2. Local `(⌈(deg + 1) / 2⌉ + 1)`-List-Colouring for Minimum Degree at Least `524` -/

section MainLocalBound

variable {V α : Type*} [Fintype V]

/-- **Local `(⌈(deg + 1) / 2⌉ + 1)`-list-colouring theorem (vertexwise degree form).**
Every finite triangle-free graph `G` with `524 ≤ G.degree v` at every vertex `v` admits a proper
`L`-list colouring for any `(k ∘ deg)`-list-assignment `L` with
`k(x) = ⌈((x : ℝ) + 1) / 2⌉₊ + 1`. -/
theorem hasListColoring_of_cliqueFree_three_of_forall_524_le_degree {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hcf : G.CliqueFree 3)
    (hmin : ∀ v : V, 524 ≤ G.degree v)
    (hL : IsLocalListAssignment G (fun x : ℕ ↦ ⌈((x : ℝ) + 1) / 2⌉₊ + 1) L) :
    G.HasListColoring L :=
  hasPropertyP_524_8_1_ceil.hasListColoring hcf hmin hL

/-- **Local `(⌈(deg + 1) / 2⌉ + 1)`-list-colouring theorem (`minDegree` form).**
Every finite triangle-free graph `G` of minimum degree `524 ≤ G.minDegree` admits a proper `L`-list
colouring for any `(k ∘ deg)`-list-assignment `L` with `k(x) = ⌈((x : ℝ) + 1) / 2⌉₊ + 1`. -/
theorem hasListColoring_of_cliqueFree_three_of_524_le_minDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hcf : G.CliqueFree 3) (hmin : 524 ≤ G.minDegree)
    (hL : IsLocalListAssignment G (fun x : ℕ ↦ ⌈((x : ℝ) + 1) / 2⌉₊ + 1) L) :
    G.HasListColoring L :=
  hasListColoring_of_cliqueFree_three_of_forall_524_le_degree hcf
    (fun v ↦ hmin.trans (G.minDegree_le_degree v)) hL

end MainLocalBound

/-! ### 3. Vizing's Triangle-Free Bound for Maximum Degree `Δ ≥ 524` -/

section MainMaxDegreeBound

variable {V α : Type*} [Fintype V]

/-- **Uniform list-colouring theorem for triangle-free graphs (`Δ ≥ 524`).**
Every finite triangle-free graph `G` with `G.maxDegree ≤ Δ` and `524 ≤ Δ` admits a proper `L`-list
colouring whenever `⌈((Δ : ℝ) + 1) / 2⌉₊ + 1 ≤ #(L v)` for every vertex `v : V`. -/
theorem hasListColoring_of_cliqueFree_three_of_maxDegree_le_of_524_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} {L : V → Finset α} (hcf : G.CliqueFree 3)
    (hΔ_le : G.maxDegree ≤ Δ) (h524 : 524 ≤ Δ)
    (hL : ∀ v : V, ⌈((Δ : ℝ) + 1) / 2⌉₊ + 1 ≤ #(L v)) :
    G.HasListColoring L :=
  (hasPropertyP_524_8_1_ceil.hasPropertyPAt h524).hasListColoring_of_maxDegree_le hcf hΔ_le hL

/-- **List-chromatic choosability bound for triangle-free graphs (`Δ ≥ 524`).**
Every finite triangle-free graph `G` with `G.maxDegree ≤ Δ` and `524 ≤ Δ` is properly
`(⌈((Δ : ℝ) + 1) / 2⌉₊ + 1)`-choosable (`G.IsImproperChoosable 0 (⌈((Δ : ℝ) + 1) / 2⌉₊ + 1)`). -/
theorem isImproperChoosable_zero_ceil_half_add_one_of_cliqueFree_three_of_524_le
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hcf : G.CliqueFree 3)
    (hΔ_le : G.maxDegree ≤ Δ) (h524 : 524 ≤ Δ) :
    G.IsImproperChoosable 0 (⌈((Δ : ℝ) + 1) / 2⌉₊ + 1) :=
  (hasPropertyP_524_8_1_ceil.hasPropertyPAt h524).isImproperChoosable_zero_of_maxDegree_le
    hcf hΔ_le

/-- **Chromatic bound for triangle-free graphs of maximum degree `Δ ≥ 524`.**
Every finite triangle-free graph `G` with `G.maxDegree ≤ Δ` and `524 ≤ Δ` satisfies
`G.chromaticNumber ≤ ⌈((Δ : ℝ) + 1) / 2⌉₊ + 1`. -/
theorem chromaticNumber_le_ceil_half_add_one_of_cliqueFree_three_of_524_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hcf : G.CliqueFree 3) (hΔ_le : G.maxDegree ≤ Δ)
    (h524 : 524 ≤ Δ) :
    G.chromaticNumber ≤ (⌈((Δ : ℝ) + 1) / 2⌉₊ + 1 : ℕ) :=
  chromaticNumber_le_of_isImproperChoosable_zero
    (isImproperChoosable_zero_ceil_half_add_one_of_cliqueFree_three_of_524_le hcf hΔ_le h524)

/-- **Resolution of Vizing's triangle-free conjecture for `524 ≤ G.maxDegree`.**
Every finite simple graph `G` of maximum degree at least `524` satisfies
`SimpleGraph.SatisfiesVizingTriangleFreeBound`. -/
theorem satisfiesVizingTriangleFreeBound_of_524_le_maxDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : 524 ≤ G.maxDegree) :
    G.SatisfiesVizingTriangleFreeBound := by
  rw [satisfiesVizingTriangleFreeBound_iff, ← ceil_half_add_one_add_one_eq_vizingTriangleFreeBound]
  intro hcf
  exact chromaticNumber_le_ceil_half_add_one_of_cliqueFree_three_of_524_le hcf le_rfl hΔ

end MainMaxDegreeBound

/-! ### 4. Extremal Function `χ_{ω = 2}(Δ)` and Molloy's `(1 + o(1)) Δ / log Δ` Theorem -/

section MolloyAndExtremalFunction

universe u

private def isoMapEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding :=
  ⟨e, fun {a b} ↦
    ⟨fun ⟨_, _, _, hadj, ha, hb⟩ ↦ by
      rw [← e.injective ha, ← e.injective hb]
      exact hadj,
     fun hadj ↦ ⟨fun h ↦ G.ne_of_adj hadj (e.injective h), a, b, hadj, rfl, rfl⟩⟩⟩

private lemma cliqueFree_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : G.CliqueFree k ↔ H.CliqueFree k := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · refine h (s.map e.symm.toEquiv.toEmbedding) ⟨fun a ha b hb hab ↦ ?_, by simpa using hs.2⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact e.symm.map_adj_iff.mpr (hs.1 ha' hb' fun hEq ↦ hab (congrArg e.symm hEq))
  · refine h (s.map e.toEquiv.toEmbedding) ⟨fun a ha b hb hab ↦ ?_, by simpa using hs.2⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact e.map_adj_iff.mpr (hs.1 ha' hb' fun hEq ↦ hab (congrArg e hEq))

private lemma isRegularOfDegree_completeBipartiteGraph (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin n) (Fin n)).IsRegularOfDegree n := by
  rintro (i | j)
  · rw [← card_neighborFinset_eq_degree]
    have hnb : (completeBipartiteGraph (Fin n) (Fin n)).neighborFinset (Sum.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x <;> simp [mem_neighborFinset]
    rw [hnb, Finset.card_map, Finset.card_fin]
  · rw [← card_neighborFinset_eq_degree]
    have hnb : (completeBipartiteGraph (Fin n) (Fin n)).neighborFinset (Sum.inr j) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; cases x <;> simp [mem_neighborFinset]
    rw [hnb, Finset.card_map, Finset.card_fin]

/-- **Vizing's triangle-free extremal chromatic function** `χ_{ω = 2}(Δ)`: the supremum of `χ(G)`
over all finite triangle-free simple graphs `G` of maximum degree equal to `Δ`. -/
noncomputable def maxChromaticTriangleFree (Δ : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.CliqueFree 3 ∧ (∃ _ : DecidableRel G.Adj, G.maxDegree = Δ) ∧ G.chromaticNumber = (k : ℕ)}

/-- Definitional expansion of `SimpleGraph.maxChromaticTriangleFree`. -/
lemma maxChromaticTriangleFree_def (Δ : ℕ) :
    maxChromaticTriangleFree Δ =
      sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.CliqueFree 3 ∧ (∃ _ : DecidableRel G.Adj, G.maxDegree = Δ) ∧
          G.chromaticNumber = (k : ℕ)} :=
  rfl

private lemma le_add_one_of_mem_maxChromaticTriangleFreeSet {Δ k : ℕ}
    (hk : k ∈ {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.CliqueFree 3 ∧ (∃ _ : DecidableRel G.Adj, G.maxDegree = Δ) ∧
        G.chromaticNumber = (m : ℕ)}) :
    k ≤ Δ + 1 := by
  rcases hk with ⟨n, G, _, ⟨inst, hΔ⟩, hχ⟩
  have hle : G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
    G.chromaticNumber_le_degeneracy_add_one.trans
      (by have := G.degeneracy_le_maxDegree; exact_mod_cast Nat.add_le_add_right this 1)
  rw [hχ, hΔ] at hle
  exact_mod_cast hle

private lemma bddAbove_maxChromaticTriangleFreeSet (Δ : ℕ) :
    BddAbove {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.CliqueFree 3 ∧ (∃ _ : DecidableRel G.Adj, G.maxDegree = Δ) ∧
        G.chromaticNumber = (k : ℕ)} :=
  ⟨Δ + 1, fun _ ↦ le_add_one_of_mem_maxChromaticTriangleFreeSet⟩

private lemma mem_maxChromaticTriangleFreeSet_of_fintype {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {Δ : ℕ} (hcf : G.CliqueFree 3)
    (hΔ : G.maxDegree = Δ) :
    G.chromaticNumber.toNat ∈ {k : ℕ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      H.CliqueFree 3 ∧ (∃ _ : DecidableRel H.Adj, H.maxDegree = Δ) ∧
        H.chromaticNumber = (k : ℕ)} := by
  classical
  let e := Fintype.equivFin W
  let H : SimpleGraph (Fin (Fintype.card W)) := G.map e.toEmbedding
  let φ : G ≃g H := isoMapEquiv G e
  have hne : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card W, G.colorable_of_fintype⟩
  exact ⟨Fintype.card W, H, (cliqueFree_congr φ).mp hcf,
    ⟨inferInstance, φ.symm.maxDegree_eq.trans hΔ⟩,
    (chromaticNumber_congr φ.symm).trans (ENat.natCast_toNat hne).symm⟩

private lemma nonempty_maxChromaticTriangleFreeSet (Δ : ℕ) :
    {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.CliqueFree 3 ∧ (∃ _ : DecidableRel G.Adj, G.maxDegree = Δ) ∧
        G.chromaticNumber = (k : ℕ)}.Nonempty := by
  classical
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · have hcf : (⊥ : SimpleGraph (Fin 1)).CliqueFree 3 := by
      intro s hs
      have hcard := s.card_le_univ
      rw [hs.2, Fintype.card_fin] at hcard
      omega
    have hmax : (⊥ : SimpleGraph (Fin 1)).maxDegree = 0 :=
      (⊥ : SimpleGraph (Fin 1)).maxDegree_of_subsingleton
    exact ⟨_, mem_maxChromaticTriangleFreeSet_of_fintype hcf hmax⟩
  · let G := completeBipartiteGraph (Fin Δ) (Fin Δ)
    have hcf : G.CliqueFree 3 :=
      (IsBipartite.completeBipartiteGraph (Fin Δ) (Fin Δ)).cliqueFree (by omega : 2 < 3)
    have : Nonempty (Fin Δ ⊕ Fin Δ) := ⟨Sum.inl ⟨0, hΔ⟩⟩
    have hmax : G.maxDegree = Δ := (isRegularOfDegree_completeBipartiteGraph Δ).maxDegree_eq
    exact ⟨_, mem_maxChromaticTriangleFreeSet_of_fintype hcf hmax⟩

private lemma maxChromaticTriangleFree_mem_set (Δ : ℕ) :
    maxChromaticTriangleFree Δ ∈ {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.CliqueFree 3 ∧ (∃ _ : DecidableRel G.Adj, G.maxDegree = Δ) ∧
        G.chromaticNumber = (k : ℕ)} := by
  rw [maxChromaticTriangleFree_def]
  exact Nat.sSup_mem (nonempty_maxChromaticTriangleFreeSet Δ)
    (bddAbove_maxChromaticTriangleFreeSet Δ)

/-- Every finite triangle-free graph `G` of maximum degree `Δ` satisfies
`G.chromaticNumber.toNat ≤ maxChromaticTriangleFree Δ`. -/
theorem chromaticNumber_toNat_le_maxChromaticTriangleFree {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {Δ : ℕ} (hcf : G.CliqueFree 3)
    (hΔ : G.maxDegree = Δ) :
    G.chromaticNumber.toNat ≤ maxChromaticTriangleFree Δ := by
  rw [maxChromaticTriangleFree_def]
  exact le_csSup (bddAbove_maxChromaticTriangleFreeSet Δ)
    (mem_maxChromaticTriangleFreeSet_of_fintype hcf hΔ)

/-- Every finite triangle-free graph `G` of maximum degree `Δ` satisfies
`G.chromaticNumber ≤ (maxChromaticTriangleFree Δ : ℕ)`. -/
theorem chromaticNumber_le_maxChromaticTriangleFree {W : Type*} [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {Δ : ℕ} (hcf : G.CliqueFree 3)
    (hΔ : G.maxDegree = Δ) :
    G.chromaticNumber ≤ (maxChromaticTriangleFree Δ : ℕ) := by
  have hne : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card W, G.colorable_of_fintype⟩
  rw [← ENat.natCast_toNat hne]
  exact_mod_cast chromaticNumber_toNat_le_maxChromaticTriangleFree hcf hΔ

/-- Trivial greedy upper bound on `SimpleGraph.maxChromaticTriangleFree`:
`maxChromaticTriangleFree Δ ≤ Δ + 1` for every `Δ : ℕ`. -/
theorem maxChromaticTriangleFree_le_add_one (Δ : ℕ) :
    maxChromaticTriangleFree Δ ≤ Δ + 1 := by
  rw [maxChromaticTriangleFree_def]
  exact csSup_le (nonempty_maxChromaticTriangleFreeSet Δ) fun _ ↦
    le_add_one_of_mem_maxChromaticTriangleFreeSet

/-- At `Δ = 0`, `maxChromaticTriangleFree 0 = 1` (attained by `⊥ : SimpleGraph (Fin 1)`). -/
@[simp, grind =]
theorem maxChromaticTriangleFree_zero : maxChromaticTriangleFree 0 = 1 := by
  refine le_antisymm (maxChromaticTriangleFree_le_add_one 0) ?_
  have hcf : (⊥ : SimpleGraph (Fin 1)).CliqueFree 3 := by
    intro s hs
    have hcard := s.card_le_univ
    rw [hs.2, Fintype.card_fin] at hcard
    omega
  have hle := chromaticNumber_le_maxChromaticTriangleFree hcf
    (⊥ : SimpleGraph (Fin 1)).maxDegree_of_subsingleton
  rw [chromaticNumber_bot] at hle
  exact_mod_cast hle

private lemma two_le_maxChromaticTriangleFree {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    2 ≤ maxChromaticTriangleFree Δ := by
  classical
  let G := completeBipartiteGraph (Fin Δ) (Fin Δ)
  have hcf : G.CliqueFree 3 :=
    (IsBipartite.completeBipartiteGraph (Fin Δ) (Fin Δ)).cliqueFree (by omega : 2 < 3)
  have : Nonempty (Fin Δ ⊕ Fin Δ) := ⟨Sum.inl ⟨0, hΔ⟩⟩
  have hmax : G.maxDegree = Δ := (isRegularOfDegree_completeBipartiteGraph Δ).maxDegree_eq
  have hadj : G.Adj (Sum.inl ⟨0, hΔ⟩) (Sum.inr ⟨0, hΔ⟩) := by simp [G]
  have hnot1 : ¬ G.Colorable 1 := fun ⟨c⟩ ↦ c.valid hadj (Subsingleton.elim _ _)
  have hle := chromaticNumber_le_maxChromaticTriangleFree hcf hmax
  by_contra hlt
  push Not at hlt
  exact hnot1 (chromaticNumber_le_iff_colorable.mp
    (hle.trans (by exact_mod_cast Nat.le_of_lt_succ hlt :
      (maxChromaticTriangleFree Δ : ℕ∞) ≤ (1 : ℕ))))

/-- At `Δ = 1`, `maxChromaticTriangleFree 1 = 2` (attained by `K_{1, 1}`). -/
@[simp, grind =]
theorem maxChromaticTriangleFree_one : maxChromaticTriangleFree 1 = 2 :=
  le_antisymm (maxChromaticTriangleFree_le_add_one 1) (two_le_maxChromaticTriangleFree le_rfl)

/-- At `Δ = 2`, `maxChromaticTriangleFree 2 = 3` (attained by `cycleGraph 5`). -/
@[simp, grind =]
theorem maxChromaticTriangleFree_two : maxChromaticTriangleFree 2 = 3 := by
  refine le_antisymm (maxChromaticTriangleFree_le_add_one 2) ?_
  have hle := chromaticNumber_le_maxChromaticTriangleFree
    cliqueFree_cycleGraph_five_three maxDegree_cycleGraph_five
  rw [chromaticNumber_cycleGraph_five_eq_vizingTriangleFreeBound, maxDegree_cycleGraph_five,
    vizingTriangleFreeBound_def] at hle
  exact_mod_cast hle

/-- At `Δ = 3`, `maxChromaticTriangleFree 3 = 3` (attained by the Petersen graph
`kneserGraph (Fin 5) 2` and bounded above by Brooks' theorem). -/
@[simp, grind =]
theorem maxChromaticTriangleFree_three : maxChromaticTriangleFree 3 = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨n, G, hcf, ⟨inst, hΔ⟩, hχ⟩ := maxChromaticTriangleFree_mem_set 3
    have hv := satisfiesVizingTriangleFreeBound_iff.mp
      (@satisfiesVizingTriangleFreeBound_of_maxDegree_le_four _ _ G inst (by omega)) hcf
    rw [hχ, hΔ, vizingTriangleFreeBound_def] at hv
    exact_mod_cast hv
  · have hle := chromaticNumber_le_maxChromaticTriangleFree
      cliqueFree_kneserGraph_fin_five_two_three maxDegree_kneserGraph_fin_five_two
    rw [chromaticNumber_kneserGraph_fin_five_two_eq_vizingTriangleFreeBound,
      maxDegree_kneserGraph_fin_five_two, vizingTriangleFreeBound_def] at hle
    exact_mod_cast hle

/-- For every `Δ ≥ 524`, `maxChromaticTriangleFree Δ ≤ vizingTriangleFreeBound Δ`. -/
theorem maxChromaticTriangleFree_le_vizingTriangleFreeBound_of_524_le {Δ : ℕ} (h524 : 524 ≤ Δ) :
    maxChromaticTriangleFree Δ ≤ vizingTriangleFreeBound Δ := by
  obtain ⟨n, G, hcf, ⟨inst, hΔ⟩, hχ⟩ := maxChromaticTriangleFree_mem_set Δ
  have hv := satisfiesVizingTriangleFreeBound_iff.mp
    (@satisfiesVizingTriangleFreeBound_of_524_le_maxDegree _ _ G inst (h524.trans_eq hΔ.symm)) hcf
  rw [hχ, hΔ] at hv
  exact_mod_cast hv

/-- **Molloy's asymptotic list-chromatic theorem (`(1 + ε)` form).**
For every `ε > 0`, for all sufficiently large `Δ : ℕ`, every finite triangle-free simple graph `G`
of maximum degree at most `Δ` is properly `⌊(1 + ε) * Δ / log Δ⌋₊`-choosable. -/
theorem eventually_isImproperChoosable_molloy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Δ : ℕ in Filter.atTop,
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → G.maxDegree ≤ Δ →
          G.IsImproperChoosable 0 ⌊(1 + ε) * (Δ : ℝ) / Real.log Δ⌋₊ := by
  filter_upwards [eventually_exists_hasPropertyPAt_molloy hε] with Δ ⟨ℓ, t, hP⟩
  intro V _ G _ hcf hΔ
  exact hP.isImproperChoosable_zero_of_maxDegree_le hcf hΔ

/-- **Molloy's asymptotic chromatic theorem (`(1 + ε)` form).**
For every `ε > 0`, for all sufficiently large `Δ : ℕ`, every finite triangle-free simple graph `G`
of maximum degree at most `Δ` satisfies `χ(G) ≤ (1 + ε) * Δ / log Δ`. -/
theorem eventually_chromaticNumber_le_molloy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Δ : ℕ in Filter.atTop,
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → G.maxDegree ≤ Δ →
          (G.chromaticNumber.toNat : ℝ) ≤ (1 + ε) * (Δ : ℝ) / Real.log Δ := by
  filter_upwards [eventually_isImproperChoosable_molloy.{u} hε,
    Filter.eventually_ge_atTop 2] with Δ hchoos hΔ2
  intro V _ G _ hcf hΔ
  have hnat : G.chromaticNumber.toNat ≤ ⌊(1 + ε) * (Δ : ℝ) / Real.log Δ⌋₊ :=
    chromaticNumber_toNat_le_of_isImproperChoosable_zero (hchoos G hcf hΔ)
  have h1_lt : (1 : ℝ) < Δ := by exact_mod_cast (show 1 < Δ by omega)
  have hlog_pos : 0 < Real.log (Δ : ℝ) := Real.log_pos h1_lt
  have hΔ_nonneg : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have hrhs_nonneg : 0 ≤ (1 + ε) * (Δ : ℝ) / Real.log Δ :=
    div_nonneg (mul_nonneg (by linarith) hΔ_nonneg) hlog_pos.le
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hrhs_nonneg)

/-- **Molloy's asymptotic chromatic theorem (`1 + o(1)` `Asymptotics.IsLittleO` form).**
There exists a function `o : ℕ → ℝ` with `o =o[atTop] 1` such that eventually as `Δ → ∞`, every
finite triangle-free simple graph `G` of maximum degree `Δ` satisfies
`χ(G) ≤ (1 + o(Δ)) * Δ / log Δ`. -/
theorem exists_isLittleO_chromaticNumber_le_molloy :
    ∃ o : ℕ → ℝ, o =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ Δ : ℕ in Filter.atTop,
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.CliqueFree 3 → G.maxDegree = Δ →
            (G.chromaticNumber.toNat : ℝ) ≤ (1 + o Δ) * (Δ : ℝ) / Real.log Δ := by
  let o : ℕ → ℝ := fun Δ ↦
    max 0 ((maxChromaticTriangleFree Δ : ℝ) * Real.log Δ / (Δ : ℝ) - 1)
  refine ⟨o, Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_, ?_⟩
  · filter_upwards [eventually_chromaticNumber_le_molloy.{0} hc,
      Filter.eventually_ge_atTop 2] with Δ hbound hΔ2
    obtain ⟨n, G, hcf, ⟨inst, hΔ⟩, hχ⟩ := maxChromaticTriangleFree_mem_set Δ
    have hG := @hbound (Fin n) _ G inst hcf hΔ.le
    have htoNat : G.chromaticNumber.toNat = maxChromaticTriangleFree Δ := by
      rw [hχ]; rfl
    rw [htoNat] at hG
    have h1_lt : (1 : ℝ) < Δ := by exact_mod_cast (show 1 < Δ by omega)
    have hΔ_pos : (0 : ℝ) < Δ := zero_lt_one.trans h1_lt
    have hlog_pos : 0 < Real.log (Δ : ℝ) := Real.log_pos h1_lt
    have hmul : (maxChromaticTriangleFree Δ : ℝ) * Real.log Δ ≤ (1 + c) * (Δ : ℝ) :=
      (le_div_iff₀ hlog_pos).mp hG
    have hdiv : (maxChromaticTriangleFree Δ : ℝ) * Real.log Δ / (Δ : ℝ) ≤ 1 + c :=
      (div_le_iff₀ hΔ_pos).mpr hmul
    have ho_nonneg : 0 ≤ o Δ := le_max_left 0 _
    rw [Real.norm_of_nonneg ho_nonneg, norm_one, mul_one]
    exact max_le hc.le (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop 2] with Δ hΔ2
    intro V _ G _ hcf hΔ
    have h1_lt : (1 : ℝ) < Δ := by exact_mod_cast (show 1 < Δ by omega)
    have hΔ_pos : (0 : ℝ) < Δ := zero_lt_one.trans h1_lt
    have hlog_pos : 0 < Real.log (Δ : ℝ) := Real.log_pos h1_lt
    have hle_max :
        (maxChromaticTriangleFree Δ : ℝ) * Real.log Δ / (Δ : ℝ) - 1 ≤ o Δ :=
      le_max_right 0 _
    have h1o :
        (maxChromaticTriangleFree Δ : ℝ) * Real.log Δ / (Δ : ℝ) ≤ 1 + o Δ := by
      linarith
    have hmul : (maxChromaticTriangleFree Δ : ℝ) * Real.log Δ ≤ (1 + o Δ) * (Δ : ℝ) :=
      (div_le_iff₀ hΔ_pos).mp h1o
    have hextr : (maxChromaticTriangleFree Δ : ℝ) ≤ (1 + o Δ) * (Δ : ℝ) / Real.log Δ :=
      (le_div_iff₀ hlog_pos).mpr hmul
    have hχ : (G.chromaticNumber.toNat : ℝ) ≤ (maxChromaticTriangleFree Δ : ℝ) :=
      Nat.cast_le.mpr (chromaticNumber_toNat_le_maxChromaticTriangleFree hcf hΔ)
    exact hχ.trans hextr

end MolloyAndExtremalFunction

/-! ### 5. Bipartite Local `(⌈deg / 2⌉ + 1)`-List-Colouring Bound -/

section BipartiteLocal

variable {V α : Type*} [Fintype V]

/-- **Bipartite local `(⌈deg / 2⌉ + 1)`-list-colouring theorem.**
Every finite bipartite simple graph `G` admits a proper `L`-list colouring for any
`(k ∘ deg)`-list-assignment `L` with `k(x) = ⌈(x : ℝ) / 2⌉₊ + 1`. -/
theorem IsBipartite.hasListColoring_of_isLocalListAssignment_ceil_half_add_one
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset α} (hbip : G.IsBipartite)
    (hL : IsLocalListAssignment G (fun x : ℕ ↦ ⌈(x : ℝ) / 2⌉₊ + 1) L) :
    G.HasListColoring L :=
  hbip.hasListColoring_of_ceil_half_degree_add_one_le (isLocalListAssignment_iff.mp hL)

end BipartiteLocal

/-! ### 6. Open Conjectures: `5`-Regular Triangle-Free (`Δ = 5`) and `C₄`-Free Graphs -/

section Conjectures

universe u

private lemma isRegularOfDegree_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {d : ℕ} : G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d :=
  ⟨fun h w ↦ (e.symm.degree_eq w).symm.trans (h (e.symm w)),
    fun h v ↦ (e.degree_eq v).symm.trans (h (e v))⟩

/-- **Smallest open regular case (`Δ = 5`) of Vizing's triangle-free conjecture** (open):
every finite `5`-regular triangle-free simple graph has chromatic number at most `4`. -/
def VizingTriangleFreeFiveRegularConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 5 → G.CliqueFree 3 → G.chromaticNumber ≤ 4

/-- Definitional expansion of `SimpleGraph.VizingTriangleFreeFiveRegularConjecture`. -/
lemma vizingTriangleFreeFiveRegularConjecture_def :
    VizingTriangleFreeFiveRegularConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsRegularOfDegree 5 → G.CliqueFree 3 → G.chromaticNumber ≤ 4 :=
  rfl

/-- `SimpleGraph.VizingTriangleFreeFiveRegularConjecture` holds if and only if every finite
`5`-regular triangle-free simple graph on an arbitrary `[Fintype V]` carrier has chromatic number
at most `4`. -/
theorem vizingTriangleFreeFiveRegularConjecture_iff_forall_fintype :
    VizingTriangleFreeFiveRegularConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree 5 → G.CliqueFree 3 → G.chromaticNumber ≤ 4 := by
  rw [vizingTriangleFreeFiveRegularConjecture_def]
  refine ⟨fun h V _ G _ hreg hcf ↦ ?_, fun h n G _ hreg hcf ↦ ?_⟩
  · classical
    let φ := isoMapEquiv G (Fintype.equivFin V)
    rw [chromaticNumber_congr φ]
    exact h (Fintype.card V) _ ((isRegularOfDegree_congr φ).mp hreg)
      ((cliqueFree_congr φ).mp hcf)
  · classical
    let φ := isoMapEquiv G Equiv.ulift.{u}.symm
    rw [chromaticNumber_congr φ]
    exact h _ ((isRegularOfDegree_congr φ).mp hreg) ((cliqueFree_congr φ).mp hcf)

/-- **Reduction (under standard Lean axioms)**: `SimpleGraph.VizingTriangleFreeConjecture` implies
`SimpleGraph.VizingTriangleFreeFiveRegularConjecture` (`vizingTriangleFreeBound 5 = 4`). -/
theorem VizingTriangleFreeConjecture.vizingTriangleFreeFiveRegularConjecture
    (h : VizingTriangleFreeConjecture) :
    VizingTriangleFreeFiveRegularConjecture := by
  rw [vizingTriangleFreeFiveRegularConjecture_def]
  intro n G _ hreg hcf
  have hΔ : G.maxDegree ≤ 5 := G.maxDegree_le_of_forall_degree_le 5 fun v ↦ (hreg v).le
  have hχ := vizingTriangleFreeConjecture_iff_forall_maxDegree_le.mp h G 5 hcf hΔ
  have hb : vizingTriangleFreeBound 5 = 4 := by rw [vizingTriangleFreeBound_def]
  rw [hb] at hχ
  exact hχ

/-- A finite simple graph `G` **satisfies the `C₄`-free Vizing bound** if `(cycleGraph 4).Free G`
implies `G.chromaticNumber ≤ (vizingTriangleFreeBound G.maxDegree : ℕ)`. -/
def SatisfiesC4FreeVizingBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  (cycleGraph 4).Free G → G.chromaticNumber ≤ (vizingTriangleFreeBound G.maxDegree : ℕ)

/-- Definitional expansion of `SimpleGraph.SatisfiesC4FreeVizingBound`. -/
lemma satisfiesC4FreeVizingBound_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    SatisfiesC4FreeVizingBound G =
      ((cycleGraph 4).Free G →
        G.chromaticNumber ≤ (vizingTriangleFreeBound G.maxDegree : ℕ)) :=
  rfl

@[simp, grind =]
theorem satisfiesC4FreeVizingBound_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    SatisfiesC4FreeVizingBound G ↔
      ((cycleGraph 4).Free G →
        G.chromaticNumber ≤ (vizingTriangleFreeBound G.maxDegree : ℕ)) :=
  Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.SatisfiesC4FreeVizingBound`. -/
theorem Iso.satisfiesC4FreeVizingBound_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    SatisfiesC4FreeVizingBound G ↔ SatisfiesC4FreeVizingBound H := by
  have hfree : (cycleGraph 4).Free G ↔ (cycleGraph 4).Free H := free_congr_right e
  have hΔ : G.maxDegree = H.maxDegree := e.maxDegree_eq
  have hχ : G.chromaticNumber = H.chromaticNumber := chromaticNumber_congr e
  rw [satisfiesC4FreeVizingBound_def, satisfiesC4FreeVizingBound_def, hfree, hΔ, hχ]

/-- **Kang--Rosenfeld `C₄`-Free Vizing Conjecture** (open): every finite `C₄`-free simple graph
`G` satisfies `χ(G) ≤ ⌈(Δ(G) + 1) / 2⌉ + 1` (`SimpleGraph.SatisfiesC4FreeVizingBound`). -/
def C4FreeVizingConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], SatisfiesC4FreeVizingBound G

/-- Definitional expansion of `SimpleGraph.C4FreeVizingConjecture`. -/
lemma c4FreeVizingConjecture_def :
    C4FreeVizingConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        SatisfiesC4FreeVizingBound G :=
  rfl

/-- `SimpleGraph.C4FreeVizingConjecture` holds if and only if every finite simple graph on an
arbitrary `[Fintype V]` carrier satisfies `SimpleGraph.SatisfiesC4FreeVizingBound`. -/
theorem c4FreeVizingConjecture_iff_forall_fintype :
    C4FreeVizingConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        SatisfiesC4FreeVizingBound G := by
  rw [c4FreeVizingConjecture_def]
  exact ⟨fun h V _ G _ ↦ by
      classical
      exact (Iso.satisfiesC4FreeVizingBound_iff (isoMapEquiv G (Fintype.equivFin V))).mpr
        (h (Fintype.card V) _),
    fun h n G _ ↦ by
      classical
      exact (Iso.satisfiesC4FreeVizingBound_iff (isoMapEquiv G Equiv.ulift.{u}.symm)).mpr (h _)⟩

/-- Every finite bipartite simple graph satisfies `SimpleGraph.SatisfiesC4FreeVizingBound`. -/
theorem satisfiesC4FreeVizingBound_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    SatisfiesC4FreeVizingBound G := by
  rw [satisfiesC4FreeVizingBound_iff]
  intro _
  exact chromaticNumber_le_iff_colorable.mpr (hbip.mono (two_le_vizingTriangleFreeBound _))

/-- Sharpness of `(cycleGraph 4).Free` on `⊤ : SimpleGraph (Fin 4)` (paired with
`SimpleGraph.not_chromaticNumber_le_vizingTriangleFreeBound_top_fin_four`, since `χ(K₄) = 4 > 3 =
vizingTriangleFreeBound Δ(K₄)`): the complete graph `K₄` contains a copy of `C₄`. -/
theorem not_free_cycleGraph_four_top_fin_four :
    ¬ (cycleGraph 4).Free (⊤ : SimpleGraph (Fin 4)) := by
  rw [not_free, isContained_top_iff]
  exact ⟨Function.Embedding.refl _⟩

private lemma cliqueFree_four_of_free_cycleGraph_four {V : Type*} {G : SimpleGraph V}
    (hf : (cycleGraph 4).Free G) : G.CliqueFree 4 := by
  intro s hs
  let eqv := (s.equivFinOfCardEq hs.2).symm
  let cTop : Copy (⊤ : SimpleGraph (Fin 4)) G :=
    ⟨{ toFun := fun i ↦ (eqv i).1
       map_rel' := fun {i j} hij ↦
         hs.1 (eqv i).2 (eqv j).2 (Subtype.val_injective.ne (eqv.injective.ne hij)) },
     fun _ _ h ↦ eqv.injective (Subtype.ext h)⟩
  have hc4 : (cycleGraph 4) ⊑ (⊤ : SimpleGraph (Fin 4)) :=
    not_free.mp not_free_cycleGraph_four_top_fin_four
  exact hf (hc4.trans ⟨cTop⟩)

/-- **Brooks base case (`Δ ≤ 4`) for `SimpleGraph.C4FreeVizingConjecture`**: every finite simple
graph with `G.maxDegree ≤ 4` satisfies `SimpleGraph.SatisfiesC4FreeVizingBound` unconditionally. -/
theorem satisfiesC4FreeVizingBound_of_maxDegree_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 4) :
    SatisfiesC4FreeVizingBound G := by
  rw [satisfiesC4FreeVizingBound_iff]
  intro hf
  by_cases h3 : 3 ≤ G.maxDegree
  · have hcf : G.CliqueFree (G.maxDegree + 1) :=
      (cliqueFree_four_of_free_cycleGraph_four hf).mono (by omega)
    exact chromaticNumber_le_iff_colorable.mpr <|
      (colorable_of_maxDegree_le_of_cliqueFree h3 le_rfl hcf).mono
        (by rw [vizingTriangleFreeBound_def]; omega)
  · have hle : G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
      G.chromaticNumber_le_degeneracy_add_one.trans
        (by have := G.degeneracy_le_maxDegree; exact_mod_cast Nat.add_le_add_right this 1)
    exact hle.trans (by rw [vizingTriangleFreeBound_def]; exact_mod_cast (by omega))

/-- The `5`-cycle `cycleGraph 5` is `C₄`-free (`(cycleGraph 4).Free (cycleGraph 5)`). -/
theorem free_cycleGraph_four_cycleGraph_five :
    (cycleGraph 4).Free (cycleGraph 5) := by
  rintro ⟨f⟩
  have h01 : (cycleGraph 5).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have h12 : (cycleGraph 5).Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  have h23 : (cycleGraph 5).Adj (f 2) (f 3) := f.toHom.map_adj (by decide)
  have h30 : (cycleGraph 5).Adj (f 3) (f 0) := f.toHom.map_adj (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have hshift : ∀ x y : Fin 5,
      (cycleGraph 5).Adj x y ↔ (cycleGraph 5).Adj (x - f 0) (y - f 0) := fun x y ↦ by
    simp only [cycleGraph_adj, sub_sub_sub_cancel_right]
  have hex : ∃ b c d : Fin 5, (0 : Fin 5) ≠ c ∧ b ≠ d ∧
      (cycleGraph 5).Adj 0 b ∧ (cycleGraph 5).Adj b c ∧
      (cycleGraph 5).Adj c d ∧ (cycleGraph 5).Adj d 0 :=
    ⟨f 1 - f 0, f 2 - f 0, f 3 - f 0, (sub_ne_zero.mpr h02.symm).symm,
      fun h ↦ h13 (sub_left_inj.mp h),
      by simpa using (hshift (f 0) (f 1)).mp h01,
      (hshift (f 1) (f 2)).mp h12,
      (hshift (f 2) (f 3)).mp h23,
      by simpa using (hshift (f 3) (f 0)).mp h30⟩
  revert hex; decide

/-- Non-bipartite tightness witness for `SimpleGraph.C4FreeVizingConjecture`: `cycleGraph 5` is
`C₄`-free (`free_cycleGraph_four_cycleGraph_five`), satisfies `SatisfiesC4FreeVizingBound`, and
attains equality `χ(C₅) = 3 = vizingTriangleFreeBound Δ(C₅)`
(`chromaticNumber_cycleGraph_five_eq_vizingTriangleFreeBound`). -/
theorem satisfiesC4FreeVizingBound_cycleGraph_five :
    SatisfiesC4FreeVizingBound (cycleGraph 5) :=
  satisfiesC4FreeVizingBound_iff.mpr fun _ ↦
    chromaticNumber_cycleGraph_five_eq_vizingTriangleFreeBound.le

end Conjectures

/-! ### 7. Joint Intended-Domain Non-Vacuity Witness on `K_{524, 524}` -/

section JointNonVacuity

/-- **Joint intended-domain non-vacuity witness on `completeBipartiteGraph (Fin 524) (Fin 524)`.**
On the `1048`-vertex non-degenerate bipartite graph `G = K_{524, 524}` with uniform `264`-colour
lists `L = fun _ ↦ Finset.range 264`, all hypotheses and conclusions of the main theorems hold
simultaneously: `G` is triangle-free, `524`-regular (`minDegree = maxDegree = 524`), satisfies
`SatisfiesVizingTriangleFreeBound`, satisfies `IsLocalListAssignment` for
`x ↦ ⌈((x : ℝ) + 1) / 2⌉₊ + 1`, admits a proper `L`-list colouring, and satisfies the
vertex-deletion counting ratio `8 ≤ |C_L(G)| / |C_L(G - v)|` at every vertex `v`. -/
theorem joint_nonvacuity_completeBipartiteGraph_524
    [DecidableRel (completeBipartiteGraph (Fin 524) (Fin 524)).Adj] :
    let G := completeBipartiteGraph (Fin 524) (Fin 524)
    let L : Fin 524 ⊕ Fin 524 → Finset ℕ := fun _ ↦ Finset.range 264
    G.CliqueFree 3 ∧
      G.IsRegularOfDegree 524 ∧
      G.minDegree = 524 ∧
      G.maxDegree = 524 ∧
      G.SatisfiesVizingTriangleFreeBound ∧
      G.chromaticNumber ≤ (vizingTriangleFreeBound 524 : ℕ) ∧
      IsLocalListAssignment G (fun x : ℕ ↦ ⌈((x : ℝ) + 1) / 2⌉₊ + 1) L ∧
      G.HasListColoring L ∧
      ∀ v : Fin 524 ⊕ Fin 524,
        (8 : ℝ) ≤ (listColoringCount G L : ℝ) /
          (listColoringCount (G.induce ({v}ᶜ : Set (Fin 524 ⊕ Fin 524))) (fun u ↦ L u.1) : ℝ) := by
  dsimp only
  let G := completeBipartiteGraph (Fin 524) (Fin 524)
  let L : Fin 524 ⊕ Fin 524 → Finset ℕ := fun _ ↦ Finset.range 264
  have hcf : G.CliqueFree 3 :=
    (IsBipartite.completeBipartiteGraph (Fin 524) (Fin 524)).cliqueFree (by omega : 2 < 3)
  have hreg : G.IsRegularOfDegree 524 := isRegularOfDegree_completeBipartiteGraph 524
  have : Nonempty (Fin 524 ⊕ Fin 524) := ⟨Sum.inl 0⟩
  have hmin : G.minDegree = 524 :=
    le_antisymm ((G.minDegree_le_degree (Sum.inl 0)).trans_eq (hreg (Sum.inl 0)))
      (G.le_minDegree_of_forall_le_degree 524 fun v ↦ (hreg v).ge)
  have hmax : G.maxDegree = 524 := hreg.maxDegree_eq
  have hvizing : G.SatisfiesVizingTriangleFreeBound :=
    satisfiesVizingTriangleFreeBound_of_524_le_maxDegree hmax.ge
  have hχ : G.chromaticNumber ≤ (vizingTriangleFreeBound 524 : ℕ) := by
    have h := satisfiesVizingTriangleFreeBound_iff.mp hvizing hcf
    rwa [hmax] at h
  have hL : IsLocalListAssignment G (fun x : ℕ ↦ ⌈((x : ℝ) + 1) / 2⌉₊ + 1) L := by
    rw [isLocalListAssignment_iff]
    intro v
    rw [hreg v, ceil_half_add_one_add_one_eq_vizingTriangleFreeBound, vizingTriangleFreeBound_def,
      Finset.card_range]
  have hcol : G.HasListColoring L :=
    hasListColoring_of_cliqueFree_three_of_524_le_minDegree hcf hmin.ge hL
  have hdiv : ∀ v : Fin 524 ⊕ Fin 524,
      (8 : ℝ) ≤ (listColoringCount G L : ℝ) /
        (listColoringCount (G.induce ({v}ᶜ : Set (Fin 524 ⊕ Fin 524))) (fun u ↦ L u.1) : ℝ) :=
    fun v ↦ hasPropertyP_524_8_1_ceil.le_div_listColoringCount_induce_compl_of_minDegree
      hcf hmin.ge hL v
  exact ⟨hcf, hreg, hmin, hmax, hvizing, hχ, hL, hcol, hdiv⟩

end JointNonVacuity

end Papers.arxiv_2309_10876
