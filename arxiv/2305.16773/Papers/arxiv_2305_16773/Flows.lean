module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Lledó, Ignacio Sevillano,
   "Geometric and spectral analysis on weighted digraphs", arXiv:2305.16773 (v1),
   https://arxiv.org/abs/2305.16773, DOI: https://doi.org/10.1016/j.laa.2024.01.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16773.Operators
public import Papers.arxiv_2305_16773.Compression

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Circulations, Flows, Cut Capacities, and Flow Values

Geometrical interpretation of circulations and flows in weighted multidigraphs and transportation
networks (`arXiv:2305.16773v1`, Section 4 `\label{sec:flows}`):

1. Circulations as divergenceless arc functions: `C = ker d* = ran(d)ᗮ`,
   equivalently `(d⁺)* η = -(d⁻)* η`.
2. Dirichlet discrete gradient `d₀ = d ∘ ι` on `ℓ₂(V \ (V₀ ∪ V₁), m)` and `(V₀, V₁)`-flows:
   `C_{V₀, V₁} = ker d₀* = ran(d₀)ᗮ` with `d₀* = ι* ∘ d*`.
3. Capacity-weighted transportation networks, cut capacities `cap(K⁺) = ⟨1_X, L⁻ 1_X⟩` and
   `cap(K⁻) = ⟨1_X, L⁺ 1_X⟩` (item (i)), net flow value `val(η) = -⟨1_X, d*(η / c)⟩ =
   -⟨d 1_X, η / c⟩` (item (ii), including the incoming-arc correction when the source has
   incoming arcs or loops), and weak max-flow/min-cut duality.

## Main declarations

- `WeightedDigraph.IsCirculation`, `WeightedDigraph.circulations`,
  `WeightedDigraph.mem_circulations_iff_isCirculation`,
  `WeightedDigraph.circulations_eq_orthogonal_range_dGrad`
- `WeightedDigraph.dDirichlet`, `WeightedDigraph.adjoint_dDirichlet_eq`,
  `WeightedDigraph.IsFlow`, `WeightedDigraph.flows`,
  `WeightedDigraph.mem_flows_iff_isFlow`,
  `WeightedDigraph.flows_eq_orthogonal_range_dDirichlet`
- `WeightedDigraph.cutCapOut`, `WeightedDigraph.cutCapIn`,
  `WeightedDigraph.cutCapOut_eq_inner_lapOut`, `WeightedDigraph.cutCapIn_eq_inner_lapIn`
- `IsFeasibleFlow`, `netFlowOut`, `netFlowIn`, `WeightedDigraph.flowOverCap`,
  `netFlowOut_source_eq_netFlowIn_sink`, `netFlowOut_eq_cut_sub`,
  `netFlowOut_eq_neg_inner_dGrad_adjoint`, `netFlowOut_eq_neg_inner_dGrad`,
  `sum_outEdges_eq_neg_inner_dGrad_of_inEdges_empty`,
  `netFlowOut_re_le_cutCapOut_of_isFeasibleFlow`

## Source correspondence

- `main.tex` (Section 4, lines 1872–1956):
  - `\label{eq:kirchhoff}` and lines 1879–1897: `IsCirculation`, `circulations`,
    `isCirculation_ofCombinatorial_iff`, `mem_circulations_iff_isCirculation`,
    `isCirculation_iff_adjoint_dIn_eq_neg_adjoint_dOut`,
    `circulations_eq_orthogonal_range_dGrad`, `inner_eq_zero_of_isCirculation`.
  - Lines 1899–1922: `dDirichlet`, `adjoint_dDirichlet_eq`, `IsFlow`, `flows`,
    `mem_flows_iff_isFlow`, `flows_eq_orthogonal_range_dDirichlet`, `inner_eq_zero_of_isFlow`.
  - Lines 1926–1940 (item (i)): `IsFeasibleFlow`, `cutCapOut`, `cutCapIn`,
    `cutCapOut_eq_inner_dOut_dGrad`, `cutCapOut_eq_inner_lapOut`,
    `cutCapIn_eq_inner_dIn_dGrad`, `cutCapIn_eq_inner_lapIn`.
  - Lines 1942–1955 (item (ii)): `netFlowOut`, `netFlowIn`, `flowOverCap`,
    `netFlowOut_source_eq_netFlowIn_sink`, `netFlowOut_eq_cut_sub`,
    `netFlowOut_eq_neg_inner_dGrad_adjoint`, `netFlowOut_eq_neg_inner_dGrad`,
    `sum_outEdges_eq_neg_inner_dGrad_of_inEdges_empty`,
    `netFlowOut_re_le_cutCapOut_of_isFeasibleFlow`.
-/

public section

namespace Papers.arxiv_2305_16773

open Finset

namespace WeightedDigraph

section Circulations

variable {V A : Type*} [Fintype A]

/-- A circulation on a weighted digraph `(G, m)` is an arc function `η ∈ ℓ₂(A, m)` satisfying
Kirchhoff's weighted conservation law `∑_{a ∈ A_v^+} m(a) η(a) = ∑_{a ∈ A_v^-} m(a) η(a)` at
every vertex `v ∈ V` (Equation `eq:kirchhoff`). -/
def IsCirculation (G : WeightedDigraph V A) (η : G.arcSpace) : Prop := by
  classical
  exact ∀ v : V,
    ∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ) * η a =
      ∑ a ∈ G.graph.outEdges v, (G.mA a : ℂ) * η a

theorem isCirculation_def (G : WeightedDigraph V A) (η : G.arcSpace) :
    G.IsCirculation η ↔
      ∀ v : V,
        ∑ a ∈ G.inArcs Set.univ {v}, (G.mA a : ℂ) * η a =
          ∑ a ∈ G.outArcs Set.univ {v}, (G.mA a : ℂ) * η a := by
  classical
  rw [IsCirculation]
  simp only [inEdges_eq_inArcs, outEdges_eq_outArcs]

theorem isCirculation_iff [DecidableEq V] (G : WeightedDigraph V A) (η : G.arcSpace) :
    G.IsCirculation η ↔
      ∀ v : V,
        ∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ) * η a =
          ∑ a ∈ G.graph.outEdges v, (G.mA a : ℂ) * η a := by
  rw [isCirculation_def]
  simp only [inEdges_eq_inArcs, outEdges_eq_outArcs]

/-- Unweighted Kirchhoff conservation law on `G^comb` (Equation `eq:kirchhoff`). -/
theorem isCirculation_ofCombinatorial_iff [DecidableEq V] (G : DirectedMultigraph V A)
    (η : (ofCombinatorial G).arcSpace) :
    (ofCombinatorial G).IsCirculation η ↔
      ∀ v : V, ∑ a ∈ G.inEdges v, η a = ∑ a ∈ G.outEdges v, η a := by
  rw [isCirculation_iff]
  simp

/-- Subspace `C := ker(d*)` of circulations on `G` (coclosed 1-forms on arcs). -/
noncomputable def circulations [Fintype V] (G : WeightedDigraph V A) :
    Submodule ℂ G.arcSpace :=
  LinearMap.ker (LinearMap.adjoint G.dGrad)

theorem circulations_def [Fintype V] (G : WeightedDigraph V A) :
    G.circulations = LinearMap.ker (LinearMap.adjoint G.dGrad) := by
  rw [circulations]

/-- A function `η ∈ ℓ₂(A, m)` is a circulation iff `d* η = 0` (`C = ker d*`). -/
theorem mem_circulations_iff_isCirculation [Fintype V] (G : WeightedDigraph V A)
    (η : G.arcSpace) :
    η ∈ G.circulations ↔ G.IsCirculation η := by
  classical
  rw [circulations_def, LinearMap.mem_ker, WeightedL2.ext_iff, isCirculation_iff]
  have hmV : ∀ v : V, ((G.mV v : ℂ)⁻¹) ≠ 0 := fun v ↦
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (G.mV_pos v).ne')
  constructor
  · intro h v
    have hv := h v
    rw [WeightedL2.zero_apply, dGrad_adjoint_apply, mul_eq_zero] at hv
    exact sub_eq_zero.mp (hv.resolve_left (hmV v))
  · intro h v
    rw [WeightedL2.zero_apply, dGrad_adjoint_apply, h v, sub_self, mul_zero]

/-- Equivalently, `η` is a circulation iff `(d⁺)* η = -(d⁻)* η`. -/
theorem isCirculation_iff_adjoint_dIn_eq_neg_adjoint_dOut [Fintype V] (G : WeightedDigraph V A)
    (η : G.arcSpace) :
    G.IsCirculation η ↔ LinearMap.adjoint G.dIn η = -LinearMap.adjoint G.dOut η := by
  rw [← mem_circulations_iff_isCirculation, circulations_def, LinearMap.mem_ker,
    dGrad_adjoint_eq_add, LinearMap.add_apply, add_eq_zero_iff_eq_neg]

/-- Circulations equal the orthogonal complement `(ran d)ᗮ` of exact arc forms. -/
theorem circulations_eq_orthogonal_range_dGrad [Fintype V] (G : WeightedDigraph V A) :
    G.circulations = (LinearMap.range G.dGrad)ᗮ := by
  rw [circulations_def, LinearMap.orthogonal_range]

/-- Every circulation is orthogonal to every discrete gradient `d φ`. -/
theorem inner_eq_zero_of_isCirculation [Finite V] (G : WeightedDigraph V A) {η : G.arcSpace}
    (hη : G.IsCirculation η) (φ : G.vertexSpace) :
    inner ℂ η (G.dGrad φ) = 0 := by
  let _ := Fintype.ofFinite V
  have hmem : η ∈ (LinearMap.range G.dGrad)ᗮ := by
    rw [← circulations_eq_orthogonal_range_dGrad]
    exact (mem_circulations_iff_isCirculation G η).mpr hη
  rw [Submodule.mem_orthogonal'] at hmem
  exact hmem (G.dGrad φ) ⟨φ, rfl⟩

end Circulations

section DirichletFlows

variable {V A : Type*} [Fintype V]

/-- Dirichlet discrete gradient `d₀ := d ∘ ι` on `ℓ₂(V \ W, m)`. -/
noncomputable def dDirichlet (G : WeightedDigraph V A) (W : Set V) [Fintype (Wᶜ : Set V)] :
    WeightedL2 (fun v : ↑Wᶜ ↦ G.mV v.1) (fun v ↦ G.mV_pos v.1) →ₗ[ℂ] G.arcSpace :=
  G.dGrad ∘ₗ (WeightedL2.subspaceEmbed G.mV G.mV_pos Wᶜ).toLinearMap

theorem dDirichlet_def (G : WeightedDigraph V A) (W : Set V) [Fintype (Wᶜ : Set V)] :
    G.dDirichlet W = G.dGrad ∘ₗ (WeightedL2.subspaceEmbed G.mV G.mV_pos Wᶜ).toLinearMap := by
  rw [dDirichlet]

@[simp] theorem dDirichlet_apply (G : WeightedDigraph V A) (W : Set V) [Fintype (Wᶜ : Set V)]
    (φ : WeightedL2 (fun v : ↑Wᶜ ↦ G.mV v.1) (fun v ↦ G.mV_pos v.1)) :
    G.dDirichlet W φ = G.dGrad (WeightedL2.subspaceEmbed G.mV G.mV_pos Wᶜ φ) := by
  rw [dDirichlet_def, LinearMap.comp_apply]
  rfl

/-- Adjoint identity `d₀* = ι* ∘ d*`. -/
theorem adjoint_dDirichlet_eq [Fintype A] (G : WeightedDigraph V A) (W : Set V)
    [Fintype (Wᶜ : Set V)] :
    LinearMap.adjoint (G.dDirichlet W) =
      LinearMap.adjoint (WeightedL2.subspaceEmbed G.mV G.mV_pos Wᶜ).toLinearMap ∘ₗ
        LinearMap.adjoint G.dGrad := by
  rw [dDirichlet_def, LinearMap.adjoint_comp]

theorem adjoint_dDirichlet_eq_restrict [Fintype A] (G : WeightedDigraph V A) (W : Set V)
    [Fintype (Wᶜ : Set V)] :
    LinearMap.adjoint (G.dDirichlet W) =
      WeightedL2.restrict G.mV G.mV_pos Wᶜ ∘ₗ LinearMap.adjoint G.dGrad := by
  rw [adjoint_dDirichlet_eq, WeightedL2.subspaceEmbed_adjoint_eq_restrict]

@[simp] theorem adjoint_dDirichlet_apply [Fintype A] (G : WeightedDigraph V A) (W : Set V)
    [Fintype (Wᶜ : Set V)] (η : G.arcSpace) (v : ↑Wᶜ) :
    LinearMap.adjoint (G.dDirichlet W) η v = LinearMap.adjoint G.dGrad η v.1 := by
  rw [adjoint_dDirichlet_eq_restrict, LinearMap.comp_apply, WeightedL2.restrict_apply]

end DirichletFlows

section Flows

variable {V A : Type*} [Fintype A]

/-- A `(V₀, V₁)`-flow on `(G, m)` is an arc function `η ∈ ℓ₂(A, m)` satisfying weighted
conservation at every interior vertex `v ∈ V \ (V₀ ∪ V₁)`. -/
def IsFlow (G : WeightedDigraph V A) (V₀ V₁ : Set V) (η : G.arcSpace) : Prop := by
  classical
  exact ∀ v ∈ (V₀ ∪ V₁)ᶜ,
    ∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ) * η a =
      ∑ a ∈ G.graph.outEdges v, (G.mA a : ℂ) * η a

theorem isFlow_def (G : WeightedDigraph V A) (V₀ V₁ : Set V) (η : G.arcSpace) :
    G.IsFlow V₀ V₁ η ↔
      ∀ v ∈ (V₀ ∪ V₁)ᶜ,
        ∑ a ∈ G.inArcs Set.univ {v}, (G.mA a : ℂ) * η a =
          ∑ a ∈ G.outArcs Set.univ {v}, (G.mA a : ℂ) * η a := by
  classical
  rw [IsFlow]
  simp only [inEdges_eq_inArcs, outEdges_eq_outArcs]

theorem isFlow_iff [DecidableEq V] (G : WeightedDigraph V A) (V₀ V₁ : Set V) (η : G.arcSpace) :
    G.IsFlow V₀ V₁ η ↔
      ∀ v ∈ (V₀ ∪ V₁)ᶜ,
        ∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ) * η a =
          ∑ a ∈ G.graph.outEdges v, (G.mA a : ℂ) * η a := by
  rw [isFlow_def]
  simp only [inEdges_eq_inArcs, outEdges_eq_outArcs]

theorem isFlow_ofCombinatorial_iff [DecidableEq V] (G : DirectedMultigraph V A) (V₀ V₁ : Set V)
    (η : (ofCombinatorial G).arcSpace) :
    (ofCombinatorial G).IsFlow V₀ V₁ η ↔
      ∀ v ∈ (V₀ ∪ V₁)ᶜ, ∑ a ∈ G.inEdges v, η a = ∑ a ∈ G.outEdges v, η a := by
  rw [isFlow_iff]
  simp

theorem isFlow_empty_iff_isCirculation (G : WeightedDigraph V A) (η : G.arcSpace) :
    G.IsFlow ∅ ∅ η ↔ G.IsCirculation η := by
  simp [isFlow_def, isCirculation_def]

/-- Subspace `C_{V₀, V₁} := ker(d₀*)` of `(V₀, V₁)`-flows on `G`. -/
noncomputable def flows [Fintype V] (G : WeightedDigraph V A) (V₀ V₁ : Set V) :
    Submodule ℂ G.arcSpace := by
  classical exact LinearMap.ker (LinearMap.adjoint (G.dDirichlet (V₀ ∪ V₁)))

theorem flows_def [Fintype V] (G : WeightedDigraph V A) (V₀ V₁ : Set V)
    [Fintype (((V₀ ∪ V₁)ᶜ : Set V))] :
    G.flows V₀ V₁ = LinearMap.ker (LinearMap.adjoint (G.dDirichlet (V₀ ∪ V₁))) := by
  classical
  rw [flows]
  congr!

/-- A function `η ∈ ℓ₂(A, m)` is a `(V₀, V₁)`-flow iff `η ∈ ker(d₀*)`. -/
theorem mem_flows_iff_isFlow [Fintype V] (G : WeightedDigraph V A) (V₀ V₁ : Set V)
    (η : G.arcSpace) :
    η ∈ G.flows V₀ V₁ ↔ G.IsFlow V₀ V₁ η := by
  classical
  rw [flows_def, LinearMap.mem_ker, WeightedL2.ext_iff, isFlow_iff]
  have hmV : ∀ v : V, ((G.mV v : ℂ)⁻¹) ≠ 0 := fun v ↦
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (G.mV_pos v).ne')
  constructor
  · intro h v hv
    have hv0 := h ⟨v, hv⟩
    rw [WeightedL2.zero_apply, adjoint_dDirichlet_apply, dGrad_adjoint_apply, mul_eq_zero] at hv0
    exact sub_eq_zero.mp (hv0.resolve_left (hmV v))
  · intro h ⟨v, hv⟩
    rw [WeightedL2.zero_apply, adjoint_dDirichlet_apply, dGrad_adjoint_apply, h v hv, sub_self,
      mul_zero]

/-- `(V₀, V₁)`-flows equal the orthogonal complement `(ran d₀)ᗮ`. -/
theorem flows_eq_orthogonal_range_dDirichlet [Fintype V] (G : WeightedDigraph V A) (V₀ V₁ : Set V)
    [Fintype (((V₀ ∪ V₁)ᶜ : Set V))] :
    G.flows V₀ V₁ = (LinearMap.range (G.dDirichlet (V₀ ∪ V₁)))ᗮ := by
  rw [flows_def, LinearMap.orthogonal_range]

/-- Every `(V₀, V₁)`-flow is orthogonal to every Dirichlet gradient `d₀ φ`. -/
theorem inner_eq_zero_of_isFlow (G : WeightedDigraph V A) {V₀ V₁ : Set V}
    [Fintype V] [Fintype (((V₀ ∪ V₁)ᶜ : Set V))] {η : G.arcSpace} (hη : G.IsFlow V₀ V₁ η)
    (φ : WeightedL2 (fun v : ↑((V₀ ∪ V₁)ᶜ) ↦ G.mV v.1) (fun v ↦ G.mV_pos v.1)) :
    inner ℂ η (G.dDirichlet (V₀ ∪ V₁) φ) = 0 := by
  have hmem : η ∈ (LinearMap.range (G.dDirichlet (V₀ ∪ V₁)))ᗮ := by
    rw [← flows_eq_orthogonal_range_dDirichlet]
    exact (mem_flows_iff_isFlow G V₀ V₁ η).mpr hη
  rw [Submodule.mem_orthogonal'] at hmem
  exact hmem (G.dDirichlet (V₀ ∪ V₁) φ) ⟨φ, rfl⟩

end Flows

section CutCapacities

variable {V A : Type*}

/-- Out-cut capacity `cap(K⁺) = m(A⁺(X, Xᶜ))` of a vertex subset `X ⊆ V`. -/
noncomputable def cutCapOut (Gc : WeightedDigraph V A) [Fintype A] (X : Set V) : ℝ :=
  Gc.arcMeasure (Gc.inArcs X Xᶜ)

/-- In-cut capacity `cap(K⁻) = m(A⁻(X, Xᶜ))` of a vertex subset `X ⊆ V`. -/
noncomputable def cutCapIn (Gc : WeightedDigraph V A) [Fintype A] (X : Set V) : ℝ :=
  Gc.arcMeasure (Gc.outArcs X Xᶜ)

theorem cutCapOut_def (Gc : WeightedDigraph V A) [Fintype A] (X : Set V) :
    Gc.cutCapOut X = Gc.arcMeasure (Gc.inArcs X Xᶜ) := by
  rw [cutCapOut]

theorem cutCapIn_def (Gc : WeightedDigraph V A) [Fintype A] (X : Set V) :
    Gc.cutCapIn X = Gc.arcMeasure (Gc.outArcs X Xᶜ) := by
  rw [cutCapIn]

theorem cutCapOut_nonneg (Gc : WeightedDigraph V A) [Fintype A] (X : Set V) :
    0 ≤ Gc.cutCapOut X :=
  Gc.arcMeasure_nonneg _

theorem cutCapIn_nonneg (Gc : WeightedDigraph V A) [Fintype A] (X : Set V) :
    0 ≤ Gc.cutCapIn X :=
  Gc.arcMeasure_nonneg _

@[simp] theorem cutCapOut_reverse (Gc : WeightedDigraph V A) [Fintype A] (X : Set V) :
    Gc.reverse.cutCapOut X = Gc.cutCapIn X := by
  simp [cutCapOut, cutCapIn]

@[simp] theorem cutCapIn_reverse (Gc : WeightedDigraph V A) [Fintype A] (X : Set V) :
    Gc.reverse.cutCapIn X = Gc.cutCapOut X := by
  simp [cutCapOut, cutCapIn]

theorem inArcs_eq_of_graph_eq {G₁ G₂ : WeightedDigraph V A} [Fintype A]
    (h : G₁.graph = G₂.graph) (B C : Set V) :
    G₁.inArcs B C = G₂.inArcs B C := by
  ext a; simp [h]

theorem outArcs_eq_of_graph_eq {G₁ G₂ : WeightedDigraph V A} [Fintype A]
    (h : G₁.graph = G₂.graph) (B C : Set V) :
    G₁.outArcs B C = G₂.outArcs B C := by
  ext a; simp [h]

@[simp] theorem inArcs_withArcWeight (G : WeightedDigraph V A) [Fintype A] (c : A → ℝ)
    (hc : ∀ a : A, 0 < c a) (B C : Set V) :
    (G.withArcWeight c hc).inArcs B C = G.inArcs B C :=
  inArcs_eq_of_graph_eq (withArcWeight_graph G c hc) B C

@[simp] theorem outArcs_withArcWeight (G : WeightedDigraph V A) [Fintype A] (c : A → ℝ)
    (hc : ∀ a : A, 0 < c a) (B C : Set V) :
    (G.withArcWeight c hc).outArcs B C = G.outArcs B C :=
  outArcs_eq_of_graph_eq (withArcWeight_graph G c hc) B C

theorem cutCapOut_withArcWeight (G : WeightedDigraph V A) [Fintype A] (c : A → ℝ)
    (hc : ∀ a : A, 0 < c a) (X : Set V) :
    (G.withArcWeight c hc).cutCapOut X = ∑ a ∈ G.inArcs X Xᶜ, c a := by
  rw [cutCapOut_def, arcMeasure_def, inArcs_withArcWeight]
  simp

theorem cutCapIn_withArcWeight (G : WeightedDigraph V A) [Fintype A] (c : A → ℝ)
    (hc : ∀ a : A, 0 < c a) (X : Set V) :
    (G.withArcWeight c hc).cutCapIn X = ∑ a ∈ G.outArcs X Xᶜ, c a := by
  rw [cutCapIn_def, arcMeasure_def, outArcs_withArcWeight]
  simp

/-- Item (i) in Section 4: `cap(K⁺) = ⟨d⁻ 1_X, d 1_X⟩_{ℓ₂(A, m)}` for any vertex weights `mV`. -/
theorem cutCapOut_eq_inner_dOut_dGrad (Gc : WeightedDigraph V A) [Fintype A] (X : Set V) :
    (Gc.cutCapOut X : ℂ) =
      inner ℂ (Gc.dOut (WeightedL2.indicator X)) (Gc.dGrad (WeightedL2.indicator X)) := by
  classical
  rw [cutCapOut_def, arcMeasure_def, Complex.ofReal_sum, WeightedL2.inner_eq_sum]
  have hsum : ∑ a : A, (if a ∈ Gc.inArcs X Xᶜ then (Gc.mA a : ℂ) else 0) =
      ∑ a : A, starRingEnd ℂ (Gc.dOut (WeightedL2.indicator X) a) *
        Gc.dGrad (WeightedL2.indicator X) a * (Gc.mA a : ℂ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [dOut_apply, dGrad_apply, WeightedL2.indicator_apply, mem_inArcs, Set.mem_compl_iff]
    by_cases hs : Gc.graph.src a ∈ X <;> by_cases ht : Gc.graph.tgt a ∈ X <;> simp [hs, ht]
  rw [← hsum, Finset.sum_ite_mem, Finset.univ_inter]

/-- Item (i) in Section 4: `cap(K⁺) = ⟨1_X, L⁻ 1_X⟩_{ℓ₂(V, m)}`. -/
theorem cutCapOut_eq_inner_lapOut (Gc : WeightedDigraph V A) [Fintype V] [Fintype A]
    (X : Set V) :
    (Gc.cutCapOut X : ℂ) =
      inner ℂ (WeightedL2.indicator X) (Gc.lapOut (WeightedL2.indicator X)) := by
  rw [cutCapOut_eq_inner_dOut_dGrad, lapOut_def, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right]

/-- Item (i) dual in Section 4: `cap(K⁻) = ⟨d⁺ 1_X, d 1_X⟩_{ℓ₂(A, m)}`. -/
theorem cutCapIn_eq_inner_dIn_dGrad (Gc : WeightedDigraph V A) [Fintype A] (X : Set V) :
    (Gc.cutCapIn X : ℂ) =
      inner ℂ (Gc.dIn (WeightedL2.indicator X)) (Gc.dGrad (WeightedL2.indicator X)) := by
  classical
  rw [cutCapIn_def, arcMeasure_def, Complex.ofReal_sum, WeightedL2.inner_eq_sum]
  have hsum : ∑ a : A, (if a ∈ Gc.outArcs X Xᶜ then (Gc.mA a : ℂ) else 0) =
      ∑ a : A, starRingEnd ℂ (Gc.dIn (WeightedL2.indicator X) a) *
        Gc.dGrad (WeightedL2.indicator X) a * (Gc.mA a : ℂ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [dIn_apply, dGrad_apply, WeightedL2.indicator_apply, mem_outArcs, Set.mem_compl_iff]
    by_cases hs : Gc.graph.src a ∈ X <;> by_cases ht : Gc.graph.tgt a ∈ X <;> simp [hs, ht]
  rw [← hsum, Finset.sum_ite_mem, Finset.univ_inter]

/-- Item (i) dual in Section 4: `cap(K⁻) = ⟨1_X, L⁺ 1_X⟩_{ℓ₂(V, m)}`. -/
theorem cutCapIn_eq_inner_lapIn (Gc : WeightedDigraph V A) [Fintype V] [Fintype A]
    (X : Set V) :
    (Gc.cutCapIn X : ℂ) =
      inner ℂ (WeightedL2.indicator X) (Gc.lapIn (WeightedL2.indicator X)) := by
  rw [cutCapIn_eq_inner_dIn_dGrad, lapIn_def, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right]

/-- Capacity specialization of item (i) on `(ofCombinatorial G).withArcWeight c hc`. -/
theorem cutCapOut_withArcWeight_eq_inner_lapOut (G : DirectedMultigraph V A) [Fintype V]
    [Fintype A] (c : A → ℝ) (hc : ∀ a : A, 0 < c a) (X : Set V) :
    ((∑ a ∈ (ofCombinatorial G).inArcs X Xᶜ, c a : ℝ) : ℂ) =
      inner ℂ (WeightedL2.indicator X)
        (((ofCombinatorial G).withArcWeight c hc).lapOut (WeightedL2.indicator X)) := by
  rw [← cutCapOut_withArcWeight (ofCombinatorial G) c hc X, cutCapOut_eq_inner_lapOut]

/-- Dual capacity specialization of item (i) on `(ofCombinatorial G).withArcWeight c hc`. -/
theorem cutCapIn_withArcWeight_eq_inner_lapIn (G : DirectedMultigraph V A) [Fintype V]
    [Fintype A] (c : A → ℝ) (hc : ∀ a : A, 0 < c a) (X : Set V) :
    ((∑ a ∈ (ofCombinatorial G).outArcs X Xᶜ, c a : ℝ) : ℂ) =
      inner ℂ (WeightedL2.indicator X)
        (((ofCombinatorial G).withArcWeight c hc).lapIn (WeightedL2.indicator X)) := by
  rw [← cutCapIn_withArcWeight (ofCombinatorial G) c hc X, cutCapIn_eq_inner_lapIn]

/-- Normalization `η / mA` in `ℓ₂(A, mA)` used in the flow-value formula (item (ii)). -/
noncomputable def flowOverCap (Gc : WeightedDigraph V A) (η : A → ℂ) : Gc.arcSpace :=
  ⟨fun a ↦ η a / (Gc.mA a : ℂ)⟩

theorem flowOverCap_def (Gc : WeightedDigraph V A) (η : A → ℂ) :
    Gc.flowOverCap η = ⟨fun a ↦ η a / (Gc.mA a : ℂ)⟩ := by
  rw [flowOverCap]

@[simp] theorem flowOverCap_apply (Gc : WeightedDigraph V A) (η : A → ℂ) (a : A) :
    Gc.flowOverCap η a = η a / (Gc.mA a : ℂ) := by
  rw [flowOverCap]; rfl

theorem cut_sub_eq_neg_inner_dGrad (Gc : WeightedDigraph V A) [Fintype A] (η : A → ℂ)
    (X : Set V) :
    ∑ a ∈ Gc.inArcs X Xᶜ, η a - ∑ a ∈ Gc.outArcs X Xᶜ, η a =
      -inner ℂ (Gc.dGrad (WeightedL2.indicator X)) (Gc.flowOverCap η) := by
  classical
  rw [WeightedL2.inner_eq_sum, ← Finset.sum_neg_distrib]
  have hsum :
      ∑ a : A, -(starRingEnd ℂ (Gc.dGrad (WeightedL2.indicator X) a) *
          Gc.flowOverCap η a * (Gc.mA a : ℂ)) =
        ∑ a : A, ((if a ∈ Gc.inArcs X Xᶜ then η a else 0) -
          (if a ∈ Gc.outArcs X Xᶜ then η a else 0)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmA : (Gc.mA a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Gc.mA_pos a).ne'
    rw [flowOverCap_apply, mul_assoc, div_mul_cancel₀ _ hmA]
    simp only [dGrad_apply, WeightedL2.indicator_apply, mem_inArcs, mem_outArcs, Set.mem_compl_iff]
    by_cases hs : Gc.graph.src a ∈ X <;> by_cases ht : Gc.graph.tgt a ∈ X <;> simp [hs, ht]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.univ_inter]

theorem cut_sub_eq_neg_inner_dGrad_adjoint (Gc : WeightedDigraph V A) [Fintype V] [Fintype A]
    (η : A → ℂ) (X : Set V) :
    ∑ a ∈ Gc.inArcs X Xᶜ, η a - ∑ a ∈ Gc.outArcs X Xᶜ, η a =
      -inner ℂ (WeightedL2.indicator (m := Gc.mV) (hm := Gc.mV_pos) X)
          (LinearMap.adjoint Gc.dGrad (Gc.flowOverCap η)) := by
  rw [LinearMap.adjoint_inner_right, cut_sub_eq_neg_inner_dGrad]

theorem inner_indicator_dGrad_adjoint_eq_sum_orientedFlow (Gc : WeightedDigraph V A)
    [Fintype V] [Fintype A] [DecidableEq V] (η : A → ℂ) (X : Set V)
    [DecidablePred (· ∈ X)] :
    inner ℂ (WeightedL2.indicator (m := Gc.mV) (hm := Gc.mV_pos) X)
        (LinearMap.adjoint Gc.dGrad (Gc.flowOverCap η)) =
      ∑ v ∈ Finset.univ.filter (· ∈ X),
        ∑ a : A, Gc.orientedFlowAt (Gc.flowOverCap η) a v * (Gc.mA a : ℂ) := by
  rw [WeightedL2.inner_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [WeightedL2.indicator_apply]
  split_ifs with hv
  · have hmV : (Gc.mV v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Gc.mV_pos v).ne'
    rw [map_one, one_mul, dGrad_adjoint_apply_orientedFlow, mul_comm ((Gc.mV v : ℂ)⁻¹),
      mul_assoc, inv_mul_cancel₀ hmV, mul_one]
  · simp

end CutCapacities

end WeightedDigraph

section TransportationFlows

open WeightedDigraph

variable {V A : Type*}

/-- Net flow out of vertex `x`: `∑_{a ∈ A_x^-} η(a) - ∑_{a ∈ A_x^+} η(a)`. -/
def netFlowOut (G : DirectedMultigraph V A) [Fintype A] [DecidableEq V] (η : A → ℂ)
    (x : V) : ℂ :=
  ∑ a ∈ G.outEdges x, η a - ∑ a ∈ G.inEdges x, η a

/-- Net flow into vertex `y`: `∑_{a ∈ A_y^+} η(a) - ∑_{a ∈ A_y^-} η(a)`. -/
def netFlowIn (G : DirectedMultigraph V A) [Fintype A] [DecidableEq V] (η : A → ℂ)
    (y : V) : ℂ :=
  ∑ a ∈ G.inEdges y, η a - ∑ a ∈ G.outEdges y, η a

theorem netFlowOut_def (G : DirectedMultigraph V A) [Fintype A] [DecidableEq V] (η : A → ℂ)
    (x : V) :
    netFlowOut G η x = ∑ a ∈ G.outEdges x, η a - ∑ a ∈ G.inEdges x, η a := by
  rw [netFlowOut]

theorem netFlowIn_def (G : DirectedMultigraph V A) [Fintype A] [DecidableEq V] (η : A → ℂ)
    (y : V) :
    netFlowIn G η y = ∑ a ∈ G.inEdges y, η a - ∑ a ∈ G.outEdges y, η a := by
  rw [netFlowIn]

theorem netFlowIn_eq_neg_netFlowOut (G : DirectedMultigraph V A) [Fintype A] [DecidableEq V]
    (η : A → ℂ) (v : V) :
    netFlowIn G η v = -netFlowOut G η v := by
  rw [netFlowIn_def, netFlowOut_def, neg_sub]

/-- Feasible `(V₀, V₁)`-flow with capacity `c : A → ℝ`: a `(V₀, V₁)`-flow taking real values
satisfying `0 ≤ η(a) ≤ c(a)` for every arc `a ∈ A`. -/
def IsFeasibleFlow (G : DirectedMultigraph V A) [Fintype A] (c : A → ℝ) (V₀ V₁ : Set V)
    (η : (ofCombinatorial G).arcSpace) : Prop :=
  (ofCombinatorial G).IsFlow V₀ V₁ η ∧
    ∀ a : A, (η a).im = 0 ∧ 0 ≤ (η a).re ∧ (η a).re ≤ c a

theorem isFeasibleFlow_def (G : DirectedMultigraph V A) [Fintype A] (c : A → ℝ) (V₀ V₁ : Set V)
    (η : (ofCombinatorial G).arcSpace) :
    IsFeasibleFlow G c V₀ V₁ η ↔
      (ofCombinatorial G).IsFlow V₀ V₁ η ∧
        ∀ a : A, (η a).im = 0 ∧ 0 ≤ (η a).re ∧ (η a).re ≤ c a := by
  rw [IsFeasibleFlow]

private theorem sum_netFlowOut_filter_eq_cut_sub [Fintype V] [Fintype A] [DecidableEq V]
    (Gc : WeightedDigraph V A) (η : A → ℂ) (X : Set V) [DecidablePred (· ∈ X)] :
    ∑ v ∈ Finset.univ.filter (· ∈ X), netFlowOut Gc.graph η v =
      ∑ a ∈ Gc.inArcs X Xᶜ, η a - ∑ a ∈ Gc.outArcs X Xᶜ, η a := by
  classical
  simp only [netFlowOut_def, Finset.sum_sub_distrib]
  have hout :
      ∑ v ∈ Finset.univ.filter (· ∈ X), ∑ a ∈ Gc.graph.outEdges v, η a =
        ∑ a : A, if Gc.graph.src a ∈ X then η a else 0 := by
    have h1 : ∀ v : V, ∑ a ∈ Gc.graph.outEdges v, η a =
        ∑ a : A, if v = Gc.graph.src a then η a else 0 := fun v ↦ by
      have hfilt : Gc.graph.outEdges v = Finset.univ.filter (fun a ↦ v = Gc.graph.src a) := by
        ext a; simp [DirectedMultigraph.mem_outEdges, eq_comm]
      rw [hfilt, Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  have hin :
      ∑ v ∈ Finset.univ.filter (· ∈ X), ∑ a ∈ Gc.graph.inEdges v, η a =
        ∑ a : A, if Gc.graph.tgt a ∈ X then η a else 0 := by
    have h1 : ∀ v : V, ∑ a ∈ Gc.graph.inEdges v, η a =
        ∑ a : A, if v = Gc.graph.tgt a then η a else 0 := fun v ↦ by
      have hfilt : Gc.graph.inEdges v = Finset.univ.filter (fun a ↦ v = Gc.graph.tgt a) := by
        ext a; simp [DirectedMultigraph.mem_inEdges, eq_comm]
      rw [hfilt, Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hout, hin, ← Finset.sum_sub_distrib]
  have hterm :
      ∑ a : A, ((if Gc.graph.src a ∈ X then η a else 0) -
          (if Gc.graph.tgt a ∈ X then η a else 0)) =
        ∑ a : A, ((if a ∈ Gc.inArcs X Xᶜ then η a else 0) -
          (if a ∈ Gc.outArcs X Xᶜ then η a else 0)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [mem_inArcs, mem_outArcs, Set.mem_compl_iff]
    by_cases hs : Gc.graph.src a ∈ X <;> by_cases ht : Gc.graph.tgt a ∈ X <;> simp [hs, ht]
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.univ_inter]

private theorem sum_netFlowOut_univ [Fintype V] [Fintype A] [DecidableEq V]
    (G : DirectedMultigraph V A) (η : A → ℂ) :
    ∑ v : V, netFlowOut G η v = 0 := by
  have h := sum_netFlowOut_filter_eq_cut_sub (ofCombinatorial G) η Set.univ
  have huniv : Finset.univ.filter (· ∈ (Set.univ : Set V)) = Finset.univ := by ext; simp
  have hin : (ofCombinatorial G).inArcs Set.univ Set.univᶜ = ∅ := by ext; simp
  have hout : (ofCombinatorial G).outArcs Set.univ Set.univᶜ = ∅ := by ext; simp
  rw [huniv, hin, hout] at h
  simpa using h

/-- For any `(x, y)`-flow `η` with `x ≠ y`, the net flow out of `x` equals the net flow into
`y` (Section 4, item (ii)). -/
theorem netFlowOut_source_eq_netFlowIn_sink (G : DirectedMultigraph V A) [Finite V] [Fintype A]
    [DecidableEq V] {x y : V} (hxy : x ≠ y) {η : (ofCombinatorial G).arcSpace}
    (hη : (ofCombinatorial G).IsFlow {x} {y} η) :
    netFlowOut G η x = netFlowIn G η y := by
  let _ := Fintype.ofFinite V
  have hflow := (isFlow_ofCombinatorial_iff G {x} {y} η).mp hη
  have hsum : ∑ v : V, netFlowOut G η v = 0 := sum_netFlowOut_univ G η
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hsum
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  rw [← Finset.add_sum_erase _ _ hy] at hsum
  have hrest : ∑ v ∈ (Finset.univ.erase x).erase y, netFlowOut G η v = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    have hvc : v ∈ (({x} : Set V) ∪ {y})ᶜ := by simp [hvx, hvy]
    rw [netFlowOut_def, hflow v hvc, sub_self]
  rw [hrest, add_zero] at hsum
  rw [netFlowIn_eq_neg_netFlowOut]
  exact eq_neg_iff_add_eq_zero.mpr hsum

/-- Cut-value formula for any `(x, y)`-flow `η` and any `(x, y)`-cut `X` (`x ∈ X`, `y ∉ X`):
`netFlowOut G η x = ∑_{a ∈ K⁺} η(a) - ∑_{a ∈ K⁻} η(a)`. -/
theorem netFlowOut_eq_cut_sub (G : DirectedMultigraph V A) [Finite V] [Fintype A] [DecidableEq V]
    {x y : V} {η : (ofCombinatorial G).arcSpace} (hη : (ofCombinatorial G).IsFlow {x} {y} η)
    {X : Set V} (hx : x ∈ X) (hy : y ∉ X) :
    netFlowOut G η x =
      ∑ a ∈ (ofCombinatorial G).inArcs X Xᶜ, η a -
        ∑ a ∈ (ofCombinatorial G).outArcs X Xᶜ, η a := by
  classical
  let _ := Fintype.ofFinite V
  have hflow := (isFlow_ofCombinatorial_iff G {x} {y} η).mp hη
  rw [← sum_netFlowOut_filter_eq_cut_sub (ofCombinatorial G) η X, ofCombinatorial_graph]
  have hxmem : x ∈ Finset.univ.filter (· ∈ X) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  rw [← Finset.add_sum_erase _ _ hxmem]
  have hrest : ∑ v ∈ (Finset.univ.filter (· ∈ X)).erase x, netFlowOut G η v = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
    have hvX : v ∈ X := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
    have hvy : v ≠ y := fun h ↦ hy (h ▸ hvX)
    have hvc : v ∈ (({x} : Set V) ∪ {y})ᶜ := by simp [hvx, hvy]
    rw [netFlowOut_def, hflow v hvc, sub_self]
  rw [hrest, add_zero]

/-- Item (ii) in Section 4: `netFlowOut G η x = -⟨1_X, d*(η / mA)⟩_{ℓ₂(V, mV)}` for any
weighted digraph `Gc` with `Gc.graph = G`. -/
theorem netFlowOut_eq_neg_inner_dGrad_adjoint (G : DirectedMultigraph V A) [Fintype V] [Fintype A]
    [DecidableEq V] (Gc : WeightedDigraph V A) (hG : Gc.graph = G) {x y : V}
    {η : (ofCombinatorial G).arcSpace} (hη : (ofCombinatorial G).IsFlow {x} {y} η)
    {X : Set V} (hx : x ∈ X) (hy : y ∉ X) :
    netFlowOut G η x =
      -inner ℂ (WeightedL2.indicator (m := Gc.mV) (hm := Gc.mV_pos) X)
          (LinearMap.adjoint Gc.dGrad (Gc.flowOverCap η)) := by
  have hin : Gc.inArcs X Xᶜ = (ofCombinatorial G).inArcs X Xᶜ :=
    inArcs_eq_of_graph_eq (by simp [hG]) X Xᶜ
  have hout : Gc.outArcs X Xᶜ = (ofCombinatorial G).outArcs X Xᶜ :=
    outArcs_eq_of_graph_eq (by simp [hG]) X Xᶜ
  rw [netFlowOut_eq_cut_sub G hη hx hy, ← hin, ← hout, cut_sub_eq_neg_inner_dGrad_adjoint]

/-- Item (ii) in Section 4: `netFlowOut G η x = -⟨d 1_X, η / mA⟩_{ℓ₂(A, mA)}` for any
weighted digraph `Gc` with `Gc.graph = G`. -/
theorem netFlowOut_eq_neg_inner_dGrad (G : DirectedMultigraph V A) [Finite V] [Fintype A]
    [DecidableEq V] (Gc : WeightedDigraph V A) (hG : Gc.graph = G) {x y : V}
    {η : (ofCombinatorial G).arcSpace} (hη : (ofCombinatorial G).IsFlow {x} {y} η)
    {X : Set V} (hx : x ∈ X) (hy : y ∉ X) :
    netFlowOut G η x =
      -inner ℂ (Gc.dGrad (WeightedL2.indicator (m := Gc.mV) (hm := Gc.mV_pos) X))
          (Gc.flowOverCap η) := by
  let _ := Fintype.ofFinite V
  rw [netFlowOut_eq_neg_inner_dGrad_adjoint G Gc hG hη hx hy, LinearMap.adjoint_inner_right]

/-- Exact Section 4 item (ii) formula `∑_{a ∈ A_x^-} η(a) = -⟨d 1_X, η / mA⟩` when the sum
of flows entering `x` vanishes. -/
theorem sum_outEdges_eq_neg_inner_dGrad_of_sum_inEdges_eq_zero (G : DirectedMultigraph V A)
    [Finite V] [Fintype A] [DecidableEq V] (Gc : WeightedDigraph V A) (hG : Gc.graph = G)
    {x y : V} {η : (ofCombinatorial G).arcSpace} (hη : (ofCombinatorial G).IsFlow {x} {y} η)
    (hin : ∑ a ∈ G.inEdges x, η a = 0) {X : Set V} (hx : x ∈ X) (hy : y ∉ X) :
    ∑ a ∈ G.outEdges x, η a =
      -inner ℂ (Gc.dGrad (WeightedL2.indicator (m := Gc.mV) (hm := Gc.mV_pos) X))
          (Gc.flowOverCap η) := by
  rw [← netFlowOut_eq_neg_inner_dGrad G Gc hG hη hx hy, netFlowOut_def, hin, sub_zero]

/-- Exact Section 4 item (ii) formula when the source `x` has no incoming arcs (`A_x^+ = ∅`). -/
theorem sum_outEdges_eq_neg_inner_dGrad_of_inEdges_empty (G : DirectedMultigraph V A)
    [Finite V] [Fintype A] [DecidableEq V] (Gc : WeightedDigraph V A) (hG : Gc.graph = G)
    {x y : V} {η : (ofCombinatorial G).arcSpace} (hη : (ofCombinatorial G).IsFlow {x} {y} η)
    (hin : G.inEdges x = ∅) {X : Set V} (hx : x ∈ X) (hy : y ∉ X) :
    ∑ a ∈ G.outEdges x, η a =
      -inner ℂ (Gc.dGrad (WeightedL2.indicator (m := Gc.mV) (hm := Gc.mV_pos) X))
          (Gc.flowOverCap η) :=
  sum_outEdges_eq_neg_inner_dGrad_of_sum_inEdges_eq_zero G Gc hG hη (by simp [hin]) hx hy

/-- Weak max-flow/min-cut duality: for any feasible `(x, y)`-flow `η` with positive capacities `c`
and any `(x, y)`-cut `X`, `(netFlowOut G η x).re ≤ cutCapOut X`. -/
theorem netFlowOut_re_le_cutCapOut_of_isFeasibleFlow (G : DirectedMultigraph V A)
    [Finite V] [Fintype A] [DecidableEq V] (c : A → ℝ) (hc : ∀ a : A, 0 < c a)
    {x y : V} {η : (ofCombinatorial G).arcSpace} (hη : IsFeasibleFlow G c {x} {y} η)
    {X : Set V} (hx : x ∈ X) (hy : y ∉ X) :
    (netFlowOut G η x).re ≤ ((ofCombinatorial G).withArcWeight c hc).cutCapOut X := by
  rw [netFlowOut_eq_cut_sub G hη.1 hx hy, Complex.sub_re, Complex.re_sum, Complex.re_sum,
    cutCapOut_withArcWeight]
  have hin : ∑ a ∈ (ofCombinatorial G).inArcs X Xᶜ, (η a).re ≤
      ∑ a ∈ (ofCombinatorial G).inArcs X Xᶜ, c a :=
    Finset.sum_le_sum fun a _ ↦ (hη.2 a).2.2
  have hout : 0 ≤ ∑ a ∈ (ofCombinatorial G).outArcs X Xᶜ, (η a).re :=
    Finset.sum_nonneg fun a _ ↦ (hη.2 a).2.1
  linarith

end TransportationFlows

end Papers.arxiv_2305_16773
