/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Normalized Laplacian
   eigenvalues of hypergraphs", arXiv:2303.13145, https://arxiv.org/abs/2303.13145. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13145.SpectralCharacterization

/-!
# Edge-Deletion Eigenvalue Interlacing for Uniform Hypergraphs

Normalized Laplacian `k / (k - 1)` spectral bounds without isolated-vertex assumptions and the
edge-deletion eigenvalue interlacing theorem for `k`-uniform hypergraphs (`arXiv:2303.13145v3`,
Sections 3–4).

## Main declarations

- **Universal `k / (k - 1)` upper bounds**:
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.modRayleighH_le_div_sub_one`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_le_div_sub_one`.
- **Edge-deletion interlacing bounds**:
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.deleteEdge_normLapEig₁_le_normLapEigInt`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEigInt_le_deleteEdge`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig_deleteEdge_interlacing`,
  `Papers.arxiv_2303_13145.Hypergraph.exists_two_edge_noIsolated_isolated_edge_component`.

## Source correspondence

`main.tex` (`arXiv:2303.13145v3`), Sections 3–4:
- Section 3 (Theorem 3.2), extended unconditionally to hypergraphs possibly containing isolated
  vertices: `Papers.arxiv_2303_13145.Hypergraph.IsUniform.modRayleighH_le_div_sub_one`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_le_div_sub_one`.
- Section 4, Theorem 4.1:
  - Claim 1 (`λ_i(H - e) ≤ λ_{i - k + 1}(H)`):
    `Papers.arxiv_2303_13145.Hypergraph.IsUniform.deleteEdge_normLapEig₁_le_normLapEigInt`.
  - Claim 2 (`λ_{i + k - 1}(H) ≤ λ_i(H - e)`):
    `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEigInt_le_deleteEdge`.
  - Combined interlacing theorem (Theorem 4.1):
    `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig_deleteEdge_interlacing`.

## Formalization notes

None in the statement of Theorem 4.1. In the proof (`main.tex`, Section 4, `arXiv:2303.13145v3`),
having at least two hyperedges does not guarantee `∃ v₁ ∈ e, d_H(v₁) ≥ 2` when `e` forms an
isolated edge component (`∀ v ∈ e, d_H(v) = 1`), so the formalization splits directly on
`∃ v₁ ∈ e, 2 ≤ d_H(v₁)` versus `∀ v ∈ e, d_H(v) ≤ 1`. The `k / (k - 1)` upper bound cited in the
proof is also proved unconditionally here without assuming no isolated vertices.
-/

@[expose] public section

namespace Papers.arxiv_2303_13145

open Finset _root_.Hypergraph

namespace Hypergraph

/-! ### 1. Universal `k / (k - 1)` Upper Bounds -/

section UniformUpperBound

private lemma modRayleighH_nonneg {V : Type*} [Fintype V] {H : Hypergraph V}
    (hge : HasCardGeTwoEdges H) (y : V → ℝ) : 0 ≤ modRayleighH H y := by
  rw [modRayleighH_def]
  refine div_nonneg (HasCardGeTwoEdges.rayleighNum_nonneg hge y) ?_
  rw [modRayleighDen_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma sum_edgeFinset_sum_sq_eq_rayleighDen {V : Type*} [Fintype V]
    (H : Hypergraph V) (y : V → ℝ) :
    ∑ e ∈ H.edgeFinset, ∑ u ∈ e, y u ^ 2 = rayleighDen H y := by
  classical
  have hrewrite : ∀ e ∈ H.edgeFinset,
      (∑ u ∈ e, y u ^ 2) = ∑ u : V, if u ∈ e then y u ^ 2 else 0 := fun e _ ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm, rayleighDen_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfilt : H.edgeFinset.filter (fun e ↦ u ∈ e) = H.incEdgeFinset u := by
    ext e; simp [mem_incEdgeFinset]
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, H.card_incEdgeFinset]

private lemma rayleighDen_le_modRayleighDen {V : Type*} [Fintype V]
    (H : Hypergraph V) (y : V → ℝ) : rayleighDen H y ≤ modRayleighDen H y := by
  rw [rayleighDen_def, modRayleighDen_def]
  refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast (by rw [modWeight_def]; split_ifs <;> omega : H.degree u ≤ modWeight H u)

/-- For any `k`-uniform hypergraph (`2 ≤ k`), with or without isolated vertices, the modified
Rayleigh quotient `modRayleighH H y` is at most `k / (k - 1)` for every vector `y : V → ℝ`. -/
theorem IsUniform.modRayleighH_le_div_sub_one {V : Type*} [Fintype V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (y : V → ℝ) :
    modRayleighH H y ≤ (k : ℝ) / ((k : ℝ) - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hk : (1 : ℝ) < k)
  by_cases hy : y = 0
  · subst hy
    have hden0 : modRayleighDen H 0 = 0 := by simp [modRayleighDen_def]
    rw [modRayleighH_def, hden0, div_zero]
    positivity
  · have hden_pos : 0 < modRayleighDen H y := modRayleighDen_pos hy
    rw [modRayleighH_def, div_le_iff₀ hden_pos]
    calc rayleighNum H y
        ≤ ∑ e ∈ H.edgeFinset, ((#e : ℝ) / ((#e : ℝ) - 1)) * (∑ u ∈ e, y u ^ 2) :=
          HasCardGeTwoEdges.rayleighNum_le_sum_sq (IsUniform.hasCardGeTwoEdges hu hk) y
      _ = ((k : ℝ) / ((k : ℝ) - 1)) * ∑ e ∈ H.edgeFinset, ∑ u ∈ e, y u ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [hu.card_eq_of_mem_edgeFinset he]
      _ = ((k : ℝ) / ((k : ℝ) - 1)) * rayleighDen H y := by
          rw [sum_edgeFinset_sum_sq_eq_rayleighDen H y]
      _ ≤ ((k : ℝ) / ((k : ℝ) - 1)) * modRayleighDen H y :=
          mul_le_mul_of_nonneg_left (rayleighDen_le_modRayleighDen H y) (by positivity)

/-- For any `k`-uniform hypergraph (`2 ≤ k`), with or without isolated vertices, every normalized
Laplacian eigenvalue `normLapEig₁ H i` (`i : ℕ`) is at most `k / (k - 1)`. -/
theorem IsUniform.normLapEig₁_le_div_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k) (hk : 2 ≤ k) (i : ℕ) :
    normLapEig₁ H i ≤ (k : ℝ) / ((k : ℝ) - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hk : (1 : ℝ) < k)
  by_cases hi : 1 ≤ i ∧ i ≤ Fintype.card V
  · obtain ⟨hi1, hin⟩ := hi
    rw [HasCardGeTwoEdges.normLapEig₁_eq_maxMinFunctional_modRayleighH
        (IsUniform.hasCardGeTwoEdges hu hk) hi1 hin,
      Matrix.maxMinFunctional_def]
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := V → ℝ)
      (by simpa only [Module.finrank_pi] using hin)
    refine csSup_le ⟨_, Submodule.span ℝ (Set.range v),
      by rw [finrank_span_eq_card hv, Fintype.card_fin], rfl⟩ ?_
    rintro _ ⟨F, hF, rfl⟩
    have hne_bot : F ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hF; omega
    obtain ⟨y, hyF, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    rw [Matrix.subspaceInfNonZero_def]
    have hbdd : BddBelow {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ modRayleighH H x = r} :=
      ⟨0, fun _ ⟨x, _, _, hr⟩ ↦
        hr ▸ modRayleighH_nonneg (IsUniform.hasCardGeTwoEdges hu hk) x⟩
    exact (csInf_le hbdd ⟨y, hyF, hy0, rfl⟩).trans
      (IsUniform.modRayleighH_le_div_sub_one hu hk y)
  · rw [normLapEig₁_def, dite_eq_right hi]
    positivity

end UniformUpperBound

/-! ### 2. Variational Dimension Helpers and Edge-Deletion Identities -/

section VariationalHelpers

private lemma exists_submodule_le_finrank_eq {V : Type*} (B : Submodule ℝ (V → ℝ))
    {d : ℕ} (hd : d ≤ Module.finrank ℝ B) :
    ∃ G : Submodule ℝ (V → ℝ), G ≤ B ∧ Module.finrank ℝ G = d := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hd
  have hv' := hv.map' B.subtype (Submodule.ker_subtype _)
  exact ⟨Submodule.span ℝ (Set.range (B.subtype ∘ v)),
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (v j).2),
    by rw [finrank_span_eq_card hv', Fintype.card_fin]⟩

private lemma minMaxSubspaceFunctional_le_minMaxFunctional_of_finrank {V : Type*} [Fintype V]
    (f : (V → ℝ) → ℝ) (S : Submodule ℝ (V → ℝ)) {d₁ d₂ : ℕ}
    (hd₁n : d₁ ≤ Fintype.card V) (hd₂ : 1 ≤ d₂)
    (hdim : Fintype.card V + d₂ ≤ d₁ + Module.finrank ℝ S)
    {m M : ℝ} (hlo : ∀ x : V → ℝ, m ≤ f x) (hhi : ∀ x : V → ℝ, f x ≤ M) :
    Matrix.minMaxSubspaceFunctional f S d₂ ≤ Matrix.minMaxFunctional f d₁ := by
  have hd₂S : d₂ ≤ Module.finrank ℝ S := by omega
  obtain ⟨G₀, hG₀S, hG₀d⟩ := exists_submodule_le_finrank_eq S hd₂S
  have hbdd : BddBelow {r : ℝ | ∃ G : Submodule ℝ (V → ℝ),
      G ≤ S ∧ Module.finrank ℝ G = d₂ ∧ Matrix.subspaceSupNonZero f G = r} := by
    refine ⟨m, fun _ ⟨G, _, hGd, hr⟩ ↦ hr ▸ ?_⟩
    have hne : G ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hGd; omega
    obtain ⟨x, hxG, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hbG : BddAbove {r : ℝ | ∃ y ∈ G, y ≠ 0 ∧ f y = r} :=
      ⟨M, fun _ ⟨y, _, _, hry⟩ ↦ hry ▸ hhi y⟩
    exact (hlo x).trans (le_csSup hbG ⟨x, hxG, hx0, rfl⟩)
  obtain ⟨F₀, _, hF₀d⟩ := exists_submodule_le_finrank_eq (⊤ : Submodule ℝ (V → ℝ))
    (by simpa only [finrank_top, Module.finrank_pi] using hd₁n)
  rw [Matrix.minMaxFunctional_def]
  refine le_csInf ⟨_, F₀, hF₀d, rfl⟩ fun _ ⟨F, hFd, hr⟩ ↦ ?_
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq F S
  have hsup_le : Module.finrank ℝ ↥(F ⊔ S) ≤ Fintype.card V := by
    simpa only [Module.finrank_pi] using Submodule.finrank_le (F ⊔ S)
  have hinf_ge : d₂ ≤ Module.finrank ℝ ↥(F ⊓ S) := by omega
  obtain ⟨G, hG_inf, hGd⟩ := exists_submodule_le_finrank_eq (F ⊓ S) hinf_ge
  have hGS : G ≤ S := hG_inf.trans inf_le_right
  have hGF : G ≤ F := hG_inf.trans inf_le_left
  have hneG : G ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hGd; omega
  obtain ⟨x₀, hx₀G, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneG
  have hbF : BddAbove {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ f x = r} :=
    ⟨M, fun _ ⟨x, _, _, hrx⟩ ↦ hrx ▸ hhi x⟩
  have hsup_le_sup : Matrix.subspaceSupNonZero f G ≤ Matrix.subspaceSupNonZero f F := by
    rw [Matrix.subspaceSupNonZero_def, Matrix.subspaceSupNonZero_def]
    exact csSup_le_csSup hbF ⟨_, x₀, hx₀G, hx₀0, rfl⟩ fun _ ⟨x, hxG, hx0, hrx⟩ ↦
      ⟨x, hGF hxG, hx0, hrx⟩
  exact hr ▸ (csInf_le hbdd ⟨G, hGS, hGd, rfl⟩).trans hsup_le_sup

private lemma maxMinFunctional_le_maxMinSubspaceFunctional_of_finrank {V : Type*} [Fintype V]
    (f : (V → ℝ) → ℝ) (S : Submodule ℝ (V → ℝ)) {d₁ d₂ : ℕ}
    (hd₁n : d₁ ≤ Fintype.card V) (hd₂ : 1 ≤ d₂)
    (hdim : Fintype.card V + d₂ ≤ d₁ + Module.finrank ℝ S)
    {m M : ℝ} (hlo : ∀ x : V → ℝ, m ≤ f x) (hhi : ∀ x : V → ℝ, f x ≤ M) :
    Matrix.maxMinFunctional f d₁ ≤ Matrix.maxMinSubspaceFunctional f S d₂ := by
  have h := minMaxSubspaceFunctional_le_minMaxFunctional_of_finrank (fun x ↦ -f x) S
    hd₁n hd₂ hdim (fun x ↦ neg_le_neg (hhi x)) (fun x ↦ neg_le_neg (hlo x))
  rw [← Matrix.minMaxSubspaceFunctional_top, Matrix.minMaxSubspaceFunctional_neg,
    Matrix.minMaxSubspaceFunctional_neg, Matrix.maxMinSubspaceFunctional_top] at h
  linarith

end VariationalHelpers

section DeleteEdgeUniform

private lemma isUniform_deleteEdge {V : Type*} {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (e : Set V) : (H.deleteEdge e).IsUniform k := by
  rw [deleteEdge_def]
  exact hu.deleteEdges {e}

end DeleteEdgeUniform

section DeleteEdgeFinite

private lemma edgeFinset_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (e : Set V) :
    (H.deleteEdge e).edgeFinset = H.edgeFinset.erase (Set.toFinite e).toFinset := by
  ext f
  simp only [mem_edgeFinset, mem_deleteEdge_edgeSet_iff, Finset.mem_erase, ne_eq]
  rw [and_comm]
  refine and_congr_left fun _ ↦ not_congr ?_
  exact ⟨fun h ↦ Finset.coe_injective (h.trans (Set.Finite.coe_toFinset _).symm),
    fun h ↦ (congrArg ((↑) : Finset V → Set V) h).trans (Set.Finite.coe_toFinset _)⟩

private lemma incEdgeFinset_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (e : Set V) (u : V) :
    (H.deleteEdge e).incEdgeFinset u = (H.incEdgeFinset u).erase (Set.toFinite e).toFinset := by
  ext f
  simp only [mem_incEdgeFinset, mem_deleteEdge_edgeSet_iff, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨⟨hfE, hfne⟩, hfu⟩
    exact ⟨fun hfe ↦ hfne (by rw [hfe, Set.Finite.coe_toFinset]), hfE, hfu⟩
  · rintro ⟨hfne, hfE, hfu⟩
    refine ⟨⟨hfE, fun hfe ↦ hfne (Finset.coe_injective ?_)⟩, hfu⟩
    rw [hfe, Set.Finite.coe_toFinset]

private lemma degree_deleteEdge_of_mem {V : Type*} [Finite V] {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) {u : V} (hu : u ∈ e) :
    (H.deleteEdge e).degree u + 1 = H.degree u := by
  have := Fintype.ofFinite V
  classical
  let ef := (Set.toFinite e).toFinset
  have hue : u ∈ ef := (Set.Finite.mem_toFinset _).mpr hu
  have hef : ef ∈ H.incEdgeFinset u := mem_incEdgeFinset.mpr ⟨by simpa [ef] using he, hue⟩
  rw [← H.card_incEdgeFinset u, ← (H.deleteEdge e).card_incEdgeFinset u,
    incEdgeFinset_deleteEdge, Finset.card_erase_add_one hef]

private lemma degree_deleteEdge_of_notMem {V : Type*} [Finite V] (H : Hypergraph V) (e : Set V)
    {u : V} (hu : u ∉ e) : (H.deleteEdge e).degree u = H.degree u := by
  have := Fintype.ofFinite V
  classical
  let ef := (Set.toFinite e).toFinset
  have hue : u ∉ ef := fun h ↦ hu ((Set.Finite.mem_toFinset _).mp h)
  have hef : ef ∉ H.incEdgeFinset u := fun h ↦ hue (mem_incEdgeFinset.mp h).2
  rw [← H.card_incEdgeFinset u, ← (H.deleteEdge e).card_incEdgeFinset u,
    incEdgeFinset_deleteEdge, Finset.erase_eq_of_notMem hef]

private lemma modWeight_deleteEdge_le {V : Type*} [Finite V] (H : Hypergraph V) {e : Set V}
    (he : e ∈ E(H)) (u : V) : modWeight (H.deleteEdge e) u ≤ modWeight H u := by
  by_cases hu : u ∈ e
  · have hd := degree_deleteEdge_of_mem he hu
    rw [modWeight_def, modWeight_def]
    split_ifs <;> omega
  · rw [modWeight_def, modWeight_def, degree_deleteEdge_of_notMem H e hu]

private lemma modWeight_deleteEdge_cast_of_mem_of_ne_one {V : Type*} [Finite V] (H : Hypergraph V)
    {e : Set V} (he : e ∈ E(H)) {u : V} (hu : u ∈ e) (h1 : H.degree u ≠ 1) :
    (modWeight (H.deleteEdge e) u : ℝ) = (modWeight H u : ℝ) - 1 := by
  have hd := degree_deleteEdge_of_mem he hu
  have hpos1 : (H.deleteEdge e).degree u ≠ 0 := by omega
  have hpos2 : H.degree u ≠ 0 := by omega
  simp only [modWeight_def, ite_eq_right hpos1, ite_eq_right hpos2]
  have hle : 1 ≤ H.degree u := by omega
  rw [show (H.deleteEdge e).degree u = H.degree u - 1 by omega, Nat.cast_sub hle, Nat.cast_one]

private lemma modWeight_deleteEdge_cast_of_mem_of_eq_one {V : Type*} [Finite V] (H : Hypergraph V)
    {e : Set V} (he : e ∈ E(H)) {u : V} (hu : u ∈ e) (h1 : H.degree u = 1) :
    (modWeight (H.deleteEdge e) u : ℝ) = (modWeight H u : ℝ) := by
  have hd := degree_deleteEdge_of_mem he hu
  have hd0 : (H.deleteEdge e).degree u = 0 := by omega
  simp [modWeight_def, hd0, h1]

private lemma modWeight_deleteEdge_cast_of_notMem {V : Type*} [Finite V] (H : Hypergraph V)
    (e : Set V) {u : V} (hu : u ∉ e) :
    (modWeight (H.deleteEdge e) u : ℝ) = (modWeight H u : ℝ) := by
  simp [modWeight_def, degree_deleteEdge_of_notMem H e hu]

end DeleteEdgeFinite

section DeleteEdgeAlgebra

variable {V : Type*} [Fintype V]

private lemma rayleighNum_eq_edge_add_deleteEdge (H : Hypergraph V) {e : Set V} (he : e ∈ E(H))
    (y : V → ℝ) :
    rayleighNum H y =
      (((Set.toFinite e).toFinset.card : ℝ) - 1)⁻¹ *
          (2⁻¹ * ∑ u ∈ (Set.toFinite e).toFinset, ∑ v ∈ (Set.toFinite e).toFinset,
            (y u - y v) ^ 2) +
        rayleighNum (H.deleteEdge e) y := by
  classical
  let ef := (Set.toFinite e).toFinset
  have hef : ef ∈ H.edgeFinset := mem_edgeFinset.mpr (by simpa [ef] using he)
  rw [rayleighNum_def, rayleighNum_def, edgeFinset_deleteEdge]
  exact (Finset.add_sum_erase H.edgeFinset _ hef).symm

private lemma modRayleighDen_deleteEdge_le (H : Hypergraph V) {e : Set V} (he : e ∈ E(H))
    (x : V → ℝ) :
    modRayleighDen (H.deleteEdge e) x ≤ modRayleighDen H x := by
  rw [modRayleighDen_def, modRayleighDen_def]
  refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast modWeight_deleteEdge_le H he u

private lemma modRayleighDen_deleteEdge_ge_sub (H : Hypergraph V) {e : Set V} (he : e ∈ E(H))
    (z : V → ℝ) :
    modRayleighDen H z - ∑ u ∈ (Set.toFinite e).toFinset, z u ^ 2 ≤
      modRayleighDen (H.deleteEdge e) z := by
  classical
  let ef := (Set.toFinite e).toFinset
  have hsum : modRayleighDen (H.deleteEdge e) z =
      modRayleighDen H z -
        ∑ u : V, (if u ∈ e ∧ H.degree u ≠ 1 then (1 : ℝ) else 0) * z u ^ 2 := by
    rw [modRayleighDen_def, modRayleighDen_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hue : u ∈ e <;> by_cases h1 : H.degree u = 1
    · simp [hue, h1, modWeight_deleteEdge_cast_of_mem_of_eq_one H he hue h1]
    · simp [hue, h1, modWeight_deleteEdge_cast_of_mem_of_ne_one H he hue h1]; ring
    · simp [hue, modWeight_deleteEdge_cast_of_notMem H e hue]
    · simp [hue, modWeight_deleteEdge_cast_of_notMem H e hue]
  rw [hsum]
  refine sub_le_sub_left ?_ _
  have hrewrite : (∑ u ∈ ef, z u ^ 2) =
      ∑ u : V, (if u ∈ e then (1 : ℝ) else 0) * z u ^ 2 := by
    symm
    simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext u; simp [ef]) fun _ _ ↦ rfl
  rw [hrewrite]
  refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 h1.1).elim
  · norm_num
  · exact le_rfl

private lemma modRayleighH_deleteEdge_le_of_forall_degree_le_one {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) {e : Set V} (he : e ∈ E(H))
    (hdeg : ∀ v ∈ (Set.toFinite e).toFinset, H.degree v ≤ 1) (z : V → ℝ) :
    modRayleighH (H.deleteEdge e) z ≤ modRayleighH H z := by
  let ef := (Set.toFinite e).toFinset
  have hef_card : #ef = k :=
    hu.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr (by simpa [ef] using he))
  have hden_eq : modRayleighDen (H.deleteEdge e) z = modRayleighDen H z := by
    rw [modRayleighDen_def, modRayleighDen_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hue : u ∈ ef
    · have hue_set : u ∈ e := (Set.Finite.mem_toFinset _).mp hue
      have hd1 : H.degree u = 1 := by
        have := degree_deleteEdge_of_mem he hue_set
        have := hdeg u hue
        omega
      have hd0 : (H.deleteEdge e).degree u = 0 := by
        have := degree_deleteEdge_of_mem he hue_set
        omega
      simp [modWeight_def, hd0, hd1]
    · have hue_set : u ∉ e := fun h ↦ hue ((Set.Finite.mem_toFinset _).mpr h)
      rw [modWeight_def, modWeight_def, degree_deleteEdge_of_notMem H e hue_set]
  have hnum_le : rayleighNum (H.deleteEdge e) z ≤ rayleighNum H z := by
    have hadd := rayleighNum_eq_edge_add_deleteEdge H he z
    have hterm_nn : 0 ≤ ((#ef : ℝ) - 1)⁻¹ *
        (2⁻¹ * ∑ u ∈ ef, ∑ v ∈ ef, (z u - z v) ^ 2) := by
      have hc : (2 : ℝ) ≤ #ef := by exact_mod_cast (hef_card ▸ hk)
      exact mul_nonneg (inv_nonneg.mpr (by linarith))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _))
    linarith
  rw [modRayleighH_def, modRayleighH_def, hden_eq]
  refine div_le_div_of_nonneg_right hnum_le ?_
  rw [modRayleighDen_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private def subspaceS₀ (ef : Finset V) (k : ℕ) (v₁ : V) : Submodule ℝ (V → ℝ) where
  carrier := {z : V → ℝ | ∀ l ∈ ef, l ≠ v₁ → z v₁ + ((k : ℝ) - 1) * z l = 0}
  zero_mem' l _ _ := by simp
  add_mem' {x y} hx hy l hl hne := by
    have hx' := hx l hl hne
    have hy' := hy l hl hne
    simp only [Pi.add_apply]
    linarith
  smul_mem' c {x} hx l hl hne := by
    have hx' := hx l hl hne
    simp only [Pi.smul_apply, smul_eq_mul]
    calc c * x v₁ + ((k : ℝ) - 1) * (c * x l)
        = c * (x v₁ + ((k : ℝ) - 1) * x l) := by ring
      _ = 0 := by rw [hx', mul_zero]

private lemma finrank_subspaceS₀ {ef : Finset V} {k : ℕ} (hk : 2 ≤ k) (hef : #ef = k)
    {v₁ : V} (hv₁ : v₁ ∈ ef) :
    Module.finrank ℝ (subspaceS₀ ef k v₁) = Fintype.card V - k + 1 := by
  classical
  let S := subspaceS₀ ef k v₁
  let T := {v : V // v ∉ ef.erase v₁}
  have hk_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  let e₀ : (T → ℝ) ≃ₗ[ℝ] S :=
    { toFun := fun g ↦
        ⟨fun v ↦ if hv : v ∈ ef.erase v₁ then
            -(g ⟨v₁, Finset.notMem_erase v₁ ef⟩) / ((k : ℝ) - 1) else g ⟨v, hv⟩,
          fun l hl hne ↦ by
            have hler : l ∈ ef.erase v₁ := Finset.mem_erase.mpr ⟨hne, hl⟩
            have hv₁er : v₁ ∉ ef.erase v₁ := Finset.notMem_erase v₁ ef
            simp only [dite_eq_left hler, dite_eq_right hv₁er]
            field_simp [hk_ne]
            ring⟩
      map_add' := fun g₁ g₂ ↦ by
        ext v
        simp only [Submodule.coe_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c g ↦ by
        ext v
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring
      invFun := fun z v ↦ z.1 v.1
      left_inv := fun g ↦ by
        ext ⟨v, hv⟩
        simp only [dite_eq_right hv]
      right_inv := fun ⟨z, hz⟩ ↦ by
        ext v
        dsimp only
        split_ifs with hv
        · have hmem := hz v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
          field_simp [hk_ne]
          linarith
        · rfl }
  rw [← e₀.finrank_eq, Module.finrank_pi, Fintype.card_subtype_compl, Fintype.card_coe,
    Finset.card_erase_of_mem hv₁, hef]
  have hle : k ≤ Fintype.card V := hef ▸ Finset.card_le_univ ef
  omega

private lemma modRayleighH_deleteEdge_le_of_mem_subspaceS₀ {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) {e : Set V} (he : e ∈ E(H))
    {v₁ : V} (hv₁ : v₁ ∈ (Set.toFinite e).toFinset) (hdeg : 2 ≤ H.degree v₁)
    {z : V → ℝ} (hzS : z ∈ subspaceS₀ (Set.toFinite e).toFinset k v₁) (hz0 : z ≠ 0) :
    modRayleighH (H.deleteEdge e) z ≤ modRayleighH H z := by
  classical
  let ef := (Set.toFinite e).toFinset
  have hef_card : #ef = k :=
    hu.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr (by simpa [ef] using he))
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hk : (1 : ℝ) < k)
  have hk_ne : (k : ℝ) - 1 ≠ 0 := hk_pos.ne'
  let a : ℝ := -(z v₁) / ((k : ℝ) - 1)
  have hzv₁ : z v₁ = -((k : ℝ) - 1) * a := by
    dsimp only [a]; field_simp [hk_ne]
  have hzl : ∀ l ∈ ef.erase v₁, z l = a := fun l hl ↦ by
    have hmem := hzS l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)
    dsimp only [a]; field_simp [hk_ne]; linarith
  have hsum_ef : ∑ u ∈ ef, z u = 0 := by
    rw [← Finset.add_sum_erase ef z hv₁,
      Finset.sum_congr rfl fun u hu' ↦ hzl u hu', Finset.sum_const,
      Finset.card_erase_of_mem hv₁, hef_card, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, hzv₁]
    ring
  have hsum_sq_ef : ∑ u ∈ ef, z u ^ 2 = (k : ℝ) * ((k : ℝ) - 1) * a ^ 2 := by
    rw [← Finset.add_sum_erase ef (fun u ↦ z u ^ 2) hv₁,
      Finset.sum_congr rfl fun u hu' ↦ by rw [hzl u hu'], Finset.sum_const,
      Finset.card_erase_of_mem hv₁, hef_card, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, hzv₁]
    ring
  have hnum_eq : rayleighNum (H.deleteEdge e) z = rayleighNum H z - (k : ℝ) ^ 2 * a ^ 2 := by
    have hadd := rayleighNum_eq_edge_add_deleteEdge H he z
    have hedge := (rayleighNum_edge_eq_and_le ef (by rw [hef_card]; exact hk) z).1
    have hterm : ((#ef : ℝ) - 1)⁻¹ * (2⁻¹ * ∑ u ∈ ef, ∑ v ∈ ef, (z u - z v) ^ 2) =
        (k : ℝ) ^ 2 * a ^ 2 := by
      rw [hedge, hef_card, hsum_sq_ef, hsum_ef]
      field_simp [hk_ne]
      ring
    linarith
  have hD_pos : 0 < modRayleighDen H z := modRayleighDen_pos hz0
  let c : ℝ := (k : ℝ) * ((k : ℝ) - 1) * a ^ 2
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hD₂_pos : 0 < modRayleighDen H z - c := by
    by_cases ha : a = 0
    · simp only [c, ha, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero]
      exact hD_pos
    · have hzv₁_ne : z v₁ ≠ 0 := by rw [hzv₁]; exact mul_ne_zero (neg_ne_zero.mpr hk_ne) ha
      have hzv₁_pos : 0 < z v₁ ^ 2 := sq_pos_of_ne_zero hzv₁_ne
      have hsum_ef_le : ∑ u ∈ ef, (modWeight H u : ℝ) * z u ^ 2 ≤ modRayleighDen H z := by
        rw [modRayleighDen_def]
        exact Finset.sum_le_univ_sum_of_nonneg fun u ↦ by positivity
      have hw_v₁ : (2 : ℝ) ≤ (modWeight H v₁ : ℝ) := by
        have hpos : H.degree v₁ ≠ 0 := by omega
        rw [modWeight_def, ite_eq_right hpos]
        exact_mod_cast hdeg
      have hsub_sum : z v₁ ^ 2 + ∑ u ∈ ef, z u ^ 2 ≤
          ∑ u ∈ ef, (modWeight H u : ℝ) * z u ^ 2 := by
        rw [← Finset.add_sum_erase ef (fun u ↦ (modWeight H u : ℝ) * z u ^ 2) hv₁,
          ← Finset.add_sum_erase ef (fun u ↦ z u ^ 2) hv₁]
        have hv₁_le : 2 * z v₁ ^ 2 ≤ (modWeight H v₁ : ℝ) * z v₁ ^ 2 :=
          mul_le_mul_of_nonneg_right hw_v₁ (sq_nonneg _)
        have her_le : ∑ u ∈ ef.erase v₁, z u ^ 2 ≤
            ∑ u ∈ ef.erase v₁, (modWeight H u : ℝ) * z u ^ 2 := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have h1 : (1 : ℝ) ≤ (modWeight H u : ℝ) := by exact_mod_cast one_le_modWeight H u
          calc z u ^ 2 = 1 * z u ^ 2 := (one_mul _).symm
            _ ≤ (modWeight H u : ℝ) * z u ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        linarith
      have hbound := hsub_sum.trans hsum_ef_le
      rw [hsum_sq_ef] at hbound
      change z v₁ ^ 2 + c ≤ modRayleighDen H z at hbound
      linarith
  have hD₂_le : modRayleighDen H z - c ≤ modRayleighDen (H.deleteEdge e) z := by
    have hge := modRayleighDen_deleteEdge_ge_sub H he z
    rwa [hsum_sq_ef] at hge
  have hnum_nn : 0 ≤ rayleighNum (H.deleteEdge e) z :=
    HasCardGeTwoEdges.rayleighNum_nonneg
      (IsUniform.hasCardGeTwoEdges (isUniform_deleteEdge hu e) hk) z
  have hN_le : rayleighNum H z ≤ ((k : ℝ) / ((k : ℝ) - 1)) * modRayleighDen H z := by
    have hle := IsUniform.modRayleighH_le_div_sub_one hu hk z
    rwa [modRayleighH_def, div_le_iff₀ hD_pos] at hle
  have hmul : rayleighNum H z * c ≤ (k : ℝ) ^ 2 * a ^ 2 * modRayleighDen H z := by
    have hm := mul_le_mul_of_nonneg_right hN_le hc_nn
    have hid : ((k : ℝ) / ((k : ℝ) - 1)) * modRayleighDen H z * c =
        (k : ℝ) ^ 2 * a ^ 2 * modRayleighDen H z := by
      dsimp only [c]
      field_simp [hk_ne]
    linarith
  rw [modRayleighH_def, modRayleighH_def]
  calc rayleighNum (H.deleteEdge e) z / modRayleighDen (H.deleteEdge e) z
      ≤ rayleighNum (H.deleteEdge e) z / (modRayleighDen H z - c) :=
        div_le_div_of_nonneg_left hnum_nn hD₂_pos hD₂_le
    _ = (rayleighNum H z - (k : ℝ) ^ 2 * a ^ 2) / (modRayleighDen H z - c) := by rw [hnum_eq]
    _ ≤ rayleighNum H z / modRayleighDen H z := by
        rw [div_le_div_iff₀ hD₂_pos hD_pos]
        linarith

private def subspaceS₁ (ef : Finset V) : Submodule ℝ (V → ℝ) where
  carrier := {x : V → ℝ | ∀ u ∈ ef, ∀ v ∈ ef, x u = x v}
  zero_mem' _ _ _ _ := rfl
  add_mem' {x y} hx hy u hu v hv := by simp only [Pi.add_apply, hx u hu v hv, hy u hu v hv]
  smul_mem' c {x} hx u hu v hv := by simp only [Pi.smul_apply, smul_eq_mul, hx u hu v hv]

private lemma finrank_subspaceS₁ {ef : Finset V} {k : ℕ} (hk : 2 ≤ k) (hef : #ef = k) :
    Module.finrank ℝ (subspaceS₁ ef) = Fintype.card V - k + 1 := by
  classical
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < #ef)
  let S := subspaceS₁ ef
  let T := {v : V // v ∉ ef.erase v₀}
  let e₁ : (T → ℝ) ≃ₗ[ℝ] S :=
    { toFun := fun g ↦
        ⟨fun v ↦ if hv : v ∈ ef.erase v₀ then g ⟨v₀, Finset.notMem_erase v₀ ef⟩ else g ⟨v, hv⟩,
          fun u hu v hv ↦ by
            have hval : ∀ w ∈ ef,
                (if hw : w ∈ ef.erase v₀ then g ⟨v₀, Finset.notMem_erase v₀ ef⟩
                  else g ⟨w, hw⟩) =
                  g ⟨v₀, Finset.notMem_erase v₀ ef⟩ := fun w hw ↦ by
              by_cases hw0 : w = v₀
              · subst hw0
                rw [dite_eq_right (Finset.notMem_erase w ef)]
              · rw [dite_eq_left (Finset.mem_erase.mpr ⟨hw0, hw⟩)]
            exact (hval u hu).trans (hval v hv).symm⟩
      map_add' := fun g₁ g₂ ↦ by
        ext v
        simp only [Submodule.coe_add, Pi.add_apply]
        split_ifs <;> rfl
      map_smul' := fun c g ↦ by
        ext v
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> rfl
      invFun := fun x v ↦ x.1 v.1
      left_inv := fun g ↦ by
        ext ⟨v, hv⟩
        simp only [dite_eq_right hv]
      right_inv := fun ⟨x, hx⟩ ↦ by
        ext v
        dsimp only
        split_ifs with hv
        · exact hx v₀ hv₀ v (Finset.mem_of_mem_erase hv)
        · rfl }
  rw [← e₁.finrank_eq, Module.finrank_pi, Fintype.card_subtype_compl, Fintype.card_coe,
    Finset.card_erase_of_mem hv₀, hef]
  have hle : k ≤ Fintype.card V := hef ▸ Finset.card_le_univ ef
  omega

private lemma modRayleighH_le_deleteEdge_of_mem_subspaceS₁ {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) {e : Set V} (he : e ∈ E(H))
    {x : V → ℝ} (hxS : x ∈ subspaceS₁ (Set.toFinite e).toFinset) (hx0 : x ≠ 0) :
    modRayleighH H x ≤ modRayleighH (H.deleteEdge e) x := by
  let ef := (Set.toFinite e).toFinset
  have hsum0 : ∑ u ∈ ef, ∑ v ∈ ef, (x u - x v) ^ 2 = 0 :=
    Finset.sum_eq_zero fun u hu' ↦ Finset.sum_eq_zero fun v hv' ↦ by
      rw [hxS u hu' v hv', sub_self, sq, mul_zero]
  have hnum_eq : rayleighNum (H.deleteEdge e) x = rayleighNum H x := by
    have hadd := rayleighNum_eq_edge_add_deleteEdge H he x
    rw [hsum0, mul_zero, mul_zero, zero_add] at hadd
    exact hadd.symm
  have hden_pos : 0 < modRayleighDen (H.deleteEdge e) x := modRayleighDen_pos hx0
  have hden_le : modRayleighDen (H.deleteEdge e) x ≤ modRayleighDen H x :=
    modRayleighDen_deleteEdge_le H he x
  have hnum_nn : 0 ≤ rayleighNum H x :=
    HasCardGeTwoEdges.rayleighNum_nonneg (IsUniform.hasCardGeTwoEdges hu hk) x
  rw [modRayleighH_def, modRayleighH_def, hnum_eq]
  exact div_le_div_of_nonneg_left hnum_nn hden_pos hden_le

end DeleteEdgeAlgebra

/-! ### 3. Edge-Deletion Eigenvalue Interlacing Theorems -/

section InterlacingTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Upper edge-deletion interlacing bound: for any `k`-uniform hypergraph `H` (`2 ≤ k`),
hyperedge `e ∈ E(H)`, and `1 ≤ i ≤ Fintype.card V`, the `i`-th normalized Laplacian eigenvalue
of `H.deleteEdge e` is at most `normLapEigInt H k (i - k + 1)`. -/
theorem IsUniform.deleteEdge_normLapEig₁_le_normLapEigInt {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) {e : Set V} (he : e ∈ E(H))
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ Fintype.card V) :
    normLapEig₁ (H.deleteEdge e) i ≤ normLapEigInt H k ((i : ℤ) - (k : ℤ) + 1) := by
  have hu' : (H.deleteEdge e).IsUniform k := isUniform_deleteEdge hu e
  by_cases hik : i < k
  · rw [normLapEigInt_of_lt_one H k (by omega)]
    exact IsUniform.normLapEig₁_le_div_sub_one hu' hk i
  · have hki : k ≤ i := Nat.le_of_not_lt hik
    have hind : (i : ℤ) - (k : ℤ) + 1 = ((i - k + 1 : ℕ) : ℤ) := by omega
    rw [hind, normLapEigInt_of_nat H k (by omega) (by omega)]
    let ef := (Set.toFinite e).toFinset
    have hef_card : #ef = k :=
      hu.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr (by simpa [ef] using he))
    have hge : HasCardGeTwoEdges H := IsUniform.hasCardGeTwoEdges hu hk
    have hge' : HasCardGeTwoEdges (H.deleteEdge e) := IsUniform.hasCardGeTwoEdges hu' hk
    let M : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    by_cases hdeg2 : ∃ v₁ ∈ ef, 2 ≤ H.degree v₁
    · obtain ⟨v₁, hv₁, hv₁_deg⟩ := hdeg2
      let S₀ := subspaceS₀ ef k v₁
      have hS₀_dim : Module.finrank ℝ S₀ = Fintype.card V - k + 1 :=
        finrank_subspaceS₀ hk hef_card hv₁
      have hdim_sum : Fintype.card V + (i - k + 1) ≤ i + Module.finrank ℝ S₀ := by
        rw [hS₀_dim]; omega
      have hd_le_S₀ : i - k + 1 ≤ Module.finrank ℝ S₀ := by rw [hS₀_dim]; omega
      calc normLapEig₁ (H.deleteEdge e) i
          = Matrix.maxMinFunctional (modRayleighH (H.deleteEdge e)) i :=
            HasCardGeTwoEdges.normLapEig₁_eq_maxMinFunctional_modRayleighH hge' hi1 hin
        _ ≤ Matrix.maxMinSubspaceFunctional (modRayleighH (H.deleteEdge e)) S₀ (i - k + 1) :=
            maxMinFunctional_le_maxMinSubspaceFunctional_of_finrank
              (modRayleighH (H.deleteEdge e)) S₀ hin (by omega) hdim_sum
              (modRayleighH_nonneg hge') (IsUniform.modRayleighH_le_div_sub_one hu' hk)
        _ ≤ Matrix.maxMinSubspaceFunctional (modRayleighH H) S₀ (i - k + 1) :=
            Matrix.maxMinSubspaceFunctional_mono S₀ (by omega) hd_le_S₀
              (fun z hz hz0 ↦ modRayleighH_deleteEdge_le_of_mem_subspaceS₀ hu hk he hv₁ hv₁_deg
                hz hz0)
              ⟨0, fun _ ⟨z, _, _, hr⟩ ↦ hr ▸ modRayleighH_nonneg hge' z⟩
              ⟨M, fun _ ⟨z, _, _, hr⟩ ↦ hr ▸ IsUniform.modRayleighH_le_div_sub_one hu hk z⟩
        _ ≤ Matrix.maxMinFunctional (modRayleighH H) (i - k + 1) :=
            Matrix.maxMinSubspaceFunctional_le_maxMinFunctional S₀ (by omega) hd_le_S₀
              ⟨M, fun _ ⟨z, _, hr⟩ ↦ hr ▸ IsUniform.modRayleighH_le_div_sub_one hu hk z⟩
        _ = normLapEig₁ H (i - k + 1) :=
            (HasCardGeTwoEdges.normLapEig₁_eq_maxMinFunctional_modRayleighH
              hge (by omega) (by omega)).symm
    · push Not at hdeg2
      have hdeg1 : ∀ v ∈ ef, H.degree v ≤ 1 := fun v hv ↦ by
        have := hdeg2 v hv; omega
      calc normLapEig₁ (H.deleteEdge e) i
          = Matrix.maxMinFunctional (modRayleighH (H.deleteEdge e)) i :=
            HasCardGeTwoEdges.normLapEig₁_eq_maxMinFunctional_modRayleighH hge' hi1 hin
        _ = Matrix.maxMinSubspaceFunctional (modRayleighH (H.deleteEdge e)) ⊤ i :=
            (Matrix.maxMinSubspaceFunctional_top _ _).symm
        _ ≤ Matrix.maxMinSubspaceFunctional (modRayleighH H) ⊤ i :=
            Matrix.maxMinSubspaceFunctional_mono ⊤ hi1
              (by simpa only [finrank_top, Module.finrank_pi] using hin)
              (fun z _ _ ↦ modRayleighH_deleteEdge_le_of_forall_degree_le_one hu hk he hdeg1 z)
              ⟨0, fun _ ⟨z, _, _, hr⟩ ↦ hr ▸ modRayleighH_nonneg hge' z⟩
              ⟨M, fun _ ⟨z, _, _, hr⟩ ↦ hr ▸ IsUniform.modRayleighH_le_div_sub_one hu hk z⟩
        _ = Matrix.maxMinFunctional (modRayleighH H) i := Matrix.maxMinSubspaceFunctional_top _ _
        _ = normLapEig₁ H i :=
            (HasCardGeTwoEdges.normLapEig₁_eq_maxMinFunctional_modRayleighH hge hi1 hin).symm
        _ ≤ normLapEig₁ H (i - k + 1) := normLapEig₁_antitone_on H (by omega) (by omega) hin

/-- Lower edge-deletion interlacing bound: for any `k`-uniform hypergraph `H` (`2 ≤ k`),
hyperedge `e ∈ E(H)`, and `1 ≤ i ≤ Fintype.card V`, `normLapEigInt H k (i + k - 1)` is at most
the `i`-th normalized Laplacian eigenvalue of `H.deleteEdge e`. -/
theorem IsUniform.normLapEigInt_le_deleteEdge {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) {e : Set V} (he : e ∈ E(H))
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ Fintype.card V) :
    normLapEigInt H k ((i : ℤ) + (k : ℤ) - 1) ≤ normLapEig₁ (H.deleteEdge e) i := by
  have hu' : (H.deleteEdge e).IsUniform k := isUniform_deleteEdge hu e
  have hge : HasCardGeTwoEdges H := IsUniform.hasCardGeTwoEdges hu hk
  have hge' : HasCardGeTwoEdges (H.deleteEdge e) := IsUniform.hasCardGeTwoEdges hu' hk
  by_cases hhi : Fintype.card V < i + k - 1
  · rw [normLapEigInt_of_card_lt H k (by omega) (by omega)]
    exact HasCardGeTwoEdges.normLapEig₁_nonneg hge' i
  · have hle : i + k - 1 ≤ Fintype.card V := Nat.le_of_not_lt hhi
    have hind : (i : ℤ) + (k : ℤ) - 1 = ((i + k - 1 : ℕ) : ℤ) := by omega
    rw [hind, normLapEigInt_of_nat H k (by omega) hle]
    let ef := (Set.toFinite e).toFinset
    have hef_card : #ef = k :=
      hu.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr (by simpa [ef] using he))
    let S₁ := subspaceS₁ ef
    have hS₁_dim : Module.finrank ℝ S₁ = Fintype.card V - k + 1 :=
      finrank_subspaceS₁ hk hef_card
    let d₁ : ℕ := Fintype.card V - i + 1
    let d₂ : ℕ := Fintype.card V - (i + k - 1) + 1
    have hd₂_le_S₁ : d₂ ≤ Module.finrank ℝ S₁ := by
      dsimp only [d₂]; rw [hS₁_dim]; omega
    have hdim_sum : Fintype.card V + d₂ ≤ d₁ + Module.finrank ℝ S₁ := by
      dsimp only [d₁, d₂]; rw [hS₁_dim]; omega
    let M : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    calc normLapEig₁ H (i + k - 1)
        = Matrix.minMaxFunctional (modRayleighH H) d₂ :=
          HasCardGeTwoEdges.normLapEig₁_eq_minMaxFunctional_modRayleighH hge (by omega) hle
      _ ≤ Matrix.minMaxSubspaceFunctional (modRayleighH H) S₁ d₂ :=
          Matrix.minMaxFunctional_le_minMaxSubspaceFunctional S₁ (by dsimp only [d₂]; omega)
            hd₂_le_S₁ ⟨0, fun _ ⟨x, _, hr⟩ ↦ hr ▸ modRayleighH_nonneg hge x⟩
      _ ≤ Matrix.minMaxSubspaceFunctional (modRayleighH (H.deleteEdge e)) S₁ d₂ :=
          Matrix.minMaxSubspaceFunctional_mono S₁ (by dsimp only [d₂]; omega) hd₂_le_S₁
            (fun x hx hx0 ↦ modRayleighH_le_deleteEdge_of_mem_subspaceS₁ hu hk he hx hx0)
            ⟨0, fun _ ⟨x, _, _, hr⟩ ↦ hr ▸ modRayleighH_nonneg hge x⟩
            ⟨M, fun _ ⟨x, _, _, hr⟩ ↦ hr ▸ IsUniform.modRayleighH_le_div_sub_one hu' hk x⟩
      _ ≤ Matrix.minMaxFunctional (modRayleighH (H.deleteEdge e)) d₁ :=
          minMaxSubspaceFunctional_le_minMaxFunctional_of_finrank
            (modRayleighH (H.deleteEdge e)) S₁
            (by dsimp only [d₁]; omega) (by dsimp only [d₂]; omega) hdim_sum
            (modRayleighH_nonneg hge') (IsUniform.modRayleighH_le_div_sub_one hu' hk)
      _ = normLapEig₁ (H.deleteEdge e) i :=
          (HasCardGeTwoEdges.normLapEig₁_eq_minMaxFunctional_modRayleighH hge' hi1 hin).symm

/-- Edge-deletion eigenvalue interlacing theorem: for a `k`-uniform hypergraph `H` (`2 ≤ k`)
possibly containing isolated vertices and a hyperedge `e ∈ E(H)`, for every `1 ≤ i ≤ |V|`,
`λ_{i + k - 1}(H) ≤ λ_i(H - e) ≤ λ_{i - k + 1}(H)` under the extended eigenvalue convention
`normLapEigInt H`. -/
theorem IsUniform.normLapEig_deleteEdge_interlacing {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) {e : Set V} (he : e ∈ E(H)) :
    ∀ i ∈ Finset.Icc 1 (Fintype.card V),
      normLapEigInt H k ((i : ℤ) + (k : ℤ) - 1) ≤ normLapEig₁ (H.deleteEdge e) i ∧
        normLapEig₁ (H.deleteEdge e) i ≤ normLapEigInt H k ((i : ℤ) - (k : ℤ) + 1) :=
  fun i hi ↦
    have hi' := Finset.mem_Icc.mp hi
    ⟨IsUniform.normLapEigInt_le_deleteEdge hu hk he (i := i) hi'.1 hi'.2,
      IsUniform.deleteEdge_normLapEig₁_le_normLapEigInt hu hk he (i := i) hi'.1 hi'.2⟩

/-- Witness on `Fin 4` showing that a `2`-uniform hypergraph with no isolated vertices and
two hyperedges (`{0, 1}` and `{2, 3}`) can have `H.degree v = 1` for every vertex `v` of a
hyperedge `e ∈ E(H)`. -/
theorem exists_two_edge_noIsolated_isolated_edge_component :
    ∃ (H : Hypergraph (Fin 4)) (e : Set (Fin 4)),
      H.IsUniform 2 ∧ NoIsolated H ∧ V(H) = Set.univ ∧ H.size = 2 ∧ e ∈ E(H) ∧
        ∀ v ∈ e, H.degree v = 1 := by
  let e₁ : Set (Fin 4) := {0, 1}
  let e₂ : Set (Fin 4) := {2, 3}
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ
      edgeSet := {e₁, e₂}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hE : H.edgeFinset = {({0, 1} : Finset (Fin 4)), {2, 3}} := by
    ext s; rw [mem_edgeFinset]
    simp only [H, e₁, e₂, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
    have c1 : (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) = {0, 1} := by simp
    have c2 : (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) = {2, 3} := by simp
    rw [← c1, ← c2, Finset.coe_injective.eq_iff, Finset.coe_injective.eq_iff]
  have hdeg : ∀ u : Fin 4, H.degree u = 1 := fun u ↦ by
    rw [← H.card_incEdgeFinset, incEdgeFinset_def, hE]
    fin_cases u <;> simp [Finset.filter_insert, Finset.filter_singleton]
  refine ⟨H, e₁, ?_, ?_, rfl, ?_, Or.inl rfl, fun v _ ↦ hdeg v⟩
  · rintro e (rfl | rfl)
    · exact ⟨Set.toFinite _, by simp [e₁, Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)]⟩
    · exact ⟨Set.toFinite _, by simp [e₂, Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)]⟩
  · rw [noIsolated_iff_forall_degree_pos (rfl : V(H) = Set.univ)]
    intro u; rw [hdeg u]; omega
  · rw [← H.card_edgeFinset, hE]
    exact Finset.card_pair (by decide : ({0, 1} : Finset (Fin 4)) ≠ {2, 3})

end InterlacingTheorems

end Hypergraph

end Papers.arxiv_2303_13145
