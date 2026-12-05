module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Chauhan, A. Satyanarayana Reddy,
   "Algebraic connectivity of Kronecker products of line graphs", arXiv:2308.06040,
   https://arxiv.org/abs/2308.06040, DOI: https://doi.org/10.1142/S1793830923500751. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2308_06040.Defs
public import Papers.arxiv_2308_06040.Isomorphisms
public import Papers.arxiv_2308_06040.KroneckerSpectrum
public import Papers.arxiv_2308_06040.WindmillGraphs

import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree

/-!
# Algebraic Connectivity Bounds for Diameter-Four and Rooted Trees

This module formalizes the twin-pendant-star eigenvector bound and Corollary `thm:corW'(n,u)`
(`cor:child1` and `cor:child2`), together with the illustrative sanity check `tab:diameter4ex`,
from `main.tex` (Section 3, lines 823--941) under standard Lean
axioms:

- **Twin-pendant-star eigenvector bound**:
  `algebraicConnectivity_lineGraph_le_of_twin_pendant_stars`,
  `algebraicConnectivity_lineGraph_le_extendedWindmill_of_twin_pendant_stars`,
  `algebraicConnectivity_betaProd_le_of_twin_pendant_stars`, and
  `algebraicConnectivity_betaProd_le_extendedWindmill_tensorProd_of_twin_pendant_stars`.
  Whenever a vertex `w` of degree `η` has two distinct neighbors `v₁ ≠ v₂` of degree `μ + 1`
  (`1 ≤ μ`) whose remaining neighbors are all pendant leaves, an explicit antisymmetric
  eigenvector supported on the `v₁`- and `v₂`-star branches realizes the eigenvalue
  `windRoot1 η (μ + 1)` on `L(T)`.
- **Corollary `thm:corW'(n,u)` Part 1 (`cor:child1`, repaired)**:
  `algebraicConnectivity_lineGraph_diameterFourTree_le`,
  `algebraicConnectivity_betaProd_diameterFourTree_le`, and
  `algebraicConnectivity_betaProd_diameterFourTree_le_tensorProd`, bounding
  `a(β_m(diameterFourTree η x))` above by `(m - 1) * a(W'(η, μ + 1))` (for `2 ≤ η`, `2 ≤ μ`,
  `2 ≤ m`) and by `a(W'(η, μ + 1) × K_m)` (when `3 ≤ η`).
- **Corollary `thm:corW'(n,u)` Part 2 (`cor:child2`, repaired)**:
  `algebraicConnectivity_betaProd_rootedTree_le`,
  `algebraicConnectivity_betaProd_rootedTree_le_tensorProd`,
  `algebraicConnectivity_betaProd_rootedTree_root_le`, and
  `algebraicConnectivity_betaProd_rootedTree_nonroot_le`. For any rooted tree `(T, o)` in which a
  vertex `w` has two distinct children `v₁ ≠ v₂` each with `μ ≥ 2` leaf children, the sharp
  bound uses `d = T.degree w` (which equals `η` at `w = o`, and `η + 1` at `w ≠ o`, where `η` is
  the child count of `w`) together with the `(m - 1)` Kronecker scaling factor.
- **Table `tab:diameter4ex` sanity check**:
  `tabDiameter4Tree` (`diameterFourTree 3 ![2, 1, 2]`, `9` vertices, `8` edges, `16`-vertex
  Kronecker product `β_2(tabDiameter4Tree)` matching the `16 × 16` matrix `L(β_2(X))` in
  `tab:diameter4ex`), `tabDiameter4Tree_isTree`, `tabDiameter4Tree_card_verts`,
  `tabDiameter4Tree_card_edges`, `betaProd_tabDiameter4Tree_card_verts`,
  `algebraicConnectivity_betaProd_tabDiameter4Tree_pos`, and
  `algebraicConnectivity_betaProd_tabDiameter4Tree_le`.

## Formalization Notes

In `main.tex:925-931` (`thm:corW'(n,u)`), the published statement omits the `(m - 1)` factor on
the right-hand side `a(W'(η, μ + 1))` (and `a(W'(η, μ + 1) × K_m)` requires `η ≥ 3` and `μ ≥ 2`),
and Part 2 uses the child count `η` of the parent vertex `w` rather than `T.degree w` (which is
`η + 1` when `w` is not the root). We state and prove the sharp repaired inequalities here.
-/

@[expose] public section

namespace Papers.arxiv_2308_06040

open Matrix SimpleGraph
open scoped Matrix

/-! ### 1. Twin-Pendant-Star Eigenvector Bound on Line Graphs -/

section TwinPendantStars

private def incEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (v : V) : Finset G.edgeSet :=
  Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.1

private lemma mem_incEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {v : V} {e : G.edgeSet} : e ∈ incEdges G v ↔ v ∈ e.1 := by
  simp [incEdges]

private lemma exists_adj_of_mem_edge {V : Type*} {G : SimpleGraph V} {v : V} {e : G.edgeSet}
    (hv : v ∈ e.1) : ∃ u : V, G.Adj v u ∧ e.1 = s(v, u) := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  rw [mem_edgeSet] at hab
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨b, hab, rfl⟩
  · exact ⟨a, hab.symm, Sym2.eq_swap⟩

private lemma card_incEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    [Fintype G.edgeSet] (v : V) : (incEdges G v).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  refine (Finset.card_bij
    (fun u hu ↦ (⟨s(v, u), (mem_neighborFinset G v u).mp hu⟩ : G.edgeSet))
    (fun u _ ↦ (mem_incEdges G).mpr (by simp))
    (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
    (fun e he ↦ ?_)).symm
  · have hmem : u₁ ∈ s(v, u₂) := by rw [← Subtype.mk.inj heq]; simp
    rcases Sym2.mem_iff.mp hmem with h | h
    · exact absurd h ((mem_neighborFinset G v u₁).mp hu₁).ne.symm
    · exact h
  · obtain ⟨u, hu, he_eq⟩ := exists_adj_of_mem_edge ((mem_incEdges G).mp he)
    exact ⟨u, (mem_neighborFinset G v u).mpr hu, Subtype.ext he_eq.symm⟩

private lemma incEdges_inter_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] {w v : V} (hwv : G.Adj w v) :
    incEdges G w ∩ incEdges G v = {⟨s(w, v), hwv⟩} := by
  ext e
  simp only [Finset.mem_inter, mem_incEdges, Finset.mem_singleton, Subtype.ext_iff]
  exact ⟨fun ⟨hw, hv⟩ ↦ (Sym2.mem_and_mem_iff hwv.ne).mp ⟨hw, hv⟩,
    fun h ↦ h ▸ ⟨by simp, by simp⟩⟩

private lemma lineGraph_neighborFinset_of_leaf {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] [Fintype G.edgeSet] [DecidableEq G.edgeSet] [G.lineGraph.LocallyFinite]
    {v ℓ : V} (h : G.Adj v ℓ) (hℓ : G.degree ℓ = 1) :
    G.lineGraph.neighborFinset ⟨s(v, ℓ), h⟩ = (incEdges G v).erase ⟨s(v, ℓ), h⟩ := by
  ext f
  simp only [mem_neighborFinset, lineGraph_adj_iff_exists, Finset.mem_erase, mem_incEdges,
    Sym2.mem_iff]
  constructor
  · rintro ⟨hne, c, hcv | hcℓ, hcf⟩
    · exact ⟨hne.symm, hcv ▸ hcf⟩
    · obtain ⟨y, hℓy, hf⟩ := exists_adj_of_mem_edge (hcℓ ▸ hcf)
      have hy : y = v := (degree_eq_one_iff_existsUnique_adj.mp hℓ).unique hℓy h.symm
      subst hy
      exact absurd (Subtype.ext (hf.trans Sym2.eq_swap)) hne.symm
  · rintro ⟨hne, hv⟩
    exact ⟨hne.symm, v, Or.inl rfl, hv⟩

private lemma lineGraph_degree_of_leaf {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [Finite G.edgeSet] [G.lineGraph.LocallyFinite]
    {v ℓ : V} (h : G.Adj v ℓ) (hℓ : G.degree ℓ = 1) :
    G.lineGraph.degree ⟨s(v, ℓ), h⟩ = G.degree v - 1 := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  rw [← card_neighborFinset_eq_degree, lineGraph_neighborFinset_of_leaf G h hℓ,
    Finset.card_erase_of_mem ((mem_incEdges G).mpr (by simp)), card_incEdges]

private lemma lineGraph_neighborFinset_stem {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] [G.lineGraph.LocallyFinite]
    {w v : V} (hwv : G.Adj w v) :
    G.lineGraph.neighborFinset ⟨s(w, v), hwv⟩ =
      (incEdges G w ∪ incEdges G v).erase ⟨s(w, v), hwv⟩ := by
  ext f
  simp only [mem_neighborFinset, lineGraph_adj_iff_exists, Finset.mem_erase, Finset.mem_union,
    mem_incEdges, Sym2.mem_iff]
  constructor
  · rintro ⟨hne, c, hcw | hcv, hcf⟩
    · exact ⟨hne.symm, Or.inl (hcw ▸ hcf)⟩
    · exact ⟨hne.symm, Or.inr (hcv ▸ hcf)⟩
  · rintro ⟨hne, hw | hv⟩
    · exact ⟨hne.symm, w, Or.inl rfl, hw⟩
    · exact ⟨hne.symm, v, Or.inr rfl, hv⟩

private lemma lineGraph_degree_stem {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [Finite G.edgeSet] [G.lineGraph.LocallyFinite] {w v : V} (hwv : G.Adj w v) :
    G.lineGraph.degree ⟨s(w, v), hwv⟩ = (G.degree w - 1) + (G.degree v - 1) := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  have hw1 : 1 ≤ G.degree w := hwv.degree_pos_left
  have hv1 : 1 ≤ G.degree v := hwv.degree_pos_right
  have hunion : (incEdges G w ∪ incEdges G v).card + 1 = G.degree w + G.degree v := by
    have h := Finset.card_union_add_card_inter (incEdges G w) (incEdges G v)
    rwa [incEdges_inter_eq G hwv, Finset.card_singleton, card_incEdges, card_incEdges] at h
  rw [← card_neighborFinset_eq_degree, lineGraph_neighborFinset_stem G hwv,
    Finset.card_erase_of_mem (Finset.mem_union_left _ ((mem_incEdges G).mpr (by simp)))]
  omega

private def branchVec {V : Type*} [DecidableEq V] (G : SimpleGraph V) {w v : V}
    (hwv : G.Adj w v) [DecidableEq G.edgeSet] (x : ℝ) : G.edgeSet → ℝ :=
  fun e ↦ if e = ⟨s(w, v), hwv⟩ then x else if v ∈ e.1 then 1 else 0

private lemma branchVec_eq_zero_of_notMem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w v : V} (hwv : G.Adj w v) [DecidableEq G.edgeSet] (x : ℝ) {e : G.edgeSet}
    (hv : v ∉ e.1) : branchVec G hwv x e = 0 := by
  have hne : e ≠ ⟨s(w, v), hwv⟩ := fun h ↦ hv (h ▸ by simp)
  simp [branchVec, hne, hv]

private lemma sum_branchVec {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] {w v : V} (hwv : G.Adj w v) (x : ℝ) :
    ∑ e : G.edgeSet, branchVec G hwv x e = x + ((G.degree v : ℝ) - 1) := by
  let e₀ : G.edgeSet := ⟨s(w, v), hwv⟩
  have he₀_mem : e₀ ∈ incEdges G v := (mem_incEdges G).mpr (by simp [e₀])
  have hsub : ∑ e : G.edgeSet, branchVec G hwv x e =
      ∑ e ∈ incEdges G v, branchVec G hwv x e := by
    rw [← Finset.sum_subset (Finset.subset_univ (incEdges G v))]
    intro e _ he
    exact branchVec_eq_zero_of_notMem hwv x (mt (mem_incEdges G).mpr he)
  rw [hsub, ← Finset.add_sum_erase (incEdges G v) (branchVec G hwv x) he₀_mem]
  have he₀ : branchVec G hwv x e₀ = x := by simp [branchVec, e₀]
  have hrest : ∑ e ∈ (incEdges G v).erase e₀, branchVec G hwv x e =
      (((incEdges G v).erase e₀).card : ℝ) := by
    rw [Finset.sum_congr rfl fun e he ↦ ?_, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
    have hv : v ∈ e.1 := (mem_incEdges G).mp (Finset.mem_of_mem_erase he)
    simp [branchVec, e₀, hne, hv]
  have hv1 : 1 ≤ G.degree v := hwv.degree_pos_right
  have hcard : (((incEdges G v).erase e₀).card : ℝ) = (G.degree v : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem he₀_mem, card_incEdges, Nat.cast_sub hv1, Nat.cast_one]
  rw [he₀, hrest, hcard]

private lemma sum_neighbor_branchVec_mem {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] [Finite G.edgeSet] [DecidableEq G.edgeSet] [G.lineGraph.LocallyFinite]
    {w v : V} (hwv : G.Adj w v) (x : ℝ) {e : G.edgeSet} (he : v ∈ e.1) :
    ∑ f ∈ G.lineGraph.neighborFinset e, branchVec G hwv x f =
      if e = ⟨s(w, v), hwv⟩ then (G.degree v : ℝ) - 1 else x + ((G.degree v : ℝ) - 2) := by
  let _ := Fintype.ofFinite G.edgeSet
  let e₀ : G.edgeSet := ⟨s(w, v), hwv⟩
  have hsub : ∑ f ∈ G.lineGraph.neighborFinset e, branchVec G hwv x f =
      ∑ f ∈ (incEdges G v).erase e, branchVec G hwv x f := by
    refine (Finset.sum_subset_zero_on_sdiff (fun f hf ↦ ?_) (fun f hf ↦ ?_)
      (fun _ _ ↦ rfl)).symm
    · rw [Finset.mem_erase, mem_incEdges] at hf
      exact (mem_neighborFinset ..).mpr (lineGraph_adj_iff_exists.mpr ⟨hf.1.symm, v, he, hf.2⟩)
    · rw [Finset.mem_sdiff, Finset.mem_erase, mem_incEdges] at hf
      have hv_not : v ∉ f.1 := fun hv ↦ hf.2 ⟨((mem_neighborFinset ..).mp hf.1).ne.symm, hv⟩
      exact branchVec_eq_zero_of_notMem hwv x hv_not
  rw [hsub]
  by_cases he₀ : e = e₀
  · subst he₀
    simp only [e₀, ↓reduceIte]
    have he₀_mem : e₀ ∈ incEdges G v := (mem_incEdges G).mpr (by simp [e₀])
    have hones : ∑ f ∈ (incEdges G v).erase e₀, branchVec G hwv x f =
        (((incEdges G v).erase e₀).card : ℝ) := by
      rw [Finset.sum_congr rfl fun f hf ↦ ?_, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hne : f ≠ e₀ := Finset.ne_of_mem_erase hf
      have hv : v ∈ f.1 := (mem_incEdges G).mp (Finset.mem_of_mem_erase hf)
      simp [branchVec, e₀, hne, hv]
    have hv1 : 1 ≤ G.degree v := hwv.degree_pos_right
    rw [hones, Finset.card_erase_of_mem he₀_mem, card_incEdges, Nat.cast_sub hv1, Nat.cast_one]
  · simp only [show e ≠ ⟨s(w, v), hwv⟩ from he₀, ↓reduceIte]
    have he₀_mem : e₀ ∈ (incEdges G v).erase e :=
      Finset.mem_erase.mpr ⟨Ne.symm he₀, (mem_incEdges G).mpr (by simp [e₀])⟩
    rw [← Finset.add_sum_erase _ (branchVec G hwv x) he₀_mem]
    have hx : branchVec G hwv x e₀ = x := by simp [branchVec, e₀]
    have hrest : ∑ f ∈ ((incEdges G v).erase e).erase e₀, branchVec G hwv x f =
        ((((incEdges G v).erase e).erase e₀).card : ℝ) := by
      rw [Finset.sum_congr rfl fun f hf ↦ ?_, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hne : f ≠ e₀ := Finset.ne_of_mem_erase hf
      have hv : v ∈ f.1 :=
        (mem_incEdges G).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hf))
      simp [branchVec, e₀, hne, hv]
    have h2 : 2 ≤ G.degree v := by
      rw [← card_incEdges G v]
      exact Finset.one_lt_card.mpr ⟨e, (mem_incEdges G).mpr he, e₀,
        (mem_incEdges G).mpr (by simp [e₀]), he₀⟩
    have hcard : ((((incEdges G v).erase e).erase e₀).card : ℝ) = (G.degree v : ℝ) - 2 := by
      rw [Finset.card_erase_of_mem he₀_mem, Finset.card_erase_of_mem ((mem_incEdges G).mpr he),
        card_incEdges, Nat.sub_sub, Nat.cast_sub h2, Nat.cast_ofNat]
    rw [hx, hrest, hcard]

private lemma sum_neighbor_branchVec_notMem {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] [Finite G.edgeSet] [DecidableEq G.edgeSet] [G.lineGraph.LocallyFinite]
    {w v : V} (hwv : G.Adj w v)
    (hleaf : ∀ u : V, G.Adj v u → u ≠ w → G.degree u = 1) (x : ℝ)
    {e : G.edgeSet} (he : v ∉ e.1) :
    ∑ f ∈ G.lineGraph.neighborFinset e, branchVec G hwv x f = if w ∈ e.1 then x else 0 := by
  let _ := Fintype.ofFinite G.edgeSet
  let e₀ : G.edgeSet := ⟨s(w, v), hwv⟩
  have he_ne : e ≠ e₀ := fun h ↦ he (h ▸ by simp [e₀])
  have hzero : ∀ f ∈ G.lineGraph.neighborFinset e, f ≠ e₀ → branchVec G hwv x f = 0 := by
    intro f hf hf0
    by_cases hv : v ∈ f.1
    · exfalso
      obtain ⟨u, hvu, hfeq⟩ := exists_adj_of_mem_edge hv
      have huw : u ≠ w := fun hu ↦ hf0 (Subtype.ext (hfeq.trans (hu ▸ Sym2.eq_swap)))
      have hdeg_u : G.degree u = 1 := hleaf u hvu huw
      obtain ⟨_, c, hce, hcf⟩ := lineGraph_adj_iff_exists.mp ((mem_neighborFinset ..).mp hf)
      have hcu : c = u := by
        rw [hfeq] at hcf
        rcases Sym2.mem_iff.mp hcf with rfl | rfl
        · exact absurd hce he
        · rfl
      subst hcu
      obtain ⟨y, hcy, he_eq⟩ := exists_adj_of_mem_edge hce
      have hyv : y = v := (degree_eq_one_iff_existsUnique_adj.mp hdeg_u).unique hcy hvu.symm
      exact he (by rw [he_eq, hyv]; simp)
    · exact branchVec_eq_zero_of_notMem hwv x hv
  by_cases hw : w ∈ e.1
  · have he₀_mem : e₀ ∈ G.lineGraph.neighborFinset e :=
      (mem_neighborFinset ..).mpr (lineGraph_adj_iff_exists.mpr ⟨he_ne, w, hw, by simp [e₀]⟩)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hw).elim),
      ← Finset.add_sum_erase _ (branchVec G hwv x) he₀_mem]
    have hrest : ∑ f ∈ (G.lineGraph.neighborFinset e).erase e₀, branchVec G hwv x f = 0 :=
      Finset.sum_eq_zero fun f hf ↦
        hzero f (Finset.mem_of_mem_erase hf) (Finset.ne_of_mem_erase hf)
    rw [hrest, add_zero]
    simp [branchVec, e₀]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hw h).elim)]
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    by_cases hf0 : f = e₀
    · exfalso
      subst hf0
      obtain ⟨_, c, hce, hcf⟩ := lineGraph_adj_iff_exists.mp ((mem_neighborFinset ..).mp hf)
      rcases Sym2.mem_iff.mp hcf with rfl | rfl
      · exact hw hce
      · exact he hce
    · exact hzero f hf hf0

private lemma disjoint_incEdges_of_pendant_stars {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] [Fintype G.edgeSet] {w v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) (hwv₂ : G.Adj w v₂)
    (hdeg₂ : 2 ≤ G.degree v₂) (hleaf₁ : ∀ u : V, G.Adj v₁ u → u ≠ w → G.degree u = 1) :
    Disjoint (incEdges G v₁) (incEdges G v₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_incEdges] at he₁ he₂
  have he_eq : e.1 = s(v₁, v₂) := (Sym2.mem_and_mem_iff hv₁₂).mp ⟨he₁, he₂⟩
  have hadj : G.Adj v₁ v₂ := by rw [← mem_edgeSet, ← he_eq]; exact e.2
  have h1 := hleaf₁ v₂ hadj hwv₂.ne.symm
  omega

/-- **Core twin-pendant-star eigenvector bound**: if a vertex `w` in a finite simple graph `T`
has two distinct neighbors `v₁ ≠ v₂` each of degree `μ + 1` (`1 ≤ μ`) whose remaining neighbors
are pendant leaves (degree `1`), then the antisymmetric eigenvector supported on the `v₁`- and
`v₂`-branches yields `a(L(T)) ≤ windRoot1 (T.degree w) (μ + 1)`. -/
theorem algebraicConnectivity_lineGraph_le_of_twin_pendant_stars
    {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] [Fintype T.edgeSet]
    {w v₁ v₂ : V} {μ : ℕ} (hμ : 1 ≤ μ) (hv₁₂ : v₁ ≠ v₂)
    (hwv₁ : T.Adj w v₁) (hwv₂ : T.Adj w v₂)
    (hdeg₁ : T.degree v₁ = μ + 1) (hdeg₂ : T.degree v₂ = μ + 1)
    (hleaf₁ : ∀ u : V, T.Adj v₁ u → u ≠ w → T.degree u = 1)
    (hleaf₂ : ∀ u : V, T.Adj v₂ u → u ≠ w → T.degree u = 1) :
    T.lineGraph.algebraicConnectivity ≤ windRoot1 (T.degree w) (μ + 1) := by
  classical
  let lam : ℝ := windRoot1 (T.degree w) (μ + 1)
  let x : ℝ := 1 - lam
  let e₁ : T.edgeSet := ⟨s(w, v₁), hwv₁⟩
  let e₂ : T.edgeSet := ⟨s(w, v₂), hwv₂⟩
  let z : T.edgeSet → ℝ := fun e ↦ branchVec T hwv₁ x e - branchVec T hwv₂ x e
  have hdisj : Disjoint (incEdges T v₁) (incEdges T v₂) :=
    disjoint_incEdges_of_pendant_stars T hv₁₂ hwv₂ (by omega) hleaf₁
  have hz_ne : z ≠ 0 := by
    have hcard1 : 2 ≤ (incEdges T v₁).card := by rw [card_incEdges, hdeg₁]; omega
    have herase_ne : ((incEdges T v₁).erase e₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ((mem_incEdges T).mpr (by simp [e₁]))]
      omega
    obtain ⟨e₀, he₀⟩ := herase_ne
    have hv₁_mem : v₁ ∈ e₀.1 := (mem_incEdges T).mp (Finset.mem_of_mem_erase he₀)
    have hv₂_nmem : v₂ ∉ e₀.1 := fun hv₂ ↦
      Finset.disjoint_left.mp hdisj ((mem_incEdges T).mpr hv₁_mem) ((mem_incEdges T).mpr hv₂)
    have hne1 : e₀ ≠ e₁ := Finset.ne_of_mem_erase he₀
    have hz0 : z e₀ = 1 := by
      dsimp only [z]
      rw [branchVec_eq_zero_of_notMem hwv₂ x hv₂_nmem, sub_zero]
      simp [branchVec, e₁, hne1, hv₁_mem]
    exact Function.ne_iff.mpr ⟨e₀, by rw [hz0]; exact one_ne_zero⟩
  have hz_sum : ∑ e : T.edgeSet, z e = 0 := by
    simp only [z, Finset.sum_sub_distrib, sum_branchVec, hdeg₁, hdeg₂, sub_self]
  have hroot := windRoot1_isRoot (η := T.degree w) (μ := μ + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at hroot
  have hz_eig : T.lineGraph.lapMatrix ℝ *ᵥ z = lam • z := by
    ext e
    rw [lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    simp only [z, Finset.sum_sub_distrib]
    by_cases hv₁ : v₁ ∈ e.1
    · have hv₂ : v₂ ∉ e.1 := fun h ↦
        Finset.disjoint_left.mp hdisj ((mem_incEdges T).mpr hv₁) ((mem_incEdges T).mpr h)
      have hsub : branchVec T hwv₁ x e - branchVec T hwv₂ x e = branchVec T hwv₁ x e := by
        rw [branchVec_eq_zero_of_notMem hwv₂ x hv₂, sub_zero]
      rw [hsub, sum_neighbor_branchVec_mem T hwv₁ x hv₁,
        sum_neighbor_branchVec_notMem T hwv₂ hleaf₂ x hv₂]
      by_cases he : e = e₁
      · subst he
        have hw_mem : w ∈ e₁.1 := by simp [e₁]
        have hdeg_e₁ : T.lineGraph.degree e₁ = (T.degree w - 1) + μ := by
          rw [lineGraph_degree_stem T hwv₁, hdeg₁]; omega
        have hw_pos : 1 ≤ T.degree w := hwv₁.degree_pos_left
        have hcast_w : ((T.degree w - 1 : ℕ) : ℝ) = (T.degree w : ℝ) - 1 := by
          rw [Nat.cast_sub hw_pos, Nat.cast_one]
        simp only [e₁, ↓reduceIte, branchVec, hw_mem, hdeg_e₁, hdeg₁, Nat.cast_add, Nat.cast_one,
          hcast_w]
        dsimp only [lam, x] at hroot ⊢
        linear_combination hroot
      · have hw_nmem : w ∉ e.1 := fun hw ↦
          he (Subtype.ext ((Sym2.mem_and_mem_iff hwv₁.ne).mp ⟨hw, hv₁⟩))
        obtain ⟨ℓ, hv₁ℓ, hℓ_eq⟩ := exists_adj_of_mem_edge hv₁
        have hℓw : ℓ ≠ w := fun h ↦ he (Subtype.ext (hℓ_eq.trans (h ▸ Sym2.eq_swap)))
        have hℓ_deg : T.degree ℓ = 1 := hleaf₁ ℓ hv₁ℓ hℓw
        have he_mk : e = ⟨s(v₁, ℓ), hv₁ℓ⟩ := Subtype.ext hℓ_eq
        have hdeg_e : T.lineGraph.degree e = μ := by
          rw [he_mk, lineGraph_degree_of_leaf T hv₁ℓ hℓ_deg, hdeg₁]; omega
        simp only [e₁, he, ↓reduceIte, branchVec, hv₁, hw_nmem, hdeg_e, hdeg₁, Nat.cast_add,
          Nat.cast_one]
        dsimp only [lam, x]
        ring
    · by_cases hv₂ : v₂ ∈ e.1
      · have hsub : branchVec T hwv₁ x e - branchVec T hwv₂ x e = -branchVec T hwv₂ x e := by
          rw [branchVec_eq_zero_of_notMem hwv₁ x hv₁, zero_sub]
        rw [hsub, sum_neighbor_branchVec_notMem T hwv₁ hleaf₁ x hv₁,
          sum_neighbor_branchVec_mem T hwv₂ x hv₂]
        by_cases he : e = e₂
        · subst he
          have hw_mem : w ∈ e₂.1 := by simp [e₂]
          have hdeg_e₂ : T.lineGraph.degree e₂ = (T.degree w - 1) + μ := by
            rw [lineGraph_degree_stem T hwv₂, hdeg₂]; omega
          have hw_pos : 1 ≤ T.degree w := hwv₂.degree_pos_left
          have hcast_w : ((T.degree w - 1 : ℕ) : ℝ) = (T.degree w : ℝ) - 1 := by
            rw [Nat.cast_sub hw_pos, Nat.cast_one]
          simp only [e₂, ↓reduceIte, branchVec, hw_mem, hdeg_e₂, hdeg₂, Nat.cast_add, Nat.cast_one,
            hcast_w]
          dsimp only [lam, x] at hroot ⊢
          linear_combination -hroot
        · have hw_nmem : w ∉ e.1 := fun hw ↦
            he (Subtype.ext ((Sym2.mem_and_mem_iff hwv₂.ne).mp ⟨hw, hv₂⟩))
          obtain ⟨ℓ, hv₂ℓ, hℓ_eq⟩ := exists_adj_of_mem_edge hv₂
          have hℓw : ℓ ≠ w := fun h ↦ he (Subtype.ext (hℓ_eq.trans (h ▸ Sym2.eq_swap)))
          have hℓ_deg : T.degree ℓ = 1 := hleaf₂ ℓ hv₂ℓ hℓw
          have he_mk : e = ⟨s(v₂, ℓ), hv₂ℓ⟩ := Subtype.ext hℓ_eq
          have hdeg_e : T.lineGraph.degree e = μ := by
            rw [he_mk, lineGraph_degree_of_leaf T hv₂ℓ hℓ_deg, hdeg₂]; omega
          simp only [e₂, he, ↓reduceIte, branchVec, hv₂, hw_nmem, hdeg_e, hdeg₂, Nat.cast_add,
            Nat.cast_one]
          dsimp only [lam, x]
          ring
      · rw [branchVec_eq_zero_of_notMem hwv₁ x hv₁, branchVec_eq_zero_of_notMem hwv₂ x hv₂,
          sum_neighbor_branchVec_notMem T hwv₁ hleaf₁ x hv₁,
          sum_neighbor_branchVec_notMem T hwv₂ hleaf₂ x hv₂]
        simp
  exact T.lineGraph.algebraicConnectivity_le_of_eigenvector hz_ne hz_sum hz_eig

/-- Extended-windmill form of the twin-pendant-star eigenvector bound on `L(T)`. -/
theorem algebraicConnectivity_lineGraph_le_extendedWindmill_of_twin_pendant_stars
    {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] [Fintype T.edgeSet]
    {w v₁ v₂ : V} {μ : ℕ} (hμ : 1 ≤ μ) (hv₁₂ : v₁ ≠ v₂)
    (hwv₁ : T.Adj w v₁) (hwv₂ : T.Adj w v₂)
    (hdeg₁ : T.degree v₁ = μ + 1) (hdeg₂ : T.degree v₂ = μ + 1)
    (hleaf₁ : ∀ u : V, T.Adj v₁ u → u ≠ w → T.degree u = 1)
    (hleaf₂ : ∀ u : V, T.Adj v₂ u → u ≠ w → T.degree u = 1) :
    T.lineGraph.algebraicConnectivity ≤
      (extendedWindmillGraph (T.degree w) (μ + 1)).algebraicConnectivity := by
  have hw2 : 2 ≤ T.degree w := by
    rw [← T.card_neighborFinset_eq_degree]
    exact Finset.one_lt_card.mpr ⟨v₁, (mem_neighborFinset T w v₁).mpr hwv₁,
      v₂, (mem_neighborFinset T w v₂).mpr hwv₂, hv₁₂⟩
  rw [algebraicConnectivity_extendedWindmillGraph_eq_windRoot1_of_two_le hw2 (by omega)]
  exact algebraicConnectivity_lineGraph_le_of_twin_pendant_stars T hμ hv₁₂ hwv₁ hwv₂
    hdeg₁ hdeg₂ hleaf₁ hleaf₂

/-- Kronecker-product bound `a(β_m(T)) ≤ (m - 1) * a(W'(deg_T(w), μ + 1))` for `1 ≤ μ` and
`2 ≤ m`. -/
theorem algebraicConnectivity_betaProd_le_of_twin_pendant_stars
    {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] [Fintype T.edgeSet]
    {w v₁ v₂ : V} {μ m : ℕ} (hμ : 1 ≤ μ) (hm : 2 ≤ m) (hv₁₂ : v₁ ≠ v₂)
    (hwv₁ : T.Adj w v₁) (hwv₂ : T.Adj w v₂)
    (hdeg₁ : T.degree v₁ = μ + 1) (hdeg₂ : T.degree v₂ = μ + 1)
    (hleaf₁ : ∀ u : V, T.Adj v₁ u → u ≠ w → T.degree u = 1)
    (hleaf₂ : ∀ u : V, T.Adj v₂ u → u ≠ w → T.degree u = 1) :
    (betaProd m T).algebraicConnectivity ≤
      ((m : ℝ) - 1) * (extendedWindmillGraph (T.degree w) (μ + 1)).algebraicConnectivity := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h1 := algebraicConnectivity_betaProd_le_mul T hm
  have h2 := algebraicConnectivity_lineGraph_le_extendedWindmill_of_twin_pendant_stars T hμ hv₁₂
    hwv₁ hwv₂ hdeg₁ hdeg₂ hleaf₁ hleaf₂
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hm_nonneg)

/-- Kronecker-product bound `a(β_m(T)) ≤ a(W'(deg_T(w), μ + 1) × K_m)` when `3 ≤ T.degree w`,
`2 ≤ μ`, and `2 ≤ m`. -/
theorem algebraicConnectivity_betaProd_le_extendedWindmill_tensorProd_of_twin_pendant_stars
    {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] [Fintype T.edgeSet]
    {w v₁ v₂ : V} {μ m : ℕ} (hw : 3 ≤ T.degree w) (hμ : 2 ≤ μ) (hm : 2 ≤ m) (hv₁₂ : v₁ ≠ v₂)
    (hwv₁ : T.Adj w v₁) (hwv₂ : T.Adj w v₂)
    (hdeg₁ : T.degree v₁ = μ + 1) (hdeg₂ : T.degree v₂ = μ + 1)
    (hleaf₁ : ∀ u : V, T.Adj v₁ u → u ≠ w → T.degree u = 1)
    (hleaf₂ : ∀ u : V, T.Adj v₂ u → u ≠ w → T.degree u = 1) :
    (betaProd m T).algebraicConnectivity ≤
      ((extendedWindmillGraph (T.degree w) (μ + 1)).tensorProd
        (⊤ : SimpleGraph (Fin m))).algebraicConnectivity := by
  rw [algebraicConnectivity_extendedWindmillGraph_tensorProd_top hw (by omega) hm]
  have hle := algebraicConnectivity_betaProd_le_of_twin_pendant_stars T (by omega) hm hv₁₂ hwv₁
    hwv₂ hdeg₁ hdeg₂ hleaf₁ hleaf₂
  rwa [algebraicConnectivity_extendedWindmillGraph_eq_windRoot1 (by omega) (by omega)] at hle

end TwinPendantStars

/-! ### 2. Corollary `thm:corW'(n,u)` Part 1 (`cor:child1`, Repaired, `main.tex:925-927`) -/

section DiameterFourCorollary

private lemma degree_diameterFourTree_root (η : ℕ) (x : Fin η → ℕ) :
    (diameterFourTree η x).degree (.inl ()) = η := by
  have hnb : (diameterFourTree η x).neighborFinset (.inl ()) =
      Finset.univ.image (fun k : Fin η ↦
        (.inr (.inl k) : Unit ⊕ Fin η ⊕ (Σ i : Fin η, Fin (x i)))) := by
    ext u
    rcases u with ⟨⟩ | k | p <;> simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hnb,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_univ, Fintype.card_fin]

private lemma degree_diameterFourTree_child (η : ℕ) (x : Fin η → ℕ) (i : Fin η) :
    (diameterFourTree η x).degree (.inr (.inl i)) = x i + 1 := by
  let root : Unit ⊕ Fin η ⊕ (Σ k : Fin η, Fin (x k)) := .inl ()
  let leaves : Finset (Unit ⊕ Fin η ⊕ (Σ k : Fin η, Fin (x k))) :=
    Finset.univ.image (fun p : Fin (x i) ↦ .inr (.inr ⟨i, p⟩))
  have hnb : (diameterFourTree η x).neighborFinset (.inr (.inl i)) = insert root leaves := by
    ext u
    rcases u with ⟨⟩ | k | ⟨k, p⟩
    · simp [root, leaves, mem_neighborFinset]
    · simp [root, leaves, mem_neighborFinset]
    · simp only [root, leaves, mem_neighborFinset, diameterFourTree_adj_inr_inl_inr_inr,
        Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Sum.inr.injEq,
        reduceCtorEq, Sigma.mk.injEq, false_or]
      constructor
      · intro h; subst h; exact ⟨p, rfl, HEq.rfl⟩
      · rintro ⟨q, h, _⟩; exact h
  have hnot : root ∉ leaves := by simp [root, leaves]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by
      have := congrArg (fun z : Unit ⊕ Fin η ⊕ (Σ k : Fin η, Fin (x k)) ↦
        match z with | .inr (.inr ⟨_, p⟩) => p.1 | _ => 0) h
      exact Fin.ext (by simpa using this)),
    Finset.card_univ, Fintype.card_fin, add_comm]

private lemma degree_diameterFourTree_leaf (η : ℕ) (x : Fin η → ℕ)
    (p : Σ i : Fin η, Fin (x i)) :
    (diameterFourTree η x).degree (.inr (.inr p)) = 1 := by
  have hnb : (diameterFourTree η x).neighborFinset (.inr (.inr p)) =
      {(.inr (.inl p.1) : Unit ⊕ Fin η ⊕ (Σ i : Fin η, Fin (x i)))} := by
    ext u
    rcases u with ⟨⟩ | k | q <;> simp [mem_neighborFinset, eq_comm]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma diameterFourTree_lineGraph_le_windRoot1
    {η : ℕ} {x : Fin η → ℕ} {i j : Fin η} {μ : ℕ}
    (hij : i ≠ j) (hxi : x i = μ) (hxj : x j = μ) (hμ : 1 ≤ μ) :
    (diameterFourTree η x).lineGraph.algebraicConnectivity ≤ windRoot1 η (μ + 1) := by
  have hleaf : ∀ (k : Fin η) (u : Unit ⊕ Fin η ⊕ (Σ r : Fin η, Fin (x r))),
      (diameterFourTree η x).Adj (.inr (.inl k)) u → u ≠ .inl () →
        (diameterFourTree η x).degree u = 1 := by
    rintro k (_ | r | p) hadj hnw
    · exact (hnw rfl).elim
    · simp at hadj
    · exact degree_diameterFourTree_leaf η x p
  have h := algebraicConnectivity_lineGraph_le_of_twin_pendant_stars
    (diameterFourTree η x) (w := .inl ()) (v₁ := .inr (.inl i)) (v₂ := .inr (.inl j))
    hμ (fun heq ↦ hij (by simpa using heq)) (by simp) (by simp)
    (by rw [degree_diameterFourTree_child, hxi]) (by rw [degree_diameterFourTree_child, hxj])
    (hleaf i) (hleaf j)
  rwa [degree_diameterFourTree_root] at h

/-- Repaired line-graph bound for `diameterFourTree η x` (`cor:child1`, `main.tex:925-927`):
if `x i = x j = μ` for `i ≠ j` and `1 ≤ μ`, then `a(L(T(n, η; x))) ≤ a(W'(η, μ + 1))`. -/
theorem algebraicConnectivity_lineGraph_diameterFourTree_le
    {η : ℕ} {x : Fin η → ℕ} {i j : Fin η} {μ : ℕ}
    (hij : i ≠ j) (hxi : x i = μ) (hxj : x j = μ) (hμ : 1 ≤ μ) :
    (diameterFourTree η x).lineGraph.algebraicConnectivity ≤
      (extendedWindmillGraph η (μ + 1)).algebraicConnectivity := by
  have hη : 2 ≤ η := by
    have : 1 < η := by simpa [Fintype.card_fin] using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
    omega
  rw [algebraicConnectivity_extendedWindmillGraph_eq_windRoot1_of_two_le hη (by omega)]
  exact diameterFourTree_lineGraph_le_windRoot1 hij hxi hxj hμ

/-- Corollary `thm:corW'(n,u)` Part 1 (`cor:child1`, repaired, `main.tex:925-927`): for `2 ≤ η`,
`2 ≤ m`, `i ≠ j` with `x i = x j = μ` (`2 ≤ μ`),
`a(β_m(diameterFourTree η x)) ≤ (m - 1) * a(W'(η, μ + 1))`. -/
theorem algebraicConnectivity_betaProd_diameterFourTree_le
    {η m : ℕ} {x : Fin η → ℕ} {i j : Fin η} {μ : ℕ}
    (hη : 2 ≤ η) (hm : 2 ≤ m) (hij : i ≠ j) (hxi : x i = μ) (hxj : x j = μ) (hμ : 2 ≤ μ) :
    (betaProd m (diameterFourTree η x)).algebraicConnectivity ≤
      ((m : ℝ) - 1) * (extendedWindmillGraph η (μ + 1)).algebraicConnectivity := by
  rw [algebraicConnectivity_extendedWindmillGraph_eq_windRoot1 hη (by omega)]
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact (algebraicConnectivity_betaProd_le_mul (diameterFourTree η x) hm).trans
    (mul_le_mul_of_nonneg_left
      (diameterFourTree_lineGraph_le_windRoot1 hij hxi hxj (by omega)) hm_nonneg)

/-- Corollary `thm:corW'(n,u)` Part 1 (`cor:child1`, repaired, `main.tex:925-927`) for `3 ≤ η`:
`a(β_m(diameterFourTree η x)) ≤ a(W'(η, μ + 1) × K_m)`. -/
theorem algebraicConnectivity_betaProd_diameterFourTree_le_tensorProd
    {η m : ℕ} {x : Fin η → ℕ} {i j : Fin η} {μ : ℕ}
    (hη : 3 ≤ η) (hm : 2 ≤ m) (hij : i ≠ j) (hxi : x i = μ) (hxj : x j = μ) (hμ : 2 ≤ μ) :
    (betaProd m (diameterFourTree η x)).algebraicConnectivity ≤
      ((extendedWindmillGraph η (μ + 1)).tensorProd
        (⊤ : SimpleGraph (Fin m))).algebraicConnectivity := by
  rw [algebraicConnectivity_extendedWindmillGraph_tensorProd_top hη (by omega) hm]
  have hle := algebraicConnectivity_betaProd_diameterFourTree_le (by omega) hm hij hxi hxj hμ
  rwa [algebraicConnectivity_extendedWindmillGraph_eq_windRoot1 (by omega) (by omega)] at hle

end DiameterFourCorollary

/-! ### 3. Corollary `thm:corW'(n,u)` Part 2 (`cor:child2`, Repaired, `main.tex:928-931`) -/

section RootedTreeCorollary

private lemma rootedTree_neighborFinset_eq_insert_childrenFinset
    {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {o w : V} (hw : w ≠ o) :
    T.neighborFinset w = insert (hT.treeParent o w) (hT.childrenFinset o w) := by
  ext u
  rw [mem_neighborFinset, Finset.mem_insert, hT.mem_childrenFinset_iff,
    hT.adj_iff_isChild_or_isChild (o := o), or_comm]
  constructor
  · rintro (hpar | hch)
    · exact Or.inl (hT.isAncestor_treeParent_of_isChild hpar).symm
    · exact Or.inr hch
  · rintro (rfl | hch)
    · exact Or.inl (hT.isChild_treeParent hw)
    · exact Or.inr hch

private lemma rootedTree_treeParent_notMem_childrenFinset
    {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {o w : V} (hw : w ≠ o) :
    hT.treeParent o w ∉ hT.childrenFinset o w := by
  rw [hT.mem_childrenFinset_iff]
  intro hch
  have h1 := (hT.isChild_treeParent hw).vertexLength_eq
  have h2 := hch.vertexLength_eq
  omega

/-- For any non-root vertex `w` in a locally finite rooted tree `(T, o)`,
`T.degree w = (hT.childrenFinset o w).card + 1`. -/
theorem rootedTree_degree_eq_card_childrenFinset_add_one
    {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {o w : V} (hw : w ≠ o) :
    T.degree w = (hT.childrenFinset o w).card + 1 := by
  classical
  rw [← T.card_neighborFinset_eq_degree,
    rootedTree_neighborFinset_eq_insert_childrenFinset hT hw,
    Finset.card_insert_of_notMem (rootedTree_treeParent_notMem_childrenFinset hT hw)]

/-- At the root `o` of a locally finite rooted tree `(T, o)`,
`T.degree o = (hT.childrenFinset o o).card`. -/
theorem rootedTree_degree_root
    {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite] (o : V) :
    T.degree o = (hT.childrenFinset o o).card := by
  have hnb : T.neighborFinset o = hT.childrenFinset o o := by
    ext u
    rw [mem_neighborFinset, hT.mem_childrenFinset_iff, hT.adj_iff_isChild_or_isChild (o := o)]
    exact ⟨fun h ↦ h.elim id (fun h' ↦ absurd rfl h'.ne_root), Or.inl⟩
  rw [← T.card_neighborFinset_eq_degree, hnb]

private lemma rootedTree_degree_eq_one_of_isChild_of_childrenFinset_eq_empty
    {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {o p u : V} (hpu : hT.IsChild o p u) (hemp : hT.childrenFinset o u = ∅) :
    T.degree u = 1 := by
  rw [rootedTree_degree_eq_card_childrenFinset_add_one hT hpu.ne_root, hemp, Finset.card_empty]

private lemma rootedTree_twin_pendant_aux
    {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {o w v : V} {μ : ℕ} (hwv : hT.IsChild o w v)
    (hcard : (hT.childrenFinset o v).card = μ)
    (hleaf : ∀ u ∈ hT.childrenFinset o v, hT.childrenFinset o u = ∅) :
    T.degree v = μ + 1 ∧ ∀ u : V, T.Adj v u → u ≠ w → T.degree u = 1 := by
  classical
  refine ⟨by rw [rootedTree_degree_eq_card_childrenFinset_add_one hT hwv.ne_root, hcard], ?_⟩
  intro u hvu huw
  have hnb := rootedTree_neighborFinset_eq_insert_childrenFinset hT hwv.ne_root
  have humem : u ∈ insert (hT.treeParent o v) (hT.childrenFinset o v) := by
    rw [← hnb, mem_neighborFinset]; exact hvu
  rw [Finset.mem_insert, hT.isAncestor_treeParent_of_isChild hwv] at humem
  have huch := humem.resolve_left huw
  exact rootedTree_degree_eq_one_of_isChild_of_childrenFinset_eq_empty hT
    ((hT.mem_childrenFinset_iff).mp huch) (hleaf u huch)

/-- Corollary `thm:corW'(n,u)` Part 2 (`cor:child2`, repaired, `main.tex:928-931`), general exact
form: if `w` in a rooted tree `(T, o)` has two distinct children `v₁ ≠ v₂` each with `μ ≥ 2`
leaf children, then `a(β_m(T)) ≤ (m - 1) * a(W'(T.degree w, μ + 1))`. -/
theorem algebraicConnectivity_betaProd_rootedTree_le
    {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] [Fintype T.edgeSet]
    (hT : T.IsTree) {o w v₁ v₂ : V} {μ m : ℕ}
    (hμ : 2 ≤ μ) (hm : 2 ≤ m) (hv₁₂ : v₁ ≠ v₂)
    (hwv₁ : hT.IsChild o w v₁) (hwv₂ : hT.IsChild o w v₂)
    (hcard₁ : (hT.childrenFinset o v₁).card = μ)
    (hcard₂ : (hT.childrenFinset o v₂).card = μ)
    (hleaf₁ : ∀ u ∈ hT.childrenFinset o v₁, hT.childrenFinset o u = ∅)
    (hleaf₂ : ∀ u ∈ hT.childrenFinset o v₂, hT.childrenFinset o u = ∅) :
    (betaProd m T).algebraicConnectivity ≤
      ((m : ℝ) - 1) * (extendedWindmillGraph (T.degree w) (μ + 1)).algebraicConnectivity := by
  obtain ⟨hd₁, hl₁⟩ := rootedTree_twin_pendant_aux hT hwv₁ hcard₁ hleaf₁
  obtain ⟨hd₂, hl₂⟩ := rootedTree_twin_pendant_aux hT hwv₂ hcard₂ hleaf₂
  exact algebraicConnectivity_betaProd_le_of_twin_pendant_stars T (by omega) hm hv₁₂
    hwv₁.adj hwv₂.adj hd₁ hd₂ hl₁ hl₂

/-- Corollary `thm:corW'(n,u)` Part 2 (`cor:child2`, repaired, `main.tex:928-931`),
`W'(T.degree w, μ + 1) × K_m` form when `3 ≤ T.degree w`. -/
theorem algebraicConnectivity_betaProd_rootedTree_le_tensorProd
    {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] [Fintype T.edgeSet]
    (hT : T.IsTree) {o w v₁ v₂ : V} {μ m : ℕ}
    (hw : 3 ≤ T.degree w) (hμ : 2 ≤ μ) (hm : 2 ≤ m) (hv₁₂ : v₁ ≠ v₂)
    (hwv₁ : hT.IsChild o w v₁) (hwv₂ : hT.IsChild o w v₂)
    (hcard₁ : (hT.childrenFinset o v₁).card = μ)
    (hcard₂ : (hT.childrenFinset o v₂).card = μ)
    (hleaf₁ : ∀ u ∈ hT.childrenFinset o v₁, hT.childrenFinset o u = ∅)
    (hleaf₂ : ∀ u ∈ hT.childrenFinset o v₂, hT.childrenFinset o u = ∅) :
    (betaProd m T).algebraicConnectivity ≤
      ((extendedWindmillGraph (T.degree w) (μ + 1)).tensorProd
        (⊤ : SimpleGraph (Fin m))).algebraicConnectivity := by
  obtain ⟨hd₁, hl₁⟩ := rootedTree_twin_pendant_aux hT hwv₁ hcard₁ hleaf₁
  obtain ⟨hd₂, hl₂⟩ := rootedTree_twin_pendant_aux hT hwv₂ hcard₂ hleaf₂
  exact algebraicConnectivity_betaProd_le_extendedWindmill_tensorProd_of_twin_pendant_stars T
    hw hμ hm hv₁₂ hwv₁.adj hwv₂.adj hd₁ hd₂ hl₁ hl₂

/-- Root specialization (`w = o`, `T.degree o = η`, `3 ≤ η`) of `cor:child2`:
`a(β_m(T)) ≤ a(W'(η, μ + 1) × K_m)`. -/
theorem algebraicConnectivity_betaProd_rootedTree_root_le
    {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] [Fintype T.edgeSet]
    (hT : T.IsTree) {o v₁ v₂ : V} {η μ m : ℕ}
    (hη : 3 ≤ η) (hμ : 2 ≤ μ) (hm : 2 ≤ m) (hv₁₂ : v₁ ≠ v₂)
    (hw : (hT.childrenFinset o o).card = η)
    (hov₁ : hT.IsChild o o v₁) (hov₂ : hT.IsChild o o v₂)
    (hcard₁ : (hT.childrenFinset o v₁).card = μ)
    (hcard₂ : (hT.childrenFinset o v₂).card = μ)
    (hleaf₁ : ∀ u ∈ hT.childrenFinset o v₁, hT.childrenFinset o u = ∅)
    (hleaf₂ : ∀ u ∈ hT.childrenFinset o v₂, hT.childrenFinset o u = ∅) :
    (betaProd m T).algebraicConnectivity ≤
      ((extendedWindmillGraph η (μ + 1)).tensorProd
        (⊤ : SimpleGraph (Fin m))).algebraicConnectivity := by
  have hdeg : T.degree o = η := by rw [rootedTree_degree_root hT o, hw]
  have hle := algebraicConnectivity_betaProd_rootedTree_le_tensorProd T hT (hdeg ▸ hη)
    hμ hm hv₁₂ hov₁ hov₂ hcard₁ hcard₂ hleaf₁ hleaf₂
  rwa [hdeg] at hle

/-- Non-root specialization (`w ≠ o`, `η = (hT.childrenFinset o w).card`, `T.degree w = η + 1`)
of `cor:child2`: `a(β_m(T)) ≤ a(W'(η + 1, μ + 1) × K_m)`. -/
theorem algebraicConnectivity_betaProd_rootedTree_nonroot_le
    {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] [Fintype T.edgeSet]
    (hT : T.IsTree) {o w v₁ v₂ : V} {η μ m : ℕ}
    (hwo : w ≠ o) (hμ : 2 ≤ μ) (hm : 2 ≤ m) (hv₁₂ : v₁ ≠ v₂)
    (hw : (hT.childrenFinset o w).card = η)
    (hwv₁ : hT.IsChild o w v₁) (hwv₂ : hT.IsChild o w v₂)
    (hcard₁ : (hT.childrenFinset o v₁).card = μ)
    (hcard₂ : (hT.childrenFinset o v₂).card = μ)
    (hleaf₁ : ∀ u ∈ hT.childrenFinset o v₁, hT.childrenFinset o u = ∅)
    (hleaf₂ : ∀ u ∈ hT.childrenFinset o v₂, hT.childrenFinset o u = ∅) :
    (betaProd m T).algebraicConnectivity ≤
      ((extendedWindmillGraph (η + 1) (μ + 1)).tensorProd
        (⊤ : SimpleGraph (Fin m))).algebraicConnectivity := by
  have h2 : 2 ≤ η := by
    rw [← hw]
    exact Finset.one_lt_card.mpr ⟨v₁, (hT.mem_childrenFinset_iff).mpr hwv₁,
      v₂, (hT.mem_childrenFinset_iff).mpr hwv₂, hv₁₂⟩
  have hdeg : T.degree w = η + 1 := by
    rw [rootedTree_degree_eq_card_childrenFinset_add_one hT hwo, hw]
  have hle := algebraicConnectivity_betaProd_rootedTree_le_tensorProd T hT
    (by omega : 3 ≤ T.degree w) hμ hm hv₁₂ hwv₁ hwv₂ hcard₁ hcard₂ hleaf₁ hleaf₂
  rwa [hdeg] at hle

end RootedTreeCorollary

/-! ### 4. Table `tab:diameter4ex` Sanity Check (`main.tex:823-921`) -/

section TableExample

/-- The `9`-vertex diameter-`4` tree `T(9, 3; 2, 1, 2)` from Table `tab:diameter4ex`
(`main.tex:823-921`). -/
abbrev tabDiameter4Tree :
    SimpleGraph (Unit ⊕ Fin 3 ⊕ (Σ i : Fin 3, Fin (![2, 1, 2] i))) :=
  diameterFourTree 3 ![2, 1, 2]

theorem tabDiameter4Tree_isTree : tabDiameter4Tree.IsTree :=
  isTree_diameterFourTree 3 ![2, 1, 2]

theorem tabDiameter4Tree_card_verts :
    Fintype.card (Unit ⊕ Fin 3 ⊕ (Σ i : Fin 3, Fin (![2, 1, 2] i))) = 9 := by
  simp [Fin.sum_univ_three]

theorem tabDiameter4Tree_card_edges : Fintype.card tabDiameter4Tree.edgeSet = 8 := by
  have h := tabDiameter4Tree_isTree.card_edgeFinset
  rw [edgeFinset_card, tabDiameter4Tree_card_verts] at h
  omega

theorem betaProd_tabDiameter4Tree_card_verts :
    Fintype.card (tabDiameter4Tree.edgeSet × Fin 2) = 16 := by
  rw [Fintype.card_prod, tabDiameter4Tree_card_edges, Fintype.card_fin]

theorem algebraicConnectivity_betaProd_tabDiameter4Tree_pos :
    0 < (betaProd 2 tabDiameter4Tree).algebraicConnectivity := by
  have hE : 2 ≤ Fintype.card tabDiameter4Tree.edgeSet := by
    rw [tabDiameter4Tree_card_edges]; omega
  have hnt : Nontrivial tabDiameter4Tree.edgeSet := Fintype.one_lt_card_iff_nontrivial.mp hE
  have : Nonempty tabDiameter4Tree.edgeSet := hnt.to_nonempty
  have hconn : tabDiameter4Tree.lineGraph.Connected :=
    tabDiameter4Tree_isTree.connected.lineGraph_connected
  have hnb : ¬ tabDiameter4Tree.lineGraph.IsBipartite := by
    rw [isBipartite_lineGraph_iff_degree_le_two tabDiameter4Tree_isTree]
    push Not
    exact ⟨.inl (), by
      change 2 < (diameterFourTree 3 ![2, 1, 2]).degree (.inl ())
      rw [degree_diameterFourTree_root]
      decide⟩
  rw [betaProd_def]
  exact (algebraicConnectivity_tensorProd_top_pos_iff tabDiameter4Tree.lineGraph
    (by decide : 2 ≤ 2)).mpr ⟨hconn, Or.inr hnb⟩

theorem algebraicConnectivity_betaProd_tabDiameter4Tree_le :
    (betaProd 2 tabDiameter4Tree).algebraicConnectivity ≤
      (extendedWindmillGraph 3 3).algebraicConnectivity ∧
    (betaProd 2 tabDiameter4Tree).algebraicConnectivity ≤
      ((extendedWindmillGraph 3 3).tensorProd (⊤ : SimpleGraph (Fin 2))).algebraicConnectivity ∧
    (betaProd 2 tabDiameter4Tree).algebraicConnectivity ≤ 3 - Real.sqrt 6 := by
  have hle1 : (betaProd 2 tabDiameter4Tree).algebraicConnectivity ≤
      ((2 : ℝ) - 1) * (extendedWindmillGraph 3 3).algebraicConnectivity :=
    algebraicConnectivity_betaProd_diameterFourTree_le (η := 3) (m := 2) (x := ![2, 1, 2])
      (i := 0) (j := 2) (μ := 2) (by decide) (by decide) (by decide) (by simp) (by simp)
      (by decide)
  have hle1' : (betaProd 2 tabDiameter4Tree).algebraicConnectivity ≤
      (extendedWindmillGraph 3 3).algebraicConnectivity := by linarith
  have hle2 : (betaProd 2 tabDiameter4Tree).algebraicConnectivity ≤
      ((extendedWindmillGraph 3 3).tensorProd (⊤ : SimpleGraph (Fin 2))).algebraicConnectivity :=
    algebraicConnectivity_betaProd_diameterFourTree_le_tensorProd (η := 3) (m := 2)
      (x := ![2, 1, 2]) (i := 0) (j := 2) (μ := 2) (by decide) (by decide) (by decide)
      (by simp) (by simp) (by decide)
  have hval : ((extendedWindmillGraph 3 3).tensorProd
      (⊤ : SimpleGraph (Fin 2))).algebraicConnectivity = 3 - Real.sqrt 6 := by
    rw [algebraicConnectivity_extendedWindmillGraph_tensorProd_top (by decide) (by decide)
      (by decide)]
    norm_num
    have h24 : Real.sqrt 24 = 2 * Real.sqrt 6 := by
      rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h24]
    ring
  exact ⟨hle1', hle2, hle2.trans_eq hval⟩

end TableExample

end Papers.arxiv_2308_06040
