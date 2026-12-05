module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
public import Papers.arxiv_2310_00557.Defs
public import Papers.arxiv_2310_00557.InnerFacesEuler

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Papers.arxiv_2310_00557.FaceBoundary
import Papers.arxiv_2310_00557.InnerFaceCycle
import Papers.arxiv_2310_00557.OuterplanarEquiv
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve

/-!
# Edge-Maximal Outerplanar Plane Graphs: Characterizations, Paths, and Cycles

This module formalizes the structural characterizations and path/cycle existence theorems for
edge-maximal outerplanar plane graphs in Ervin Győri, Guilherme Zeus Dantas e Moura, and
Runtian Zhou, *"Outerplanar Tur\'an number of a cycle"* (`arXiv:2310.00557v1`), under standard
Lean axioms:

1. **Biconnectivity and non-2-connected decomposition**: `IsBiconnected`, the vertex/edge
   decomposition when `¬ G.IsVertexConnected 2`, and `IsEdgeMaximalOuterplanar`.
2. **Outer-cycle geometry**: identification of `outerFace` and its frontier with the Jordan
   exterior and curve of an outer cycle, characterizing `IsOuterFaceEdge` via `cycleEdgeSet`.
3. **Characterization of edge-maximal outerplanar plane graphs**: equivalence of edge-maximality,
   biconnectivity with all triangular innerfaces, and `|E| = 2|V| - 3`.
4. **Paths and cycles in edge-maximal outerplanar plane graphs**: paths of every length
   `1 ≤ i ≤ |V| - 1` between endpoints of any outerface edge, and cycles of every length
   `3 ≤ i ≤ |V|`.

## Source correspondence

- `outerplanarck.tex`, Propositions 5–6 (lines 99–115) and
  Section 3 Case 3 (line 309).
-/

public section

namespace Papers.arxiv_2310_00557

open Bornology Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

/-! ### 1. Biconnectivity, non-2-connected decomposition, and edge-maximal outerplanarity -/

section BiconnectedAndEdgeMaximal

variable {W V : Type*}

private lemma card_eq_two_vertices [Finite V] (hcard : Nat.card V = 2) :
    ∃ a b : V, a ≠ b ∧ ∀ x : V, x = a ∨ x = b := by
  let _ : Fintype V := Fintype.ofFinite V
  let eqv : Fin 2 ≃ V := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard])
  refine ⟨eqv 0, eqv 1, fun h ↦ by have := eqv.injective h; omega, fun x ↦ ?_⟩
  have hi := (eqv.symm x).isLt
  rcases (show (eqv.symm x).val = 0 ∨ (eqv.symm x).val = 1 by omega) with h0 | h1
  · exact Or.inl ((eqv.apply_symm_apply x).symm.trans (congrArg eqv (Fin.ext h0)))
  · exact Or.inr ((eqv.apply_symm_apply x).symm.trans (congrArg eqv (Fin.ext h1)))

/-- **Biconnectivity** (`IsBiconnected`) of a simple graph `G`: `V` has at least `2` vertices,
`G` is connected, and `G` has no cut vertex (agreeing with `G = ⊤` when `Nat.card V = 2` and with
`G.IsVertexConnected 2` when `3 ≤ Nat.card V`). -/
@[expose]
def IsBiconnected (G : SimpleGraph V) : Prop :=
  2 ≤ Nat.card V ∧ G.Connected ∧ ∀ v : V, ¬ G.IsCutVertex v

/-- Explicit unfolding of `IsBiconnected`. -/
theorem isBiconnected_def (G : SimpleGraph V) :
    IsBiconnected G ↔ 2 ≤ Nat.card V ∧ G.Connected ∧ ∀ v : V, ¬ G.IsCutVertex v := by rfl

/-- Characterization of `IsBiconnected`. -/
@[simp, grind =]
theorem isBiconnected_iff {G : SimpleGraph V} :
    IsBiconnected G ↔ 2 ≤ Nat.card V ∧ G.Connected ∧ ∀ v : V, ¬ G.IsCutVertex v := by rfl

/-- For `3 ≤ Nat.card V`, `IsBiconnected G` is equivalent to `G.IsVertexConnected 2`. -/
theorem isBiconnected_iff_isVertexConnected_two [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) : IsBiconnected G ↔ G.IsVertexConnected 2 := by
  rw [isBiconnected_iff, isVertexConnected_two_iff, ENat.card_eq_coe_natCard]
  have h3 : (3 : ℕ∞) ≤ (Nat.card V : ℕ∞) := by exact_mod_cast hcard
  exact ⟨fun ⟨_, hc, hcut⟩ ↦ ⟨h3, hc, hcut⟩, fun ⟨_, hc, hcut⟩ ↦ ⟨by omega, hc, hcut⟩⟩

/-- When `Nat.card V = 2`, `IsBiconnected G` holds if and only if `G = ⊤`. -/
theorem isBiconnected_iff_eq_top_of_card_eq_two [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V = 2) : IsBiconnected G ↔ G = ⊤ := by
  classical
  obtain ⟨a, b, hab, hmem⟩ := card_eq_two_vertices hcard
  constructor
  · rintro ⟨_, hconn, _⟩
    ext x y; simp only [top_adj]
    refine ⟨Adj.ne, fun hxy ↦ ?_⟩
    obtain ⟨p⟩ := hconn x y
    have hadj : G.Adj x p.snd := p.adj_snd (Walk.not_nil_of_ne hxy)
    have hsnd_ne : p.snd ≠ x := hadj.ne.symm
    rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl <;>
      rcases hmem p.snd with hs | hs
    all_goals first | contradiction | (rw [← hs]; exact hadj)
  · rintro rfl
    have : Nonempty V := ⟨a⟩
    refine ⟨by omega, Connected.mk fun x y ↦ if hxy : x = y then hxy ▸ Reachable.refl x
      else (show (⊤ : SimpleGraph V).Adj x y from hxy).reachable, fun v hv ↦ ?_⟩
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
    obtain ⟨u, w, huv, hwv, _, hall⟩ := hv
    have huw : u = w := by
      rcases hmem v with rfl | rfl <;> rcases hmem u with rfl | rfl <;>
        rcases hmem w with rfl | rfl <;> first | rfl | contradiction
    subst huw
    exact huv (List.mem_singleton.mp (hall .nil)).symm

private lemma isBiconnected_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : IsBiconnected G) : IsBiconnected H := by
  obtain ⟨h2, hconn, hcut⟩ := isBiconnected_iff.mp hG
  rw [isBiconnected_iff, ← Nat.card_congr e.toEquiv]
  refine ⟨h2, @Connected.mk W H (fun x y ↦ ?_) (hconn.nonempty.map e),
    fun w hw ↦ hcut (e.symm w) ?_⟩
  · obtain ⟨p⟩ := hconn (e.symm x) (e.symm y)
    exact ⟨(p.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩
  · rw [isCutVertex_iff_exists_forall_walk_mem_support] at hw ⊢
    obtain ⟨u, z, huw, hzw, ⟨p₀⟩, hall⟩ := hw
    refine ⟨e.symm u, e.symm z, fun h ↦ huw (e.symm.injective h),
      fun h ↦ hzw (e.symm.injective h), ⟨p₀.map e.symm.toHom⟩, fun q ↦ ?_⟩
    have hw_mem := hall ((q.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply z))
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hw_mem
    obtain ⟨t, ht, htw⟩ := hw_mem
    exact e.injective (htw.trans (e.apply_symm_apply w).symm) ▸ ht

/-- Graph isomorphisms preserve `IsBiconnected`. -/
theorem Iso.isBiconnected_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsBiconnected G ↔ IsBiconnected H :=
  ⟨isBiconnected_of_iso e, isBiconnected_of_iso e.symm⟩

private lemma ncard_induce_edgeSet_eq {G : SimpleGraph V} (S : Set V) :
    (G.induce S).edgeSet.ncard = {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ S}.ncard := by
  have hEq : Sym2.map Subtype.val '' (G.induce S).edgeSet = {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ S} := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [mem_image, mem_edgeSet, mem_ofPred_eq]
    refine ⟨fun ⟨e', he', hmap⟩ ↦ ?_, fun ⟨hab, hS⟩ ↦
      ⟨s(⟨a, hS a (Sym2.mem_mk_left a b)⟩, ⟨b, hS b (Sym2.mem_mk_right a b)⟩), hab, rfl⟩⟩
    induction e' using Sym2.ind with | _ u v =>
    rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he', fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ u.2) (· ▸ v.2)⟩
    · exact ⟨he'.symm, fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ v.2) (· ▸ u.2)⟩
  rw [← hEq, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- Cardinality and edge-partition identities for any decomposition `V = S₁ ∪ S₂` into two sets of
size `≥ 2` meeting in at most `1` vertex with every edge contained in `S₁` or `S₂`. -/
theorem ncard_decomposition_bounds [Finite V] {G : SimpleGraph V} {S₁ S₂ : Set V}
    (hS₁ : 2 ≤ S₁.ncard) (hS₂ : 2 ≤ S₂.ncard) (hint : (S₁ ∩ S₂).ncard ≤ 1)
    (huni : S₁ ∪ S₂ = Set.univ)
    (hedges : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂)) :
    S₁.ncard + S₂.ncard ≤ Nat.card V + 1 ∧ S₁.ncard < Nat.card V ∧ S₂.ncard < Nat.card V ∧
      (G.induce S₁).edgeSet.ncard + (G.induce S₂).edgeSet.ncard = G.edgeSet.ncard := by
  have hsum := Set.ncard_union_add_ncard_inter S₁ S₂ (Set.toFinite S₁) (Set.toFinite S₂)
  rw [huni, Set.ncard_univ] at hsum
  have hpair_mem : ∀ {S : Set V} {a b : V}, (∀ x ∈ s(a, b), x ∈ S) ↔ a ∈ S ∧ b ∈ S :=
    fun {S a b} ↦
      ⟨fun h ↦ ⟨h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b)⟩,
        fun ⟨ha, hb⟩ x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ ha) (· ▸ hb)⟩
  let E₁ : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ S₁}
  let E₂ : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ S₂}
  have hE_union : E₁ ∪ E₂ = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [E₁, E₂, mem_union, mem_ofPred_eq, mem_edgeSet, hpair_mem]
    exact ⟨fun h ↦ h.elim (·.1) (·.1),
      fun hab ↦ (hedges hab).imp (fun h ↦ ⟨hab, h.1, h.2⟩) (fun h ↦ ⟨hab, h.1, h.2⟩)⟩
  have hE_disj : E₁ ∩ E₂ = ∅ := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [E₁, E₂, mem_inter_iff, mem_ofPred_eq, mem_edgeSet, hpair_mem,
      mem_empty_iff_false, iff_false]
    rintro ⟨⟨hab, ha₁, hb₁⟩, ⟨_, ha₂, hb₂⟩⟩
    have hsub : ({a, b} : Set V) ⊆ S₁ ∩ S₂ := fun z hz ↦ (mem_insert_iff.mp hz).elim
      (fun h ↦ h ▸ ⟨ha₁, ha₂⟩) (fun h ↦ mem_singleton_iff.mp h ▸ ⟨hb₁, hb₂⟩)
    have hp := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hab.ne] at hp; omega
  have hE_sum := Set.ncard_union_add_ncard_inter E₁ E₂ (Set.toFinite E₁) (Set.toFinite E₂)
  rw [hE_union, hE_disj, Set.ncard_empty, add_zero, ← ncard_induce_edgeSet_eq S₁,
    ← ncard_induce_edgeSet_eq S₂] at hE_sum
  exact ⟨by omega, by omega, by omega, hE_sum.symm⟩

private lemma decomp_of_isolated [Finite V] {G : SimpleGraph V} {u z : V} (huz : u ≠ z)
    (hu : ∀ y : V, ¬ G.Adj u y) (hcard : 3 ≤ Nat.card V) :
    ∃ S₁ S₂ : Set V, 2 ≤ S₁.ncard ∧ 2 ≤ S₂.ncard ∧ (S₁ ∩ S₂).ncard ≤ 1 ∧ S₁ ∪ S₂ = Set.univ ∧
      ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂) := by
  have hS₂ : 2 ≤ ({u}ᶜ : Set V).ncard := by
    have := Set.ncard_add_ncard_compl ({u} : Set V); rw [Set.ncard_singleton] at this; omega
  have hint : ({u, z} : Set V) ∩ {u}ᶜ = {z} := by
    ext w; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_compl_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun h ↦ ⟨Or.inr h, h ▸ huz.symm⟩⟩
  refine ⟨{u, z}, {u}ᶜ, by rw [Set.ncard_pair huz], hS₂, by rw [hint, Set.ncard_singleton],
    by ext w; simp; tauto, fun x y hxy ↦
      Or.inr ⟨fun hxu ↦ hu y (hxu ▸ hxy), fun hyu ↦ hu x (hyu ▸ hxy.symm)⟩⟩

/-- **Non-2-connected decomposition lemma**: every finite simple graph `G` with `3 ≤ Nat.card V`
and `¬ G.IsVertexConnected 2` decomposes as `V = S₁ ∪ S₂` with `2 ≤ S₁.ncard`, `2 ≤ S₂.ncard`,
`(S₁ ∩ S₂).ncard ≤ 1`, and every edge of `G` contained in `S₁` or `S₂`. -/
theorem exists_decomposition_of_not_isBiconnected [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hnot : ¬ G.IsVertexConnected 2) :
    ∃ S₁ S₂ : Set V, 2 ≤ S₁.ncard ∧ 2 ≤ S₂.ncard ∧ (S₁ ∩ S₂).ncard ≤ 1 ∧ S₁ ∪ S₂ = Set.univ ∧
      ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂) := by
  classical
  rw [isVertexConnected_two_iff, ENat.card_eq_coe_natCard] at hnot
  have h3 : (3 : ℕ∞) ≤ (Nat.card V : ℕ∞) := by exact_mod_cast hcard
  by_cases hconn : G.Connected
  · have hcut : ∃ v : V, G.IsCutVertex v := by by_contra! hno; exact hnot ⟨h3, hconn, hno⟩
    obtain ⟨v, hv⟩ := hcut
    obtain ⟨S₁, S₂, huni, hint, ⟨a, ha⟩, ⟨b, hb⟩, hno_cross, -⟩ := hv.exists_vertex_cut_union
    have hv₁ : v ∈ S₁ := (hint ▸ mem_singleton v).1
    have hv₂ : v ∈ S₂ := (hint ▸ mem_singleton v).2
    have h2₁ : 2 ≤ S₁.ncard := by
      have hp := Set.ncard_le_ncard (s := {v, a})
        (fun z hz ↦ hz.elim (· ▸ hv₁) (· ▸ ha.1)) (Set.toFinite S₁)
      rwa [Set.ncard_pair (fun h ↦ ha.2 (mem_singleton_iff.mpr h.symm))] at hp
    have h2₂ : 2 ≤ S₂.ncard := by
      have hp := Set.ncard_le_ncard (s := {v, b})
        (fun z hz ↦ hz.elim (· ▸ hv₂) (· ▸ hb.1)) (Set.toFinite S₂)
      rwa [Set.ncard_pair (fun h ↦ hb.2 (mem_singleton_iff.mpr h.symm))] at hp
    refine ⟨S₁, S₂, h2₁, h2₂, by rw [hint, Set.ncard_singleton], huni, fun x y hxy ↦ ?_⟩
    by_cases hx₁ : x ∈ S₁ <;> by_cases hy₁ : y ∈ S₁
    · exact Or.inl ⟨hx₁, hy₁⟩
    · have hy₂ : y ∈ S₂ := (Set.ext_iff.mp huni y |>.mpr trivial).resolve_left hy₁
      exact if hxv : x = v then Or.inr ⟨hxv ▸ hv₂, hy₂⟩ else (hno_cross x ⟨hx₁, hxv⟩ y
        ⟨hy₂, fun h ↦ hy₁ (mem_singleton_iff.mp h ▸ hv₁)⟩ hxy).elim
    · have hx₂ : x ∈ S₂ := (Set.ext_iff.mp huni x |>.mpr trivial).resolve_left hx₁
      exact if hyv : y = v then Or.inr ⟨hx₂, hyv ▸ hv₂⟩ else (hno_cross y ⟨hy₁, hyv⟩ x
        ⟨hx₂, fun h ↦ hx₁ (mem_singleton_iff.mp h ▸ hv₁)⟩ hxy.symm).elim
    · exact Or.inr ⟨(Set.ext_iff.mp huni x |>.mpr trivial).resolve_left hx₁,
        (Set.ext_iff.mp huni y |>.mpr trivial).resolve_left hy₁⟩
  · have : Nonempty V := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card V)).1
    have hnot_pre : ¬ G.Preconnected := fun hp ↦ hconn ⟨hp⟩
    rw [Preconnected] at hnot_pre; push Not at hnot_pre
    obtain ⟨u, z, huz⟩ := hnot_pre
    have huz_ne : u ≠ z := fun h ↦ huz (h ▸ Reachable.refl u)
    let C : Set V := {x : V | G.Reachable u x}
    have huC : u ∈ C := Reachable.refl u
    have hzC : z ∈ Cᶜ := huz
    have hno_cross : ∀ x ∈ C, ∀ y ∈ Cᶜ, ¬ G.Adj x y :=
      fun x hx y hy hxy ↦ hy (hx.trans hxy.reachable)
    by_cases hC2 : 2 ≤ C.ncard
    · by_cases hCc2 : 2 ≤ Cᶜ.ncard
      · refine ⟨C, Cᶜ, hC2, hCc2, by rw [inter_compl_self, Set.ncard_empty]; omega,
          union_compl_self C, fun x y hxy ↦ if hx : x ∈ C then
            Or.inl ⟨hx, by_contra fun hy ↦ hno_cross x hx y hy hxy⟩ else
            Or.inr ⟨hx, fun hy ↦ hno_cross y hy x hx hxy.symm⟩⟩
      · have hCc1 : Cᶜ.ncard = 1 := by
          have := (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hzC⟩; omega
        have hCc_eq : Cᶜ = {z} := (Set.ncard_eq_one.mp hCc1).elim fun w hw ↦
          hw ▸ (mem_singleton_iff.mp (hw ▸ hzC) ▸ rfl)
        exact decomp_of_isolated huz_ne.symm (fun y hzy ↦ if hyC : y ∈ C then
          hno_cross y hyC z hzC hzy.symm else
          hzy.ne (mem_singleton_iff.mp (hCc_eq ▸ hyC)).symm) hcard
    · have hC1 : C.ncard = 1 := by
        have := (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, huC⟩; omega
      have hC_eq : C = {u} := (Set.ncard_eq_one.mp hC1).elim fun w hw ↦
        hw ▸ (mem_singleton_iff.mp (hw ▸ huC) ▸ rfl)
      exact decomp_of_isolated huz_ne
        (fun y huy ↦ huy.ne (mem_singleton_iff.mp (hC_eq ▸ huy.reachable)).symm) hcard

/-- **Edge-maximal outerplanarity**: `G` is outerplanar and no missing edge `s(u, v)` (`u ≠ v`)
can be added to `G` while preserving `SimpleGraph.IsOuterplanar`. -/
@[expose]
def IsEdgeMaximalOuterplanar (G : SimpleGraph V) : Prop :=
  G.IsOuterplanar ∧
    ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ¬ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsOuterplanar

/-- Explicit unfolding of `IsEdgeMaximalOuterplanar`. -/
theorem isEdgeMaximalOuterplanar_def (G : SimpleGraph V) :
    IsEdgeMaximalOuterplanar G ↔ G.IsOuterplanar ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      ¬ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsOuterplanar := by rfl

/-- Characterization of `IsEdgeMaximalOuterplanar`. -/
@[simp, grind =]
theorem isEdgeMaximalOuterplanar_iff {G : SimpleGraph V} :
    IsEdgeMaximalOuterplanar G ↔ G.IsOuterplanar ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
      ¬ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsOuterplanar := by rfl

/-- `G` is edge-maximal outerplanar if and only if `G` is outerplanar and no strictly larger
simple graph `H > G` on `V` is outerplanar. -/
theorem isEdgeMaximalOuterplanar_iff_forall_gt {G : SimpleGraph V} :
    IsEdgeMaximalOuterplanar G ↔
      G.IsOuterplanar ∧ ∀ H : SimpleGraph V, G < H → ¬ H.IsOuterplanar := by
  refine ⟨fun ⟨hO, hmax⟩ ↦ ⟨hO, fun H hlt hHO ↦ ?_⟩, fun ⟨hO, hmax⟩ ↦ ⟨hO, fun u v huv hnad ↦ ?_⟩⟩
  · obtain ⟨hle, hnot⟩ := lt_iff_le_not_ge.mp hlt
    have hex : ∃ u v : V, H.Adj u v ∧ ¬ G.Adj u v := by by_contra! hall; exact hnot hall
    obtain ⟨u, v, huvH, huvG⟩ := hex
    refine hmax huvH.ne huvG (hHO.mono (sup_le hle fun a b hab ↦ ?_))
    rw [fromEdgeSet_adj, mem_singleton_iff, Sym2.eq_iff] at hab
    exact hab.1.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ huvH) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ huvH.symm)
  · refine hmax (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) (lt_of_le_of_ne le_sup_left fun hEq ↦ ?_)
    exact hnad (hEq ▸ Or.inr (by rw [fromEdgeSet_adj]; exact ⟨mem_singleton _, huv⟩))

private lemma isEdgeMaximalOuterplanar_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (hG : IsEdgeMaximalOuterplanar G) : IsEdgeMaximalOuterplanar H := by
  rw [isEdgeMaximalOuterplanar_iff_forall_gt] at hG ⊢
  refine ⟨f.isOuterplanar_iff.mp hG.1, fun H' hlt hH'O ↦ ?_⟩
  let G' : SimpleGraph V := H'.comap f.toEmbedding
  let iso' : G' ≃g H' := { toEquiv := f.toEquiv, map_rel_iff' := Iff.rfl }
  obtain ⟨hle, hnot⟩ := lt_iff_le_not_ge.mp hlt
  refine hG.2 G' (lt_of_le_not_ge (fun a b hab ↦ hle (f.map_adj_iff.mpr hab)) fun hge ↦ hnot ?_)
    (iso'.isOuterplanar_iff.mpr hH'O)
  intro x y hxy
  have hxy' : G'.Adj (f.symm x) (f.symm y) := by
    change H'.Adj (f (f.symm x)) (f (f.symm y)); simpa using hxy
  simpa using f.map_adj_iff.mpr (hge hxy')

/-- Graph isomorphisms preserve `IsEdgeMaximalOuterplanar`. -/
theorem Iso.isEdgeMaximalOuterplanar_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsEdgeMaximalOuterplanar G ↔ IsEdgeMaximalOuterplanar H :=
  ⟨isEdgeMaximalOuterplanar_of_iso e, isEdgeMaximalOuterplanar_of_iso e.symm⟩

end BiconnectedAndEdgeMaximal

/-! ### 2. Outer cycles and outerface edges in 2-connected outerplanar plane drawings -/

section OuterCycleGeometry

variable {V : Type*}

/-- In an outerplanar plane drawing `(ν, γ)` of `G`, every vertex of `G` belongs to any outer
cycle `C`. -/
theorem IsOuterplanarDrawing.mem_outerCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) {C : List V}
    (hOC : ChenYuPlanar.IsOuterCycleDrawing G ν γ C) (x : V) : x ∈ C := by
  by_contra hx
  have hJ_sub : ChenYuPlanar.cycleCurve ν γ C ⊆ planarDrawingSet G ν γ := fun z hz ↦ by
    obtain ⟨u, v, huv, _, hzg⟩ := ChenYuPlanar.mem_cycleCurve_iff.mp hz
    exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, huv, hzg⟩)
  obtain ⟨z, hz_in, hz_out⟩ := _root_.mem_closure_iff.mp (hO.vertex_mem_closure_outerFace x)
    (TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C)) hOC.isJordanCurve.isOpen_jordanInside
    (hOC.vertex_mem_jordanInside_of_notMem hx)
  exact mem_outerFace_iff.mp hz_out
    (TauCeti.filledHull_mono hJ_sub (TauCeti.mem_jordanInside_iff.mp hz_in).1)

/-- In an outerplanar plane drawing `(ν, γ)` of `G`, any outer cycle `C` is Hamiltonian
(`C.length = Nat.card V`). -/
theorem IsOuterplanarDrawing.length_outerCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) {C : List V}
    (hOC : ChenYuPlanar.IsOuterCycleDrawing G ν γ C) : C.length = Nat.card V := by
  have hf_bij : Bijective (fun i : Fin C.length ↦ C[i]) :=
    ⟨fun i j h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hOC.cycle.1).mp h), fun x ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hO.mem_outerCycle hOC x); exact ⟨⟨i, hi⟩, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hf_bij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For any outer-cycle drawing `hOC`, `filledHull (planarDrawingSet G ν γ)` equals
`filledHull (cycleCurve ν γ C)`. -/
theorem filledHull_planarDrawingSet_eq_outerCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (hOC : ChenYuPlanar.IsOuterCycleDrawing G ν γ C) :
    TauCeti.filledHull (planarDrawingSet G ν γ) =
      TauCeti.filledHull (ChenYuPlanar.cycleCurve ν γ C) := by
  refine Subset.antisymm (TauCeti.subset_filledHull_iff.mp fun z hz ↦ ?_)
    (TauCeti.filledHull_mono fun z hz ↦ ?_)
  · exact (mem_planarDrawingSet_iff.mp hz).elim (fun ⟨v, hv⟩ ↦ hv ▸ hOC.vertex_mem_filledHull v)
      (fun ⟨_, _, huv, hzg⟩ ↦ hOC.edge_subset_filledHull huv hzg)
  · obtain ⟨u, v, huv, _, hzg⟩ := ChenYuPlanar.mem_cycleCurve_iff.mp hz
    exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, huv, hzg⟩)

/-- For any outer-cycle drawing `hOC`, `outerFace G ν γ` equals the Jordan outside of `C`. -/
theorem outerFace_eq_jordanOutside_outerCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (hOC : ChenYuPlanar.IsOuterCycleDrawing G ν γ C) :
    outerFace G ν γ = TauCeti.jordanOutside (ChenYuPlanar.cycleCurve ν γ C) := by
  rw [outerFace_def, filledHull_planarDrawingSet_eq_outerCycle hOC, TauCeti.jordanOutside_def]

/-- For any outer-cycle drawing `hOC`, `frontier (outerFace G ν γ)` equals `cycleCurve ν γ C`. -/
theorem frontier_outerFace_eq_cycleCurve_outerCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (hOC : ChenYuPlanar.IsOuterCycleDrawing G ν γ C) :
    frontier (outerFace G ν γ) = ChenYuPlanar.cycleCurve ν γ C := by
  rw [outerFace_eq_jordanOutside_outerCycle hOC, hOC.isJordanCurve.frontier_jordanOutside]

/-- For any outer-cycle drawing `hOC`, an edge `s(u, v)` is an outerface edge of `(G, ν, γ)` if
and only if `s(u, v) ∈ ChenYuPlanar.cycleEdgeSet C`. -/
theorem isOuterFaceEdge_iff_mem_cycleEdgeSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (hOC : ChenYuPlanar.IsOuterCycleDrawing G ν γ C) {u v : V} :
    IsOuterFaceEdge G ν γ s(u, v) ↔ s(u, v) ∈ ChenYuPlanar.cycleEdgeSet C := by
  rw [isOuterFaceEdge_iff, frontier_outerFace_eq_cycleCurve_outerCycle hOC]
  constructor
  · rintro ⟨huv, z, hze, hzJ⟩
    have huv' : G.Adj u v := huv
    rw [hOC.drawing.edgeInterior_mk huv'] at hze
    exact by_contra fun hnot ↦ Set.disjoint_left.mp
      (ChenYuPlanar.IsPlanarDrawing.disjoint_image_Ioo_cycleCurve hOC.drawing huv' hnot) hze hzJ
  · intro heC
    have huv : G.Adj u v := hOC.cycle.adj_of_mem_cycleEdgeSet heC
    refine ⟨huv, γ huv ⟨1 / 2, by norm_num, by norm_num⟩, ?_,
      ChenYuPlanar.edge_range_subset_cycleCurve huv heC (mem_range_self _)⟩
    rw [hOC.drawing.edgeInterior_mk huv]
    exact ⟨⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, rfl⟩

end OuterCycleGeometry

/-! ### 3. Characterization of edge-maximal outerplanar plane graphs -/

section EdgeMaximalCharacterization

variable {V : Type*}

private lemma ncard_edgeSet_comap_equiv {n : ℕ} (G : SimpleGraph V) (e : Fin n ≃ V) :
    (G.comap e.toEmbedding).edgeSet.ncard = G.edgeSet.ncard := by
  have hEq : Sym2.map e '' (G.comap e.toEmbedding).edgeSet = G.edgeSet := by
    ext x; induction x using Sym2.ind with | _ a b =>
    simp only [mem_image, mem_edgeSet]
    refine ⟨fun ⟨y, hy, hmap⟩ ↦ ?_, fun hab ↦
      ⟨s(e.symm a, e.symm b), by change G.Adj _ _; simpa using hab, by simp⟩⟩
    induction y using Sym2.ind with | _ u v =>
    rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hy
    · exact hy.symm
  rw [← hEq, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

private lemma not_cycleGraph_adj_of_between {m : ℕ} {a b c : Fin m}
    (hab : a < b) (hbc : b < c) (hnot : ¬ (a.val = 0 ∧ c.val + 1 = m)) :
    ¬ (cycleGraph m).Adj a c := by
  have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc; have hc' := c.isLt
  rw [cycleGraph_adj']
  have hsub1 : (a - c).val = m + a.val - c.val := by
    change (m - c.val + a.val) % m = m + a.val - c.val
    rw [show m - c.val + a.val = m + a.val - c.val by omega]; exact Nat.mod_eq_of_lt (by omega)
  have hsub2 : (c - a).val = c.val - a.val := by
    change (m - a.val + c.val) % m = c.val - a.val
    rw [show m - a.val + c.val = m + (c.val - a.val) by omega, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hsub1, hsub2]; omega

private lemma hasNoncrossingEdges_sup_cycleGraph {m : ℕ} {H : SimpleGraph (Fin m)}
    (hH : H.HasNoncrossingEdges) : (H ⊔ cycleGraph m).HasNoncrossingEdges := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  have hkl' : k.val < l.val := hkl; have hl' := l.isLt; have hij' : i.val < j.val := hij
  exact hH ⟨i, j, k, l, hij, hjk, hkl,
    hik.resolve_right (not_cycleGraph_adj_of_between hij hjk (by omega)),
    hjl.resolve_right (not_cycleGraph_adj_of_between hjk hkl (by omega))⟩

private lemma cycleGraph_adj_succ {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (hi : i.val + 1 < m) :
    (cycleGraph m).Adj i ⟨i.val + 1, hi⟩ := by
  rw [cycleGraph_adj']; right; change (m - i.val + (i.val + 1)) % m = 1
  rw [show m - i.val + (i.val + 1) = m + 1 by omega, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

private lemma cycleGraph_adj_zero_last {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩ := by
  rw [cycleGraph_adj']; left; change (m - (m - 1) + 0) % m = 1
  rw [show m - (m - 1) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega)]

private lemma cycleGraph_le_of_ncard_eq {m : ℕ} (hm : 3 ≤ m) {H : SimpleGraph (Fin m)}
    (hH : H.HasNoncrossingEdges) (hcard : H.edgeSet.ncard + 3 = 2 * m) :
    cycleGraph m ≤ H ∧ H.IsNoncrossingInterval ∧ H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩ := by
  have hH'_nc := hasNoncrossingEdges_sup_cycleGraph hH
  have hH'_le : (H ⊔ cycleGraph m).edgeSet.ncard + 3 ≤ 2 * m := by
    have := IsOuterplanar.ncard_edgeSet_add_three_le hH'_nc.isOuterplanar
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have hle : cycleGraph m ≤ H := fun a b hab ↦ by_contra fun hnot ↦ by
    have hssub : H.edgeSet ⊂ (H ⊔ cycleGraph m).edgeSet := ssubset_iff_subset_ne.mpr
      ⟨edgeSet_mono le_sup_left, fun hEq ↦ hnot (by rw [← mem_edgeSet, hEq]; exact Or.inr hab)⟩
    have := Set.ncard_lt_ncard hssub (Set.toFinite _); omega
  exact ⟨hle, ⟨by omega, hH, fun i hi ↦ hle (cycleGraph_adj_succ hm i hi)⟩,
    hle (cycleGraph_adj_zero_last hm)⟩

private lemma chordless_add_zero_two {m : ℕ} (hm4 : 4 ≤ m) {H : SimpleGraph (Fin m)}
    (hH : H.HasNoncrossingEdges) (hcyc : cycleGraph m ≤ H) (hch : H.IsChordlessInterval) :
    ∃ i j : Fin m, i ≠ j ∧ ¬ H.Adj i j ∧
      (H ⊔ SimpleGraph.fromEdgeSet {s(i, j)}).HasNoncrossingEdges := by
  have hm3 : 3 ≤ m := by omega
  have hInt : H.IsNoncrossingInterval :=
    ⟨by omega, hH, fun i hi ↦ hcyc (cycleGraph_adj_succ hm3 i hi)⟩
  have hEq := hInt.eq_cycleGraph_of_isChordlessInterval hm3 hch
    (hcyc (cycleGraph_adj_zero_last hm3))
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin m := ⟨2, by omega⟩
  refine ⟨i₀, j₀, fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, j₀] at this; omega,
    hch i₀ j₀ (by dsimp [i₀, j₀]; omega) (by dsimp [i₀, j₀]; omega), ?_⟩
  rw [hEq]; rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩
  have : a.val < b.val := hab; have : b.val < c.val := hbc
  have : c.val < d.val := hcd; have := d.isLt
  have hac' := hac.resolve_left (not_cycleGraph_adj_of_between hab hbc (by omega))
  have hbd' := hbd.resolve_left (not_cycleGraph_adj_of_between hbc hcd (by omega))
  rw [fromEdgeSet_adj, mem_singleton_iff, Sym2.eq_iff] at hac' hbd'
  rcases hac'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hbd'.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp [i₀, j₀] at *; omega)

private lemma minimal_chord_ear_step {n : ℕ} (hn : 3 ≤ n) {H : SimpleGraph (Fin (n + 1))}
    (hH : H.HasNoncrossingEdges) (hcyc : cycleGraph (n + 1) ≤ H) (hch : ¬ H.IsChordlessInterval) :
    (∃ a b : Fin (n + 1), a ≠ b ∧ ¬ H.Adj a b ∧
      (H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).HasNoncrossingEdges) ∨
    (∃ w : Fin (n + 1), 0 < w.val ∧ w.val < n ∧
      H.edgeSet.ncard = (H.comap (Fin.succAboveOrderEmb w).toEmbedding).edgeSet.ncard + 2 ∧
      ∀ u v : Fin n,
        (H.comap (Fin.succAboveOrderEmb w).toEmbedding ⊔
          SimpleGraph.fromEdgeSet {s(u, v)}).HasNoncrossingEdges →
        (H ⊔ SimpleGraph.fromEdgeSet {s(w.succAbove u, w.succAbove v)}).HasNoncrossingEdges) := by
  classical
  let P (d : ℕ) : Prop := ∃ p q : Fin (n + 1),
    p.val + 2 ≤ q.val ∧ ¬ (p.val = 0 ∧ q.val = n) ∧ H.Adj p q ∧ q.val - p.val = d
  have hex : ∃ d, P d := by
    rw [isChordlessInterval_iff] at hch; push Not at hch
    obtain ⟨p, q, hpq_le, hpq_not, hpq_adj⟩ := hch
    exact ⟨q.val - p.val, p, q, hpq_le, fun ⟨h1, h2⟩ ↦ hpq_not h1 (by omega), hpq_adj, rfl⟩
  obtain ⟨p, q, hpq_le, hpq_not, hpq_adj, hd₀⟩ := Nat.find_spec hex
  have hq_lt := q.isLt
  let w : Fin (n + 1) := ⟨p.val + 1, by omega⟩
  have hw_val : w.val = p.val + 1 := rfl
  have hw_nb : ∀ x : Fin (n + 1), H.Adj w x → x.val = p.val ∨ x.val = p.val + 2 := by
    intro x hwx
    have hx_ne : x.val ≠ p.val + 1 := fun h ↦ hwx.ne (Fin.ext (by omega))
    have hx_in : p.val ≤ x.val ∧ x.val ≤ q.val := by_contra fun hx_out ↦
      hH.not_adj_of_chord hpq_adj (by omega : x < p ∨ q < x) ⟨by omega, by omega⟩ hwx.symm
    have hx_le2 : x.val ≤ p.val + 2 := by_contra fun hx_gt ↦
      Nat.find_min hex (show x.val - w.val < Nat.find hex by omega)
        ⟨w, x, by omega, by omega, hwx, rfl⟩
    omega
  by_cases hd2 : Nat.find hex = 2
  · right
    have hq_eq : q = ⟨p.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have hq_val : q.val = p.val + 2 := by omega
    let emb : Fin n ↪o Fin (n + 1) := Fin.succAboveOrderEmb w
    have hrange : Set.range emb = {w}ᶜ := Fin.range_succAbove w
    let E₀ : Set (Sym2 (Fin (n + 1))) := {e ∈ H.edgeSet | w ∉ e}
    have hcard_keep : (H.comap emb.toEmbedding).edgeSet.ncard = E₀.ncard := by
      have himg : Sym2.map emb '' (H.comap emb.toEmbedding).edgeSet = E₀ := by
        ext e; induction e using Sym2.ind with | _ a b =>
        simp only [E₀, mem_image, mem_edgeSet, mem_ofPred_eq, Sym2.mem_iff, not_or]
        refine ⟨fun ⟨e', he', hmap⟩ ↦ ?_, fun ⟨hab, hwa, hwb⟩ ↦ ?_⟩
        · induction e' using Sym2.ind with | _ u v =>
          rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨he', (Fin.succAbove_ne w u).symm, (Fin.succAbove_ne w v).symm⟩
          · exact ⟨he'.symm, (Fin.succAbove_ne w v).symm, (Fin.succAbove_ne w u).symm⟩
        · obtain ⟨u, rfl⟩ : a ∈ Set.range emb := hrange.symm ▸ Ne.symm hwa
          obtain ⟨v, rfl⟩ : b ∈ Set.range emb := hrange.symm ▸ Ne.symm hwb
          exact ⟨s(u, v), hab, rfl⟩
      rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective emb.injective)]
    have hwp : H.Adj w p := (hcyc (cycleGraph_adj_succ (by omega) p (by omega))).symm
    have hwq : H.Adj w q := hq_eq ▸ hcyc (cycleGraph_adj_succ (by omega) w (by omega))
    have hH_eq : H.edgeSet = insert s(w, p) (insert s(w, q) E₀) := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [E₀, mem_edgeSet, mem_insert_iff, mem_ofPred_eq, Sym2.mem_iff, not_or,
        Sym2.eq_iff]
      refine ⟨fun hab ↦ ?_, fun h ↦ ?_⟩
      · by_cases haw : a = w
        · subst haw; exact (hw_nb b hab).elim
            (fun h ↦ Or.inl (Or.inl ⟨rfl, Fin.ext h⟩))
            (fun h ↦ Or.inr (Or.inl (Or.inl ⟨rfl, Fin.ext (h.trans hq_val.symm)⟩)))
        · by_cases hbw : b = w
          · subst hbw; exact (hw_nb a hab.symm).elim
              (fun h ↦ Or.inl (Or.inr ⟨Fin.ext h, rfl⟩))
              (fun h ↦ Or.inr (Or.inl (Or.inr ⟨Fin.ext (h.trans hq_val.symm), rfl⟩)))
          · exact Or.inr (Or.inr ⟨hab, Ne.symm haw, Ne.symm hbw⟩)
      · rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hab, -⟩
        · exact hwp
        · exact hwp.symm
        · exact hwq
        · exact hwq.symm
        · exact hab
    have hnot1 : s(w, p) ∉ insert s(w, q) E₀ := by
      simp only [E₀, mem_insert_iff, mem_ofPred_eq, Sym2.eq_iff, Sym2.mem_mk_left,
        not_true_eq_false, and_false, or_false]
      rintro (⟨_, hpq⟩ | ⟨hwp_eq, _⟩) <;> (have := congrArg Fin.val ‹_›; omega)
    have hnot2 : s(w, q) ∉ E₀ := fun h ↦ h.2 (Sym2.mem_mk_left w q)
    have hE_cnt : H.edgeSet.ncard = (H.comap emb.toEmbedding).edgeSet.ncard + 2 := by
      rw [hH_eq, Set.ncard_insert_of_notMem hnot1, Set.ncard_insert_of_notMem hnot2, ← hcard_keep]
    refine ⟨w, by omega, by omega, hE_cnt,
      fun u v hnc' ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩ ↦ ?_⟩
    have not_w : ∀ {x y z : Fin (n + 1)}, x < y → y < z →
        (H ⊔ SimpleGraph.fromEdgeSet {s(w.succAbove u, w.succAbove v)}).Adj x z →
        x ≠ w ∧ z ≠ w := by
      intro x y z hxy hyz hxz
      have hxy' : x.val < y.val := hxy; have hyz' : y.val < z.val := hyz
      rcases hxz with hxzH | hxzN
      · refine ⟨fun hxw ↦ ?_, fun hzw ↦ ?_⟩
        · have := hw_nb z (hxw ▸ hxzH); have := congrArg Fin.val hxw; omega
        · have := hw_nb x (hzw ▸ hxzH.symm); have := congrArg Fin.val hzw; omega
      · rw [fromEdgeSet_adj, mem_singleton_iff, Sym2.eq_iff] at hxzN
        rcases hxzN.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨Fin.succAbove_ne w _, Fin.succAbove_ne w _⟩
    obtain ⟨haw, hcw⟩ := not_w hab hbc hac
    obtain ⟨hbw, hdw⟩ := not_w hbc hcd hbd
    obtain ⟨a', rfl⟩ : a ∈ Set.range emb := hrange.symm ▸ haw
    obtain ⟨b', rfl⟩ : b ∈ Set.range emb := hrange.symm ▸ hbw
    obtain ⟨c', rfl⟩ : c ∈ Set.range emb := hrange.symm ▸ hcw
    obtain ⟨d', rfl⟩ : d ∈ Set.range emb := hrange.symm ▸ hdw
    have map_adj : ∀ {x y : Fin n},
        (H ⊔ SimpleGraph.fromEdgeSet {s(w.succAbove u, w.succAbove v)}).Adj (emb x) (emb y) →
        (H.comap emb.toEmbedding ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj x y := by
      rintro x y (hxy | hxy)
      · exact Or.inl hxy
      · rw [fromEdgeSet_adj, mem_singleton_iff, Sym2.eq_iff] at hxy
        exact Or.inr (by
          rw [fromEdgeSet_adj, mem_singleton_iff, Sym2.eq_iff]
          exact ⟨hxy.1.imp (fun ⟨h1, h2⟩ ↦ ⟨emb.injective h1, emb.injective h2⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨emb.injective h1, emb.injective h2⟩),
            fun h ↦ hxy.2 (congrArg emb h)⟩)
    exact hnc' ⟨a', b', c', d', emb.lt_iff_lt.mp hab, emb.lt_iff_lt.mp hbc,
      emb.lt_iff_lt.mp hcd, map_adj hac, map_adj hbd⟩
  · left
    let b : Fin (n + 1) := ⟨p.val + 2, by omega⟩
    have hb_val : b.val = p.val + 2 := rfl
    have hnad : ¬ H.Adj p b := fun hpb ↦
      Nat.find_min hex (show b.val - p.val < Nat.find hex by omega)
        ⟨p, b, by omega, by omega, hpb, rfl⟩
    refine ⟨p, b, fun h ↦ by have := congrArg Fin.val h; omega, hnad, ?_⟩
    rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
    have hij' : i.val < j.val := hij; have hjk' : j.val < k.val := hjk
    have hkl' : k.val < l.val := hkl
    by_cases hik_new : s(i, k) = s(p, b)
    · have hik_eq : i = p ∧ k = b := (Sym2.eq_iff.mp hik_new).resolve_right
        fun ⟨h1, h2⟩ ↦ by have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
      rcases hik_eq with ⟨rfl, rfl⟩
      have hjw : j = w := Fin.ext (by omega)
      have hjl_H : H.Adj w l := hjw ▸ hjl.resolve_right fun h ↦ by
        rw [fromEdgeSet_adj, mem_singleton_iff, Sym2.eq_iff] at h
        rcases h.1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · have := congrArg Fin.val h1; omega
        · have := congrArg Fin.val h2; omega
      have := hw_nb l hjl_H; omega
    · have hik_H : H.Adj i k := hik.resolve_right fun h ↦ by
        rw [fromEdgeSet_adj, mem_singleton_iff] at h; exact hik_new h.1
      have hjl_new : s(j, l) = s(p, b) := hjl.elim
        (fun hjl_H ↦ (hH ⟨i, j, k, l, hij, hjk, hkl, hik_H, hjl_H⟩).elim)
        (fun hjl_N ↦ by rw [fromEdgeSet_adj, mem_singleton_iff] at hjl_N; exact hjl_N.1)
      have hjl_eq : j = p ∧ l = b := (Sym2.eq_iff.mp hjl_new).resolve_right
        fun ⟨h1, h2⟩ ↦ by have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
      rcases hjl_eq with ⟨rfl, rfl⟩
      have hkw : k = w := Fin.ext (by omega)
      have := hw_nb i (hkw ▸ hik_H).symm; omega

private lemma exists_add_edge_of_lt_max_noncrossing :
    ∀ (m : ℕ), 2 ≤ m → ∀ (H : SimpleGraph (Fin m)), H.HasNoncrossingEdges →
      H.edgeSet.ncard + 3 < 2 * m →
      ∃ i j : Fin m, i ≠ j ∧ ¬ H.Adj i j ∧
        (H ⊔ SimpleGraph.fromEdgeSet {s(i, j)}).HasNoncrossingEdges := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm H hH hlt
    by_cases hm2 : m = 2
    · subst hm2
      refine ⟨0, 1, by decide, fun hadj ↦ ?_, fun ⟨i, j, k, l, hij, hjk, hkl, _, _⟩ ↦ ?_⟩
      · have hpos := (Set.ncard_pos (Set.toFinite H.edgeSet)).mpr
          ⟨s(0, 1), show s(0, 1) ∈ H.edgeSet from hadj⟩
        omega
      · have : i.val < j.val := hij; have : j.val < k.val := hjk
        have : k.val < l.val := hkl; have := l.isLt; omega
    · have hm3 : 3 ≤ m := by omega
      by_cases hcyc : cycleGraph m ≤ H
      · by_cases hch : H.IsChordlessInterval
        · have hm4 : 4 ≤ m := by_contra fun hm_not4 ↦ by
            have hm_eq3 : m = 3 := by omega
            subst hm_eq3
            have hsub : ({s(0, 1), s(1, 2), s(0, 2)} : Set (Sym2 (Fin 3))) ⊆ H.edgeSet := by
              rintro e (rfl | rfl | rfl)
              · exact hcyc (cycleGraph_adj_succ (by omega) 0 (by omega))
              · exact hcyc (cycleGraph_adj_succ (by omega) 1 (by omega))
              · exact hcyc (cycleGraph_adj_zero_last (by omega))
            have h3c : ({s(0, 1), s(1, 2), s(0, 2)} : Set (Sym2 (Fin 3))).ncard = 3 := by
              rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
            have := Set.ncard_le_ncard hsub (Set.toFinite _); omega
          exact chordless_add_zero_two hm4 hH hcyc hch
        · have hm4 : 4 ≤ m := by_contra fun hm_not4 ↦ by
            have hm_eq3 : m = 3 := by omega
            subst hm_eq3
            exact hch fun i j hij hnot ↦ by have := i.isLt; have := j.isLt; omega
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          rcases minimal_chord_ear_step (by omega) hH hcyc hch with
            hex | ⟨w, _, _, hcard_eq, hlift⟩
          · exact hex
          · obtain ⟨u, v, huv, hnad, hnc'⟩ := ih n (by omega) (by omega) _
              (hH.comap_orderEmb (Fin.succAboveOrderEmb w)) (by omega)
            exact ⟨w.succAbove u, w.succAbove v, Fin.succAbove_right_injective.ne huv,
              hnad, hlift u v hnc'⟩
      · have hex : ∃ i j : Fin m, (cycleGraph m).Adj i j ∧ ¬ H.Adj i j := by
          by_contra! hall; exact hcyc hall
        obtain ⟨i, j, hijC, hijH⟩ := hex
        refine ⟨i, j, hijC.ne, hijH, (hasNoncrossingEdges_sup_cycleGraph hH).mono
          (sup_le le_sup_left fun a b hab ↦ Or.inr ?_)⟩
        rw [fromEdgeSet_adj, mem_singleton_iff, Sym2.eq_iff] at hab
        exact hab.1.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hijC) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hijC.symm)

/-- A finite outerplanar simple graph `G` with `2 ≤ Nat.card V` is edge-maximal outerplanar if and
only if `G.edgeSet.ncard + 3 = 2 * Nat.card V` (`|E| = 2|V| - 3`). -/
theorem isEdgeMaximalOuterplanar_iff_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) (hcard : 2 ≤ Nat.card V) :
    IsEdgeMaximalOuterplanar G ↔ G.edgeSet.ncard + 3 = 2 * Nat.card V := by
  constructor
  · intro hmax
    have hle := IsOuterplanar.ncard_edgeSet_add_three_le hO hcard
    by_contra hne
    obtain ⟨e, hnc⟩ := IsOuterplanar.exists_hasNoncrossingEdges_equiv hO
    let H : SimpleGraph (Fin (Nat.card V)) := G.comap e.toEmbedding
    let iso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hH_max : IsEdgeMaximalOuterplanar H :=
      (Iso.isEdgeMaximalOuterplanar_iff iso.symm).mp hmax
    obtain ⟨i, j, hij, hnad, hnc_add⟩ :=
      exists_add_edge_of_lt_max_noncrossing (Nat.card V) hcard H hnc
        (by rw [ncard_edgeSet_comap_equiv]; omega)
    exact hH_max.2 hij hnad hnc_add.isOuterplanar
  · intro hEq
    rw [isEdgeMaximalOuterplanar_iff_forall_gt]
    refine ⟨hO, fun H hlt hHO ↦ ?_⟩
    obtain ⟨hle, hnot⟩ := lt_iff_le_not_ge.mp hlt
    have hex : ∃ u v : V, H.Adj u v ∧ ¬ G.Adj u v := by by_contra! hall; exact hnot hall
    obtain ⟨u, v, huvH, huvG⟩ := hex
    have hssub : G.edgeSet ⊂ H.edgeSet := ssubset_iff_subset_ne.mpr
      ⟨edgeSet_mono hle, fun hE ↦ huvG (by rw [← mem_edgeSet, hE]; exact huvH)⟩
    have := Set.ncard_lt_ncard hssub (Set.toFinite _)
    have := IsOuterplanar.ncard_edgeSet_add_three_le hHO hcard; omega

private lemma ncard_cycleEdgeSet_eq_length {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) :
    (ChenYuPlanar.cycleEdgeSet C).ncard = C.length := by
  have hL3 : 3 ≤ C.length := hC.2.1
  let f : Fin C.length → Sym2 V :=
    fun i ↦ s(C[i.val], C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)))
  have hrange : Set.range f = ChenYuPlanar.cycleEdgeSet C := by
    ext e; simp only [Set.mem_range, f]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi.symm⟩, fun ⟨i, hi, he⟩ ↦ ⟨⟨i, hi⟩, he.symm⟩⟩
  have hf_inj : Injective f := fun i j hij ↦ by
    have hi := i.isLt; have hj := j.isLt
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp h1)
    · exfalso
      have e1 := (List.Nodup.getElem_inj_iff hC.1).mp h1
      have e2 := (List.Nodup.getElem_inj_iff hC.1).mp h2
      by_cases hi1 : i.val + 1 < C.length <;> by_cases hj1 : j.val + 1 < C.length
      · rw [Nat.mod_eq_of_lt hi1] at e2; rw [Nat.mod_eq_of_lt hj1] at e1; omega
      · rw [Nat.mod_eq_of_lt hi1] at e2
        rw [show j.val + 1 = C.length by omega, Nat.mod_self] at e1; omega
      · rw [Nat.mod_eq_of_lt hj1] at e1
        rw [show i.val + 1 = C.length by omega, Nat.mod_self] at e2; omega
      · rw [show j.val + 1 = C.length by omega, Nat.mod_self] at e1; omega
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma not_isBridge_of_isVertexConnected_two [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {u v : V} (huv : G.Adj u v) : ¬ G.IsBridge s(u, v) := by
  classical
  have hcard : 3 ≤ Nat.card V := h2.add_one_le_natCard
  obtain ⟨_, hconn, hcut⟩ := isVertexConnected_two_iff.mp h2
  have hex_w : ∃ w : V, w ≠ u ∧ w ≠ v := by
    by_contra! hall
    have hsub : (Set.univ : Set V) ⊆ {u, v} :=
      fun x _ ↦ if hxu : x = u then Or.inl hxu else Or.inr (hall x hxu)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_univ, Set.ncard_pair huv.ne] at hle; omega
  obtain ⟨w, hwu, hwv⟩ := hex_w
  obtain ⟨p₁, hp₁⟩ :=
    (hconn u w).exists_walk_notMem_support_of_not_isCutVertex (hcut v) huv.ne hwv
  obtain ⟨p₂, hp₂⟩ := (hconn w v).exists_walk_notMem_support_of_not_isCutVertex
    (hcut u) hwu huv.ne.symm
  rw [isBridge_iff]; intro hnot_reach
  refine hnot_reach ⟨(p₁.append p₂).toDeleteEdges {s(u, v)} fun e he hmem ↦ ?_⟩
  rw [mem_singleton_iff] at hmem; subst hmem
  rw [Walk.edges_append, List.mem_append] at he
  exact he.elim (fun h1 ↦ hp₁ (p₁.snd_mem_support_of_mem_edges h1))
    (fun h2 ↦ hp₂ (p₂.fst_mem_support_of_mem_edges h2))

private lemma all_faceSize_eq_three_iff_ncard_edgeSet [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (h2 : G.IsVertexConnected 2) :
    (∀ f : InnerFace G ν γ, faceSize f = 3) ↔ G.edgeSet.ncard + 3 = 2 * Nat.card V := by
  classical
  have hD := hO.isPlanarDrawing
  have : Finite (InnerFace G ν γ) := finite_innerFace hD
  let _ : Fintype (InnerFace G ν γ) := Fintype.ofFinite _
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨C, hOC⟩ := ChenYuPlanar.exists_isOuterCycleDrawing h2 hD
  have hC_len : C.length = Nat.card V := hO.length_outerCycle hOC
  have hge3 : ∀ f : InnerFace G ν γ, 3 ≤ faceSize f := fun f ↦
    (exists_bounding_cycle_of_innerFace hO f).choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hcard_sub : ∀ {S : Set (Sym2 V)}, S ⊆ G.edgeSet →
      (Finset.univ.filter fun e : G.edgeSet ↦ e.1 ∈ S).card = S.ncard := fun {S} hS ↦ by
    rw [← Set.ncard_coe_finset]
    have hEq : Subtype.val '' ((Finset.univ.filter fun e : G.edgeSet ↦ e.1 ∈ S) :
        Set G.edgeSet) = S := by
      ext x; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Subtype.exists]
      exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, hS hx, hx, rfl⟩⟩
    exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans
      (congrArg Set.ncard hEq)
  have hrow : ∀ f : InnerFace G ν γ,
      (Finset.univ.filter fun e : G.edgeSet ↦ e.1 ∈ innerFaceEdges f).card = faceSize f :=
    fun f ↦ (hcard_sub (innerFaceEdges_subset_edgeSet f)).trans (faceSize_def f).symm
  have hcol : ∀ e : G.edgeSet,
      (Finset.univ.filter fun f : InnerFace G ν γ ↦ e.1 ∈ innerFaceEdges f).card =
        if e.1 ∈ ChenYuPlanar.cycleEdgeSet C then 1 else 2 := by
    rintro ⟨e, heG⟩; induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := heG
    obtain ⟨f₁, f₂, hne12, -, hiff⟩ :=
      hD.cycle_edge_faces huv (not_isBridge_of_isVertexConnected_two h2 huv)
    let f₀ := outerFaceComponent G ν γ
    have hout_iff : (f₀ = f₁ ∨ f₀ = f₂) ↔ s(u, v) ∈ ChenYuPlanar.cycleEdgeSet C := by
      rw [← isOuterFaceEdge_iff_mem_cycleEdgeSet hOC, isOuterFaceEdge_iff,
        ← faceSet_outerFaceComponent G ν γ, hiff f₀]
      exact ⟨fun h ↦ ⟨huv, h⟩, fun h ↦ h.2⟩
    have hmem_iff : ∀ f : InnerFace G ν γ, s(u, v) ∈ innerFaceEdges f ↔ f.1 = f₁ ∨ f.1 = f₂ := by
      intro f; rw [mem_innerFaceEdges_iff, innerFaceSet_def, hiff f.1]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨huv, h⟩⟩
    have hf_ne : ∀ c : ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ,
        c ≠ f₀ → faceSet (planarDrawingSet G ν γ) c ≠ outerFace G ν γ :=
      fun c hc hEq ↦ hc (faceSet_injective (hEq.trans (faceSet_outerFaceComponent G ν γ).symm))
    have hinner_ne : ∀ f : InnerFace G ν γ, f.1 ≠ f₀ :=
      fun f h ↦ f.2 (h ▸ faceSet_outerFaceComponent G ν γ)
    have hinner_ext : ∀ {a b : InnerFace G ν γ}, a = b ↔ a.1 = b.1 :=
      fun {_ _} ↦ Subtype.ext_iff
    split_ifs with heC
    · rcases hout_iff.mpr heC with rfl | rfl
      · let g₂ : InnerFace G ν γ := ⟨f₂, hf_ne f₂ hne12.symm⟩
        rw [Finset.card_eq_one]; refine ⟨g₂, Finset.ext fun f ↦ ?_⟩
        rw [Finset.mem_filter, Finset.mem_singleton, hinner_ext, hmem_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left (hinner_ne f), fun h ↦ ⟨Finset.mem_univ f, Or.inr h⟩⟩
      · let g₁ : InnerFace G ν γ := ⟨f₁, hf_ne f₁ hne12⟩
        rw [Finset.card_eq_one]; refine ⟨g₁, Finset.ext fun f ↦ ?_⟩
        rw [Finset.mem_filter, Finset.mem_singleton, hinner_ext, hmem_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h.resolve_right (hinner_ne f), fun h ↦ ⟨Finset.mem_univ f, Or.inl h⟩⟩
    · have hnot : ¬ (f₀ = f₁ ∨ f₀ = f₂) := hout_iff.not.mpr heC
      push Not at hnot
      let g₁ : InnerFace G ν γ := ⟨f₁, hf_ne f₁ hnot.1.symm⟩
      let g₂ : InnerFace G ν γ := ⟨f₂, hf_ne f₂ hnot.2.symm⟩
      have hset : (Finset.univ.filter fun f : InnerFace G ν γ ↦ s(u, v) ∈ innerFaceEdges f) =
          {g₁, g₂} := Finset.ext fun f ↦ by
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hinner_ext, hinner_ext,
          hmem_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Finset.mem_univ f, h⟩⟩
      have hne_g : g₁ ≠ g₂ := fun h ↦ hne12 (hinner_ext.mp h)
      rw [hset, Finset.card_pair hne_g]
  have hdbl : ∑ f : InnerFace G ν γ, faceSize f =
      ∑ e : G.edgeSet, (if e.1 ∈ ChenYuPlanar.cycleEdgeSet C then 1 else 2) := by
    simp_rw [← hrow, ← hcol, Finset.card_filter]; exact Finset.sum_comm
  have hcyc_card : (Finset.univ.filter fun e : G.edgeSet ↦
      e.1 ∈ ChenYuPlanar.cycleEdgeSet C).card = Nat.card V := by
    rw [hcard_sub fun e he ↦ by
      induction e using Sym2.ind with | _ a b => exact hOC.cycle.adj_of_mem_cycleEdgeSet he]
    exact (ncard_cycleEdgeSet_eq_length hOC.cycle).trans hC_len
  have hsum2 : (∑ e : G.edgeSet, (if e.1 ∈ ChenYuPlanar.cycleEdgeSet C then 1 else 2)) +
      (∑ e : G.edgeSet, (if e.1 ∈ ChenYuPlanar.cycleEdgeSet C then 1 else 0)) =
      2 * G.edgeSet.ncard := by
    rw [← Finset.sum_add_distrib]
    have hconst : ∀ e : G.edgeSet,
        (if e.1 ∈ ChenYuPlanar.cycleEdgeSet C then 1 else 2) +
          (if e.1 ∈ ChenYuPlanar.cycleEdgeSet C then 1 else 0) = 2 := fun e ↦ by split_ifs <;> rfl
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, mul_comm]
  rw [← Finset.card_filter, hcyc_card, ← hdbl] at hsum2
  have hsub3 : (∑ f : InnerFace G ν γ, (faceSize f - 3)) + 3 * Nat.card (InnerFace G ν γ) =
      ∑ f : InnerFace G ν γ, faceSize f := by
    have hconst : 3 * Nat.card (InnerFace G ν γ) = ∑ _ : InnerFace G ν γ, 3 := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
    rw [hconst, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ Nat.sub_add_cancel (hge3 f)
  have hconn := (isVertexConnected_two_iff.mp h2).2.1
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk hconn.nonempty.some⟩
  have : Subsingleton G.ConnectedComponent :=
    ⟨fun a b ↦ a.ind fun x ↦ b.ind fun y ↦ ConnectedComponent.eq.mpr (hconn x y)⟩
  have hcc1 : Nat.card G.ConnectedComponent = 1 := Nat.card_unique
  have hEuler := euler_innerFace_formula hD
  have hid : (∑ f : InnerFace G ν γ, (faceSize f - 3)) + G.edgeSet.ncard + 3 =
      2 * Nat.card V := by
    omega
  refine ⟨fun htri ↦ ?_, fun hEq f ↦ ?_⟩
  · have hzero : ∑ f : InnerFace G ν γ, (faceSize f - 3) = 0 :=
      Finset.sum_eq_zero fun f _ ↦ by rw [htri f]; rfl
    omega
  · have hzero : ∑ g : InnerFace G ν γ, (faceSize g - 3) = 0 := by omega
    have hf0 := Finset.sum_eq_zero_iff.mp hzero f (Finset.mem_univ f)
    have := hge3 f; omega

/-- In a finite outerplanar plane drawing `(ν, γ)` with `2 ≤ Nat.card V`, `G` is biconnected with
all triangular innerfaces if and only if `G.edgeSet.ncard + 3 = 2 * Nat.card V`. -/
theorem biconnected_and_triangular_iff_ncard_edgeSet [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (hcard : 2 ≤ Nat.card V) :
    (IsBiconnected G ∧ ∀ f : InnerFace G ν γ, faceSize f = 3) ↔
      G.edgeSet.ncard + 3 = 2 * Nat.card V := by
  by_cases h2card : Nat.card V = 2
  · obtain ⟨u, v, huv_ne, hmem⟩ := card_eq_two_vertices h2card
    rw [isBiconnected_iff_eq_top_of_card_eq_two h2card]
    constructor
    · rintro ⟨rfl, _⟩
      have hE : (⊤ : SimpleGraph V).edgeSet = {s(u, v)} := by
        ext e; induction e using Sym2.ind with | _ a b =>
        simp only [mem_edgeSet, top_adj, mem_singleton_iff, Sym2.eq_iff]
        rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl
        · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ h.elim (·.2.symm ▸ huv_ne) (·.1.symm ▸ huv_ne)⟩
        · exact ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun _ ↦ huv_ne⟩
        · exact ⟨fun _ ↦ Or.inr ⟨rfl, rfl⟩, fun _ ↦ huv_ne.symm⟩
        · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ h.elim (·.1 ▸ huv_ne) (·.2 ▸ huv_ne)⟩
      rw [hE, Set.ncard_singleton]; omega
    · intro hEq
      have hmax := (isEdgeMaximalOuterplanar_iff_ncard_edgeSet hO.isOuterplanar hcard).mpr hEq
      have htop : G = ⊤ := by
        ext a b; simp only [top_adj]
        refine ⟨Adj.ne, fun hab ↦ by_contra fun hnad ↦ hmax.2 hab hnad ?_⟩
        let _ : Fintype V := Fintype.ofFinite V
        exact isOuterplanar_of_card_le_three _ (by rw [← Nat.card_eq_fintype_card]; omega)
      refine ⟨htop, fun f ↦ ?_⟩
      obtain ⟨_, c, -, hc, -⟩ := exists_bounding_cycle_of_innerFace hO f
      let _ : Fintype V := Fintype.ofFinite V
      have hle := (walk_cycle_to_simpleCycle_list hc).1.1.length_le_card
      rw [(walk_cycle_to_simpleCycle_list hc).2.1, ← Nat.card_eq_fintype_card, h2card] at hle
      have := hc.three_le_length; omega
  · have hcard3 : 3 ≤ Nat.card V := by omega
    rw [isBiconnected_iff_isVertexConnected_two hcard3]
    refine ⟨fun ⟨h2, htri⟩ ↦ (all_faceSize_eq_three_iff_ncard_edgeSet hO h2).mp htri,
      fun hEq ↦ ?_⟩
    have h2 : G.IsVertexConnected 2 := by_contra fun hnot ↦ by
      obtain ⟨S₁, S₂, hS₁, hS₂, hint, huni, hedges⟩ :=
        exists_decomposition_of_not_isBiconnected hcard3 hnot
      obtain ⟨hsum_le, _, _, hE_sum⟩ := ncard_decomposition_bounds hS₁ hS₂ hint huni hedges
      have hb₁ := IsOuterplanar.ncard_edgeSet_add_three_le (hO.isOuterplanar.induce S₁)
        (by rwa [Nat.card_coe_set_eq])
      have hb₂ := IsOuterplanar.ncard_edgeSet_add_three_le (hO.isOuterplanar.induce S₂)
        (by rwa [Nat.card_coe_set_eq])
      rw [Nat.card_coe_set_eq] at hb₁ hb₂; omega
    exact ⟨h2, (all_faceSize_eq_three_iff_ncard_edgeSet hO h2).mpr hEq⟩

/-- In a finite outerplanar plane drawing `(ν, γ)` with `2 ≤ Nat.card V`, `G` is edge-maximal
outerplanar if and only if `G` is biconnected and every innerface of `(G, ν, γ)` is triangular
(`faceSize f = 3`). -/
theorem isEdgeMaximalOuterplanar_iff_biconnected_and_triangular [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (hcard : 2 ≤ Nat.card V) :
    IsEdgeMaximalOuterplanar G ↔ IsBiconnected G ∧ ∀ f : InnerFace G ν γ, faceSize f = 3 :=
  (isEdgeMaximalOuterplanar_iff_ncard_edgeSet hO.isOuterplanar hcard).trans
    (biconnected_and_triangular_iff_ncard_edgeSet hO hcard).symm

/-- For `3 ≤ Nat.card V`, `IsEdgeMaximalOuterplanar G` is equivalent to `G.IsVertexConnected 2`
together with `∀ f : InnerFace G ν γ, faceSize f = 3`. -/
theorem isEdgeMaximalOuterplanar_iff_isVertexConnected_two_and_triangular [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (hcard : 3 ≤ Nat.card V) :
    IsEdgeMaximalOuterplanar G ↔
      G.IsVertexConnected 2 ∧ ∀ f : InnerFace G ν γ, faceSize f = 3 := by
  rw [isEdgeMaximalOuterplanar_iff_biconnected_and_triangular hO (by omega),
    isBiconnected_iff_isVertexConnected_two hcard]

/-- Three-way characterization of edge-maximal outerplanar plane graphs: for any finite
outerplanar plane drawing `(ν, γ)` of `G` with `2 ≤ Nat.card V`, edge-maximality, biconnectivity
with all triangular innerfaces, and `(G.edgeSet.ncard : ℤ) = 2 * (Nat.card V : ℤ) - 3`
(equivalently `G.edgeSet.ncard = 2 * Nat.card V - 3`) are mutually equivalent. -/
theorem edgeMaximal_characterization [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (hcard : 2 ≤ Nat.card V) :
    (IsEdgeMaximalOuterplanar G ↔ IsBiconnected G ∧ ∀ f : InnerFace G ν γ, faceSize f = 3) ∧
      ((IsBiconnected G ∧ ∀ f : InnerFace G ν γ, faceSize f = 3) ↔
        (G.edgeSet.ncard : ℤ) = 2 * (Nat.card V : ℤ) - 3) ∧
      (IsEdgeMaximalOuterplanar G ↔ G.edgeSet.ncard = 2 * Nat.card V - 3) := by
  refine ⟨isEdgeMaximalOuterplanar_iff_biconnected_and_triangular hO hcard, ?_, ?_⟩
  · rw [biconnected_and_triangular_iff_ncard_edgeSet hO hcard]; omega
  · rw [isEdgeMaximalOuterplanar_iff_ncard_edgeSet hO.isOuterplanar hcard]; omega

end EdgeMaximalCharacterization

/-! ### 4. Paths and cycles in edge-maximal outerplanar plane graphs -/

section EdgeMaximalPathsAndCycles

variable {V : Type*}

private lemma exists_walk_to_last {m : ℕ} (hm : 1 ≤ m) {H : SimpleGraph (Fin m)}
    (hInt : H.IsNoncrossingInterval) :
    ∀ (d k : ℕ) (hkd : k + d = m - 1),
      ∃ P : H.Walk ⟨k, by omega⟩ ⟨m - 1, by omega⟩,
        P.IsPath ∧ P.length = d ∧ ∀ x ∈ P.support, k ≤ x.val
  | 0, k, hkd =>
    ⟨Walk.nil.copy (Fin.ext (by dsimp; omega)) rfl, by simp, by simp,
      fun x hx ↦ by
        simp only [Walk.support_copy, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        subst hx; dsimp; omega⟩
  | d + 1, k, hkd => by
    obtain ⟨P', hP', hlen, hge⟩ := exists_walk_to_last hm hInt d (k + 1) (by omega)
    have hadj := hInt.adj_succ ⟨k, by omega⟩ (by dsimp; omega)
    refine ⟨Walk.cons hadj P', hP'.cons fun hm' ↦ by have := hge _ hm'; dsimp at this; omega,
      by simp [hlen], fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact (Nat.le_succ k).trans (hge x hx')

private lemma exists_path_fin_maximal :
    ∀ (m : ℕ) (hm : 2 ≤ m) (H : SimpleGraph (Fin m)),
      H.HasNoncrossingEdges → H.edgeSet.ncard + 3 = 2 * m →
      ∀ {i : ℕ}, 1 ≤ i → i ≤ m - 1 →
      ∃ P : H.Walk ⟨0, by omega⟩ ⟨m - 1, by omega⟩, P.IsPath ∧ P.length = i := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm H hH hcard i hi1 hi2
    by_cases hm2 : m = 2
    · subst hm2; obtain rfl : i = 1 := by omega
      have hadj : H.Adj 0 1 := by_contra fun hnad ↦ by
        have hempty : H.edgeSet = ∅ := by
          ext e; induction e using Sym2.ind with | _ a b =>
          simp only [mem_edgeSet, mem_empty_iff_false, iff_false]
          intro hab; have := a.isLt; have := b.isLt; have := hab.ne
          rcases (show a.val = 0 ∨ a.val = 1 by omega) with ha | ha <;>
            rcases (show b.val = 0 ∨ b.val = 1 by omega) with hb | hb
          · exact hab.ne (Fin.ext (ha.trans hb.symm))
          · exact hnad ((Fin.ext ha : a = 0) ▸ (Fin.ext hb : b = 1) ▸ hab)
          · exact hnad ((Fin.ext hb : b = 0) ▸ (Fin.ext ha : a = 1) ▸ hab.symm)
          · exact hab.ne (Fin.ext (ha.trans hb.symm))
        rw [hempty, Set.ncard_empty] at hcard; omega
      exact ⟨Walk.cons hadj .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp), rfl⟩
    · have hm3 : 3 ≤ m := by omega
      obtain ⟨hcyc, hInt, hroot⟩ := cycleGraph_le_of_ncard_eq hm3 hH hcard
      by_cases hi_top : i = m - 1
      · subst hi_top
        obtain ⟨P, hP, hlen, -⟩ := exists_walk_to_last (by omega) hInt (m - 1) 0 (by omega)
        exact ⟨P, hP, hlen⟩
      · by_cases hm_eq3 : m = 3
        · subst hm_eq3; obtain rfl : i = 1 := by omega
          exact ⟨Walk.cons hroot .nil,
            Walk.IsPath.cons Walk.IsPath.nil (by simp [Fin.ext_iff]), rfl⟩
        · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          have hmax : IsEdgeMaximalOuterplanar H :=
            (isEdgeMaximalOuterplanar_iff_ncard_edgeSet hH.isOuterplanar
              (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)).mpr
              (by rwa [Nat.card_eq_fintype_card, Fintype.card_fin])
          have hnot_ch : ¬ H.IsChordlessInterval := fun hch ↦ by
            obtain ⟨a, b, hab, hnad, hnc⟩ := chordless_add_zero_two (by omega) hH hcyc hch
            exact hmax.2 hab hnad hnc.isOuterplanar
          rcases minimal_chord_ear_step (by omega) hH hcyc hnot_ch with
            ⟨a, b, hab, hnad, hnc_add⟩ | ⟨w, hw0, hwn, hcard_eq, -⟩
          · exact (hmax.2 hab hnad hnc_add.isOuterplanar).elim
          · let emb : Fin n ↪o Fin (n + 1) := Fin.succAboveOrderEmb w
            obtain ⟨P', hP', hlen'⟩ := ih n (by omega) (by omega)
              (H.comap emb.toEmbedding) (hH.comap_orderEmb emb)
              (by dsimp [emb] at *; omega) hi1 (by omega)
            let hom : H.comap emb.toEmbedding →g H := ⟨emb, fun h ↦ h⟩
            have he0 : emb ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
              Fin.succAbove_of_castSucc_lt w ⟨0, by omega⟩ (Fin.mk_lt_mk.mpr hw0)
            have hen : emb ⟨n - 1, by omega⟩ = ⟨n, by omega⟩ := by
              change w.succAbove ⟨n - 1, by omega⟩ = ⟨n, by omega⟩
              rw [Fin.succAbove_of_le_castSucc w ⟨n - 1, by omega⟩
                (show w ≤ (⟨n - 1, by omega⟩ : Fin n).castSucc from
                  show w.val ≤ n - 1 by omega)]
              exact Fin.ext (by dsimp; omega)
            exact ⟨(P'.map hom).copy he0 hen,
              (Walk.isPath_copy _ he0 hen).mpr (hP'.map (f := hom) emb.injective),
              (Walk.length_copy _ he0 hen).trans
                ((SimpleGraph.Walk.length_map hom P').trans hlen')⟩

/-- Every finite edge-maximal outerplanar plane graph `(G, ν, γ)` with `2 ≤ Nat.card V` has at
least one edge on the outerface. -/
theorem exists_isOuterFaceEdge_of_isEdgeMaximalOuterplanar [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (hcard : 2 ≤ Nat.card V)
    (hmax : IsEdgeMaximalOuterplanar G) :
    ∃ u v : V, G.Adj u v ∧ IsOuterFaceEdge G ν γ s(u, v) := by
  have hD := hO.isPlanarDrawing
  by_cases h2card : Nat.card V = 2
  · have hbi := ((isEdgeMaximalOuterplanar_iff_biconnected_and_triangular hO hcard).mp hmax).1
    have htop := (isBiconnected_iff_eq_top_of_card_eq_two h2card).mp hbi
    obtain ⟨u, v, huv_ne, hmem⟩ := card_eq_two_vertices h2card
    have huv : G.Adj u v := htop ▸ huv_ne
    let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let z₀ : ℂ := γ huv t₀
    have hz₀_int : z₀ ∈ edgeInterior γ s(u, v) := by
      rw [hD.edgeInterior_mk huv]
      exact ⟨t₀, ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, rfl⟩
    refine ⟨u, v, huv, huv, z₀, hz₀_int, ?_, notMem_interior_outerFace_of_mem_planarDrawingSet
      (mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, huv, mem_range_self t₀⟩))⟩
    have hDG_eq : planarDrawingSet G ν γ = range (γ huv) := by
      ext z; rw [mem_planarDrawingSet_iff]
      refine ⟨fun hz ↦ ?_, fun hz ↦ Or.inr ⟨u, v, huv, hz⟩⟩
      rcases hz with ⟨x, rfl⟩ | ⟨a, b, hab, hzg⟩
      · exact (hmem x).elim (· ▸ (γ huv).source_mem_range) (· ▸ (γ huv).target_mem_range)
      · rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl
        · exact (hab.ne rfl).elim
        · exact hzg
        · rwa [← hD.range_symm huv]
        · exact (hab.ne rfl).elim
    have hE1 := (isEdgeMaximalOuterplanar_iff_ncard_edgeSet hO.isOuterplanar hcard).mp hmax
    have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk u⟩
    have : Subsingleton G.ConnectedComponent :=
      ⟨fun a b ↦ a.ind fun x ↦ b.ind fun y ↦ ConnectedComponent.eq.mpr (hbi.2.1 x y)⟩
    have hcc1 : Nat.card G.ConnectedComponent = 1 := Nat.card_unique
    have hEuler := euler_innerFace_formula hD
    have hFin : Finite (InnerFace G ν γ) := finite_innerFace hD
    have hEmpty : IsEmpty (InnerFace G ν γ) :=
      (Nat.card_eq_zero.mp (by omega)).resolve_right (not_infinite_iff_finite.mpr hFin)
    have hout_eq : outerFace G ν γ = (range (γ huv))ᶜ := Set.ext fun z ↦
      ⟨fun hz hzD ↦ mem_outerFace_iff.mp hz (TauCeti.subset_filledHull (hDG_eq ▸ hzD)),
       fun hz ↦ by_contra fun hno ↦ hEmpty.false
         (exists_innerFace_of_mem_filledHull_sdiff ⟨not_not.mp hno, hDG_eq ▸ hz⟩).choose⟩
    rw [hout_eq, Metric.mem_closure_iff]
    intro ε hε; by_contra! hall
    have hsub : Metric.ball z₀ ε ⊆ range (γ huv) := fun w hw ↦ by_contra fun hw_not ↦ by
      have := hall w hw_not; rw [Metric.mem_ball, _root_.dist_comm] at hw; linarith
    have hγ := hD.injective_arc huv
    have hd0 : 0 < dist (γ huv 0) z₀ := dist_pos.mpr fun h ↦
      (Subtype.coe_ne_coe.mp (by norm_num : ((0 : unitInterval) : ℝ) ≠ 1 / 2)) (hγ h)
    have hd1 : 0 < dist (γ huv 1) z₀ := dist_pos.mpr fun h ↦
      (Subtype.coe_ne_coe.mp (by norm_num : ((1 : unitInterval) : ℝ) ≠ 1 / 2)) (hγ h)
    let ρ := min (ε / 2) (min (dist (γ huv 0) z₀) (dist (γ huv 1) z₀))
    have hρ_pos : 0 < ρ := lt_min (half_pos hε) (lt_min hd0 hd1)
    have hρ_lt : ρ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    let g : ℝ → ℝ := fun r ↦ dist ((γ huv).extend r) z₀
    have hg_cont : Continuous g := (γ huv).continuous_extend.dist continuous_const
    have hg0 : g 0 = dist (γ huv 0) z₀ := by simp [g]
    have hg_half : g (1 / 2) = 0 := by
      have ht0 : (γ huv).extend (1 / 2) = z₀ :=
        (γ huv).extend_apply (t := 1 / 2) (by norm_num)
      dsimp [g]; rw [ht0, _root_.dist_self]
    have hg1 : g 1 = dist (γ huv 1) z₀ := by simp [g]
    have hmem1 : ρ ∈ Set.Icc (g (1 / 2)) (g 0) :=
      ⟨by rw [hg_half]; exact hρ_pos.le,
        by rw [hg0]; exact (min_le_right _ _).trans (min_le_left _ _)⟩
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hg_cont.continuousOn hmem1
    have hmem2 : ρ ∈ Set.Icc (g (1 / 2)) (g 1) :=
      ⟨by rw [hg_half]; exact hρ_pos.le,
        by rw [hg1]; exact (min_le_right _ _).trans (min_le_right _ _)⟩
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hg_cont.continuousOn hmem2
    let s₁ : unitInterval := ⟨r₁, hr₁_mem.1, hr₁_mem.2.trans (by norm_num)⟩
    let s₂ : unitInterval := ⟨r₂, (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hr₂_mem.1, hr₂_mem.2⟩
    have hs₁_eq : dist (γ huv s₁) z₀ = ρ := by
      have h1 : (γ huv).extend r₁ = γ huv s₁ := (γ huv).extend_apply s₁.2
      dsimp [g] at hr₁_eq; rwa [h1] at hr₁_eq
    have hs₂_eq : dist (γ huv s₂) z₀ = ρ := by
      have h2 : (γ huv).extend r₂ = γ huv s₂ := (γ huv).extend_apply s₂.2
      dsimp [g] at hr₂_eq; rwa [h2] at hr₂_eq
    have hs₁_lt : s₁ < t₀ := lt_of_le_of_ne (Subtype.mk_le_mk.mpr hr₁_mem.2) fun h ↦ by
      rw [h, show γ huv t₀ = z₀ from rfl, _root_.dist_self] at hs₁_eq; linarith
    have hs₂_gt : t₀ < s₂ := lt_of_le_of_ne (Subtype.mk_le_mk.mpr hr₂_mem.1) fun h ↦ by
      rw [← h, show γ huv t₀ = z₀ from rfl, _root_.dist_self] at hs₂_eq; linarith
    let U₁ : Set ℂ := (γ huv '' Ici t₀)ᶜ
    let U₂ : Set ℂ := (γ huv '' Iic t₀)ᶜ
    have hU₁ : IsOpen U₁ :=
      (isClosed_Ici.isCompact.image (γ huv).continuous).isClosed.isOpen_compl
    have hU₂ : IsOpen U₂ :=
      (isClosed_Iic.isCompact.image (γ huv).continuous).isClosed.isOpen_compl
    have hsph_sub : Metric.sphere z₀ ρ ⊆ U₁ ∪ U₂ := fun w hw ↦ by
      obtain ⟨s, rfl⟩ := hsub (Metric.sphere_subset_ball hρ_lt hw)
      have hst : s ≠ t₀ := fun h ↦ by
        rw [h, Metric.mem_sphere, show γ huv t₀ = z₀ from rfl, _root_.dist_self] at hw; linarith
      exact (lt_or_gt_of_ne hst).imp
        (fun hlt ⟨u', hu', heq⟩ ↦ hlt.not_ge (hγ heq ▸ hu'))
        (fun hgt ⟨u', hu', heq⟩ ↦ hgt.not_ge (hγ heq ▸ hu'))
    obtain ⟨w, hw_sph, hw₁, hw₂⟩ := (isPreconnected_sphere
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) z₀ ρ) U₁ U₂ hU₁ hU₂ hsph_sub
      ⟨γ huv s₁, hs₁_eq, fun ⟨u', hu', heq⟩ ↦ hs₁_lt.not_ge (hγ heq ▸ hu')⟩
      ⟨γ huv s₂, hs₂_eq, fun ⟨u', hu', heq⟩ ↦ hs₂_gt.not_ge (hγ heq ▸ hu')⟩
    obtain ⟨s, rfl⟩ := hsub (Metric.sphere_subset_ball hρ_lt hw_sph)
    exact (le_total s t₀).elim (fun h ↦ hw₂ ⟨s, h, rfl⟩) (fun h ↦ hw₁ ⟨s, h, rfl⟩)
  · have h2 := ((isEdgeMaximalOuterplanar_iff_isVertexConnected_two_and_triangular hO
      (by omega)).mp hmax).1
    obtain ⟨C, hOC⟩ := ChenYuPlanar.exists_isOuterCycleDrawing h2 hD
    have hlen : 3 ≤ C.length := hOC.cycle.2.1
    have heC : s(C[0], C[1]) ∈ ChenYuPlanar.cycleEdgeSet C :=
      ⟨0, by omega, by congr 2; exact (Nat.mod_eq_of_lt (by omega)).symm⟩
    exact ⟨C[0], C[1], hOC.cycle.adj_of_mem_cycleEdgeSet heC,
      (isOuterFaceEdge_iff_mem_cycleEdgeSet hOC).mpr heC⟩

/-- In any finite edge-maximal outerplanar plane graph `(G, ν, γ)` with `2 ≤ Nat.card V`, if
`s(u, v)` is an edge on the outerface, then for every `1 ≤ i ≤ Nat.card V - 1` there is a simple
path between `u` and `v` of length `i`. -/
theorem exists_path_of_isOuterFaceEdge [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (hcard : 2 ≤ Nat.card V)
    (hmax : IsEdgeMaximalOuterplanar G) {u v : V}
    (hout : IsOuterFaceEdge G ν γ s(u, v)) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Nat.card V - 1) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = i := by
  have huv : G.Adj u v := hout.1
  by_cases h2card : Nat.card V = 2
  · obtain rfl : i = 1 := by omega
    exact ⟨Walk.cons huv .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]), rfl⟩
  · have hcard3 : 3 ≤ Nat.card V := by omega
    have hD := hO.isPlanarDrawing
    have h2 := ((isEdgeMaximalOuterplanar_iff_isVertexConnected_two_and_triangular hO
      hcard3).mp hmax).1
    have hE_eq := (isEdgeMaximalOuterplanar_iff_ncard_edgeSet hO.isOuterplanar hcard).mp hmax
    obtain ⟨C₀, hOC₀⟩ := ChenYuPlanar.exists_isOuterCycleDrawing h2 hD
    have hlen₀ : C₀.length = Nat.card V := hO.length_outerCycle hOC₀
    obtain ⟨k, hk, heq⟩ := (isOuterFaceEdge_iff_mem_cycleEdgeSet hOC₀).mp hout
    let C₁ := C₀.rotate ((k + 1) % C₀.length)
    have hOC₁ : ChenYuPlanar.IsOuterCycleDrawing G ν γ C₁ := hOC₀.rotate _
    have hlen₁ : C₁.length = C₀.length := by simp [C₁]
    have hC₁_0 : C₁[0]'(by omega) = C₀[(k + 1) % C₀.length]'(Nat.mod_lt _ (by omega)) := by
      simp only [C₁, List.getElem_rotate, zero_add, Nat.mod_mod]
    have hC₁_last : C₁[C₁.length - 1]'(by omega) = C₀[k] := by
      simp only [C₁, List.getElem_rotate, List.length_rotate]; congr 1
      by_cases hk1 : k + 1 < C₀.length
      · rw [Nat.mod_eq_of_lt hk1, show C₀.length - 1 + (k + 1) = C₀.length + k by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hk]
      · rw [show k + 1 = C₀.length by omega, Nat.mod_self, add_zero,
          Nat.mod_eq_of_lt (by omega)]; omega
    have hex_C : ∃ C : List V, ChenYuPlanar.IsOuterCycleDrawing G ν γ C ∧
        ∃ hC_pos : 0 < C.length, C[0]'hC_pos = u ∧ C[C.length - 1]'(by omega) = v := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨C₁.reverse, hOC₁.reverse, by rw [List.length_reverse]; omega, ?_, ?_⟩
        · rw [List.getElem_reverse]; simpa [show C₁.length - 1 - 0 = C₁.length - 1 by omega]
            using hC₁_last
        · rw [List.getElem_reverse]
          simpa [show C₁.length - 1 - (C₁.reverse.length - 1) = 0 by
            rw [List.length_reverse]; omega] using hC₁_0
      · exact ⟨C₁, hOC₁, by omega, hC₁_0, hC₁_last⟩
    obtain ⟨C, hOC, _, hC0, hClast⟩ := hex_C
    have hlenC : C.length = Nat.card V := hO.length_outerCycle hOC
    let e : Fin C.length ≃ V := Equiv.ofBijective (fun t ↦ C[t.val])
      ⟨fun a b h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hOC.cycle.1).mp h), fun x ↦ by
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (hO.mem_outerCycle hOC x)
        exact ⟨⟨t, ht⟩, rfl⟩⟩
    let H : SimpleGraph (Fin C.length) := G.comap e.toEmbedding
    have hH_nc : H.HasNoncrossingEdges := by
      rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩
      let hac' : G.Adj C[a.val] C[c.val] := hac
      let hbd' : G.Adj C[b.val] C[d.val] := hbd
      obtain ⟨z, hz1, hz2⟩ := hOC.exists_mem_support_of_alternating hab hbc hcd d.isLt
        (Walk.cons hac' .nil) (Walk.cons hbd' .nil)
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz1 hz2
      have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;>
        (have := (List.Nodup.getElem_inj_iff hOC.cycle.1).mp h; omega)
    obtain ⟨P, hP, hPlen⟩ := exists_path_fin_maximal C.length (by omega) H hH_nc
      (by rw [ncard_edgeSet_comap_equiv, hlenC]; exact hE_eq) hi1 (by omega)
    let hom : H →g G := ⟨e, fun h ↦ h⟩
    exact ⟨(P.map hom).copy hC0 hClast,
      (Walk.isPath_copy _ hC0 hClast).mpr (hP.map (f := hom) e.injective),
      (Walk.length_copy _ hC0 hClast).trans ((SimpleGraph.Walk.length_map hom P).trans hPlen)⟩

/-- In any finite edge-maximal outerplanar plane graph `(G, ν, γ)` with `2 ≤ Nat.card V`, for
every `3 ≤ i ≤ Nat.card V` there exists a simple cycle of `G` of length `i`. -/
theorem exists_cycle_of_isEdgeMaximalOuterplanar [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (hcard : 2 ≤ Nat.card V)
    (hmax : IsEdgeMaximalOuterplanar G) {i : ℕ}
    (hi3 : 3 ≤ i) (hiV : i ≤ Nat.card V) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = i := by
  obtain ⟨u, v, huv, hout⟩ := exists_isOuterFaceEdge_of_isEdgeMaximalOuterplanar hO hcard hmax
  obtain ⟨p, hp, hplen⟩ := exists_path_of_isOuterFaceEdge hO hcard hmax hout
    (i := i - 1) (by omega) (by omega)
  have hnot_edge : s(u, v) ∉ p.edges := by
    cases p with
    | nil => simp at hplen; omega
    | @cons _ w _ huw q =>
      rw [Walk.cons_isPath_iff] at hp
      simp only [Walk.edges_cons, List.mem_cons, not_or]
      refine ⟨fun hEq ↦ ?_, fun hmem ↦ hp.2 (q.fst_mem_support_of_mem_edges hmem)⟩
      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · cases q with
        | nil => rw [Walk.length_cons, Walk.length_nil] at hplen; omega
        | cons _ _ =>
          have hnd := hp.1.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.end_mem_support _)
      · exact huv.ne rfl
  refine ⟨u, Walk.cons huv p.reverse, (Walk.cons_isCycle_iff p.reverse huv).mpr ⟨hp.reverse, ?_⟩,
    by rw [Walk.length_cons, Walk.length_reverse, hplen]; omega⟩
  intro hmem
  rw [Walk.edges_reverse, List.mem_reverse] at hmem
  exact hnot_edge hmem

/-- Every finite edge-maximal outerplanar plane graph `(G, ν, γ)` contains a subgraph copy of
`cycleGraph i` for every `3 ≤ i ≤ Nat.card V`. -/
theorem cycleGraph_isContained_of_isEdgeMaximalOuterplanar [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (hcard : 2 ≤ Nat.card V)
    (hmax : IsEdgeMaximalOuterplanar G) {i : ℕ}
    (hi3 : 3 ≤ i) (hiV : i ≤ Nat.card V) : cycleGraph i ⊑ G :=
  (cycleGraph_isContained_iff_exists_isCycle hi3).mpr
    (exists_cycle_of_isEdgeMaximalOuterplanar hO hcard hmax hi3 hiV)

end EdgeMaximalPathsAndCycles

end Papers.arxiv_2310_00557
