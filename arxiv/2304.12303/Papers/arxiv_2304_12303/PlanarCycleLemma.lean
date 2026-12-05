module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason DiCicco, Henry Poskanzer, Daniel
   Reichman, "Inoculation strategies for bounded degree graphs", arXiv:2304.12303,
   https://arxiv.org/abs/2304.12303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.JordanCurve
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
public import PaperLib.Combinatorics.StructuralDecomposition.WagnerEdgeSurgery

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Planar Triangulation and Lipton–Tarjan Fundamental Cycle Separator Lemma

Develops the combinatorial core of Lipton and Tarjan's (1979) planar separator theorem under
standard Lean axioms (reusing `SimpleGraph.PlanarMap`, `PlanarMap.addChord`,
`PlanarMap.not_adj_of_face_quad`, `exists_twoConnected_isWagnerPlanar_sup`,
`exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected`, and
`SimpleGraph.CombMap.exists_jordanSide_of_mem_cycleSpace` from `PaperLib`):

1. **Planar triangulation (`exists_triangulated_planarMap`)**: every finite Wagner-planar graph on
   at least `3` vertices extends to a `2`-vertex-connected supergraph equipped with a triangulated
   `PlanarMap` (every face has length `3`).
2. **`PlanarMap` to `CombMap` bridge (`planarMapToCombMap`)**: converts a `2`-connected
   `PlanarMap H` into a simple planar `CombMap V H.Dart` with identical face permutation.
3. **Tree $\mathbb{F}_2$-cycle vanishing**: every $\mathbb{F}_2$-cycle in `ker boundaryMap`
   supported on an acyclic subgraph vanishes identically.
4. **Lipton–Tarjan Fundamental Cycle Lemma (`exists_fundamental_cycle_separator`)**: given a
   triangulated `2`-connected planar map `H`, a spanning tree `T ≤ H` of radius `R`, and vertex
   weights `wt : V → ℕ`, there exists a fundamental cycle separator `S` of size at most `2 * R + 1`
   splitting `V \ S` into two non-adjacent parts each of weight at most `(2 / 3) * ∑ wt`.
-/

public section

namespace Papers.arxiv_2304_12303

open Finset SimpleGraph

section ZMod2Helpers

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := a.val_lt
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
  · left; rw [← ZMod.natCast_zmod_val a, h]; rfl
  · right; rw [← ZMod.natCast_zmod_val a, h]; rfl

private lemma zmod2_add_eq_one_iff' (a b : ZMod 2) : a + b = 1 ↔ a ≠ b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma zmod2_ne_zero_iff_eq_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma crossing_xor_iff {P₁ Q₁ P₂ Q₂ : Prop} {a b : ZMod 2}
    (ha : a = 1 ↔ (P₁ ↔ ¬ Q₁)) (hb : b = 1 ↔ (P₂ ↔ ¬ Q₂)) :
    ((P₁ ↔ ¬ P₂) ↔ ¬ (Q₁ ↔ ¬ Q₂)) ↔ a + b = 1 := by
  rw [zmod2_add_eq_one_iff']
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    by_cases h1 : P₁ <;> by_cases h2 : Q₁ <;> by_cases h3 : P₂ <;> by_cases h4 : Q₂ <;>
    simp_all

private lemma zmod2_ite_add_eq_one_iff (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : ZMod 2) else 0) + (if Q then 1 else 0) = 1) ↔ (P ↔ ¬ Q) := by
  by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]

private lemma zmod2_ite_add_eq_zero_iff (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : ZMod 2) else 0) + (if Q then 1 else 0) = 0) ↔ (P ↔ Q) := by
  by_cases h1 : P <;> by_cases h2 : Q
  · simp only [h1, h2, ↓reduceIte, iff_self, iff_true]; decide
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma ite_zmod2_pos {P : Prop} [Decidable P] (h : P) :
    (if P then (1 : ZMod 2) else 0) = 1 := by simp [h]

private lemma ite_zmod2_neg {P : Prop} [Decidable P] (h : ¬ P) :
    (if P then (1 : ZMod 2) else 0) = 0 := by simp [h]

private lemma mem_symmDiff_iff_xor {α : Type*} (S T : Set α) (x : α) :
    x ∈ symmDiff S T ↔ (x ∈ S ↔ x ∉ T) := by
  simp only [Set.mem_symmDiff]; tauto

private lemma inter_iff_of_sdiff_eq_symmDiff {α : Type*} {S S₁ S₂ : Set α} {F : α}
    (hF1 : F ∉ S₁) (h : S \ {F} = symmDiff S₁ S₂) (f : α) :
    f ∈ S₁ ∩ S₂ ↔ f ∉ S ∧ f ∈ S₁ := by
  have hf := Set.ext_iff.mp h f
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_symmDiff, Set.mem_inter_iff] at hf ⊢
  by_cases hfF : f = F
  · subst hfF; tauto
  · tauto

private lemma union_eq_sdiff_of_symmDiff_of_inter_empty {α : Type*} {S S₁ S₂ : Set α} {F : α}
    (h : S \ {F} = symmDiff S₁ S₂) (hemp : S₁ ∩ S₂ = ∅) :
    S₁ ∪ S₂ = S \ {F} := by
  rw [h, Set.symmDiff_def]
  ext f
  have hnb : ¬ (f ∈ S₁ ∧ f ∈ S₂) := fun h12 ↦ by
    have : f ∈ S₁ ∩ S₂ := h12; rw [hemp] at this; exact this
  simp only [Set.mem_union, Set.mem_sdiff]; tauto

private lemma iff_of_iff_not_iff_false {P Q R : Prop} (h : (P ↔ ¬ Q) ↔ R) (hR : ¬ R) : P ↔ Q := by
  tauto

private lemma iff_not_and_of_iff {P₁ P₂ Q₁ Q₂ : Prop} (h1 : P₁ ↔ P₂) (h2 : Q₁ ↔ Q₂) :
    (¬ P₁ ∧ Q₁) ↔ (¬ P₂ ∧ Q₂) := by
  tauto

private lemma tree_path_triangle_support {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {a b c : V} (p₁ : T.Walk a b) (p₂ : T.Walk b c) (p₃ : T.Walk a c)
    (hp₃ : p₃.IsPath) :
    ∀ x ∈ p₃.support, x ∈ p₁.support ∨ x ∈ p₂.support := by
  classical
  intro x hx
  have heq : (p₁.append p₂).bypass = p₃ :=
    (hT.existsUnique_path a c).unique (SimpleGraph.Walk.bypass_isPath _) hp₃
  rw [← heq] at hx
  exact (SimpleGraph.Walk.mem_support_append_iff p₁ p₂).mp
    (SimpleGraph.Walk.support_bypass_subset_support (p₁.append p₂) hx)

end ZMod2Helpers

section Triangulation

private lemma isVertexConnected_two_of_le {V : Type*} [Finite V] {G H : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (hGH : G ≤ H) : H.IsVertexConnected 2 := by
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.isVertexConnected_two_iff_card] at hG ⊢
  refine ⟨hG.1, fun v ↦ ?_⟩
  have hle : G.induce ({v}ᶜ : Set V) ≤ H.induce ({v}ᶜ : Set V) := fun _ _ h ↦ hGH h
  have hc := hG.2 v
  have : Nonempty ({x : V // x ∈ ({v}ᶜ : Set V)}) := hc.nonempty
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  obtain ⟨w⟩ := hc a b
  exact ⟨w.map (SimpleGraph.Hom.ofLE hle)⟩

private lemma connected_of_isVertexConnected_two {V : Type*} [Finite V] {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) : H.Connected := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcard3 : 3 ≤ Fintype.card V := ((SimpleGraph.isVertexConnected_two_iff_card H).mp h2).1
  have hconn' := ((SimpleGraph.isVertexConnected_two_iff_card H).mp h2).2
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact .rfl
  · obtain ⟨z, hzu, hzv⟩ : ∃ z : V, z ≠ u ∧ z ≠ v := by
      have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_pair huv, Finset.card_univ]; omega
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact ⟨z, hz.1, hz.2⟩
    obtain ⟨p⟩ := hconn' z ⟨u, hzu.symm⟩ ⟨v, hzv.symm⟩
    exact ⟨p.map (SimpleGraph.Embedding.induce ({z}ᶜ : Set V)).toHom⟩

private lemma fst_ne_facePerm_sq_fst {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d : G.Dart) :
    d.fst ≠ ((M.facePerm ^ 2) d).fst := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro hEq
  have hface : M.SameFace d ((M.facePerm ^ 2) d) := ⟨2, rfl⟩
  have hd_eq : d = (M.facePerm ^ 2) d := M.eq_of_sameFace_of_fst_eq h2 hface hEq
  have hd1_snd : (M.facePerm d).snd = d.fst := by
    have h1 : (M.facePerm (M.facePerm d)).fst = (M.facePerm d).snd := M.facePerm_fst _
    have h2' : M.facePerm (M.facePerm d) = d := by
      simpa [pow_two, Equiv.Perm.mul_apply] using hd_eq.symm
    rw [← h1, h2']
  have hd1_fst : (M.facePerm d).fst = d.snd := M.facePerm_fst d
  have hd1_symm : M.facePerm d = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext hd1_fst hd1_snd)
  have hrot_fix : M.rot d.symm = d.symm := by
    rw [← M.facePerm_apply d, hd1_symm]
  have hall : ∀ q : G.Dart, q.fst = d.snd → q = d.symm := fun q hq ↦
    ((M.sameCycle_of_fst_eq d.symm q hq.symm).eq_of_left hrot_fix).symm
  have hdeg1 : G.degree d.snd ≤ 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset d.snd ⊆ {d.fst} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hq := hall ⟨(d.snd, w), hw⟩ rfl
      rw [Finset.mem_singleton]
      exact congrArg (fun x : G.Dart ↦ x.snd) hq
    exact (Finset.card_le_card hsub).trans (by simp)
  have hdeg2 : 2 ≤ G.degree d.snd := h2.two_le_degree_of_two d.snd
  omega

private lemma exists_triangulated_planarMap_of_planarMap {V : Type*} [Fintype V] :
    ∀ (m : ℕ) (H : SimpleGraph V) (_ : PlanarMap H),
      H.IsVertexConnected 2 →
      Fintype.card (Sym2 V) - (by classical exact H.edgeFinset.card) ≤ m →
      ∃ (H' : SimpleGraph V) (M' : PlanarMap H'),
        H ≤ H' ∧ H'.IsVertexConnected 2 ∧ ∀ d : H'.Dart, (M'.facePerm ^ 3) d = d := by
  intro m
  induction m with
  | zero =>
    intro H M h2 hm
    classical
    refine ⟨H, M, le_rfl, h2, fun d₀ ↦ ?_⟩
    by_contra h4
    let d₁ := M.facePerm d₀
    let d₂ := (M.facePerm ^ 2) d₀
    let d₃ := (M.facePerm ^ 3) d₀
    have hnotboth : ¬ H.Adj d₀.fst d₂.fst ∨ ¬ H.Adj d₁.fst d₃.fst := by
      by_cases h02 : H.Adj d₀.fst d₂.fst
      · right; exact M.not_adj_of_face_quad h2 h4 h02
      · left; exact h02
    have hcard_lt : H.edgeFinset.card < Fintype.card (Sym2 V) := by
      have hsub : H.edgeFinset ⊂ (Finset.univ : Finset (Sym2 V)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
        rcases hnotboth with hn02 | hn13
        · have hmem : s(d₀.fst, d₂.fst) ∈ H.edgeFinset := by
            rw [heq]; exact Finset.mem_univ _
          exact hn02 (SimpleGraph.mem_edgeFinset.mp hmem)
        · have hmem : s(d₁.fst, d₃.fst) ∈ H.edgeFinset := by
            rw [heq]; exact Finset.mem_univ _
          exact hn13 (SimpleGraph.mem_edgeFinset.mp hmem)
      exact (Finset.card_lt_card hsub).trans_eq Finset.card_univ
    have hcard_eq : (by classical exact H.edgeFinset.card) = H.edgeFinset.card :=
      congrArg Finset.card (Finset.ext fun _ ↦ by simp)
    omega
  | succ m ih =>
    intro H M h2 hm
    classical
    by_cases hall : ∀ d : H.Dart, (M.facePerm ^ 3) d = d
    · exact ⟨H, M, le_rfl, h2, hall⟩
    · push Not at hall
      obtain ⟨d₀, h4⟩ := hall
      let d₁ := M.facePerm d₀
      let d₂ := (M.facePerm ^ 2) d₀
      let d₃ := (M.facePerm ^ 3) d₀
      have hstep : ∀ {a b : H.Dart}, M.SameFace a b → a.fst ≠ b.fst → ¬ H.Adj a.fst b.fst →
          ∃ (H' : SimpleGraph V) (M' : PlanarMap H'),
            H ≤ H' ∧ H'.IsVertexConnected 2 ∧ ∀ d : H'.Dart, (M'.facePerm ^ 3) d = d := by
        intro a b hface hne hnadj
        let H₁ := addEdgeGraph H a.fst b.fst
        let M₁ := M.addChord hface hne hnadj
        have hle : H ≤ H₁ := le_addEdgeGraph H a.fst b.fst
        have h2₁ : H₁.IsVertexConnected 2 := isVertexConnected_two_of_le h2 hle
        have hlt_card : H.edgeFinset.card < H₁.edgeFinset.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro e he
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            exact SimpleGraph.edgeSet_mono hle he
          · intro heq
            have hmem : s(a.fst, b.fst) ∈ H₁.edgeFinset :=
              SimpleGraph.mem_edgeFinset.mpr (addEdgeGraph_adj_of_ne H hne)
            rw [← heq] at hmem
            exact hnadj (SimpleGraph.mem_edgeFinset.mp hmem)
        have hcard_eq0 : (by classical exact H.edgeFinset.card) = H.edgeFinset.card :=
          congrArg Finset.card (Finset.ext fun _ ↦ by simp)
        have hcard_eq1 : (by classical exact H₁.edgeFinset.card) = H₁.edgeFinset.card :=
          congrArg Finset.card (Finset.ext fun _ ↦ by simp)
        have hm₁ : Fintype.card (Sym2 V) - (by classical exact H₁.edgeFinset.card) ≤ m := by
          have hle_u : H₁.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
          omega
        obtain ⟨H', M', hle', h2', htri'⟩ := ih H₁ M₁ h2₁ hm₁
        exact ⟨H', M', hle.trans hle', h2', htri'⟩
      by_cases h02 : H.Adj d₀.fst d₂.fst
      · have hn13 : ¬ H.Adj d₁.fst d₃.fst := M.not_adj_of_face_quad h2 h4 h02
        have hne13 : d₁.fst ≠ d₃.fst := by
          have := fst_ne_facePerm_sq_fst h2 M d₁
          simpa [d₁, d₃, pow_succ, pow_two, Equiv.Perm.mul_apply] using this
        have hface13 : M.SameFace d₁ d₃ :=
          ⟨2, by simp [d₁, d₃, pow_succ, Equiv.Perm.mul_apply]⟩
        exact hstep hface13 hne13 hn13
      · have hne02 : d₀.fst ≠ d₂.fst := fst_ne_facePerm_sq_fst h2 M d₀
        have hface02 : M.SameFace d₀ d₂ := ⟨2, rfl⟩
        exact hstep hface02 hne02 h02

/-- Every finite Wagner-planar graph on `|V| ≥ 3` vertices embeds as a spanning subgraph of a
`2`-vertex-connected graph admitting a triangulated combinatorial `PlanarMap`. -/
theorem exists_triangulated_planarMap {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hW : G.IsWagnerPlanar) :
    ∃ (H : SimpleGraph V) (M : PlanarMap H),
      G ≤ H ∧ H.IsVertexConnected 2 ∧ ∀ d : H.Dart, (M.facePerm ^ 3) d = d := by
  have hncard : 3 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨H₁, hGH₁, hW₁, h2₁⟩ := exists_twoConnected_isWagnerPlanar_sup hncard hW
  obtain ⟨H₂, hH₁₂, _, h2₂, ⟨M₂⟩⟩ :=
    exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2₁ hW₁
  obtain ⟨H', M', hH₂', h2', htri'⟩ :=
    exists_triangulated_planarMap_of_planarMap (Fintype.card (Sym2 V)) H₂ M₂ h2₂ (Nat.sub_le ..)
  exact ⟨H', M', hGH₁.trans (hH₁₂.trans hH₂'), h2', htri'⟩

end Triangulation

section PlanarMapToCombMap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Convert a combinatorial `PlanarMap H` on a finite simple graph into a `CombMap V H.Dart`
with identical vertex rotation, dart reversal, and face permutation. -/
noncomputable def planarMapToCombMap {H : SimpleGraph V} [Fintype H.Dart] [DecidableEq H.Dart]
    (M : PlanarMap H) : CombMap V H.Dart where
  α := H.dartSymmPerm
  α_invol := SimpleGraph.Dart.symm_symm
  α_ne := H.dartSymmPerm_ne_self
  σ := M.rot
  src := fun d ↦ d.fst
  src_σ := M.rot_fst
  σ_trans := fun d₁ d₂ h ↦ (M.sameCycle_of_fst_eq d₁ d₂ h).exists_nat_pow_eq

private lemma planarMapToCombMap_φ {H : SimpleGraph V} [Fintype H.Dart] [DecidableEq H.Dart]
    (M : PlanarMap H) :
    (planarMapToCombMap M).φ = M.facePerm := rfl

private lemma planarMapToCombMap_toSimpleGraph {H : SimpleGraph V} [Fintype H.Dart]
    [DecidableEq H.Dart] (M : PlanarMap H) :
    (planarMapToCombMap M).toSimpleGraph = H := by
  ext u v
  simp only [CombMap.toSimpleGraph_adj, ← CombMap.src_α, planarMapToCombMap, dartSymmPerm_apply,
    SimpleGraph.Dart.fst_symm]
  constructor
  · rintro ⟨_, d, rfl, rfl⟩; exact d.adj
  · intro huv; exact ⟨huv.ne, ⟨(u, v), huv⟩, rfl, rfl⟩

private lemma planarMapToCombMap_isSimple {H : SimpleGraph V} [Fintype H.Dart]
    [DecidableEq H.Dart] (M : PlanarMap H) :
    (planarMapToCombMap M).IsSimple := by
  rw [CombMap.isSimple_iff]
  exact ⟨fun d ↦ d.adj.ne, fun d₁ d₂ h1 h2 ↦ SimpleGraph.Dart.ext d₁ d₂ (Prod.ext h1 h2)⟩

private lemma planarMapToCombMap_isPlanar {H : SimpleGraph V} [Fintype H.Dart]
    [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H) :
    (planarMapToCombMap M).IsPlanar := by
  classical
  let MC := planarMapToCombMap M
  have hG : MC.toSimpleGraph = H := planarMapToCombMap_toSimpleGraph M
  have hnoiso : ∀ v : V, ∃ w : V, H.Adj v w := fun v ↦ by
    have hdeg : 2 ≤ H.degree v := h2.two_le_degree_of_two v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset v).card)
    exact ⟨w, (SimpleGraph.mem_neighborFinset H v w).mp hw⟩
  have hconn : H.Connected := connected_of_isVertexConnected_two h2
  have hconnM : MC.toSimpleGraph.Connected := by rw [hG]; exact hconn
  have hC1 : MC.numComps = 1 := MC.numComps_eq_one_of_connected hconnM
  have hIso0 : MC.numIsolated = 0 := MC.numIsolated_eq_zero_of_forall fun v ↦ by
    obtain ⟨w, hw⟩ := hnoiso v
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  have hV : TauCeti.orbitCount M.rot = Fintype.card V := M.orbitCount_rot_eq_card hnoiso
  have h2E : 2 * MC.numEdges = Fintype.card H.Dart := MC.two_mul_numEdges
  have hE_eq : TauCeti.orbitCount H.dartSymmPerm = MC.numEdges := by
    have hcard_edge : 2 * Fintype.card MC.Edge = Fintype.card H.Dart := by
      have hsum : Fintype.card H.Dart =
          ∑ e : MC.Edge, Fintype.card {d : H.Dart // MC.edgeOf d = e} := by
        rw [← Fintype.card_sigma]
        exact Fintype.card_congr (Equiv.sigmaFiberEquiv MC.edgeOf).symm
      simp_rw [MC.card_edge_fiber] at hsum
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
      omega
    have hbij : Quotient (Equiv.Perm.SameCycle.setoid H.dartSymmPerm) ≃ MC.Edge :=
      { toFun := Quotient.lift (fun d ↦ MC.edgeOf d) fun d₁ d₂ ⟨k, hk⟩ ↦ by
          apply Quotient.sound
          have hinv : ∀ n : ℕ, (H.dartSymmPerm ^ n) d₁ = d₁ ∨
              (H.dartSymmPerm ^ n) d₁ = d₁.symm := by
            intro n
            induction n with
            | zero => left; rfl
            | succ m ih =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              rcases ih with h | h
              · right; rw [h]; rfl
              · left; rw [h]; exact SimpleGraph.Dart.symm_symm d₁
          have hsym : H.dartSymmPerm⁻¹ = H.dartSymmPerm := by
            ext1 d; exact H.dartSymmPerm.injective (by simp [SimpleGraph.Dart.symm_symm])
          have hz : (H.dartSymmPerm ^ k) d₁ = d₁ ∨ (H.dartSymmPerm ^ k) d₁ = d₁.symm := by
            cases k with
            | ofNat n => simpa using hinv n
            | negSucc n =>
              rw [zpow_negSucc, ← inv_pow, hsym]
              exact hinv (n + 1)
          rw [hk] at hz
          rcases hz with h | h
          · exact Or.inl h.symm
          · exact Or.inr (show d₁ = d₂.symm by rw [h, SimpleGraph.Dart.symm_symm])
        invFun := Quotient.lift (fun d ↦ Quotient.mk _ d) fun d₁ d₂ h ↦ by
          apply Quotient.sound
          rcases h with rfl | h
          · exact .refl _ _
          · exact ⟨1, by change d₁.symm = d₂; rw [h]; exact SimpleGraph.Dart.symm_symm d₂⟩
        left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
        right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
    have hq : TauCeti.orbitCount H.dartSymmPerm = Fintype.card MC.Edge := by
      rw [TauCeti.orbitCount_def, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr hbij
    omega
  have hF_eq : MC.numFaces = TauCeti.orbitCount (H.dartSymmPerm * M.rot) := by
    have : Fintype MC.Face := Fintype.ofFinite (α := Quotient (Equiv.Perm.SameCycle.setoid MC.φ))
    rw [MC.numFaces_eq_card_face hIso0, TauCeti.orbitCount_mul_comm H.dartSymmPerm M.rot,
      TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.refl _)
  have heuler := M.euler_eq_two
  rw [Nat.card_eq_fintype_card] at heuler
  rw [CombMap.isPlanar_iff, CombMap.eulerChar_def, hC1, hF_eq]
  change (Fintype.card V : ℤ) - (MC.numEdges : ℤ) +
    (TauCeti.orbitCount (H.dartSymmPerm * M.rot) : ℤ) = 2 * (1 : ℕ)
  rw [← hE_eq]
  omega

end PlanarMapToCombMap

section TreeCycleVanishing

/-- In any finite acyclic simple graph with at least one edge, there is a vertex of degree `1`. -/
private lemma exists_degree_eq_one_of_isAcyclic {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) {u₀ v₀ : V} (huv₀ : F.Adj u₀ v₀) :
    ∃ v : V, F.degree v = 1 := by
  classical
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k ↦
    ∃ (a b : V) (p : F.Walk a b), p.IsPath ∧ p.length = k
  have hS1 : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, u₀, v₀,
      SimpleGraph.Walk.cons huv₀ .nil, ?_, rfl⟩
    · have := Fintype.card_pos_iff.mpr ⟨u₀⟩; omega
    · simp [SimpleGraph.Walk.isPath_def, huv₀.ne]
  let m := S.max' ⟨1, hS1⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨1, hS1⟩
  have hm_ge1 : 1 ≤ m := Finset.le_max' S 1 hS1
  obtain ⟨a, b, p, hp, hplen⟩ := (Finset.mem_filter.mp hm_mem).2
  cases hr : p.reverse with
  | nil =>
    have h0 : p.length = 0 := by
      have := congrArg SimpleGraph.Walk.length hr
      rw [SimpleGraph.Walk.length_reverse] at this
      exact this
    omega
  | @cons _ c _ hbc r =>
    have hprev_path : (SimpleGraph.Walk.cons hbc r).IsPath := by
      rw [← hr]; exact hp.reverse
    have hnd : (b :: r.support).Nodup := hprev_path.support_nodup
    have hb_not_r : b ∉ r.support := (List.nodup_cons.mp hnd).1
    have hr_path : r.IsPath := hprev_path.of_cons
    refine ⟨b, ?_⟩
    have hsub : F.neighborFinset b ⊆ {c} := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      rw [Finset.mem_singleton]
      by_contra hxc
      by_cases hx_r : x ∈ r.support
      · let q : F.Walk c x := r.takeUntil x hx_r
        have hq_path : q.IsPath := hr_path.takeUntil hx_r
        have hb_not_q : b ∉ q.support := fun hb ↦
          hb_not_r (SimpleGraph.Walk.support_takeUntil_subset_support r hx_r hb)
        have hcons_path : (SimpleGraph.Walk.cons hbc q).IsPath := hq_path.cons hb_not_q
        have hedge_not : s(x, b) ∉ (SimpleGraph.Walk.cons hbc q).edges := by
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
          rintro (heq | hmem)
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
            · exact hx.ne rfl
            · exact hxc h1
          · exact hb_not_q (SimpleGraph.Walk.snd_mem_support_of_mem_edges q hmem)
        have hcyc : (SimpleGraph.Walk.cons hx.symm (SimpleGraph.Walk.cons hbc q)).IsCycle :=
          (SimpleGraph.Walk.cons_isCycle_iff _ hx.symm).mpr ⟨hcons_path, hedge_not⟩
        exact hF _ hcyc
      · have hx_not : x ∉ (SimpleGraph.Walk.cons hbc r).support := by
          simp [SimpleGraph.Walk.support_cons, hx.ne', hx_r]
        let p' : F.Walk x a := SimpleGraph.Walk.cons hx.symm (SimpleGraph.Walk.cons hbc r)
        have hp'_path : p'.IsPath := hprev_path.cons hx_not
        have hp'_len : p'.length = m + 1 := by
          have hlen_r : (SimpleGraph.Walk.cons hbc r).length = m := by
            rw [← hr, SimpleGraph.Walk.length_reverse]; exact hplen
          simp [p', hlen_r]
        have hlt_card : m + 1 < Fintype.card V + 1 := by
          have hlen_le : p'.support.length ≤ Fintype.card V :=
            hp'_path.support_nodup.length_le_card
          rw [SimpleGraph.Walk.length_support, hp'_len] at hlen_le
          omega
        have hm1_mem : m + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_card, x, a, p', hp'_path, hp'_len⟩
        have hm1_le : m + 1 ≤ m := Finset.le_max' S (m + 1) hm1_mem
        omega
    have hge1 : 1 ≤ F.degree b := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨c, (SimpleGraph.mem_neighborFinset F b c).mpr hbc⟩
    have hle1 : F.degree b ≤ 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (by simp)
    omega

/-- Any $\mathbb{F}_2$-cycle in `ker M.boundaryMap` supported on an acyclic graph `T` is zero. -/
private lemma eq_zero_of_mem_ker_boundaryMap_of_support_tree {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (M : CombMap V D) (hS : M.IsSimple)
    {T : SimpleGraph V} (hT : T.IsAcyclic) {z : M.Edge → ZMod 2}
    (hz : z ∈ LinearMap.ker M.boundaryMap)
    (hsupp : ∀ d : D, z (M.edgeOf d) ≠ 0 → T.Adj (M.src d) (M.tgt d)) :
    z = 0 := by
  classical
  by_contra hne
  have hex : ∃ e : M.Edge, z e ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨e₀, he₀⟩ := hex
  obtain ⟨d₀, rfl⟩ := Quotient.exists_rep e₀
  let F : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ d : D, M.src d = u ∧ M.tgt d = v ∧ z (M.edgeOf d) ≠ 0
      symm := ⟨fun _ _ ⟨d, h1, h2, hz0⟩ ↦ ⟨M.α d, (M.src_α d).trans h2, (M.tgt_α d).trans h1,
        by rw [CombMap.edgeOf_α]; exact hz0⟩⟩
      loopless := ⟨fun _ ⟨d, h1, h2, _⟩ ↦ hS.1 d (h1.trans h2.symm)⟩ }
  have hFT : F ≤ T := fun _ _ ⟨d, h1, h2, hz0⟩ ↦ h1 ▸ h2 ▸ hsupp d hz0
  have hF_acyc : F.IsAcyclic := fun _ p hp ↦
    hT _ (hp.map (f := SimpleGraph.Hom.ofLE hFT) Function.injective_id)
  have hF_adj0 : F.Adj (M.src d₀) (M.tgt d₀) := ⟨d₀, rfl, rfl, he₀⟩
  obtain ⟨v, hv_deg⟩ := exists_degree_eq_one_of_isAcyclic hF_acyc hF_adj0
  have hker_v : M.boundaryMap z v = 0 := congrFun (LinearMap.mem_ker.mp hz) v
  rw [CombMap.boundaryMap_apply] at hker_v
  have hsum_eq : (∑ d ∈ Finset.univ.filter (fun d : D ↦ M.src d = v), z (M.edgeOf d)) =
      (F.degree v : ZMod 2) := by
    have hfilt : (∑ d ∈ Finset.univ.filter (fun d : D ↦ M.src d = v), z (M.edgeOf d)) =
        ((Finset.univ.filter fun d : D ↦ M.src d = v ∧ z (M.edgeOf d) ≠ 0).card : ZMod 2) := by
      have hterm : ∀ d : D, z (M.edgeOf d) = if z (M.edgeOf d) ≠ 0 then (1 : ZMod 2) else 0 := by
        intro d
        rcases zmod2_eq_zero_or_one (z (M.edgeOf d)) with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_boole, Finset.filter_filter]
    rw [hfilt, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    refine Finset.card_bij (fun d _ ↦ M.tgt d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact (SimpleGraph.mem_neighborFinset F v (M.tgt d)).mpr ⟨d, hd.1, rfl, hd.2⟩
    · intro d₁ hd₁ d₂ hd₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      exact hS.2 d₁ d₂ (hd₁.1.trans hd₂.1.symm) hEq
    · intro w hw
      obtain ⟨d, h1, h2, hz0⟩ := (SimpleGraph.mem_neighborFinset F v w).mp hw
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hz0⟩, h2⟩
  rw [hsum_eq, hv_deg] at hker_v
  exact absurd hker_v (by decide)

/-- If a set of faces `A` omits a reference face `F` and no non-tree dart crosses `A`, then
`A = ∅` by uniqueness of Jordan sides and tree-cycle vanishing. -/
private lemma face_set_empty_of_nontree_no_cross {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] [Nonempty D] (M : CombMap V D)
    (hconn : M.toSimpleGraph.Connected) (hP : M.IsPlanar) (hS : M.IsSimple)
    {T : SimpleGraph V} (hT : T.IsAcyclic) (F : M.Face) (A : Set M.Face) (hF : F ∉ A)
    (hnc : ∀ q : D, ¬ T.Adj (M.src q) (M.tgt q) → (M.faceOf q ∈ A ↔ M.faceOf (M.α q) ∈ A)) :
    A = ∅ := by
  classical
  have : Finite M.Face := Quotient.finite _
  have : Fintype M.Face := Fintype.ofFinite M.Face
  let zA : M.Edge → ZMod 2 := ∑ f ∈ Finset.univ.filter (fun f : M.Face ↦ f ∈ A), M.faceVec f
  have hzA_ker : zA ∈ LinearMap.ker M.boundaryMap :=
    Submodule.sum_mem _ fun f _ ↦ M.faceVec_mem_ker_boundaryMap f
  have hzA_eval : ∀ q : D, zA (M.edgeOf q) =
      (if M.faceOf q ∈ A then (1 : ZMod 2) else 0) +
        (if M.faceOf (M.α q) ∈ A then 1 else 0) := by
    intro q
    simp only [zA, Finset.sum_apply, M.faceVec_edgeOf, Finset.sum_add_distrib]
    congr 1
    · simp [Finset.sum_ite_eq]
    · simp [Finset.sum_ite_eq]
  have hzA_zero : zA = 0 := by
    refine eq_zero_of_mem_ker_boundaryMap_of_support_tree M hS hT hzA_ker fun q hq0 ↦ ?_
    by_contra hntq
    have hq1 := (zmod2_ne_zero_iff_eq_one _).mp hq0
    rw [hzA_eval q, zmod2_ite_add_eq_one_iff] at hq1
    have hsame := hnc q hntq
    tauto
  have hU0 := M.exists_jordanSide_of_mem_cycleSpace hconn hP F 0 (Submodule.zero_mem _)
  refine hU0.unique ⟨hF, fun q ↦ ?_⟩ ⟨Set.notMem_empty F, fun q ↦ ?_⟩
  · have h0 : zA (M.edgeOf q) = 0 := congrFun hzA_zero (M.edgeOf q)
    rw [hzA_eval q, zmod2_ite_add_eq_zero_iff] at h0
    simp only [Pi.zero_apply, zero_ne_one, iff_false]
    tauto
  · simp

/-- Uniqueness of symmetric-difference Jordan side when a cycle sum equals `z₁ + z₂` in `ZMod 2`. -/
private lemma jordanSide_eq_symmDiff {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] [Nonempty D] (M : CombMap V D)
    (hconn : M.toSimpleGraph.Connected) (hP : M.IsPlanar) (F : M.Face)
    {z z₁ z₂ : M.Edge → ZMod 2} (hz : z ∈ LinearMap.ker M.boundaryMap) (hzeq : z = z₁ + z₂)
    {S S₁ S₂ : Set M.Face} (hFS : F ∉ S) (hF1 : F ∉ S₁) (hF2 : F ∉ S₂)
    (hS : ∀ q : D, (M.faceOf q ∈ S ↔ M.faceOf (M.α q) ∉ S) ↔ z (M.edgeOf q) = 1)
    (hS1 : ∀ q : D, z₁ (M.edgeOf q) = 1 ↔ (M.faceOf q ∈ S₁ ↔ M.faceOf (M.α q) ∉ S₁))
    (hS2 : ∀ q : D, z₂ (M.edgeOf q) = 1 ↔ (M.faceOf q ∈ S₂ ↔ M.faceOf (M.α q) ∉ S₂)) :
    S = symmDiff S₁ S₂ := by
  have hU := M.exists_jordanSide_of_mem_cycleSpace hconn hP F z hz
  refine hU.unique ⟨hFS, hS⟩ ⟨by simp [Set.mem_symmDiff, hF1, hF2], fun q ↦ ?_⟩
  rw [hzeq, Pi.add_apply, mem_symmDiff_iff_xor, mem_symmDiff_iff_xor]
  exact crossing_xor_iff (hS1 q) (hS2 q)

end TreeCycleVanishing

section FundamentalCycleSeparator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lipton–Tarjan Fundamental Cycle Separator Lemma**: given a `2`-connected triangulated planar
map `(H, M)`, a spanning tree `T ≤ H` of radius `R`, and nonnegative integer vertex weights
`wt : V → ℕ`, there exists a vertex separator `S` of cardinality at most `2 * R + 1` partitioning
`V` into `A ⊔ S ⊔ B` with no edges between `A` and `B` and `3 * wt(A), 3 * wt(B) ≤ 2 * wt(V)`. -/
theorem exists_fundamental_cycle_separator {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (htri : ∀ d : H.Dart, (M.facePerm ^ 3) d = d)
    {T : SimpleGraph V} (hTle : T ≤ H) (hT : T.IsTree)
    (r : V) (R : ℕ) (hR : ∀ v : V, ∃ w : T.Walk r v, w.length ≤ R)
    (wt : V → ℕ) :
    ∃ (A S B : Finset V),
      Disjoint A S ∧ Disjoint A B ∧ Disjoint S B ∧
      A ∪ S ∪ B = Finset.univ ∧
      S.card ≤ 2 * R + 1 ∧
      3 * (∑ v ∈ A, wt v) ≤ 2 * (∑ v : V, wt v) ∧
      3 * (∑ v ∈ B, wt v) ≤ 2 * (∑ v : V, wt v) ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ H.Adj u v := by
  classical
  have : Fintype H.Dart := Fintype.ofFinite H.Dart
  let MC := planarMapToCombMap M
  have hG : MC.toSimpleGraph = H := planarMapToCombMap_toSimpleGraph M
  have hS : MC.IsSimple := planarMapToCombMap_isSimple M
  have hP : MC.IsPlanar := planarMapToCombMap_isPlanar h2 M
  have hconn : H.Connected := connected_of_isVertexConnected_two h2
  have hconnM : MC.toSimpleGraph.Connected := by rw [hG]; exact hconn
  have hnoiso : ∀ v : V, ∃ w : V, H.Adj v w := fun v ↦ by
    have hdeg : 2 ≤ H.degree v := h2.two_le_degree_of_two v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset v).card)
    exact ⟨w, (SimpleGraph.mem_neighborFinset H v w).mp hw⟩
  have hdart_ne : Nonempty H.Dart := by
    obtain ⟨w, hw⟩ := hnoiso r; exact ⟨⟨(r, w), hw⟩⟩
  have hF_fin : Finite MC.Face := Quotient.finite _
  have : Fintype MC.Face := Fintype.ofFinite MC.Face
  have hφ3 : ∀ d : H.Dart, (MC.φ ^ 3) d = d := htri
  have hface_eq_iff : ∀ d₁ d₂ : H.Dart, MC.faceOf d₁ = MC.faceOf d₂ ↔ MC.φ.SameCycle d₁ d₂ :=
    fun _ _ ↦ Quotient.eq
  have hface_ne_α : ∀ d : H.Dart, MC.faceOf (MC.α d) ≠ MC.faceOf d := by
    intro d hEq
    have hsc : M.SameFace d d.symm := ((hface_eq_iff _ _).mp hEq).symm
    have hsc1 : M.SameFace (M.facePerm d) d.symm := (M.sameFace_symm ⟨1, by simp⟩).trans hsc
    have hd1 : M.facePerm d = d.symm := M.eq_of_sameFace_of_fst_eq h2 hsc1 (M.facePerm_fst d)
    have hsq_fst : ((M.facePerm ^ 2) d).fst = d.fst := by
      have : (M.facePerm ^ 2) d = M.facePerm (M.facePerm d) := by rw [pow_two, Equiv.Perm.mul_apply]
      rw [this, M.facePerm_fst, hd1]; rfl
    exact fst_ne_facePerm_sq_fst h2 M d hsq_fst.symm
  -- Fundamental tree path and cycle for any non-tree dart
  let tPath : ∀ d : H.Dart, T.Walk d.snd d.fst := fun d ↦
    (hT.existsUnique_path d.snd d.fst).exists.choose
  have tPath_isPath : ∀ d : H.Dart, (tPath d).IsPath := fun d ↦
    (hT.existsUnique_path d.snd d.fst).exists.choose_spec
  have tPath_unique : ∀ (d : H.Dart) (q : T.Walk d.snd d.fst), q.IsPath → q = tPath d :=
    fun d q hq ↦ (hT.existsUnique_path d.snd d.fst).unique hq (tPath_isPath d)
  have tPath_len : ∀ d : H.Dart, (tPath d).length ≤ 2 * R := by
    intro d
    obtain ⟨w₁, hw₁⟩ := hR d.snd
    obtain ⟨w₂, hw₂⟩ := hR d.fst
    let w := (w₁.reverse.append w₂).bypass
    rw [← tPath_unique d w (SimpleGraph.Walk.bypass_isPath _)]
    calc w.length ≤ (w₁.reverse.append w₂).length := SimpleGraph.Walk.length_bypass_le_length _
      _ = w₁.length + w₂.length := by
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      _ ≤ 2 * R := by omega
  have tPath_rev : ∀ d : H.Dart, (tPath d).reverse = tPath d.symm := fun d ↦
    tPath_unique d.symm (tPath d).reverse (tPath_isPath d).reverse
  have hTleM : T ≤ MC.toSimpleGraph := hG.symm ▸ hTle
  have hadjM : ∀ d : H.Dart, MC.toSimpleGraph.Adj d.fst d.snd := fun d ↦ by
    rw [hG]; exact d.adj
  let fundCycle : ∀ d : H.Dart, MC.toSimpleGraph.Walk d.fst d.fst := fun d ↦
    SimpleGraph.Walk.cons (hadjM d) ((tPath d).map (SimpleGraph.Hom.ofLE hTleM))
  have fundCycle_edges : ∀ d : H.Dart,
      (fundCycle d).edges = s(d.fst, d.snd) :: (tPath d).edges := by
    intro d; simp only [fundCycle, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_map]; congr 1
    have hid : Sym2.map (SimpleGraph.Hom.ofLE hTleM) = id := by
      funext e; induction e using Sym2.ind with | _ a b => rfl
    rw [hid, List.map_id]
  have fundCycle_isCycle : ∀ d : H.Dart, ¬ T.Adj d.fst d.snd → (fundCycle d).IsCycle := by
    intro d hnt
    have hmap_path : ((tPath d).map (SimpleGraph.Hom.ofLE hTleM)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      simpa [SimpleGraph.Hom.ofLE] using (tPath_isPath d).support_nodup
    have hedge_not : s(d.fst, d.snd) ∉ ((tPath d).map (SimpleGraph.Hom.ofLE hTleM)).edges := by
      rw [SimpleGraph.Walk.edges_map]
      have hid : Sym2.map (SimpleGraph.Hom.ofLE hTleM) = id := by
        funext e; induction e using Sym2.ind with | _ a b => rfl
      rw [hid, List.map_id]
      intro hm; exact hnt (SimpleGraph.Walk.adj_of_mem_edges (tPath d) hm)
    exact (SimpleGraph.Walk.cons_isCycle_iff _ (hadjM d)).mpr ⟨hmap_path, hedge_not⟩
  have walkVec_fundCycle_nontree : ∀ (d : H.Dart) (_ : ¬ T.Adj d.fst d.snd) (q : H.Dart),
      ¬ T.Adj q.fst q.snd →
        MC.walkVec (fundCycle d) (MC.edgeOf q) = if MC.edgeOf q = MC.edgeOf d then 1 else 0 := by
    intro d hnt q hntq
    have hiff : MC.walkVec (fundCycle d) (MC.edgeOf q) = 1 ↔ MC.edgeOf q = MC.edgeOf d := by
      rw [MC.walkVec_eq_one_iff_of_isSimple hS (fundCycle d) (fundCycle_isCycle d hnt).isTrail q]
      change s(q.fst, q.snd) ∈ (fundCycle d).edges ↔ _
      rw [fundCycle_edges d, List.mem_cons]
      have hnot_t : s(q.fst, q.snd) ∉ (tPath d).edges := fun hm ↦
        hntq (SimpleGraph.Walk.adj_of_mem_edges (tPath d) hm)
      simp only [hnot_t, or_false]
      exact (MC.edgeEndpoints_injective_of_isSimple hS).eq_iff (a := MC.edgeOf q) (b := MC.edgeOf d)
    by_cases h : MC.edgeOf q = MC.edgeOf d
    · rw [ite_zmod2_pos h]; exact hiff.mpr h
    · rw [ite_zmod2_neg h]
      rcases zmod2_eq_zero_or_one (MC.walkVec (fundCycle d) (MC.edgeOf q)) with h0 | h1
      · exact h0
      · exact False.elim (h (hiff.mp h1))
  -- Cycle vertices and size bound
  let cycVerts : H.Dart → Finset V := fun d ↦ (tPath d).support.toFinset
  have cycVerts_card : ∀ d : H.Dart, (cycVerts d).card ≤ 2 * R + 1 := fun d ↦ by
    calc (tPath d).support.toFinset.card
        ≤ (tPath d).support.length := List.toFinset_card_le _
      _ = (tPath d).length + 1 := SimpleGraph.Walk.length_support _
      _ ≤ 2 * R + 1 := by have := tPath_len d; omega
  have cycVerts_symm : ∀ d : H.Dart, cycVerts d.symm = cycVerts d := fun d ↦ by
    have hsup : (tPath d.symm).support = (tPath d).support.reverse :=
      (congrArg SimpleGraph.Walk.support (tPath_rev d).symm).trans
        (SimpleGraph.Walk.support_reverse (tPath d))
    ext x
    simp only [cycVerts, hsup, List.mem_toFinset, List.mem_reverse]
  have fst_mem_cycVerts : ∀ d : H.Dart, d.fst ∈ cycVerts d := fun d ↦
    List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support (tPath d))
  have snd_mem_cycVerts : ∀ d : H.Dart, d.snd ∈ cycVerts d := fun d ↦
    List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support (tPath d))
  have mem_cycVerts_of_mem_edges : ∀ {d : H.Dart} {x y : V},
      s(x, y) ∈ (fundCycle d).edges → x ∈ cycVerts d := by
    intro d x y hmem
    rw [fundCycle_edges d, List.mem_cons] at hmem
    rcases hmem with hEq | hmt
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fst_mem_cycVerts d
      · exact snd_mem_cycVerts d
    · exact List.mem_toFinset.mpr (SimpleGraph.Walk.fst_mem_support_of_mem_edges (tPath d) hmt)
  -- Jordan interior faces for every non-tree dart
  let insideFaces : ∀ d : H.Dart, ¬ T.Adj d.fst d.snd → Set MC.Face := fun d hnt ↦
    (MC.jordan_cycle_partition hconnM hP hS (MC.faceOf (MC.α d)) (fundCycle d)
      (fundCycle_isCycle d hnt)).exists.choose
  have insideFaces_spec : ∀ (d : H.Dart) (hnt : ¬ T.Adj d.fst d.snd),
      MC.faceOf (MC.α d) ∉ insideFaces d hnt ∧
      ∀ q : H.Dart, (MC.faceOf q ∈ insideFaces d hnt ↔ MC.faceOf (MC.α q) ∉ insideFaces d hnt) ↔
        s(q.fst, q.snd) ∈ (fundCycle d).edges := fun d hnt ↦
    (MC.jordan_cycle_partition hconnM hP hS (MC.faceOf (MC.α d)) (fundCycle d)
      (fundCycle_isCycle d hnt)).exists.choose_spec
  have insideFaces_unique : ∀ (d : H.Dart) (hnt : ¬ T.Adj d.fst d.snd) (S' : Set MC.Face),
      MC.faceOf (MC.α d) ∉ S' →
      (∀ q : H.Dart, (MC.faceOf q ∈ S' ↔ MC.faceOf (MC.α q) ∉ S') ↔
        s(q.fst, q.snd) ∈ (fundCycle d).edges) →
      S' = insideFaces d hnt := fun d hnt S' hout hcross ↦
    (MC.jordan_cycle_partition hconnM hP hS (MC.faceOf (MC.α d)) (fundCycle d)
      (fundCycle_isCycle d hnt)).unique ⟨hout, hcross⟩ (insideFaces_spec d hnt)
  have walkVec_cross_iff : ∀ (d : H.Dart) (hnt : ¬ T.Adj d.fst d.snd) (q : H.Dart),
      MC.walkVec (fundCycle d) (MC.edgeOf q) = 1 ↔
        (MC.faceOf q ∈ insideFaces d hnt ↔ MC.faceOf (MC.α q) ∉ insideFaces d hnt) := by
    intro d hnt q
    rw [MC.walkVec_eq_one_iff_of_isSimple hS (fundCycle d) (fundCycle_isCycle d hnt).isTrail q]
    exact ((insideFaces_spec d hnt).2 q).symm
  have faceOf_mem_insideFaces : ∀ (d : H.Dart) (hnt : ¬ T.Adj d.fst d.snd),
      MC.faceOf d ∈ insideFaces d hnt := by
    intro d hnt
    have hsp := insideFaces_spec d hnt
    exact ((hsp.2 d).mpr (by rw [fundCycle_edges d]; simp)).mpr hsp.1
  have insideFaces_α : ∀ (d : H.Dart) (hnt : ¬ T.Adj d.fst d.snd),
      insideFaces d.symm (fun h ↦ hnt h.symm) = (insideFaces d hnt)ᶜ := by
    intro d hnt
    have hnt' : ¬ T.Adj d.symm.fst d.symm.snd := fun h ↦ hnt h.symm
    symm
    refine insideFaces_unique d.symm hnt' (insideFaces d hnt)ᶜ ?_ ?_
    · simp only [Set.mem_compl_iff, not_not]
      have hα : MC.α d.symm = d := SimpleGraph.Dart.symm_symm d
      rw [hα]; exact faceOf_mem_insideFaces d hnt
    · intro q
      have hedge_eq : s(q.fst, q.snd) ∈ (fundCycle d.symm).edges ↔
          s(q.fst, q.snd) ∈ (fundCycle d).edges := by
        have hed : (tPath d.symm).edges = (tPath d).edges.reverse :=
          (congrArg SimpleGraph.Walk.edges (tPath_rev d).symm).trans
            (SimpleGraph.Walk.edges_reverse (tPath d))
        rw [fundCycle_edges, fundCycle_edges, hed]
        change s(q.fst, q.snd) ∈ s(d.snd, d.fst) :: (tPath d).edges.reverse ↔
          s(q.fst, q.snd) ∈ s(d.fst, d.snd) :: (tPath d).edges
        simp only [List.mem_cons, List.mem_reverse, Sym2.eq_swap]
      rw [hedge_eq, ← (insideFaces_spec d hnt).2 q]
      simp only [Set.mem_compl_iff]; tauto
  -- Vertex separation induced by a non-tree dart
  let inVerts : ∀ d : H.Dart, ¬ T.Adj d.fst d.snd → Finset V := fun d hnt ↦
    Finset.univ.filter fun x ↦ x ∉ cycVerts d ∧ ∀ q : H.Dart, q.fst = x →
      MC.faceOf q ∈ insideFaces d hnt
  let outVerts : ∀ d : H.Dart, ¬ T.Adj d.fst d.snd → Finset V := fun d hnt ↦
    Finset.univ.filter fun x ↦ x ∉ cycVerts d ∧ ∀ q : H.Dart, q.fst = x →
      MC.faceOf q ∉ insideFaces d hnt
  have face_const_at_vert : ∀ (d : H.Dart) (hnt : ¬ T.Adj d.fst d.snd) {x : V}
      (_ : x ∉ cycVerts d) (q₁ q₂ : H.Dart), q₁.fst = x → q₂.fst = x →
        (MC.faceOf q₁ ∈ insideFaces d hnt ↔ MC.faceOf q₂ ∈ insideFaces d hnt) := by
    intro d hnt x hx q₁ q₂ h1 h2'
    obtain ⟨n, hn⟩ := MC.σ_trans q₁ q₂ (h1.trans h2'.symm)
    have hpow : ∀ k : ℕ, MC.faceOf q₁ ∈ insideFaces d hnt ↔
        MC.faceOf ((MC.σ ^ k) q₁) ∈ insideFaces d hnt := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        set qk := (MC.σ ^ k) q₁
        have hqk_fst : qk.fst = x := by
          change MC.src ((MC.σ ^ k) q₁) = x; rw [MC.src_σ_pow]; exact h1
        have hne_edge : s(qk.fst, qk.snd) ∉ (fundCycle d).edges := fun hm ↦
          hx (hqk_fst ▸ mem_cycVerts_of_mem_edges hm)
        have hstep1 : MC.faceOf qk ∈ insideFaces d hnt ↔
            MC.faceOf (MC.α qk) ∈ insideFaces d hnt := by
          have hcr := (insideFaces_spec d hnt).2 qk; tauto
        have hstep2 : MC.faceOf (MC.σ qk) = MC.faceOf (MC.α qk) := by
          rw [← MC.φ_α qk, MC.faceOf_φ]
        rw [hstep2, ← hstep1]; exact ih
    rw [← hn]
    exact hpow n
  have sep_props : ∀ (d : H.Dart) (hnt : ¬ T.Adj d.fst d.snd),
      Disjoint (inVerts d hnt) (cycVerts d) ∧
      Disjoint (inVerts d hnt) (outVerts d hnt) ∧
      Disjoint (cycVerts d) (outVerts d hnt) ∧
      inVerts d hnt ∪ cycVerts d ∪ outVerts d hnt = Finset.univ ∧
      ∀ u ∈ inVerts d hnt, ∀ v ∈ outVerts d hnt, ¬ H.Adj u v := by
    intro d hnt
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hx; exact (Finset.mem_filter.mp hx).2.1
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨w, hw⟩ := hnoiso x
      exact (Finset.mem_filter.mp hx2).2.2 ⟨(x, w), hw⟩ rfl
        ((Finset.mem_filter.mp hx1).2.2 ⟨(x, w), hw⟩ rfl)
    · rw [Finset.disjoint_left]; intro x hx hx2; exact (Finset.mem_filter.mp hx2).2.1 hx
    · ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, inVerts, outVerts, Finset.mem_filter,
        true_and]
      by_cases hx : x ∈ cycVerts d
      · left; right; exact hx
      · obtain ⟨w, hw⟩ := hnoiso x
        let q₀ : H.Dart := ⟨(x, w), hw⟩
        by_cases hmem : MC.faceOf q₀ ∈ insideFaces d hnt
        · left; left
          exact ⟨hx, fun q hq ↦ (face_const_at_vert d hnt hx q₀ q rfl hq).mp hmem⟩
        · right
          exact ⟨hx, fun q hq ↦ fun hm ↦ hmem ((face_const_at_vert d hnt hx q₀ q rfl hq).mpr hm)⟩
    · intro u hu v hv huv
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      let q : H.Dart := ⟨(u, v), huv⟩
      have hne_edge : s(q.fst, q.snd) ∉ (fundCycle d).edges := fun hm ↦
        hu'.1 (mem_cycVerts_of_mem_edges hm)
      have hcr := (insideFaces_spec d hnt).2 q
      exact hne_edge (hcr.mp ⟨fun _ ↦ hv'.2 q.symm rfl, fun _ ↦ hu'.2 q rfl⟩)
  have outVerts_eq_inVerts_symm : ∀ (d : H.Dart) (hnt : ¬ T.Adj d.fst d.snd),
      outVerts d hnt = inVerts d.symm (fun h ↦ hnt h.symm) := by
    intro d hnt
    ext x
    simp only [outVerts, inVerts, Finset.mem_filter, Finset.mem_univ, true_and, cycVerts_symm,
      insideFaces_α d hnt, Set.mem_compl_iff]
  let nonTreeDarts : Finset H.Dart := Finset.univ.filter fun d ↦ ¬ T.Adj d.fst d.snd
  have hnt_ne : nonTreeDarts.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hHT : H ≤ T := fun u v huv ↦ by
      by_contra hnt
      have hmem : (⟨(u, v), huv⟩ : H.Dart) ∈ nonTreeDarts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    have hH_acyc : H.IsAcyclic := fun _ p hp ↦
      hT.isAcyclic _ (hp.map (f := SimpleGraph.Hom.ofLE hHT) Function.injective_id)
    obtain ⟨w, hw⟩ := hnoiso r
    obtain ⟨v, hv1⟩ := exists_degree_eq_one_of_isAcyclic hH_acyc hw
    have hv2 := h2.two_le_degree_of_two v
    omega
  have mk_sep : ∀ (d : H.Dart) (hnt : ¬ T.Adj d.fst d.snd),
      3 * (∑ v ∈ inVerts d hnt, wt v) ≤ 2 * (∑ v : V, wt v) →
      3 * (∑ v ∈ outVerts d hnt, wt v) ≤ 2 * (∑ v : V, wt v) →
      ∃ (A S B : Finset V),
        Disjoint A S ∧ Disjoint A B ∧ Disjoint S B ∧
        A ∪ S ∪ B = Finset.univ ∧ S.card ≤ 2 * R + 1 ∧
        3 * (∑ v ∈ A, wt v) ≤ 2 * (∑ v : V, wt v) ∧
        3 * (∑ v ∈ B, wt v) ≤ 2 * (∑ v : V, wt v) ∧
        ∀ u ∈ A, ∀ v ∈ B, ¬ H.Adj u v := fun d hnt h1 h2' ↦ by
    obtain ⟨hds1, hds2, hds3, hun, hadj⟩ := sep_props d hnt
    exact ⟨inVerts d hnt, cycVerts d, outVerts d hnt, hds1, hds2, hds3, hun,
      cycVerts_card d, h1, h2', hadj⟩
  let W : ℕ := ∑ v : V, wt v
  let bad : Finset H.Dart := nonTreeDarts.filter fun d ↦
    ∃ hnt : ¬ T.Adj d.fst d.snd, 2 * W < 3 * ∑ v ∈ inVerts d hnt, wt v
  by_cases hbad : bad.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hbad
    obtain ⟨d, hd⟩ := hnt_ne
    have hnt : ¬ T.Adj d.fst d.snd := (Finset.mem_filter.mp hd).2
    have hnt' : ¬ T.Adj d.symm.fst d.symm.snd := fun h ↦ hnt h.symm
    have h1 : 3 * ∑ v ∈ inVerts d hnt, wt v ≤ 2 * W := by
      by_contra hlt
      have hm : d ∈ bad := Finset.mem_filter.mpr ⟨hd, hnt, by omega⟩
      rw [hbad] at hm; exact Finset.notMem_empty _ hm
    have h2' : 3 * ∑ v ∈ outVerts d hnt, wt v ≤ 2 * W := by
      rw [outVerts_eq_inVerts_symm d hnt]
      by_contra hlt
      have hm : d.symm ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt'⟩, hnt', by omega⟩
      rw [hbad] at hm; exact Finset.notMem_empty _ hm
    exact mk_sep d hnt h1 h2'
  let fCount : H.Dart → ℕ := fun d ↦
    if hnt : ¬ T.Adj d.fst d.snd then
      (Finset.univ.filter fun f : MC.Face ↦ f ∈ insideFaces d hnt).card
    else 0
  obtain ⟨d, hd_bad, hd_min⟩ := Finset.exists_min_image bad fCount hbad
  have hnt : ¬ T.Adj d.fst d.snd := (Finset.mem_filter.mp (Finset.mem_filter.mp hd_bad).1).2
  have hd_heavy : 2 * W < 3 * ∑ v ∈ inVerts d hnt, wt v :=
    (Finset.mem_filter.mp hd_bad).2.choose_spec
  let F : MC.Face := MC.faceOf d; let d₁ : H.Dart := MC.φ d; let d₂ : H.Dart := MC.φ d₁
  have hF_in : F ∈ insideFaces d hnt := faceOf_mem_insideFaces d hnt
  have hφ_d₂ : MC.φ d₂ = d := hφ3 d
  have hface_d₁ : MC.faceOf d₁ = F := MC.faceOf_φ d
  have hface_d₂ : MC.faceOf d₂ = F := (MC.faceOf_φ d₁).trans hface_d₁
  have hd1_fst : d₁.fst = d.snd := M.facePerm_fst d
  have hd2_fst : d₂.fst = d₁.snd := M.facePerm_fst d₁
  have hd2_snd : d₂.snd = d.fst := by
    have : (MC.φ d₂).fst = d₂.snd := M.facePerm_fst d₂
    rw [hφ_d₂] at this; exact this.symm
  have hface_mem_iff : ∀ q : H.Dart, MC.faceOf q = F ↔ q = d ∨ q = d₁ ∨ q = d₂ := by
    intro q
    constructor
    · intro hq
      obtain ⟨k, hk⟩ := ((hface_eq_iff q d).mp hq).symm
      have hφ3_eq : MC.φ ^ (3 : ℤ) = 1 := by
        ext1 x; simpa using hφ3 x
      have hpow_mod : ∀ m : ℤ, (MC.φ ^ m) d = (MC.φ ^ (m % 3)) d := by
        intro m
        have hdiv : m = 3 * (m / 3) + m % 3 := by omega
        conv_lhs => rw [hdiv, zpow_add, zpow_mul, hφ3_eq, one_zpow, one_mul]
      have hk' : q = (MC.φ ^ (k % 3)) d := hk.symm.trans (hpow_mod k)
      have hmod_ge : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
      have hmod_lt : k % 3 < 3 := Int.emod_lt_of_pos k (by decide)
      interval_cases (k % 3)
      · left; simpa using hk'
      · right; left; simpa [d₁] using hk'
      · right; right; simpa [d₂, d₁, pow_two, Equiv.Perm.mul_apply] using hk'
    · rintro (rfl | rfl | rfl)
      · rfl
      · exact hface_d₁
      · exact hface_d₂
  have hfaceVec_cross : ∀ q : H.Dart,
      MC.faceVec F (MC.edgeOf q) = 1 ↔ (MC.faceOf q = F ↔ MC.faceOf (MC.α q) ≠ F) := by
    intro q
    rw [MC.faceVec_edgeOf F q, zmod2_ite_add_eq_one_iff]
  have hfaceVec_F : ∀ q : H.Dart,
      MC.faceVec F (MC.edgeOf q) = 1 ↔
        MC.edgeOf q = MC.edgeOf d ∨ MC.edgeOf q = MC.edgeOf d₁ ∨ MC.edgeOf q = MC.edgeOf d₂ := by
    intro q
    rw [hfaceVec_cross q]
    have hiff_or : (MC.faceOf q = F ↔ MC.faceOf (MC.α q) ≠ F) ↔
        (MC.faceOf q = F ∨ MC.faceOf (MC.α q) = F) := by
      by_cases h1 : MC.faceOf q = F
      · simp only [h1, true_iff, true_or, iff_true]
        exact fun h ↦ hface_ne_α q (h.trans h1.symm)
      · simp [h1]
    rw [hiff_or, hface_mem_iff q, hface_mem_iff (MC.α q), CombMap.edgeOf_eq_iff,
      CombMap.edgeOf_eq_iff, CombMap.edgeOf_eq_iff]
    constructor
    · rintro ((rfl | rfl | rfl) | (h | h | h))
      · left; left; rfl
      · right; left; left; rfl
      · right; right; left; rfl
      · left; right; rw [← h, MC.α_invol]
      · right; left; right; rw [← h, MC.α_invol]
      · right; right; right; rw [← h, MC.α_invol]
    · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl))
      · left; left; rfl
      · right; left; exact MC.α_invol d
      · left; right; left; rfl
      · right; right; left; exact MC.α_invol d₁
      · left; right; right; rfl
      · right; right; right; exact MC.α_invol d₂
  have hne1d : MC.edgeOf d₁ ≠ MC.edgeOf d := by
    intro heq
    rcases MC.edgeOf_eq_iff.mp heq with h | h
    · exact d.adj.ne' ((congrArg (fun z : H.Dart ↦ z.fst) h).symm.trans hd1_fst).symm
    · exact hface_ne_α d ((congrArg MC.faceOf h).symm.trans hface_d₁)
  have hne2d : MC.edgeOf d₂ ≠ MC.edgeOf d := by
    intro heq
    rcases MC.edgeOf_eq_iff.mp heq with h | h
    · exact fst_ne_facePerm_sq_fst h2 M d (congrArg (fun z : H.Dart ↦ z.fst) h).symm
    · exact hface_ne_α d ((congrArg MC.faceOf h).symm.trans hface_d₂)
  have hne12 : MC.edgeOf d₁ ≠ MC.edgeOf d₂ := by
    intro heq
    rcases MC.edgeOf_eq_iff.mp heq with h | h
    · exact d₁.adj.ne ((congrArg (fun z : H.Dart ↦ z.fst) h).trans hd2_fst)
    · exact hface_ne_α d₂ (((congrArg MC.faceOf h).symm.trans hface_d₁).trans hface_d₂.symm)
  -- Helper: a face subset `S' = insideFaces d \ {F}` has crossing indicator `walkVec d + faceVec F`
  have hdiff_F_cross : ∀ q : H.Dart,
      (MC.faceOf q ∈ insideFaces d hnt \ {F} ↔ MC.faceOf (MC.α q) ∉ insideFaces d hnt \ {F}) ↔
        (MC.walkVec (fundCycle d) (MC.edgeOf q) + MC.faceVec F (MC.edgeOf q)) = 1 := by
    intro q
    have hmem_sdiff : ∀ f : MC.Face, f ∈ insideFaces d hnt \ {F} ↔
        (f ∈ insideFaces d hnt ↔ ¬ f = F) := by
      intro f
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hf : f = F
      · subst hf; simp [hF_in]
      · simp [hf]
    rw [hmem_sdiff, hmem_sdiff]
    exact crossing_xor_iff (walkVec_cross_iff d hnt q) (hfaceVec_cross q)
  -- Helper for Case 2 (one of d₁, d₂ is non-tree, the other is in T)
  have hcase2 : ∀ (e_nt e_t : H.Dart),
      MC.faceOf e_nt = F →
      (∀ q : H.Dart, MC.faceVec F (MC.edgeOf q) = 1 ↔
        MC.edgeOf q = MC.edgeOf d ∨ MC.edgeOf q = MC.edgeOf e_nt ∨ MC.edgeOf q = MC.edgeOf e_t) →
      MC.edgeOf e_nt ≠ MC.edgeOf d →
      ¬ T.Adj e_nt.fst e_nt.snd → T.Adj e_t.fst e_t.snd →
      ∃ (A S B : Finset V),
        Disjoint A S ∧ Disjoint A B ∧ Disjoint S B ∧
        A ∪ S ∪ B = Finset.univ ∧ S.card ≤ 2 * R + 1 ∧
        3 * (∑ v ∈ A, wt v) ≤ 2 * W ∧ 3 * (∑ v ∈ B, wt v) ≤ 2 * W ∧
        ∀ u ∈ A, ∀ v ∈ B, ¬ H.Adj u v := by
    intro e_nt e_t hF_nt hFV hne_d hnt_e ht_e
    let d' : H.Dart := e_nt.symm
    have hnt' : ¬ T.Adj d'.fst d'.snd := fun h ↦ hnt_e h.symm
    have hα_d' : MC.α d' = e_nt := SimpleGraph.Dart.symm_symm e_nt
    have hdiff_zero : MC.walkVec (fundCycle d) + MC.walkVec (fundCycle d') + MC.faceVec F = 0 := by
      refine eq_zero_of_mem_ker_boundaryMap_of_support_tree MC hS hT.isAcyclic ?_ ?_
      · exact Submodule.add_mem _ (Submodule.add_mem _
          (MC.walkVec_mem_ker_boundaryMap _) (MC.walkVec_mem_ker_boundaryMap _))
          (MC.faceVec_mem_ker_boundaryMap F)
      · intro q hq0
        by_contra hntq
        have hq1 := (zmod2_ne_zero_iff_eq_one _).mp hq0
        simp only [Pi.add_apply] at hq1
        have hed : MC.edgeOf d' = MC.edgeOf e_nt := MC.edgeOf_α e_nt
        have h1 := walkVec_fundCycle_nontree d hnt q hntq
        have h2' := walkVec_fundCycle_nontree d' hnt' q hntq
        rw [hed] at h2'
        have hne_t : MC.edgeOf q ≠ MC.edgeOf e_t := fun heq ↦ by
          have hep := congrArg MC.edgeEndpoints heq
          change s(q.fst, q.snd) = s(e_t.fst, e_t.snd) at hep
          rw [Sym2.eq_iff] at hep
          change ¬ T.Adj q.fst q.snd at hntq
          rcases hep with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hntq (by rw [h1, h2]; exact ht_e)
          · exact hntq (by rw [h1, h2]; exact ht_e.symm)
        have h3 : MC.faceVec F (MC.edgeOf q) =
            if MC.edgeOf q = MC.edgeOf d ∨ MC.edgeOf q = MC.edgeOf e_nt then 1 else 0 := by
          by_cases h : MC.edgeOf q = MC.edgeOf d ∨ MC.edgeOf q = MC.edgeOf e_nt
          · rw [ite_zmod2_pos h]; exact (hFV q).mpr (by tauto)
          · rw [ite_zmod2_neg h]
            rcases zmod2_eq_zero_or_one (MC.faceVec F (MC.edgeOf q)) with h0 | h1'
            · exact h0
            · have hm := (hFV q).mp h1'; tauto
        rw [h1, h2', h3] at hq1
        by_cases ha : MC.edgeOf q = MC.edgeOf d <;> by_cases hb : MC.edgeOf q = MC.edgeOf e_nt
        · exact hne_d (hb.symm.trans ha)
        · rw [ite_zmod2_pos ha, ite_zmod2_neg hb, ite_zmod2_pos (Or.inl ha)] at hq1
          exact absurd hq1 (by decide)
        · rw [ite_zmod2_neg ha, ite_zmod2_pos hb, ite_zmod2_pos (Or.inr hb)] at hq1
          exact absurd hq1 (by decide)
        · rw [ite_zmod2_neg ha, ite_zmod2_neg hb, ite_zmod2_neg (by tauto)] at hq1
          exact absurd hq1 (by decide)
    have hinside_d' : insideFaces d' hnt' = insideFaces d hnt \ {F} := by
      symm
      refine insideFaces_unique d' hnt' (insideFaces d hnt \ {F}) (by rw [hα_d', hF_nt]; simp) ?_
      intro q
      have hw_eq : MC.walkVec (fundCycle d') (MC.edgeOf q) =
          MC.walkVec (fundCycle d) (MC.edgeOf q) + MC.faceVec F (MC.edgeOf q) := by
        have h0 := congrFun hdiff_zero (MC.edgeOf q)
        simp only [Pi.add_apply, Pi.zero_apply] at h0
        have hadd : ∀ a b c : ZMod 2, a + b + c = 0 → b = a + c := fun a b c ↦ by
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide
        exact hadd _ _ _ h0
      have hw_d' := MC.walkVec_eq_one_iff_of_isSimple hS (fundCycle d')
        (fundCycle_isCycle d' hnt').isTrail q
      change _ ↔ s(MC.src q, MC.tgt q) ∈ (fundCycle d').edges
      rw [← hw_d', hw_eq]
      exact hdiff_F_cross q
    have hlt_fc : fCount d' < fCount d := by
      simp only [fCount, hnt', hnt, hinside_d']
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff] at hf ⊢
        exact hf.1
      · intro heq
        have hmem : F ∈ Finset.univ.filter (fun f : MC.Face ↦ f ∈ insideFaces d hnt) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_in⟩
        rw [← heq] at hmem; simp at hmem
    have h_in_le : 3 * ∑ v ∈ inVerts d' hnt', wt v ≤ 2 * W := by
      by_contra hlt
      have hb : d' ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt'⟩, hnt', by omega⟩
      have := hd_min d' hb; omega
    have hdisj_out : Disjoint (outVerts d' hnt') (inVerts d hnt) := by
      rw [Finset.disjoint_left]
      intro x hx_out hx_in
      have ho := (Finset.mem_filter.mp hx_out).2
      have hi := (Finset.mem_filter.mp hx_in).2
      obtain ⟨w, hw⟩ := hnoiso x
      let q : H.Dart := ⟨(x, w), hw⟩
      have hq_in : MC.faceOf q ∈ insideFaces d hnt := hi.2 q rfl
      have hq_out : MC.faceOf q ∉ insideFaces d' hnt' := ho.2 q rfl
      rw [hinside_d', Set.mem_sdiff, Set.mem_singleton_iff] at hq_out
      have hqF : MC.faceOf q = F := by tauto
      have hq_tri := (hface_mem_iff q).mp hqF
      have hnt_tri := (hface_mem_iff e_nt).mp hF_nt
      have hx_cyc : x ∈ cycVerts d ∨ x ∈ cycVerts d' := by
        rcases hq_tri with h | h | h
        · left
          have hqx : x = d.fst := congrArg (fun z : H.Dart ↦ z.fst) h
          rw [hqx]; exact fst_mem_cycVerts d
        · left
          have hqx : x = d.snd := (congrArg (fun z : H.Dart ↦ z.fst) h).trans hd1_fst
          rw [hqx]; exact snd_mem_cycVerts d
        · right
          rcases hnt_tri with hnt_e | hnt_e | hnt_e
          · exact False.elim (hne_d (congrArg MC.edgeOf hnt_e))
          · have h1 : x = d'.fst := by
              have hqx : x = d₂.fst := congrArg (fun z : H.Dart ↦ z.fst) h
              have he1 : d'.fst = d₁.snd := congrArg (fun z : H.Dart ↦ z.snd) hnt_e
              rw [hqx, hd2_fst, ← he1]
            rw [h1]; exact fst_mem_cycVerts d'
          · have h1 : x = d'.snd := by
              have hqx : x = d₂.fst := congrArg (fun z : H.Dart ↦ z.fst) h
              have he2 : d'.snd = d₂.fst := congrArg (fun z : H.Dart ↦ z.fst) hnt_e
              rw [hqx, ← he2]
            rw [h1]; exact snd_mem_cycVerts d'
      rcases hx_cyc with h | h
      · exact hi.1 h
      · exact ho.1 h
    have h_out_le : 3 * ∑ v ∈ outVerts d' hnt', wt v ≤ 2 * W := by
      have hsum_le : ∑ v ∈ outVerts d' hnt', wt v + ∑ v ∈ inVerts d hnt, wt v ≤ W := by
        rw [← Finset.sum_union hdisj_out]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      omega
    exact mk_sep d' hnt' h_in_le h_out_le
  -- Split on whether d₁ and d₂ are tree edges
  by_cases ht1 : T.Adj d₁.fst d₁.snd <;> by_cases ht2 : T.Adj d₂.fst d₂.snd
  · -- Case 1: both d₁, d₂ ∈ T → insideFaces d = {F} → inVerts d = ∅ → contradiction
    exfalso
    have hdiff_zero : MC.walkVec (fundCycle d) + MC.faceVec F = 0 := by
      refine eq_zero_of_mem_ker_boundaryMap_of_support_tree MC hS hT.isAcyclic ?_ ?_
      · exact Submodule.add_mem _ (MC.walkVec_mem_ker_boundaryMap _)
          (MC.faceVec_mem_ker_boundaryMap F)
      · intro q hq0
        by_contra hntq
        have hq1 := (zmod2_ne_zero_iff_eq_one _).mp hq0
        simp only [Pi.add_apply] at hq1
        have hne1 : MC.edgeOf q ≠ MC.edgeOf d₁ := fun heq ↦ by
          have hep := congrArg MC.edgeEndpoints heq
          change s(q.fst, q.snd) = s(d₁.fst, d₁.snd) at hep
          rw [Sym2.eq_iff] at hep
          change ¬ T.Adj q.fst q.snd at hntq
          rcases hep with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hntq (by rw [h1, h2]; exact ht1)
          · exact hntq (by rw [h1, h2]; exact ht1.symm)
        have hne2 : MC.edgeOf q ≠ MC.edgeOf d₂ := fun heq ↦ by
          have hep := congrArg MC.edgeEndpoints heq
          change s(q.fst, q.snd) = s(d₂.fst, d₂.snd) at hep
          rw [Sym2.eq_iff] at hep
          change ¬ T.Adj q.fst q.snd at hntq
          rcases hep with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hntq (by rw [h1, h2]; exact ht2)
          · exact hntq (by rw [h1, h2]; exact ht2.symm)
        rw [walkVec_fundCycle_nontree d hnt q hntq] at hq1
        by_cases hqd : MC.edgeOf q = MC.edgeOf d
        · have h2' := (hfaceVec_F q).mpr (Or.inl hqd)
          rw [ite_zmod2_pos hqd, h2'] at hq1; exact absurd hq1 (by decide)
        · have h2' : MC.faceVec F (MC.edgeOf q) = 0 := by
            rcases zmod2_eq_zero_or_one (MC.faceVec F (MC.edgeOf q)) with h0 | h1'
            · exact h0
            · have hm := (hfaceVec_F q).mp h1'; tauto
          rw [ite_zmod2_neg hqd, h2'] at hq1; exact absurd hq1 (by decide)
    have hinside_sing : insideFaces d hnt = {F} := by
      symm
      refine insideFaces_unique d hnt {F} (Set.notMem_singleton_iff.mpr (hface_ne_α d)) ?_
      intro q
      have hw_eq : MC.walkVec (fundCycle d) (MC.edgeOf q) = MC.faceVec F (MC.edgeOf q) := by
        have h0 := congrFun hdiff_zero (MC.edgeOf q)
        simp only [Pi.add_apply, Pi.zero_apply] at h0
        have hadd : ∀ a b : ZMod 2, a + b = 0 → a = b := fun a b ↦ by
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
        exact hadd _ _ h0
      have hw := MC.walkVec_eq_one_iff_of_isSimple hS (fundCycle d)
        (fundCycle_isCycle d hnt).isTrail q
      change _ ↔ s(MC.src q, MC.tgt q) ∈ (fundCycle d).edges
      rw [← hw, hw_eq]
      simpa only [Set.mem_singleton_iff] using (hfaceVec_cross q).symm
    have ht1' : T.Adj d.snd d₂.fst := hd1_fst ▸ hd2_fst ▸ ht1
    have ht2' : T.Adj d₂.fst d.fst := hd2_snd ▸ ht2
    have htp_eq : tPath d = SimpleGraph.Walk.cons ht1' (SimpleGraph.Walk.cons ht2' .nil) := by
      symm
      refine tPath_unique d _ ?_
      simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨ht1'.ne, d.adj.ne.symm⟩, ht2'.ne⟩
    have hin_empty : inVerts d hnt = ∅ := by
      ext x
      simp only [inVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hx hq_all
      obtain ⟨w, hw⟩ := hnoiso x
      have hqF : MC.faceOf (⟨(x, w), hw⟩ : H.Dart) = F := by
        have hm := hq_all ⟨(x, w), hw⟩ rfl
        rwa [hinside_sing, Set.mem_singleton_iff] at hm
      have hx_mem : x ∈ cycVerts d := by
        simp only [cycVerts, htp_eq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
        rcases (hface_mem_iff ⟨(x, w), hw⟩).mp hqF with h | h | h
        · right; right; exact congrArg (fun z : H.Dart ↦ z.fst) h
        · left; exact (congrArg (fun z : H.Dart ↦ z.fst) h).trans hd1_fst
        · right; left; exact congrArg (fun z : H.Dart ↦ z.fst) h
      exact hx hx_mem
    rw [hin_empty, Finset.sum_empty] at hd_heavy
    omega
  · -- Case 2a: d₁ ∈ T, d₂ ∉ T
    exact hcase2 d₂ d₁ hface_d₂ (fun q ↦ (hfaceVec_F q).trans (by tauto)) hne2d ht2 ht1
  · -- Case 2b: d₁ ∉ T, d₂ ∈ T
    exact hcase2 d₁ d₂ hface_d₁ hfaceVec_F hne1d ht1 ht2
  · -- Case 3: both d₁ ∉ T and d₂ ∉ T
    let d'₁ : H.Dart := d₁.symm
    let d'₂ : H.Dart := d₂.symm
    have hnt₁ : ¬ T.Adj d'₁.fst d'₁.snd := fun h ↦ ht1 h.symm
    have hnt₂ : ¬ T.Adj d'₂.fst d'₂.snd := fun h ↦ ht2 h.symm
    have hα₁ : MC.α d'₁ = d₁ := SimpleGraph.Dart.symm_symm d₁
    have hα₂ : MC.α d'₂ = d₂ := SimpleGraph.Dart.symm_symm d₂
    have hF1 : F ∉ insideFaces d'₁ hnt₁ := by
      have := (insideFaces_spec d'₁ hnt₁).1; rwa [hα₁, hface_d₁] at this
    have hF2 : F ∉ insideFaces d'₂ hnt₂ := by
      have := (insideFaces_spec d'₂ hnt₂).1; rwa [hα₂, hface_d₂] at this
    have hsum0 : MC.walkVec (fundCycle d) + MC.walkVec (fundCycle d'₁) +
        MC.walkVec (fundCycle d'₂) + MC.faceVec F = 0 := by
      refine eq_zero_of_mem_ker_boundaryMap_of_support_tree MC hS hT.isAcyclic ?_ ?_
      · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (MC.walkVec_mem_ker_boundaryMap _) (MC.walkVec_mem_ker_boundaryMap _))
          (MC.walkVec_mem_ker_boundaryMap _)) (MC.faceVec_mem_ker_boundaryMap F)
      · intro q hq0
        by_contra hntq
        have hq1 := (zmod2_ne_zero_iff_eq_one _).mp hq0
        simp only [Pi.add_apply] at hq1
        have hw0 := walkVec_fundCycle_nontree d hnt q hntq
        have hw1 := walkVec_fundCycle_nontree d'₁ hnt₁ q hntq
        have hw2 := walkVec_fundCycle_nontree d'₂ hnt₂ q hntq
        have hed1 : MC.edgeOf d'₁ = MC.edgeOf d₁ := MC.edgeOf_α d₁
        have hed2 : MC.edgeOf d'₂ = MC.edgeOf d₂ := MC.edgeOf_α d₂
        rw [hed1] at hw1; rw [hed2] at hw2
        have hwf : MC.faceVec F (MC.edgeOf q) =
            if MC.edgeOf q = MC.edgeOf d ∨ MC.edgeOf q = MC.edgeOf d₁ ∨
              MC.edgeOf q = MC.edgeOf d₂ then 1 else 0 := by
          by_cases h : MC.edgeOf q = MC.edgeOf d ∨ MC.edgeOf q = MC.edgeOf d₁ ∨
              MC.edgeOf q = MC.edgeOf d₂
          · rw [ite_zmod2_pos h]; exact (hfaceVec_F q).mpr h
          · rw [ite_zmod2_neg h]
            rcases zmod2_eq_zero_or_one (MC.faceVec F (MC.edgeOf q)) with h0 | h1'
            · exact h0
            · exact False.elim (h ((hfaceVec_F q).mp h1'))
        rw [hw0, hw1, hw2, hwf] at hq1
        by_cases ha : MC.edgeOf q = MC.edgeOf d <;>
          by_cases hb : MC.edgeOf q = MC.edgeOf d₁ <;>
          by_cases hc : MC.edgeOf q = MC.edgeOf d₂
        · exact hne1d (hb.symm.trans ha)
        · exact hne1d (hb.symm.trans ha)
        · exact hne2d (hc.symm.trans ha)
        · rw [ite_zmod2_pos ha, ite_zmod2_neg hb, ite_zmod2_neg hc, ite_zmod2_pos (Or.inl ha)]
            at hq1
          exact absurd hq1 (by decide)
        · exact hne12 (hb.symm.trans hc)
        · rw [ite_zmod2_neg ha, ite_zmod2_pos hb, ite_zmod2_neg hc,
            ite_zmod2_pos (Or.inr (Or.inl hb))] at hq1
          exact absurd hq1 (by decide)
        · rw [ite_zmod2_neg ha, ite_zmod2_neg hb, ite_zmod2_pos hc,
            ite_zmod2_pos (Or.inr (Or.inr hc))] at hq1
          exact absurd hq1 (by decide)
        · rw [ite_zmod2_neg ha, ite_zmod2_neg hb, ite_zmod2_neg hc, ite_zmod2_neg (by tauto)]
            at hq1
          exact absurd hq1 (by decide)
    have hsymm_eq : insideFaces d hnt \ {F} =
        symmDiff (insideFaces d'₁ hnt₁) (insideFaces d'₂ hnt₂) := by
      let z := MC.walkVec (fundCycle d) + MC.faceVec F
      have hz : z ∈ LinearMap.ker MC.boundaryMap :=
        Submodule.add_mem _ (MC.walkVec_mem_ker_boundaryMap _) (MC.faceVec_mem_ker_boundaryMap F)
      have hz_eq : z = MC.walkVec (fundCycle d'₁) + MC.walkVec (fundCycle d'₂) := by
        ext e
        have h0 := congrFun hsum0 e
        simp only [Pi.add_apply, Pi.zero_apply] at h0
        change MC.walkVec (fundCycle d) e + MC.faceVec F e =
          MC.walkVec (fundCycle d'₁) e + MC.walkVec (fundCycle d'₂) e
        have hadd : ∀ a b c k : ZMod 2, a + b + c + k = 0 → a + k = b + c := fun a b c k ↦ by
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one k with rfl | rfl <;> decide
        exact hadd _ _ _ _ h0
      exact jordanSide_eq_symmDiff MC hconnM hP F hz hz_eq (by simp) hF1 hF2
        hdiff_F_cross (walkVec_cross_iff d'₁ hnt₁) (walkVec_cross_iff d'₂ hnt₂)
    -- Prove A := insideFaces d'₁ ∩ insideFaces d'₂ = ∅ via face_set_empty_of_nontree_no_cross
    let A : Set MC.Face := insideFaces d'₁ hnt₁ ∩ insideFaces d'₂ hnt₂
    have hF_not_A : F ∉ A := fun h ↦ hF1 h.1
    have hmem_A_iff : ∀ f : MC.Face, f ∈ A ↔ f ∉ insideFaces d hnt ∧ f ∈ insideFaces d'₁ hnt₁ :=
      inter_iff_of_sdiff_eq_symmDiff hF1 hsymm_eq
    have hA_empty : A = ∅ := by
      refine face_set_empty_of_nontree_no_cross MC hconnM hP hS hT.isAcyclic F A hF_not_A
        fun q hntq ↦ ?_
      have hcross_d : (MC.faceOf q ∈ insideFaces d hnt ↔
          MC.faceOf (MC.α q) ∉ insideFaces d hnt) ↔ MC.edgeOf q = MC.edgeOf d := by
        rw [← walkVec_cross_iff d hnt q, walkVec_fundCycle_nontree d hnt q hntq]
        by_cases h : MC.edgeOf q = MC.edgeOf d
        · rw [ite_zmod2_pos h]; simp [h]
        · rw [ite_zmod2_neg h]; simp [h]
      have hcross_1 : (MC.faceOf q ∈ insideFaces d'₁ hnt₁ ↔
          MC.faceOf (MC.α q) ∉ insideFaces d'₁ hnt₁) ↔ MC.edgeOf q = MC.edgeOf d₁ := by
        have hed1 : MC.edgeOf d'₁ = MC.edgeOf d₁ := MC.edgeOf_α d₁
        rw [← walkVec_cross_iff d'₁ hnt₁ q, walkVec_fundCycle_nontree d'₁ hnt₁ q hntq, hed1]
        by_cases h : MC.edgeOf q = MC.edgeOf d₁
        · rw [ite_zmod2_pos h]; simp [h]
        · rw [ite_zmod2_neg h]; simp [h]
      by_cases hqd : MC.edgeOf q = MC.edgeOf d
      · have hnot1 : MC.edgeOf q ≠ MC.edgeOf d₁ := fun h ↦ hne1d (h.symm.trans hqd)
        have hsame1 := iff_of_iff_not_iff_false hcross_1 hnot1
        rcases MC.edgeOf_eq_iff.mp hqd with hEq | hEq
        · have h1 : MC.faceOf q = F := congrArg MC.faceOf hEq
          have h2' : MC.faceOf (MC.α q) ∉ insideFaces d'₁ hnt₁ := fun hm ↦ hF1 (h1 ▸ hsame1.mpr hm)
          exact ⟨fun hm ↦ absurd (h1 ▸ hm) hF_not_A, fun hm ↦ absurd hm.1 h2'⟩
        · have h1 : MC.faceOf (MC.α q) = F := by rw [hEq, MC.α_invol]
          have h2' : MC.faceOf q ∉ insideFaces d'₁ hnt₁ := fun hm ↦ hF1 (h1 ▸ hsame1.mp hm)
          exact ⟨fun hm ↦ absurd hm.1 h2', fun hm ↦ absurd (h1 ▸ hm) hF_not_A⟩
      · by_cases hq1' : MC.edgeOf q = MC.edgeOf d₁
        · have hsame_d := iff_of_iff_not_iff_false hcross_d hqd
          rcases MC.edgeOf_eq_iff.mp hq1' with hEq | hEq
          · have h1 : MC.faceOf q ∈ insideFaces d hnt := by
              rw [hEq, hface_d₁]; exact hF_in
            have h2' : MC.faceOf (MC.α q) ∈ insideFaces d hnt := hsame_d.mp h1
            exact ⟨fun hm ↦ absurd h1 ((hmem_A_iff _).mp hm).1,
              fun hm ↦ absurd h2' ((hmem_A_iff _).mp hm).1⟩
          · have h1 : MC.faceOf (MC.α q) = F := by rw [hEq, MC.α_invol]; exact hface_d₁
            have h2' : MC.faceOf q ∈ insideFaces d hnt := hsame_d.mpr (h1.symm ▸ hF_in)
            exact ⟨fun hm ↦ absurd h2' ((hmem_A_iff _).mp hm).1,
              fun hm ↦ absurd (h1 ▸ hm) hF_not_A⟩
        · have hsame_d := iff_of_iff_not_iff_false hcross_d hqd
          have hsame1 := iff_of_iff_not_iff_false hcross_1 hq1'
          rw [hmem_A_iff, hmem_A_iff]
          exact iff_not_and_of_iff hsame_d hsame1
    have hunion_faces : insideFaces d'₁ hnt₁ ∪ insideFaces d'₂ hnt₂ = insideFaces d hnt \ {F} :=
      union_eq_sdiff_of_symmDiff_of_inter_empty hsymm_eq hA_empty
    have hle1 : 3 * ∑ v ∈ inVerts d'₁ hnt₁, wt v ≤ 2 * W := by
      have hlt : fCount d'₁ < fCount d := by
        simp only [fCount, hnt₁, hnt]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          exact (hunion_faces ▸ Or.inl hf : f ∈ insideFaces d hnt \ {F}).1
        · intro heq
          have hmem : F ∈ Finset.univ.filter (fun f : MC.Face ↦ f ∈ insideFaces d hnt) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_in⟩
          rw [← heq] at hmem; exact hF1 (Finset.mem_filter.mp hmem).2
      by_contra hgt
      have hb : d'₁ ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt₁⟩, hnt₁, by omega⟩
      have := hd_min d'₁ hb; omega
    have hle2 : 3 * ∑ v ∈ inVerts d'₂ hnt₂, wt v ≤ 2 * W := by
      have hlt : fCount d'₂ < fCount d := by
        simp only [fCount, hnt₂, hnt]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          exact (hunion_faces ▸ Or.inr hf : f ∈ insideFaces d hnt \ {F}).1
        · intro heq
          have hmem : F ∈ Finset.univ.filter (fun f : MC.Face ↦ f ∈ insideFaces d hnt) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_in⟩
          rw [← heq] at hmem; exact hF2 (Finset.mem_filter.mp hmem).2
      by_contra hgt
      have hb : d'₂ ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt₂⟩, hnt₂, by omega⟩
      have := hd_min d'₂ hb; omega
    have h1s : d'₁.snd = d.snd := hd1_fst
    have h1f : d'₁.fst = d₂.fst := hd2_fst.symm
    have h1f' : d'₁.fst = d₁.snd := rfl
    have h2f : d'₂.fst = d.fst := hd2_snd
    have h2s : d'₂.snd = d₁.snd := hd2_fst
    have h2s' : d'₂.snd = d₂.fst := rfl
    have hcyc_sub2 : cycVerts d'₂ ⊆ cycVerts d ∪ cycVerts d'₁ := by
      intro x hx
      let p₂ : T.Walk d.snd d₂.fst := (tPath d'₁).copy h1s h1f
      let p₃ : T.Walk d.fst d₂.fst := (tPath d'₂).reverse.copy h2f h2s'
      have hp₃ : p₃.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; dsimp only [p₃]; rw [SimpleGraph.Walk.support_copy]
        exact (tPath_isPath d'₂).reverse.support_nodup
      have hx₃ : x ∈ p₃.support := by
        dsimp only [p₃]; rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse,
          List.mem_reverse]; exact List.mem_toFinset.mp hx
      have hor := tree_path_triangle_support hT (tPath d).reverse p₂ p₃ hp₃ x hx₃
      rw [Finset.mem_union]
      rcases hor with h | h
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
        exact Or.inl (List.mem_toFinset.mpr h)
      · dsimp only [p₂] at h; rw [SimpleGraph.Walk.support_copy] at h
        exact Or.inr (List.mem_toFinset.mpr h)
    have hcyc_sub1 : cycVerts d'₁ ⊆ cycVerts d ∪ cycVerts d'₂ := by
      intro x hx
      let p₂ : T.Walk d.fst d₁.snd := (tPath d'₂).reverse.copy h2f h2s
      let p₃ : T.Walk d.snd d₁.snd := (tPath d'₁).copy h1s h1f'
      have hp₃ : p₃.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; dsimp only [p₃]; rw [SimpleGraph.Walk.support_copy]
        exact (tPath_isPath d'₁).support_nodup
      have hx₃ : x ∈ p₃.support := by
        dsimp only [p₃]; rw [SimpleGraph.Walk.support_copy]; exact List.mem_toFinset.mp hx
      have hor := tree_path_triangle_support hT (tPath d) p₂ p₃ hp₃ x hx₃
      rw [Finset.mem_union]
      rcases hor with h | h
      · exact Or.inl (List.mem_toFinset.mpr h)
      · dsimp only [p₂] at h
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
        exact Or.inr (List.mem_toFinset.mpr h)
    have hout1_sub : outVerts d'₁ hnt₁ ⊆ (Finset.univ \ inVerts d hnt) ∪ inVerts d'₂ hnt₂ := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_sdiff]
      by_cases hxin : x ∈ inVerts d hnt
      · right
        have ho := (Finset.mem_filter.mp hx).2
        have hi := (Finset.mem_filter.mp hxin).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2c ↦ ?_, fun q hq ↦ ?_⟩
        · rcases Finset.mem_union.mp (hcyc_sub2 h2c) with h | h
          · exact hi.1 h
          · exact ho.1 h
        · have hqin : MC.faceOf q ∈ insideFaces d hnt := hi.2 q hq
          have hqout1 : MC.faceOf q ∉ insideFaces d'₁ hnt₁ := ho.2 q hq
          have hqneF : MC.faceOf q ≠ F := fun hqF ↦ by
            rcases (hface_mem_iff q).mp hqF with hEq | hEq | hEq
            · exact hi.1 (by rw [← hq, hEq]; exact fst_mem_cycVerts d)
            · exact hi.1 (by rw [← hq, hEq, hd1_fst]; exact snd_mem_cycVerts d)
            · exact ho.1 (by rw [← hq, hEq, hd2_fst]; exact fst_mem_cycVerts d'₁)
          have hm : MC.faceOf q ∈ insideFaces d hnt \ {F} := ⟨hqin, hqneF⟩
          rw [← hunion_faces] at hm
          rcases hm with h | h
          · exact False.elim (hqout1 h)
          · exact h
      · left; exact ⟨Finset.mem_univ _, hxin⟩
    have hout2_sub : outVerts d'₂ hnt₂ ⊆ (Finset.univ \ inVerts d hnt) ∪ inVerts d'₁ hnt₁ := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_sdiff]
      by_cases hxin : x ∈ inVerts d hnt
      · right
        have ho := (Finset.mem_filter.mp hx).2
        have hi := (Finset.mem_filter.mp hxin).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h1c ↦ ?_, fun q hq ↦ ?_⟩
        · rcases Finset.mem_union.mp (hcyc_sub1 h1c) with h | h
          · exact hi.1 h
          · exact ho.1 h
        · have hqin : MC.faceOf q ∈ insideFaces d hnt := hi.2 q hq
          have hqout2 : MC.faceOf q ∉ insideFaces d'₂ hnt₂ := ho.2 q hq
          have hqneF : MC.faceOf q ≠ F := fun hqF ↦ by
            rcases (hface_mem_iff q).mp hqF with hEq | hEq | hEq
            · exact hi.1 (by rw [← hq, hEq]; exact fst_mem_cycVerts d)
            · exact hi.1 (by rw [← hq, hEq, hd1_fst]; exact snd_mem_cycVerts d)
            · exact ho.1 (by rw [← hq, hEq]; exact snd_mem_cycVerts d'₂)
          have hm : MC.faceOf q ∈ insideFaces d hnt \ {F} := ⟨hqin, hqneF⟩
          rw [← hunion_faces] at hm
          rcases hm with h | h
          · exact h
          · exact False.elim (hqout2 h)
      · left; exact ⟨Finset.mem_univ _, hxin⟩
    by_cases hcmp : ∑ v ∈ inVerts d'₂ hnt₂, wt v ≤ ∑ v ∈ inVerts d'₁ hnt₁, wt v
    · have hout1_le : 3 * ∑ v ∈ outVerts d'₁ hnt₁, wt v ≤ 2 * W := by
        by_cases hbig : W ≤ 3 * ∑ v ∈ inVerts d'₁ hnt₁, wt v
        · have hdisj := (sep_props d'₁ hnt₁).2.1
          have hsum_le : ∑ v ∈ inVerts d'₁ hnt₁, wt v + ∑ v ∈ outVerts d'₁ hnt₁, wt v ≤ W := by
            rw [← Finset.sum_union hdisj]
            exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
          omega
        · have hsum_le : ∑ v ∈ outVerts d'₁ hnt₁, wt v ≤
              ∑ v ∈ Finset.univ \ inVerts d hnt, wt v + ∑ v ∈ inVerts d'₂ hnt₂, wt v := by
            have h1 := Finset.sum_le_sum_of_subset (f := wt) hout1_sub
            have h2 := Finset.sum_union_inter (s₁ := Finset.univ \ inVerts d hnt)
              (s₂ := inVerts d'₂ hnt₂) (f := wt)
            omega
          have hcompl : ∑ v ∈ Finset.univ \ inVerts d hnt, wt v +
              ∑ v ∈ inVerts d hnt, wt v = W := Finset.sum_sdiff (Finset.subset_univ _)
          omega
      exact mk_sep d'₁ hnt₁ hle1 hout1_le
    · have hout2_le : 3 * ∑ v ∈ outVerts d'₂ hnt₂, wt v ≤ 2 * W := by
        by_cases hbig : W ≤ 3 * ∑ v ∈ inVerts d'₂ hnt₂, wt v
        · have hdisj := (sep_props d'₂ hnt₂).2.1
          have hsum_le : ∑ v ∈ inVerts d'₂ hnt₂, wt v + ∑ v ∈ outVerts d'₂ hnt₂, wt v ≤ W := by
            rw [← Finset.sum_union hdisj]
            exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
          omega
        · have hsum_le : ∑ v ∈ outVerts d'₂ hnt₂, wt v ≤
              ∑ v ∈ Finset.univ \ inVerts d hnt, wt v + ∑ v ∈ inVerts d'₁ hnt₁, wt v := by
            have h1 := Finset.sum_le_sum_of_subset (f := wt) hout2_sub
            have h2 := Finset.sum_union_inter (s₁ := Finset.univ \ inVerts d hnt)
              (s₂ := inVerts d'₁ hnt₁) (f := wt)
            omega
          have hcompl : ∑ v ∈ Finset.univ \ inVerts d hnt, wt v +
              ∑ v ∈ inVerts d hnt, wt v = W := Finset.sum_sdiff (Finset.subset_univ _)
          omega
      exact mk_sep d'₂ hnt₂ hle2 hout2_le

end FundamentalCycleSeparator

end Papers.arxiv_2304_12303
