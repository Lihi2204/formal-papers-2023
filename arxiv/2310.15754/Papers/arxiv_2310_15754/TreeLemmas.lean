module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, "Linear MIM-width of the
   Square of Trees", arXiv:2310.15754, https://arxiv.org/abs/2310.15754. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15754.CutLemmas

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Order.Prod.Lex.Basic

/-!
# Tree Structural Lemmas for Linear MIM-width (Lemmas 1 and 2)

This module proves Lemmas 1 and 2 from Section 3 of Svein Høgemo,
*Linear MIM-width of the Square of Trees* (`arXiv:2310.15754`, `main.tex:93-101`),
unconditionally under standard Lean axioms:

- **Lemma 1 (`\label{pathlayout}`, Path Layout Lemma, Høgemo–Telle–Vågset 2019, Lemma 1,
  `main.tex:95-97`)**: `linearMimWidth_le_succ_of_path_components`.
- **Lemma 2 (`\label{kneighbors}`, Høgemo–Telle–Vågset 2019, Theorem 1, `main.tex:99-101`)**:
  - Backward direction for all `k : ℕ`: `linearMimWidth_ge_succ_of_exists_three_kNeighbors`.
  - Full equivalence for all `k ≥ 1`: `linearMimWidth_ge_succ_iff_exists_three_kNeighbors`.
  - Case-1 formalization-note counterexample at `k = 0` (`pathGraph 2`):
    `lemma2_counterexample_k_zero`.
-/

public section

namespace Papers.arxiv_2310_15754

open SimpleGraph

/-! ### 1. Lemma 1 (Path Layout Lemma, `main.tex:95-97`) -/

section Lemma1

variable {V : Type*}

/-- In an acyclic graph, any two vertices on a path `p` are adjacent iff they are consecutive on
`p`. -/
private lemma isAcyclic_adj_getVert_iff {G : SimpleGraph V} (hG : G.IsAcyclic)
    {s t : V} {p : G.Walk s t} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  constructor
  · intro hadj
    have hlt_imp : ∀ a b : ℕ, a < b → b ≤ p.length → G.Adj (p.getVert a) (p.getVert b) →
        a + 1 = b := by
      intro a b hab hb hadjab
      have hba : (p.drop a).getVert (b - a) = p.getVert b := by
        rw [Walk.drop_getVert, Nat.add_sub_of_le (le_of_lt hab)]
      let sub : G.Walk (p.getVert a) (p.getVert b) := ((p.drop a).take (b - a)).copy rfl hba
      have hsub_path : sub.IsPath :=
        (Walk.isPath_copy _ _ _).mpr ((hp.drop a).take (b - a))
      have hsub_len : sub.length = b - a := by
        simp only [sub, Walk.length_copy, Walk.take_length, Walk.drop_length]
        omega
      let edge : G.Walk (p.getVert a) (p.getVert b) := Walk.cons hadjab Walk.nil
      have hedge_path : edge.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hadjab.ne])
      have heq : sub = edge := Subtype.ext_iff.mp
        ((hG.subsingleton_path _ _).elim ⟨sub, hsub_path⟩ ⟨edge, hedge_path⟩)
      have hlen_eq : sub.length = edge.length := congrArg Walk.length heq
      rw [hsub_len] at hlen_eq
      simp only [edge, Walk.length_cons, Walk.length_nil] at hlen_eq
      omega
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (hlt_imp i j hij hj hadj)
    · exact (hadj.ne rfl).elim
    · exact Or.inr (hlt_imp j i hji hi hadj.symm)
  · rintro (rfl | rfl)
    · exact p.adj_getVert_succ (by omega)
    · exact (p.adj_getVert_succ (by omega)).symm

/-- Given two vertices `u, v ∈ p.support` of a walk `p` in `G`, there exists a path `q : G.Walk u v`
whose entire support is contained in `p.support`. -/
private lemma exists_subpath_of_mem_support {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
    {u v : V} (hu : u ∈ p.support) (hv : v ∈ p.support) :
    ∃ q : G.Walk u v, q.IsPath ∧ ∀ w ∈ q.support, w ∈ p.support := by
  classical
  let q := ((p.takeUntil u hu).reverse.append (p.takeUntil v hv)).toPath
  refine ⟨q.1, q.2, fun w hw ↦ ?_⟩
  have h1 := Walk.support_toPath_subset_support _ hw
  rw [Walk.support_append] at h1
  rcases List.mem_append.mp h1 with hL | hR
  · rw [Walk.support_reverse, List.mem_reverse] at hL
    exact Walk.support_takeUntil_subset_support p hu hL
  · exact Walk.support_takeUntil_subset_support p hv (List.mem_of_mem_tail hR)

/-- In an acyclic graph, a vertex outside a path `p` has at most one neighbor on `p`. -/
private lemma unique_path_neighbor {G : SimpleGraph V} (hG : G.IsAcyclic)
    {s t : V} {p : G.Walk s t} {v x₁ x₂ : V}
    (hv : v ∉ p.support) (hx₁ : x₁ ∈ p.support) (hx₂ : x₂ ∈ p.support)
    (h1 : G.Adj x₁ v) (h2 : G.Adj x₂ v) : x₁ = x₂ := by
  by_contra hne
  obtain ⟨q, hq, hqsub⟩ := exists_subpath_of_mem_support hx₁ hx₂
  have hvq : v ∉ q.support := fun h ↦ hv (hqsub v h)
  let r : G.Walk x₁ x₂ := Walk.cons h1 (Walk.cons h2.symm Walk.nil)
  have hr : r.IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h2.ne.symm])) ?_
    simp [h1.ne, hne]
  have heq : q = r := Subtype.ext_iff.mp ((hG.subsingleton_path x₁ x₂).elim ⟨q, hq⟩ ⟨r, hr⟩)
  exact hvq (by rw [heq]; simp [r])

/-- In an acyclic graph, no two vertices in the open neighborhood of a path `p` are adjacent. -/
private lemma not_adj_openNeighbor_of_path {G : SimpleGraph V} (hG : G.IsAcyclic)
    {s t : V} {p : G.Walk s t} {v₁ v₂ : V}
    (hv₁ : v₁ ∈ openNeighborSetOfSet G {w | w ∈ p.support})
    (hv₂ : v₂ ∈ openNeighborSetOfSet G {w | w ∈ p.support}) : ¬ G.Adj v₁ v₂ := by
  intro hadj
  obtain ⟨hv₁out, x₁, hx₁, h1⟩ := mem_openNeighborSetOfSet_iff.mp hv₁
  obtain ⟨hv₂out, x₂, hx₂, h2⟩ := mem_openNeighborSetOfSet_iff.mp hv₂
  obtain ⟨q, hq, hqsub⟩ := exists_subpath_of_mem_support hx₁ hx₂
  have hv₁q : v₁ ∉ q.support := fun h ↦ hv₁out (hqsub v₁ h)
  have hv₂q : v₂ ∉ q.support := fun h ↦ hv₂out (hqsub v₂ h)
  let q1 : G.Walk v₁ v₂ := Walk.cons h1.symm (q.concat h2)
  have hq_concat : (q.concat h2).IsPath := by
    rw [Walk.concat_eq_append]
    have hrev : (Walk.cons h2.symm q.reverse).IsPath :=
      Walk.IsPath.cons hq.reverse (by simpa [Walk.support_reverse] using hv₂q)
    simpa [Walk.reverse_cons] using hrev.reverse
  have hq1_path : q1.IsPath := by
    refine Walk.IsPath.cons hq_concat ?_
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hmem | rfl)
    · exact hv₁q hmem
    · exact hadj.ne rfl
  let e : G.Walk v₁ v₂ := Walk.cons hadj Walk.nil
  have he_path : e.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
  have heq : q1 = e :=
    Subtype.ext_iff.mp ((hG.subsingleton_path v₁ v₂).elim ⟨q1, hq1_path⟩ ⟨e, he_path⟩)
  have hlen := congrArg Walk.length heq
  simp [q1, e] at hlen

/-- Every connected component of `T \ N[P]` has a unique neighbor in `N(P)`. -/
private lemma existsUnique_anchor_of_component {T : SimpleGraph V} (hT : T.IsTree)
    {s t : V} {p : T.Walk s t}
    (C : (T.induce (closedNeighborSetOfSet T {w | w ∈ p.support})ᶜ).ConnectedComponent) :
    ∃! v : V, v ∈ openNeighborSetOfSet T {w | w ∈ p.support} ∧
      ∃ u ∈ C.supp, T.Adj v u.1 := by
  classical
  let Pset : Set V := {w | w ∈ p.support}
  let Rset : Set V := (closedNeighborSetOfSet T Pset)ᶜ
  have hex : ∃ v : V, v ∈ openNeighborSetOfSet T Pset ∧ ∃ u ∈ C.supp, T.Adj v u.1 := by
    obtain ⟨w₀, hw₀⟩ := C.nonempty_supp
    obtain ⟨q⟩ := hT.connected w₀.1 s
    have hstep : ∀ {a b : V} (r : T.Walk a b) (ha : a ∈ Rset)
        (haC : (⟨a, ha⟩ : Rset) ∈ C.supp) (hb : b ∉ Rset),
        ∃ v : V, v ∈ openNeighborSetOfSet T Pset ∧ ∃ u ∈ C.supp, T.Adj v u.1 := by
      intro a b r
      induction r with
      | nil => intro ha _ hb; exact (hb ha).elim
      | @cons a c b hac r' ih =>
        intro ha haC hb
        by_cases hc : c ∈ Rset
        · have hcC : (⟨c, hc⟩ : Rset) ∈ C.supp := by
            rw [ConnectedComponent.mem_supp_iff] at haC ⊢
            rw [← haC, ConnectedComponent.eq]
            exact SimpleGraph.Adj.reachable hac.symm
          exact ih hc hcC hb
        · have hcN : c ∈ closedNeighborSetOfSet T Pset := not_not.mp hc
          have hcNotP : c ∉ Pset := fun hcP ↦
            (notMem_closedNeighborSetOfSet_iff.mp ha).2 c hcP hac.symm
          exact ⟨c, mem_openNeighborSetOfSet_iff_sdiff.mpr ⟨hcN, hcNotP⟩, ⟨a, ha⟩, haC, hac.symm⟩
    exact hstep q w₀.2 hw₀
      (fun hsR ↦ hsR (subset_closedNeighborSetOfSet T Pset p.start_mem_support))
  obtain ⟨v₀, hv₀N, u₀, hu₀C, hv₀u₀⟩ := hex
  refine ⟨v₀, ⟨hv₀N, u₀, hu₀C, hv₀u₀⟩, ?_⟩
  rintro v₁ ⟨hv₁N, u₁, hu₁C, hv₁u₁⟩
  by_contra hne
  have hreachC : (T.induce Rset).Reachable u₁ u₀ := by
    rw [ConnectedComponent.mem_supp_iff] at hu₁C hu₀C
    exact ConnectedComponent.exact (hu₁C.trans hu₀C.symm)
  let qC := hreachC.some.toPath
  let qCT : T.Walk u₁.1 u₀.1 := qC.1.map (Embedding.induce (G := T) Rset).toHom
  have hqCT_path : qCT.IsPath := qC.2.map (Embedding.induce (G := T) Rset).injective
  have hqCT_sub : ∀ z ∈ qCT.support, z ∈ Rset := by
    intro z hz
    change z ∈ (qC.1.map (Embedding.induce (G := T) Rset).toHom).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz
    exact w.2
  have hv₁NotR : v₁ ∉ Rset := fun h ↦ h (mem_openNeighborSetOfSet_iff_sdiff.mp hv₁N).1
  have hv₀NotR : v₀ ∉ Rset := fun h ↦ h (mem_openNeighborSetOfSet_iff_sdiff.mp hv₀N).1
  have hqCT_c : (qCT.concat hv₀u₀.symm).IsPath := by
    rw [Walk.concat_eq_append]
    have hrev : (Walk.cons hv₀u₀ qCT.reverse).IsPath :=
      Walk.IsPath.cons hqCT_path.reverse
        (fun h ↦ hv₀NotR (hqCT_sub v₀ (by simpa [Walk.support_reverse] using h)))
    simpa [Walk.reverse_cons] using hrev.reverse
  let pathR : T.Walk v₁ v₀ := Walk.cons hv₁u₁ (qCT.concat hv₀u₀.symm)
  have hpathR : pathR.IsPath := by
    refine Walk.IsPath.cons hqCT_c ?_
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hmem | rfl)
    · exact hv₁NotR (hqCT_sub v₁ hmem)
    · exact hne rfl
  obtain ⟨hv₁out, x₁, hx₁, h1⟩ := mem_openNeighborSetOfSet_iff.mp hv₁N
  obtain ⟨hv₀out, x₀, hx₀, h0⟩ := mem_openNeighborSetOfSet_iff.mp hv₀N
  obtain ⟨qP, hqP, hqPsub⟩ := exists_subpath_of_mem_support hx₁ hx₀
  have hqP_c : (qP.concat h0).IsPath := by
    rw [Walk.concat_eq_append]
    have hrev : (Walk.cons h0.symm qP.reverse).IsPath :=
      Walk.IsPath.cons hqP.reverse
        (fun h ↦ hv₀out (hqPsub v₀ (by simpa [Walk.support_reverse] using h)))
    simpa [Walk.reverse_cons] using hrev.reverse
  let pathP : T.Walk v₁ v₀ := Walk.cons h1.symm (qP.concat h0)
  have hpathP : pathP.IsPath := by
    refine Walk.IsPath.cons hqP_c ?_
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hmem | rfl)
    · exact hv₁out (hqPsub v₁ hmem)
    · exact hne rfl
  have heq : pathR = pathP := Subtype.ext_iff.mp ((hT.isAcyclic.subsingleton_path v₁ v₀).elim
    ⟨pathR, hpathR⟩ ⟨pathP, hpathP⟩)
  have hu₁_in : u₁.1 ∈ pathP.support := by
    rw [← heq]
    simp [pathR]
  simp only [pathP, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hu₁_in
  rcases hu₁_in with h1eq | hmemP | h0eq
  · exact hv₁NotR (h1eq ▸ u₁.2)
  · exact u₁.2 (subset_closedNeighborSetOfSet T Pset (hqPsub u₁.1 hmemP))
  · exact hv₀NotR (h0eq ▸ u₁.2)

/-- Helper: splitting a `Finset` by a predicate partitions its cardinality. -/
private lemma card_filter_add_card_filter_not_eq {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter (fun x ↦ ¬ p x)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact h2 h1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

/-- **Lemma 1** (`\label{pathlayout}`, Path Layout Lemma, Høgemo–Telle–Vågset 2019, Lemma 1,
`main.tex:95-97`): if `T` is a finite tree and `p` is a path in `T` such that every connected
component of `T \ N[p]` has linear MIM-width at most `k`, then `linearMimWidth T ≤ k + 1`. -/
theorem linearMimWidth_le_succ_of_path_components [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {s t : V} {p : T.Walk s t} (hp : p.IsPath) {k : ℕ}
    (hcomp : ∀ C : (T.induce (closedNeighborSetOfSet T {v | v ∈ p.support})ᶜ).ConnectedComponent,
      linearMimWidth C.toSimpleGraph ≤ k) :
    linearMimWidth T ≤ k + 1 := by
  classical
  let Pset : Set V := {v | v ∈ p.support}
  let Nset : Set V := openNeighborSetOfSet T Pset
  let Rset : Set V := (closedNeighborSetOfSet T Pset)ᶜ
  let H : SimpleGraph Rset := T.induce Rset
  have hpIdx_ex : ∀ x : Pset, ∃ i : ℕ, p.getVert i = x.1 ∧ i ≤ p.length := fun x ↦
    Walk.mem_support_iff_exists_getVert.mp x.2
  let pIdx : Pset → ℕ := fun x ↦ (hpIdx_ex x).choose
  have hpIdx_eq : ∀ x : Pset, p.getVert (pIdx x) = x.1 := fun x ↦ (hpIdx_ex x).choose_spec.1
  have hpIdx_le : ∀ x : Pset, pIdx x ≤ p.length := fun x ↦ (hpIdx_ex x).choose_spec.2
  have hpIdx_inj : Function.Injective pIdx := fun x y h ↦
    Subtype.ext (by rw [← hpIdx_eq x, ← hpIdx_eq y, h])
  have hancN_ex : ∀ v : Nset, ∃ x : Pset, T.Adj x.1 v.1 := fun v ↦ by
    obtain ⟨-, x, hx, hadj⟩ := mem_openNeighborSetOfSet_iff.mp v.2
    exact ⟨⟨x, hx⟩, hadj⟩
  let ancN : Nset → Pset := fun v ↦ (hancN_ex v).choose
  have hancN_adj : ∀ v : Nset, T.Adj (ancN v).1 v.1 := fun v ↦ (hancN_ex v).choose_spec
  have hancN_uniq : ∀ (v : Nset) (x : Pset), T.Adj x.1 v.1 → x = ancN v := fun v x h ↦
    Subtype.ext (unique_path_neighbor hT.isAcyclic (mem_openNeighborSetOfSet_iff_sdiff.mp v.2).2
      x.2 (ancN v).2 h (hancN_adj v))
  let ancC : H.ConnectedComponent → Nset := fun C ↦
    ⟨(existsUnique_anchor_of_component hT C).choose,
      (existsUnique_anchor_of_component hT C).choose_spec.1.1⟩
  have hancC_uniq : ∀ (C : H.ConnectedComponent) (v : Nset) (u : Rset),
      u ∈ C.supp → T.Adj v.1 u.1 → v = ancC C := fun C v u hu hadj ↦
    Subtype.ext ((existsUnique_anchor_of_component hT C).choose_spec.2 v.1 ⟨v.2, u, hu, hadj⟩)
  let eN : Nset ≃ Fin (Nat.card Nset) := (nonempty_linearLayout Nset).some
  let numN : Nset → ℕ := fun v ↦ (eN v).val
  have hnumN_inj : Function.Injective numN := fun u v h ↦ eN.injective (Fin.ext h)
  let eC : H.ConnectedComponent ≃ Fin (Nat.card H.ConnectedComponent) :=
    (nonempty_linearLayout H.ConnectedComponent).some
  let numC : H.ConnectedComponent → ℕ := fun C ↦ (eC C).val
  have hnumC_inj : Function.Injective numC := fun C₁ C₂ h ↦ eC.injective (Fin.ext h)
  let M : ℕ := Nat.card H.ConnectedComponent
  have hnumC_lt : ∀ C : H.ConnectedComponent, numC C < M := fun C ↦ (eC C).isLt
  have hσC_ex : ∀ C : H.ConnectedComponent,
      ∃ τ : LinearLayout C.supp, layoutMimWidth C.toSimpleGraph τ ≤ k :=
    fun C ↦ linearMimWidth_le_iff.mp (hcomp C)
  let σC : ∀ C : H.ConnectedComponent, LinearLayout C.supp := fun C ↦ (hσC_ex C).choose
  have hσC_le : ∀ C : H.ConnectedComponent, layoutMimWidth C.toSimpleGraph (σC C) ≤ k :=
    fun C ↦ (hσC_ex C).choose_spec
  let rankR : Rset → ℕ := fun x ↦
    (σC (H.connectedComponentMk x) ⟨x, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩).val
  have hrankR_eq : ∀ (C : H.ConnectedComponent) (x : Rset) (hx : x ∈ C.supp),
      rankR x = (σC C ⟨x, hx⟩).val := by
    intro C x hx
    have hC : H.connectedComponentMk x = C := (ConnectedComponent.mem_supp_iff C x).mp hx
    subst hC
    rfl
  let mkKey : ℕ → ℕ → ℕ → ℕ → ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)) :=
    fun a b c d ↦ toLex (a, toLex (b, toLex (c, d)))
  have hnotPN_mem_R : ∀ {w : V}, w ∉ Pset → w ∉ Nset → w ∈ Rset :=
    fun hwP hwN hcl ↦ hwN (mem_openNeighborSetOfSet_iff_sdiff.mpr ⟨hcl, hwP⟩)
  let φ : V → ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)) := fun w ↦
    if hwP : w ∈ Pset then
      mkKey (pIdx ⟨w, hwP⟩) 0 0 0
    else if hwN : w ∈ Nset then
      mkKey (pIdx (ancN ⟨w, hwN⟩)) (numN ⟨w, hwN⟩ + 1) M 0
    else
      let x : Rset := ⟨w, hnotPN_mem_R hwP hwN⟩
      let C := H.connectedComponentMk x
      mkKey (pIdx (ancN (ancC C))) (numN (ancC C) + 1) (numC C) (rankR x)
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ heq
    by_cases h1P : w₁ ∈ Pset <;> by_cases h2P : w₂ ∈ Pset
    · simp only [φ, h1P, h2P, dite_true, mkKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at heq
      exact congrArg Subtype.val (hpIdx_inj heq.1)
    · by_cases h2N : w₂ ∈ Nset
      · simp only [φ, h1P, h2P, h2N, dite_true, dite_false, mkKey,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at heq
        omega
      · simp only [φ, h1P, h2P, h2N, dite_true, dite_false, mkKey,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at heq
        omega
    · by_cases h1N : w₁ ∈ Nset
      · simp only [φ, h1P, h2P, h1N, dite_true, dite_false, mkKey,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at heq
        omega
      · simp only [φ, h1P, h2P, h1N, dite_true, dite_false, mkKey,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at heq
        omega
    · by_cases h1N : w₁ ∈ Nset <;> by_cases h2N : w₂ ∈ Nset
      · simp only [φ, h1P, h2P, h1N, h2N, dite_true, dite_false, mkKey,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at heq
        have hnum : numN ⟨w₁, h1N⟩ = numN ⟨w₂, h2N⟩ := by omega
        exact congrArg Subtype.val (hnumN_inj hnum)
      · simp only [φ, h1P, h2P, h1N, h2N, dite_true, dite_false, mkKey,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at heq
        have hlt := hnumC_lt (H.connectedComponentMk ⟨w₂, hnotPN_mem_R h2P h2N⟩)
        omega
      · simp only [φ, h1P, h2P, h1N, h2N, dite_true, dite_false, mkKey,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at heq
        have hlt := hnumC_lt (H.connectedComponentMk ⟨w₁, hnotPN_mem_R h1P h1N⟩)
        omega
      · simp only [φ, h1P, h2P, h1N, h2N, dite_false, mkKey,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at heq
        let x₁ : Rset := ⟨w₁, hnotPN_mem_R h1P h1N⟩
        let x₂ : Rset := ⟨w₂, hnotPN_mem_R h2P h2N⟩
        have hCeq : H.connectedComponentMk x₁ = H.connectedComponentMk x₂ := hnumC_inj heq.2.2.1
        let C := H.connectedComponentMk x₁
        have hx₁C : x₁ ∈ C.supp := (ConnectedComponent.mem_supp_iff C x₁).mpr rfl
        have hx₂C : x₂ ∈ C.supp := (ConnectedComponent.mem_supp_iff C x₂).mpr hCeq.symm
        have hval_eq : (σC C ⟨x₁, hx₁C⟩).val = (σC C ⟨x₂, hx₂C⟩).val := by
          rw [← hrankR_eq C x₁ hx₁C, ← hrankR_eq C x₂ hx₂C]
          exact heq.2.2.2
        have hu_eq : (⟨x₁, hx₁C⟩ : C.supp) = ⟨x₂, hx₂C⟩ := (σC C).injective (Fin.ext hval_eq)
        exact congrArg (fun z : C.supp ↦ z.1.1) hu_eq
  obtain ⟨σ, hσ⟩ := exists_linearLayout_of_order φ hφ_inj
  rw [linearMimWidth_le_iff]
  refine ⟨σ, layoutMimWidth_le_iff.mpr fun cutIdx ↦ ?_⟩
  by_cases hcut0 : cutIdx = 0
  · subst hcut0; simp
  by_cases hcutHi : Nat.card V ≤ cutIdx
  · rw [prefixSet_eq_univ_of_le σ hcutHi, cutGraph_univ, mim_bot]; exact Nat.zero_le _
  have hcutLt : cutIdx < Nat.card V := Nat.lt_of_not_le hcutHi
  let wCut : V := σ.symm ⟨cutIdx, hcutLt⟩
  have hpref_iff : ∀ w : V, w ∈ prefixSet σ cutIdx ↔ φ w < φ wCut := fun w ↦ by
    have h0 : (σ wCut).val = cutIdx := by simp [wCut]
    rw [mem_prefixSet_iff, ← h0, hσ]
  let kCut := φ wCut
  let iStar : ℕ := (ofLex kCut).1
  let bStar : ℕ := (ofLex (ofLex kCut).2).1
  let cStar : ℕ := (ofLex (ofLex (ofLex kCut).2).2).1
  let dStar : ℕ := (ofLex (ofLex (ofLex kCut).2).2).2
  have hkCut_eq : kCut = mkKey iStar bStar cStar dStar := rfl
  have hmkKey_lt : ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂,
      mkKey a₁ b₁ c₁ d₁ < mkKey a₂ b₂ c₂ d₂ ↔
        a₁ < a₂ ∨ (a₁ = a₂ ∧ (b₁ < b₂ ∨ (b₁ = b₂ ∧ (c₁ < c₂ ∨ (c₁ = c₂ ∧ d₁ < d₂))))) := by
    intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
    simp only [mkKey, Prod.Lex.lt_iff, ofLex_toLex]
  have hmkKey_le : ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂,
      mkKey a₁ b₁ c₁ d₁ ≤ mkKey a₂ b₂ c₂ d₂ ↔
        a₁ < a₂ ∨ (a₁ = a₂ ∧ (b₁ < b₂ ∨ (b₁ = b₂ ∧ (c₁ < c₂ ∨ (c₁ = c₂ ∧ d₁ ≤ d₂))))) := by
    intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
    simp only [mkKey, Prod.Lex.le_iff, ofLex_toLex]
  by_contra hgt
  push Not at hgt
  have hge : k + 2 ≤ mim (cutGraph T (prefixSet σ cutIdx)) := by omega
  obtain ⟨a, b, hab, hsep⟩ := le_mim_cutGraph_iff.mp hge
  let isInt : Fin (k + 2) → Prop := fun idx ↦ a idx ∈ Rset ∧ b idx ∈ Rset
  by_cases hb0 : bStar = 0
  · have hcd0 : cStar = 0 ∧ dStar = 0 := by
      by_cases hwP : wCut ∈ Pset
      · have hkw : kCut = mkKey (pIdx ⟨wCut, hwP⟩) 0 0 0 := by simp [kCut, φ, hwP]
        exact ⟨by change (ofLex (ofLex (ofLex kCut).2).2).1 = 0; rw [hkw]; rfl,
          by change (ofLex (ofLex (ofLex kCut).2).2).2 = 0; rw [hkw]; rfl⟩
      · by_cases hwN : wCut ∈ Nset
        · have hkw : kCut = mkKey (pIdx (ancN ⟨wCut, hwN⟩)) (numN ⟨wCut, hwN⟩ + 1) M 0 := by
            simp [kCut, φ, hwP, hwN]
          have hb1 : bStar = numN ⟨wCut, hwN⟩ + 1 := by
            change (ofLex (ofLex kCut).2).1 = _; rw [hkw]; rfl
          omega
        · let xCut : Rset := ⟨wCut, hnotPN_mem_R hwP hwN⟩
          let CCut := H.connectedComponentMk xCut
          have hkw : kCut = mkKey (pIdx (ancN (ancC CCut))) (numN (ancC CCut) + 1)
              (numC CCut) (rankR xCut) := by
            simp [kCut, φ, hwP, hwN, xCut, CCut]
          have hb1 : bStar = numN (ancC CCut) + 1 := by
            change (ofLex (ofLex kCut).2).1 = _; rw [hkw]; rfl
          omega
    have hpair_eq : ∀ idx : Fin (k + 2),
        ∃ hbP : b idx ∈ Pset, pIdx ⟨b idx, hbP⟩ = iStar := by
      intro idx
      have haLt : φ (a idx) < kCut := (hpref_iff (a idx)).mp (hab idx).1
      have hbGe : kCut ≤ φ (b idx) := not_lt.mp (fun h ↦ (hab idx).2.1 ((hpref_iff (b idx)).mpr h))
      have hadj := (hab idx).2.2
      by_cases haP : a idx ∈ Pset
      · by_cases hbP : b idx ∈ Pset
        · rw [hkCut_eq, hb0, hcd0.1, hcd0.2] at haLt hbGe
          simp only [φ, haP, hbP, dite_true] at haLt hbGe
          rw [hmkKey_lt] at haLt
          rw [hmkKey_le] at hbGe
          have hia : pIdx ⟨a idx, haP⟩ < iStar := by omega
          have hib : iStar ≤ pIdx ⟨b idx, hbP⟩ := by omega
          have hadj_idx := (isAcyclic_adj_getVert_iff hT.isAcyclic hp (hpIdx_le ⟨a idx, haP⟩)
            (hpIdx_le ⟨b idx, hbP⟩)).mp (by rwa [hpIdx_eq, hpIdx_eq])
          exact ⟨hbP, by omega⟩
        · by_cases hbN : b idx ∈ Nset
          · have hanc : ⟨a idx, haP⟩ = ancN ⟨b idx, hbN⟩ :=
              hancN_uniq ⟨b idx, hbN⟩ ⟨a idx, haP⟩ hadj
            rw [hkCut_eq, hb0, hcd0.1, hcd0.2] at haLt hbGe
            simp only [φ, haP, hbP, hbN, dite_true, dite_false] at haLt hbGe
            rw [← hanc] at hbGe
            rw [hmkKey_lt] at haLt
            rw [hmkKey_le] at hbGe
            omega
          · exact (hnotPN_mem_R hbP hbN
              (mem_closedNeighborSetOfSet_iff.mpr (Or.inr ⟨a idx, haP, hadj⟩))).elim
      · by_cases haN : a idx ∈ Nset
        · by_cases hbP : b idx ∈ Pset
          · have hanc : ⟨b idx, hbP⟩ = ancN ⟨a idx, haN⟩ :=
              hancN_uniq ⟨a idx, haN⟩ ⟨b idx, hbP⟩ hadj.symm
            rw [hkCut_eq, hb0, hcd0.1, hcd0.2] at haLt hbGe
            simp only [φ, haP, haN, hbP, dite_true, dite_false] at haLt hbGe
            rw [← hanc] at haLt
            rw [hmkKey_lt] at haLt
            rw [hmkKey_le] at hbGe
            omega
          · by_cases hbN : b idx ∈ Nset
            · exact (not_adj_openNeighbor_of_path hT.isAcyclic haN hbN hadj).elim
            · have hbR : b idx ∈ Rset := hnotPN_mem_R hbP hbN
              let C := H.connectedComponentMk ⟨b idx, hbR⟩
              have hanc : ⟨a idx, haN⟩ = ancC C :=
                hancC_uniq C ⟨a idx, haN⟩ ⟨b idx, hbR⟩
                  ((ConnectedComponent.mem_supp_iff C _).mpr rfl) hadj
              rw [hkCut_eq, hb0, hcd0.1, hcd0.2] at haLt hbGe
              simp only [φ, haP, haN, hbP, hbN, dite_true, dite_false] at haLt hbGe
              rw [← hanc] at hbGe
              rw [hmkKey_lt] at haLt
              rw [hmkKey_le] at hbGe
              omega
        · have haR : a idx ∈ Rset := hnotPN_mem_R haP haN
          by_cases hbP : b idx ∈ Pset
          · exact (haR (mem_closedNeighborSetOfSet_iff.mpr (Or.inr ⟨b idx, hbP, hadj.symm⟩))).elim
          · by_cases hbN : b idx ∈ Nset
            · let C := H.connectedComponentMk ⟨a idx, haR⟩
              have hanc : ⟨b idx, hbN⟩ = ancC C :=
                hancC_uniq C ⟨b idx, hbN⟩ ⟨a idx, haR⟩
                  ((ConnectedComponent.mem_supp_iff C _).mpr rfl) hadj.symm
              rw [hkCut_eq, hb0, hcd0.1, hcd0.2] at haLt hbGe
              simp only [φ, haP, haN, hbP, hbN, dite_true, dite_false] at haLt hbGe
              rw [← hanc] at haLt
              rw [hmkKey_lt] at haLt
              rw [hmkKey_le] at hbGe
              omega
            · have hbR : b idx ∈ Rset := hnotPN_mem_R hbP hbN
              have hCeq : H.connectedComponentMk ⟨a idx, haR⟩ =
                  H.connectedComponentMk ⟨b idx, hbR⟩ :=
                ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj)
              rw [hkCut_eq, hb0, hcd0.1, hcd0.2] at haLt hbGe
              simp only [φ, haP, haN, hbP, hbN, dite_false] at haLt hbGe
              rw [hCeq] at haLt
              rw [hmkKey_lt] at haLt
              rw [hmkKey_le] at hbGe
              omega
    obtain ⟨hbP0, h0⟩ := hpair_eq ⟨0, by omega⟩
    obtain ⟨hbP1, h1⟩ := hpair_eq ⟨1, by omega⟩
    have hbEq : b ⟨0, by omega⟩ = b ⟨1, by omega⟩ :=
      congrArg Subtype.val (hpIdx_inj (h0.trans h1.symm))
    exact (hsep ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne Nat.zero_ne_one)).2.1 hbEq
  · have hbPos : 0 < bStar := Nat.pos_of_ne_zero hb0
    let Iint : Finset (Fin (k + 2)) := Finset.univ.filter (fun idx ↦ isInt idx)
    let Iext : Finset (Fin (k + 2)) := Finset.univ.filter (fun idx ↦ ¬ isInt idx)
    have hIint_le : Iint.card ≤ k := by
      by_cases hempty : Iint.Nonempty
      · obtain ⟨idx0, hidx0⟩ := hempty
        have h0R : a idx0 ∈ Rset ∧ b idx0 ∈ Rset := (Finset.mem_filter.mp hidx0).2
        let Cstar := H.connectedComponentMk ⟨a idx0, h0R.1⟩
        have hC0 : numC Cstar = cStar := by
          have ha0Lt : φ (a idx0) < kCut := (hpref_iff (a idx0)).mp (hab idx0).1
          have hb0Ge : kCut ≤ φ (b idx0) :=
            not_lt.mp (fun h ↦ (hab idx0).2.1 ((hpref_iff (b idx0)).mpr h))
          have ha0P : a idx0 ∉ Pset := fun h ↦ h0R.1 (subset_closedNeighborSetOfSet T Pset h)
          have ha0N : a idx0 ∉ Nset := fun h ↦ h0R.1 (mem_openNeighborSetOfSet_iff_sdiff.mp h).1
          have hb0P : b idx0 ∉ Pset := fun h ↦ h0R.2 (subset_closedNeighborSetOfSet T Pset h)
          have hb0N : b idx0 ∉ Nset := fun h ↦ h0R.2 (mem_openNeighborSetOfSet_iff_sdiff.mp h).1
          have hCeq0 : H.connectedComponentMk ⟨a idx0, h0R.1⟩ =
              H.connectedComponentMk ⟨b idx0, h0R.2⟩ :=
            ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (hab idx0).2.2)
          rw [hkCut_eq] at ha0Lt hb0Ge
          simp only [φ, ha0P, ha0N, hb0P, hb0N, dite_false] at ha0Lt hb0Ge
          rw [← hCeq0] at hb0Ge
          rw [hmkKey_lt] at ha0Lt
          rw [hmkKey_le] at hb0Ge
          dsimp only [Cstar]
          omega
        have hInt_char : ∀ idx ∈ Iint, ∃ (ua ub : Cstar.supp),
            ua.1.1 = a idx ∧ ub.1.1 = b idx ∧
            ua ∈ prefixSet (σC Cstar) dStar ∧ ub ∉ prefixSet (σC Cstar) dStar ∧
            Cstar.toSimpleGraph.Adj ua ub := by
          intro idx hidx
          have hR : a idx ∈ Rset ∧ b idx ∈ Rset := (Finset.mem_filter.mp hidx).2
          have haLt : φ (a idx) < kCut := (hpref_iff (a idx)).mp (hab idx).1
          have hbGe : kCut ≤ φ (b idx) :=
            not_lt.mp (fun h ↦ (hab idx).2.1 ((hpref_iff (b idx)).mpr h))
          have haP : a idx ∉ Pset := fun h ↦ hR.1 (subset_closedNeighborSetOfSet T Pset h)
          have haN : a idx ∉ Nset := fun h ↦ hR.1 (mem_openNeighborSetOfSet_iff_sdiff.mp h).1
          have hbP : b idx ∉ Pset := fun h ↦ hR.2 (subset_closedNeighborSetOfSet T Pset h)
          have hbN : b idx ∉ Nset := fun h ↦ hR.2 (mem_openNeighborSetOfSet_iff_sdiff.mp h).1
          have hCeq : H.connectedComponentMk ⟨a idx, hR.1⟩ =
              H.connectedComponentMk ⟨b idx, hR.2⟩ :=
            ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (hab idx).2.2)
          rw [hkCut_eq] at haLt hbGe
          simp only [φ, haP, haN, hbP, hbN, dite_false] at haLt hbGe
          rw [← hCeq] at hbGe
          rw [hmkKey_lt] at haLt
          rw [hmkKey_le] at hbGe
          have hCeq_star : H.connectedComponentMk ⟨a idx, hR.1⟩ = Cstar :=
            hnumC_inj
              ((by omega : numC (H.connectedComponentMk ⟨a idx, hR.1⟩) = cStar).trans hC0.symm)
          have haC : (⟨a idx, hR.1⟩ : Rset) ∈ Cstar.supp :=
            (ConnectedComponent.mem_supp_iff Cstar _).mpr hCeq_star
          have hbC : (⟨b idx, hR.2⟩ : Rset) ∈ Cstar.supp :=
            (ConnectedComponent.mem_supp_iff Cstar _).mpr (hCeq.symm.trans hCeq_star)
          let ua : Cstar.supp := ⟨⟨a idx, hR.1⟩, haC⟩
          let ub : Cstar.supp := ⟨⟨b idx, hR.2⟩, hbC⟩
          have hrA : rankR ⟨a idx, hR.1⟩ = (σC Cstar ua).val := hrankR_eq Cstar _ haC
          have hrB : rankR ⟨b idx, hR.2⟩ = (σC Cstar ub).val := hrankR_eq Cstar _ hbC
          refine ⟨ua, ub, rfl, rfl, mem_prefixSet_iff.mpr (by omega),
            fun hmem ↦ by have := mem_prefixSet_iff.mp hmem; omega, (hab idx).2.2⟩
        have hIint_mim : Iint.card ≤
            mim (cutGraph Cstar.toSimpleGraph (prefixSet (σC Cstar) dStar)) := by
          rw [le_mim_cutGraph_iff]
          let eI : Fin Iint.card ≃ Iint := (Fintype.equivFinOfCardEq (Fintype.card_coe Iint)).symm
          refine ⟨fun u ↦ (hInt_char (eI u).1 (eI u).2).choose,
            fun u ↦ (hInt_char (eI u).1 (eI u).2).choose_spec.choose, ?_, ?_⟩
          · intro u
            have hs := (hInt_char (eI u).1 (eI u).2).choose_spec.choose_spec
            exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
          · intro u v huv
            have hne : (eI u).1 ≠ (eI v).1 := fun h ↦ huv (eI.injective (Subtype.ext h))
            have hsu := (hInt_char (eI u).1 (eI u).2).choose_spec.choose_spec
            have hsv := (hInt_char (eI v).1 (eI v).2).choose_spec.choose_spec
            have hsep_uv := hsep (eI u).1 (eI v).1 hne
            refine ⟨fun h ↦ hsep_uv.1
                (hsu.1.symm.trans ((congrArg (fun z : Cstar.supp ↦ z.1.1) h).trans hsv.1)),
              fun h ↦ hsep_uv.2.1
                (hsu.2.1.symm.trans ((congrArg (fun z : Cstar.supp ↦ z.1.1) h).trans hsv.2.1)),
              fun hadj ↦ hsep_uv.2.2 (hsu.1 ▸ hsv.2.1 ▸ hadj)⟩
        exact hIint_mim.trans
          ((mim_cutGraph_prefixSet_le_layoutMimWidth Cstar.toSimpleGraph (σC Cstar) dStar).trans
            (hσC_le Cstar))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]
        exact Nat.zero_le _
    have hIext_le : Iext.card ≤ 1 := by
      by_contra hgt1
      have h2 : 2 ≤ Iext.card := by omega
      obtain ⟨s2, hs2sub, hs2card⟩ := Finset.exists_subset_card_eq h2
      obtain ⟨idx₁, idx₂, hne12, hs2eq⟩ := Finset.card_eq_two.mp hs2card
      have h1ext : ¬ isInt idx₁ :=
        (Finset.mem_filter.mp (hs2sub (hs2eq ▸ Finset.mem_insert_self _ _))).2
      have h2ext : ¬ isInt idx₂ := (Finset.mem_filter.mp
        (hs2sub (hs2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
      have hext_char : ∀ idx : Fin (k + 2), ¬ isInt idx →
          (∃ hx : a idx ∈ Pset, pIdx ⟨a idx, hx⟩ = iStar) ∨
          (∃ hv : b idx ∈ Nset, numN ⟨b idx, hv⟩ + 1 = bStar ∧
            pIdx (ancN ⟨b idx, hv⟩) = iStar) := by
        intro idx hnotInt
        have haLt : φ (a idx) < kCut := (hpref_iff (a idx)).mp (hab idx).1
        have hbGe : kCut ≤ φ (b idx) :=
          not_lt.mp (fun h ↦ (hab idx).2.1 ((hpref_iff (b idx)).mpr h))
        have hadj := (hab idx).2.2
        by_cases haP : a idx ∈ Pset
        · by_cases hbP : b idx ∈ Pset
          · rw [hkCut_eq] at haLt hbGe
            simp only [φ, haP, hbP, dite_true] at haLt hbGe
            rw [hmkKey_lt] at haLt
            rw [hmkKey_le] at hbGe
            have hadj_idx := (isAcyclic_adj_getVert_iff hT.isAcyclic hp (hpIdx_le ⟨a idx, haP⟩)
              (hpIdx_le ⟨b idx, hbP⟩)).mp (by rwa [hpIdx_eq, hpIdx_eq])
            exact Or.inl ⟨haP, by omega⟩
          · by_cases hbN : b idx ∈ Nset
            · have hanc : ⟨a idx, haP⟩ = ancN ⟨b idx, hbN⟩ :=
                hancN_uniq ⟨b idx, hbN⟩ ⟨a idx, haP⟩ hadj
              rw [hkCut_eq] at haLt hbGe
              simp only [φ, haP, hbP, hbN, dite_true, dite_false] at haLt hbGe
              rw [← hanc] at hbGe
              rw [hmkKey_lt] at haLt
              rw [hmkKey_le] at hbGe
              exact Or.inl ⟨haP, by omega⟩
            · exact (hnotPN_mem_R hbP hbN
                (mem_closedNeighborSetOfSet_iff.mpr (Or.inr ⟨a idx, haP, hadj⟩))).elim
        · by_cases haN : a idx ∈ Nset
          · by_cases hbP : b idx ∈ Pset
            · have hanc : ⟨b idx, hbP⟩ = ancN ⟨a idx, haN⟩ :=
                hancN_uniq ⟨a idx, haN⟩ ⟨b idx, hbP⟩ hadj.symm
              rw [hkCut_eq] at haLt hbGe
              simp only [φ, haP, haN, hbP, dite_true, dite_false] at haLt hbGe
              rw [← hanc] at haLt
              rw [hmkKey_lt] at haLt
              rw [hmkKey_le] at hbGe
              omega
            · by_cases hbN : b idx ∈ Nset
              · exact (not_adj_openNeighbor_of_path hT.isAcyclic haN hbN hadj).elim
              · have hbR : b idx ∈ Rset := hnotPN_mem_R hbP hbN
                let C := H.connectedComponentMk ⟨b idx, hbR⟩
                have hanc : ⟨a idx, haN⟩ = ancC C :=
                  hancC_uniq C ⟨a idx, haN⟩ ⟨b idx, hbR⟩
                    ((ConnectedComponent.mem_supp_iff C _).mpr rfl) hadj
                rw [hkCut_eq] at haLt hbGe
                simp only [φ, haP, haN, hbP, hbN, dite_true, dite_false] at haLt hbGe
                rw [← hanc] at hbGe
                rw [hmkKey_lt] at haLt
                rw [hmkKey_le] at hbGe
                have hltM : numC (H.connectedComponentMk ⟨b idx, hbR⟩) < M := hnumC_lt C
                omega
          · have haR : a idx ∈ Rset := hnotPN_mem_R haP haN
            by_cases hbP : b idx ∈ Pset
            · exact (haR (mem_closedNeighborSetOfSet_iff.mpr (Or.inr ⟨b idx, hbP, hadj.symm⟩))).elim
            · by_cases hbN : b idx ∈ Nset
              · let C := H.connectedComponentMk ⟨a idx, haR⟩
                have hanc : ⟨b idx, hbN⟩ = ancC C :=
                  hancC_uniq C ⟨b idx, hbN⟩ ⟨a idx, haR⟩
                    ((ConnectedComponent.mem_supp_iff C _).mpr rfl) hadj.symm
                rw [hkCut_eq] at haLt hbGe
                simp only [φ, haP, haN, hbP, hbN, dite_true, dite_false] at haLt hbGe
                rw [← hanc] at haLt
                rw [hmkKey_lt] at haLt
                rw [hmkKey_le] at hbGe
                have hltM : numC (H.connectedComponentMk ⟨a idx, haR⟩) < M := hnumC_lt C
                exact Or.inr ⟨hbN, by omega, by omega⟩
              · exact (hnotInt ⟨haR, hnotPN_mem_R hbP hbN⟩).elim
      rcases hext_char idx₁ h1ext with ⟨ha1P, hi1⟩ | ⟨hb1N, hnb1, hpi1⟩ <;>
        rcases hext_char idx₂ h2ext with ⟨ha2P, hi2⟩ | ⟨hb2N, hnb2, hpi2⟩
      · exact (hsep idx₁ idx₂ hne12).1
          (congrArg Subtype.val (hpIdx_inj (hi1.trans hi2.symm)))
      · have hancEq : ⟨a idx₁, ha1P⟩ = ancN ⟨b idx₂, hb2N⟩ :=
          hpIdx_inj (hi1.trans hpi2.symm)
        have hadj12 : T.Adj (a idx₁) (b idx₂) := by
          have := hancN_adj ⟨b idx₂, hb2N⟩
          rwa [← hancEq] at this
        exact (hsep idx₁ idx₂ hne12).2.2 hadj12
      · have hancEq : ⟨a idx₂, ha2P⟩ = ancN ⟨b idx₁, hb1N⟩ :=
          hpIdx_inj (hi2.trans hpi1.symm)
        have hadj21 : T.Adj (a idx₂) (b idx₁) := by
          have := hancN_adj ⟨b idx₁, hb1N⟩
          rwa [← hancEq] at this
        exact (hsep idx₂ idx₁ hne12.symm).2.2 hadj21
      · have hnumEq : numN ⟨b idx₁, hb1N⟩ = numN ⟨b idx₂, hb2N⟩ := by omega
        exact (hsep idx₁ idx₂ hne12).2.1 (congrArg Subtype.val (hnumN_inj hnumEq))
    have hsum : Iint.card + Iext.card = k + 2 := by
      simpa [Iint, Iext] using
        card_filter_add_card_filter_not_eq (Finset.univ : Finset (Fin (k + 2))) isInt
    omega

end Lemma1

/-! ### 2. Lemma 2 (`k`-Neighbor Characterization of Tree Linear MIM-width, `main.tex:99-101`) -/

section Lemma2

variable {V : Type*}

/-- Equivalence between `3 ≤ Nat.card {v | IsKNeighbor T k x v}` and the existence of three
distinct `k`-neighbors of `x`. -/
theorem three_le_card_kNeighbors_iff [Finite V] {T : SimpleGraph V} {k : ℕ} {x : V} :
    3 ≤ Nat.card {v : V | IsKNeighbor T k x v} ↔
      ∃ v : Fin 3 → V, Function.Injective v ∧ ∀ i : Fin 3, IsKNeighbor T k x (v i) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter (fun v ↦ IsKNeighbor T k x v)
  have hcard : Nat.card {v : V | IsKNeighbor T k x v} = S.card := by
    rw [Nat.card_eq_fintype_card]
    convert Fintype.card_subtype (fun v : V ↦ IsKNeighbor T k x v)
  rw [hcard]
  constructor
  · intro h3
    obtain ⟨s3, hs3sub, hs3card⟩ := Finset.exists_subset_card_eq h3
    let e : Fin 3 ≃ s3 :=
      (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hs3card)).symm
    exact ⟨fun i ↦ (e i).1, fun i j h ↦ e.injective (Subtype.ext h),
      fun i ↦ (Finset.mem_filter.mp (hs3sub (e i).2)).2⟩
  · rintro ⟨v, hvInj, hvK⟩
    have hsub : Finset.univ.image v ⊆ S := by
      intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK i⟩
    calc
      3 = (Finset.univ : Finset (Fin 3)).card := by simp
      _ = (Finset.univ.image v).card := (Finset.card_image_of_injective _ hvInj).symm
      _ ≤ S.card := Finset.card_le_card hsub

/-- **Lemma 2, backward direction** (`\label{kneighbors}`, `main.tex:99-101`), valid for all
`k : ℕ` (including `k = 0`): if a tree `T` has a node `x` with at least three `k`-neighbors, then
`k + 1 ≤ linearMimWidth T`. -/
theorem linearMimWidth_ge_succ_of_exists_three_kNeighbors [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ}
    (hx : ∃ x : V, 3 ≤ Nat.card {v : V | IsKNeighbor T k x v}) :
    k + 1 ≤ linearMimWidth T := by
  obtain ⟨x, hx3⟩ := hx
  obtain ⟨v, hvInj, hvK⟩ := three_le_card_kNeighbors_iff.mp hx3
  have hu_ex : ∀ i : Fin 3, ∃ u : V, u ≠ x ∧ T.Adj (v i) u ∧
      k ≤ linearMimWidth (T.induce (edgeComponent T u (v i))) :=
    fun i ↦ (isKNeighbor_iff.mp (hvK i)).2
  let u : Fin 3 → V := fun i ↦ (hu_ex i).choose
  have hux : ∀ i, u i ≠ x := fun i ↦ (hu_ex i).choose_spec.1
  have hvu : ∀ i, T.Adj (v i) (u i) := fun i ↦ (hu_ex i).choose_spec.2.1
  have hulmw : ∀ i, k ≤ linearMimWidth (T.induce (edgeComponent T (u i) (v i))) :=
    fun i ↦ (hu_ex i).choose_spec.2.2
  have hxv : ∀ i, T.Adj x (v i) := fun i ↦ (isKNeighbor_iff.mp (hvK i)).1
  let C : Fin 3 → Set V := fun i ↦ edgeComponent T (u i) (v i)
  have hx_side : ∀ i, x ∈ edgeComponent T (v i) (u i) := fun i ↦ by
    have hne : s(v i, x) ≠ s(v i, u i) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨-, hxu⟩ | ⟨hvu', -⟩
      · exact hux i hxu.symm
      · exact (hvu i).ne hvu'
    exact mem_edgeComponent_iff.mpr (deleteEdges_adj.mpr ⟨(hxv i).symm, hne⟩).reachable
  have hvj_side : ∀ i j, i ≠ j → v j ∈ edgeComponent T (v i) (u i) := fun i j _ ↦ by
    have hne : s(x, v j) ≠ s(v i, u i) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨hxvi, -⟩ | ⟨hxu, _⟩
      · exact (hxv i).ne hxvi
      · exact hux i hxu.symm
    exact (adj_mem_edgeComponent_iff (hxv j) hne).mp (hx_side i)
  have hCj_side : ∀ i j, i ≠ j → C j ⊆ edgeComponent T (v i) (u i) := fun i j hij w hw ↦ by
    have hsub1 := edgeComponent_subset_of_adj_ne hT (hxv j) (hvu j) (hux j) hw
    have hsub2 := edgeComponent_subset_of_adj_ne hT (hxv i).symm (hxv j)
      (fun h ↦ hij (hvInj h.symm)) hsub1
    have hsub3 : edgeComponent T x (v i) ⊆ edgeComponent T (v i) (u i) := by
      intro z hz
      obtain ⟨q⟩ := mem_edgeComponent_iff.mp hz
      suffices ∀ {a b : V} (_ : (T.deleteEdges {s(x, v i)}).Walk a b),
          a ∈ edgeComponent T x (v i) → a ∈ edgeComponent T (v i) (u i) →
          b ∈ edgeComponent T (v i) (u i) from
        this q (self_mem_edgeComponent T x (v i)) (hx_side i)
      intro a b q'
      induction q' with
      | nil => intro _ ha; exact ha
      | @cons a c b hac _ ih =>
        intro ha1 ha2
        have hacT : T.Adj a c := (deleteEdges_adj.mp hac).1
        have hc1 : c ∈ edgeComponent T x (v i) :=
          mem_edgeComponent_iff.mpr ((mem_edgeComponent_iff.mp ha1).trans hac.reachable)
        have hne : s(a, c) ≠ s(v i, u i) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨-, rfl⟩
          · exact notMem_edgeComponent hT (hxv i) ha1
          · exact notMem_edgeComponent hT (hxv i) hc1
        exact ih hc1 ((adj_mem_edgeComponent_iff hacT hne).mp ha2)
    exact hsub3 hsub2
  have hlt : k < linearMimWidth T := linearMimWidth_gt_of_three_parts (C := C)
    (fun i ↦ (isTree_induce_edgeComponent hT (u i) (v i)).connected)
    (fun i j hij a ha b hb ↦ by
      have hdist_eq :=
        edist_eq_add_one_add_of_edgeComponent hT (hvu i).symm ha (hCj_side i j hij hb)
      have hb_ne : v i ≠ b := fun h ↦ by
        have h1 : b ∈ edgeComponent T (v j) x :=
          edgeComponent_subset_of_adj_ne hT (hxv j) (hvu j) (hux j) hb
        have h2 : v i ∈ edgeComponent T x (v j) := by
          have hne : s(x, v i) ≠ s(x, v j) := fun heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨-, hvv⟩ | ⟨hxvi, -⟩
            · exact hij (hvInj hvv)
            · exact (hxv j).ne hxvi
          exact mem_edgeComponent_iff.mpr (deleteEdges_adj.mpr ⟨hxv i, hne⟩).reachable
        exact Set.disjoint_left.mp (disjoint_edgeComponent hT (hxv j).symm) (h ▸ h1) h2
      have hpos : (1 : ℕ∞) ≤ T.edist (v i) b := Order.one_le_iff_ne_zero.mpr (by
        rw [ne_eq, T.edist_eq_zero_iff]; exact hb_ne)
      rw [hdist_eq]
      calc
        (2 : ℕ∞) = 0 + 1 + 1 := rfl
        _ ≤ T.edist a (u i) + 1 + T.edist (v i) b := add_le_add (add_le_add zero_le le_rfl) hpos)
    hulmw
    (fun i j m hij hmi hmj ↦ by
      refine ⟨u i, self_mem_edgeComponent T (u i) (v i),
        u j, self_mem_edgeComponent T (u j) (v j),
        Walk.cons (hvu i).symm (Walk.cons (hxv i).symm (Walk.cons (hxv j)
          (Walk.cons (hvu j) Walk.nil))), ?_⟩
      intro w hw
      rw [notMem_closedNeighborSetOfSet_iff]
      have hnot_vm : w ≠ v m := by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · intro h
          have h2 : u i ∈ edgeComponent T (v i) x :=
            edgeComponent_subset_of_adj_ne hT (hxv i) (hvu i) (hux i) (self_mem_edgeComponent _ _ _)
          have h3 : v m ∈ edgeComponent T x (v i) := by
            have hne : s(x, v m) ≠ s(x, v i) := fun heq ↦ by
              rcases Sym2.eq_iff.mp heq with ⟨-, hvv⟩ | ⟨hxvm, -⟩
              · exact hmi (hvInj hvv)
              · exact (hxv i).ne hxvm
            exact mem_edgeComponent_iff.mpr (deleteEdges_adj.mpr ⟨hxv m, hne⟩).reachable
          exact Set.disjoint_left.mp (disjoint_edgeComponent hT (hxv i).symm) h2 (h ▸ h3)
        · exact fun h ↦ hmi (hvInj h.symm)
        · exact (hxv m).ne
        · exact fun h ↦ hmj (hvInj h.symm)
        · intro h
          have h2 : u j ∈ edgeComponent T (v j) x :=
            edgeComponent_subset_of_adj_ne hT (hxv j) (hvu j) (hux j) (self_mem_edgeComponent _ _ _)
          have h3 : v m ∈ edgeComponent T x (v j) := by
            have hne : s(x, v m) ≠ s(x, v j) := fun heq ↦ by
              rcases Sym2.eq_iff.mp heq with ⟨-, hvv⟩ | ⟨hxvm, -⟩
              · exact hmj (hvInj hvv)
              · exact (hxv j).ne hxvm
            exact mem_edgeComponent_iff.mpr (deleteEdges_adj.mpr ⟨hxv m, hne⟩).reachable
          exact Set.disjoint_left.mp (disjoint_edgeComponent hT (hxv j).symm) h2 (h ▸ h3)
      have hw_side : w ∈ edgeComponent T (v m) (u m) := by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact hCj_side m i hmi (self_mem_edgeComponent _ _ _)
        · exact hvj_side m i hmi
        · exact hx_side m
        · exact hvj_side m j hmj
        · exact hCj_side m j hmj (self_mem_edgeComponent _ _ _)
      refine ⟨fun hwC ↦ Set.disjoint_left.mp (disjoint_edgeComponent hT (hvu m).symm) hwC hw_side,
        fun z hzC hadj ↦ ?_⟩
      by_cases he : s(z, w) = s(u m, v m)
      · rcases Sym2.eq_iff.mp he with ⟨-, hweq⟩ | ⟨hzeq, -⟩
        · exact hnot_vm hweq
        · rw [hzeq] at hzC
          exact notMem_edgeComponent hT (hvu m).symm hzC
      · have hwC : w ∈ C m := (adj_mem_edgeComponent_iff hadj he).mp hzC
        exact Set.disjoint_left.mp (disjoint_edgeComponent hT (hvu m).symm) hwC hw_side)
  omega

/-- Any finite tree whose vertices all have at most two neighbors contains a path visiting every
vertex. -/
private lemma exists_hamiltonian_path_of_degree_le_two [Finite V] {H : SimpleGraph V}
    (hH : H.IsTree)
    (hdeg : ∀ x y₁ y₂ y₃ : V, H.Adj x y₁ → H.Adj x y₂ → H.Adj x y₃ →
      y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃) :
    ∃ (a b : V) (p : H.Walk a b), p.IsPath ∧ ∀ v : V, v ∈ p.support := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let P : ℕ → Prop := fun n ↦ ∃ (a b : V) (p : H.Walk a b), p.IsPath ∧ p.length = n
  have hP0 : P 0 := by
    obtain ⟨v₀⟩ := hH.connected.nonempty
    exact ⟨v₀, v₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hP_bdd : ∀ n, P n → n ≤ Fintype.card V := by
    rintro n ⟨a, b, p, hp, rfl⟩
    have hlen : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    rw [Walk.length_support] at hlen
    omega
  let nMax : ℕ := Nat.findGreatest P (Fintype.card V)
  have hPmax : P nMax := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ (a b : V) (q : H.Walk a b), q.IsPath → q.length ≤ nMax := fun a b q hq ↦
    Nat.le_findGreatest (hP_bdd q.length ⟨a, b, q, hq, rfl⟩) ⟨a, b, q, hq, rfl⟩
  obtain ⟨a, b, p, hp, hplen⟩ := hPmax
  refine ⟨a, b, p, hp, fun v ↦ ?_⟩
  by_contra hvNot
  obtain ⟨q⟩ := hH.connected a v
  obtain ⟨x, y, -, -, hxy, hxIn, hyOut⟩ :=
    walk_exists_crossing_edge (S := {w | w ∈ p.support}) q p.start_mem_support hvNot
  obtain ⟨i, hiEq, hiLe⟩ := Walk.mem_support_iff_exists_getVert.mp hxIn
  by_cases hi0 : i = 0
  · have hxa : x = a := by rw [← hiEq, hi0, Walk.getVert_zero]
    subst hxa
    have hlen := hmax y b (Walk.cons hxy.symm p) (Walk.IsPath.cons hp hyOut)
    rw [Walk.length_cons, hplen] at hlen
    omega
  · by_cases hiEnd : i = p.length
    · have hxb : x = b := by rw [← hiEq, hiEnd, Walk.getVert_length]
      subst hxb
      have hlen := hmax y a (Walk.cons hxy.symm p.reverse)
        (Walk.IsPath.cons hp.reverse (by simpa [Walk.support_reverse] using hyOut))
      rw [Walk.length_cons, Walk.length_reverse, hplen] at hlen
      omega
    · have hiPos : 0 < i := Nat.pos_of_ne_zero hi0
      have hiLt : i < p.length := lt_of_le_of_ne hiLe hiEnd
      let y₁ := p.getVert (i - 1)
      let y₂ := p.getVert (i + 1)
      have h1 : H.Adj x y₁ := by
        rw [← hiEq]
        have := p.adj_getVert_succ (i := i - 1) (by omega)
        simpa [Nat.sub_add_cancel hiPos] using this.symm
      have h2 : H.Adj x y₂ := by
        rw [← hiEq]
        exact p.adj_getVert_succ hiLt
      rcases hdeg x y₁ y₂ y h1 h2 hxy with h12 | h1y | h2y
      · have heq := hp.getVert_injOn (by omega : i - 1 ≤ p.length) (by omega : i + 1 ≤ p.length) h12
        omega
      · exact hyOut (h1y ▸ p.getVert_mem_support (i - 1))
      · exact hyOut (h2y ▸ p.getVert_mem_support (i + 1))

/-- In an acyclic graph, a walk without immediate backtracking is a path. -/
private lemma isPath_of_no_backtrack {T : SimpleGraph V} (hT : T.IsAcyclic) :
    ∀ {a b : V} (w : T.Walk a b),
      (∀ i, i + 2 ≤ w.length → w.getVert (i + 2) ≠ w.getVert i) → w.IsPath := by
  classical
  intro a b w
  induction w with
  | nil => intro _; exact Walk.IsPath.nil
  | @cons a c b hac r ih =>
    intro hnb
    have hr : r.IsPath := ih fun i hi ↦ by
      have := hnb (i + 1) (by simp only [Walk.length_cons]; omega)
      simpa [Walk.getVert_cons_succ] using this
    refine Walk.IsPath.cons hr fun haMem ↦ ?_
    let q := r.takeUntil a haMem
    have hq_path : q.IsPath := hr.takeUntil haMem
    have hq_len2 : 2 ≤ q.length := by
      cases r with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at haMem
        exact (hac.ne haMem).elim
      | @cons c d b hcd r' =>
        have had : a ≠ d := by
          have h0 := hnb 0 (by simp)
          simpa using h0.symm
        have hcne : c ≠ a := hac.ne.symm
        have hqsnd : q.snd = d := by
          change ((Walk.cons hcd r').takeUntil a haMem).snd = d
          rw [Walk.takeUntil]
          simp [hcne]
        cases hqcases : q with
        | nil => exact (hcne rfl).elim
        | @cons _ e _ hce q' =>
          cases q' with
          | nil =>
            have hde : d = a := by
              have : q.snd = a := by simp [hqcases]
              exact hqsnd.symm.trans this
            exact (had hde.symm).elim
          | cons _ _ => simp
    let e : T.Walk a c := Walk.cons hac Walk.nil
    have he_path : e.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hac.ne])
    have heq : e = q.reverse :=
      Subtype.ext_iff.mp ((hT.subsingleton_path a c).elim ⟨e, he_path⟩ ⟨q.reverse, hq_path.reverse⟩)
    have hlen := congrArg Walk.length heq
    simp only [e, Walk.length_cons, Walk.length_nil, Walk.length_reverse] at hlen
    omega

/-- **Lemma 2** (`\label{kneighbors}`, Høgemo–Telle–Vågset 2019, Theorem 1, `main.tex:99-101`),
repaired with the necessary hypothesis `1 ≤ k`: for any finite tree `T` and any `k ≥ 1`,
`k + 1 ≤ linearMimWidth T` iff some vertex `x` of `T` has at least three `k`-neighbors. -/
theorem linearMimWidth_ge_succ_iff_exists_three_kNeighbors [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) :
    k + 1 ≤ linearMimWidth T ↔ ∃ x : V, 3 ≤ Nat.card {v : V | IsKNeighbor T k x v} := by
  classical
  refine ⟨fun hlmw ↦ ?_, linearMimWidth_ge_succ_of_exists_three_kNeighbors hT⟩
  by_contra hno3
  have hle2 : ∀ x : V, ∀ y₁ y₂ y₃ : V,
      IsKNeighbor T k x y₁ → IsKNeighbor T k x y₂ → IsKNeighbor T k x y₃ →
      y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃ := by
    intro x y₁ y₂ y₃ h1 h2 h3
    by_contra hne
    push Not at hne
    let triple : Fin 3 → V := fun i ↦
      match i with
      | ⟨0, _⟩ => y₁
      | ⟨1, _⟩ => y₂
      | ⟨2, _⟩ => y₃
    refine hno3 ⟨x, three_le_card_kNeighbors_iff.mpr ⟨triple, ?_, ?_⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [triple]
    · intro i
      fin_cases i <;> assumption
  have hfinish : ∀ (a b : V) (p : T.Walk a b), p.IsPath →
      (∀ x ∈ p.support, ∀ v, v ∉ p.support → T.Adj x v → ¬ IsKNeighbor T k x v) →
      linearMimWidth T ≤ k := by
    intro a b p hp hnotK
    let Rset : Set V := (closedNeighborSetOfSet T {w | w ∈ p.support})ᶜ
    have hcomp_le : ∀ C : (T.induce Rset).ConnectedComponent,
        linearMimWidth C.toSimpleGraph ≤ k - 1 := by
      intro C
      obtain ⟨v, ⟨hvN, u, huC, hvu⟩, -⟩ := existsUnique_anchor_of_component hT C
      obtain ⟨hvOut, x, hxP, hxv⟩ := mem_openNeighborSetOfSet_iff.mp hvN
      have hux : u.1 ≠ x := fun h ↦ u.2 (subset_closedNeighborSetOfSet T _ (h ▸ hxP))
      have hC_sub_ec : ∀ z ∈ C.supp, z.1 ∈ edgeComponent T u.1 v := by
        intro z hz
        rw [ConnectedComponent.mem_supp_iff] at huC hz
        obtain ⟨q⟩ := ConnectedComponent.exact (huC.trans hz.symm)
        suffices ∀ {w₁ w₂ : Rset} (_ : (T.induce Rset).Walk w₁ w₂),
            w₁.1 ∈ edgeComponent T u.1 v → w₂.1 ∈ edgeComponent T u.1 v from
          this q (self_mem_edgeComponent T u.1 v)
        intro w₁ w₂ q'
        induction q' with
        | nil => exact id
        | @cons w₁ w₃ w₂ h13 _ ih =>
          intro hw₁
          have hne : s(w₁.1, w₃.1) ≠ s(u.1, v) := by
            intro h
            rcases Sym2.eq_iff.mp h with ⟨-, hvEq⟩ | ⟨hvEq, -⟩
            · exact w₃.2 (hvEq ▸ (mem_openNeighborSetOfSet_iff_sdiff.mp hvN).1)
            · exact w₁.2 (hvEq ▸ (mem_openNeighborSetOfSet_iff_sdiff.mp hvN).1)
          exact ih ((adj_mem_edgeComponent_iff (T := T) h13 hne).mp hw₁)
      have hP_in_vu : ∀ z ∈ p.support, z ∈ edgeComponent T v u.1 := by
        have hx_vu : x ∈ edgeComponent T v u.1 := by
          have hne : s(v, x) ≠ s(v, u.1) := by
            intro h
            rcases Sym2.eq_iff.mp h with ⟨-, hxu⟩ | ⟨hvu', -⟩
            · exact hux hxu.symm
            · exact hvu.ne hvu'
          exact mem_edgeComponent_iff.mpr (deleteEdges_adj.mpr ⟨hxv.symm, hne⟩).reachable
        intro z hz
        obtain ⟨q, -, hqsub⟩ := exists_subpath_of_mem_support hxP hz
        suffices ∀ {w₁ w₂ : V} (r : T.Walk w₁ w₂),
            (∀ w ∈ r.support, w ∈ p.support) → w₁ ∈ edgeComponent T v u.1 →
            w₂ ∈ edgeComponent T v u.1 from this q hqsub hx_vu
        intro w₁ w₂ r
        induction r with
        | nil => intro _ hw; exact hw
        | @cons w₁ w₃ w₂ h13 r' ih =>
          intro hsupp hw₁
          have hne : s(w₁, w₃) ≠ s(v, u.1) := by
            intro h
            rcases Sym2.eq_iff.mp h with ⟨h1v, -⟩ | ⟨-, h3v⟩
            · exact hvOut (h1v ▸ hsupp w₁ List.mem_cons_self)
            · exact hvOut (h3v ▸ hsupp w₃ (List.mem_cons_of_mem _ (Walk.start_mem_support r')))
          exact ih (fun w hw ↦ hsupp w (List.mem_cons_of_mem _ hw))
            ((adj_mem_edgeComponent_iff h13 hne).mp hw₁)
      have hec_sub_R : ∀ z ∈ edgeComponent T u.1 v, z ∈ Rset := by
        intro z hz hcl
        have hz_vu : z ∈ edgeComponent T v u.1 := by
          rcases mem_closedNeighborSetOfSet_iff.mp hcl with hzP | ⟨x', hx'P, hx'z⟩
          · exact hP_in_vu z hzP
          · have hne : s(x', z) ≠ s(v, u.1) := by
              intro h
              rcases Sym2.eq_iff.mp h with ⟨hxv', -⟩ | ⟨hxu', -⟩
              · exact hvOut (hxv' ▸ hx'P)
              · exact u.2 (subset_closedNeighborSetOfSet T _ (hxu' ▸ hx'P))
            exact (adj_mem_edgeComponent_iff hx'z hne).mp (hP_in_vu x' hx'P)
        exact Set.disjoint_left.mp (disjoint_edgeComponent hT hvu.symm) hz hz_vu
      have hec_sub_C : ∀ z (hz : z ∈ edgeComponent T u.1 v),
          (⟨z, hec_sub_R z hz⟩ : Rset) ∈ C.supp := by
        intro z hz
        rw [ConnectedComponent.mem_supp_iff] at huC ⊢
        rw [← huC, ConnectedComponent.eq]
        obtain ⟨q⟩ := (isTree_induce_edgeComponent hT u.1 v).connected
          ⟨z, hz⟩ ⟨u.1, self_mem_edgeComponent T u.1 v⟩
        suffices ∀ {w₁ w₂ : edgeComponent T u.1 v}
            (_ : (T.induce (edgeComponent T u.1 v)).Walk w₁ w₂),
            (T.induce Rset).Reachable
              ⟨w₁.1, hec_sub_R w₁.1 w₁.2⟩ ⟨w₂.1, hec_sub_R w₂.1 w₂.2⟩ from this q
        intro w₁ w₂ q'
        induction q' with
        | nil => exact Reachable.refl _
        | @cons w₁ w₃ w₂ h13 _ ih =>
          exact (SimpleGraph.Adj.reachable (G := T.induce Rset)
            (u := ⟨w₁.1, hec_sub_R w₁.1 w₁.2⟩) (v := ⟨w₃.1, hec_sub_R w₃.1 w₃.2⟩) h13).trans ih
      let iso : C.toSimpleGraph ≃g T.induce (edgeComponent T u.1 v) :=
        { toFun := fun z ↦ ⟨z.1.1, hC_sub_ec z.1 z.2⟩
          invFun := fun z ↦ ⟨⟨z.1, hec_sub_R z.1 z.2⟩, hec_sub_C z.1 z.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hlt_k : linearMimWidth (T.induce (edgeComponent T u.1 v)) < k := by
        by_contra hge_k
        push Not at hge_k
        exact hnotK x hxP v hvOut hxv (isKNeighbor_iff.mpr ⟨hxv, u.1, hux, hvu, hge_k⟩)
      rw [linearMimWidth_congr iso]
      omega
    have hbound := linearMimWidth_le_succ_of_path_components hT hp hcomp_le
    omega
  by_cases hsink : ∃ x : V, ∀ v : V, ¬ IsKNeighbor T k x v
  · obtain ⟨x, hx⟩ := hsink
    have hle := hfinish x x Walk.nil Walk.IsPath.nil (fun y hy v _ _ ↦ by
      have : y = x := by simpa using hy
      subst this
      exact hx v)
    omega
  · push Not at hsink
    let K : Set V := {x : V | ∃ y : V, IsKNeighbor T k x y ∧ IsKNeighbor T k y x}
    have hKne : K.Nonempty := by
      let f : V → V := fun x ↦ (hsink x).choose
      have hf : ∀ x, IsKNeighbor T k x (f x) := fun x ↦ (hsink x).choose_spec
      obtain ⟨x₀⟩ := hT.connected.nonempty
      let g : ℕ → V := fun n ↦ Nat.rec x₀ (fun _ prev ↦ f prev) n
      have hg_succ : ∀ n, g (n + 1) = f (g n) := fun _ ↦ rfl
      have hback : ∃ n, g (n + 2) = g n := by
        refine Classical.byContradiction fun hno ↦ ?_
        push Not at hno
        have hw_ex : ∀ n : ℕ, ∃ w : T.Walk (g 0) (g n),
            w.length = n ∧ ∀ i, i ≤ n → w.getVert i = g i := by
          intro n
          induction n with
          | zero =>
            refine ⟨Walk.nil, rfl, fun i hi ↦ ?_⟩
            have hi0 : i = 0 := by omega
            subst hi0
            rfl
          | succ n ih =>
            obtain ⟨w, hlen, hget⟩ := ih
            have hadj : T.Adj (g n) (g (n + 1)) := (isKNeighbor_iff.mp (hf (g n))).1
            refine ⟨w.concat hadj, by simp [hlen], fun i hi ↦ ?_⟩
            by_cases hin : i ≤ n
            · rw [Walk.concat_eq_append, Walk.getVert_append']
              split_ifs
              · exact hget i hin
              · omega
            · have heq : i = n + 1 := by omega
              subst heq
              rw [Walk.concat_eq_append, Walk.getVert_append']
              split_ifs
              · omega
              · have hsub : n + 1 - w.length = 1 := by omega
                rw [hsub]
                rfl
        have hginj : Function.Injective g := by
          intro i j hij
          wlog hle : i ≤ j generalizing i j
          · exact (this hij.symm (by omega)).symm
          obtain ⟨w, hlen, hget⟩ := hw_ex j
          have hpath : w.IsPath := isPath_of_no_backtrack hT.isAcyclic w fun r hr ↦ by
            rw [hget (r + 2) (by omega), hget r (by omega)]
            exact hno r
          exact hpath.getVert_injOn (show i ≤ w.length by omega) (show j ≤ w.length by omega)
            ((hget i hle).trans (hij.trans (hget j le_rfl).symm))
        obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
        exact hne (hginj heq)
      obtain ⟨n, hn⟩ := hback
      refine ⟨g n, g (n + 1), hf (g n), ?_⟩
      have h2 := hf (g (n + 1))
      rwa [← hg_succ (n + 1), hn] at h2
    have hK_path : ∀ x ∈ K, ∀ y ∈ K, ∀ (p : T.Walk x y), p.IsPath → ∀ z ∈ p.support, z ∈ K := by
      have hprop : ∀ {a b : V} (q : T.Walk a b), q.IsPath → a ∈ K →
          ∀ i, i < q.length → IsKNeighbor T k (q.getVert (i + 1)) (q.getVert i) := by
        intro a b q hq haK i hi
        induction i with
        | zero =>
          obtain ⟨w, haxw, hwx⟩ := haK
          rw [Walk.getVert_zero]
          by_cases heq : q.getVert 1 = w
          · rwa [heq]
          · have hadj1 : T.Adj (q.getVert 1) a := by
              have h := (q.adj_getVert_succ hi).symm
              rwa [Walk.getVert_zero] at h
            exact haxw.step hT hadj1 heq
        | succ i ih =>
          have hprev := ih (by omega)
          have hne : q.getVert (i + 2) ≠ q.getVert i := fun h ↦ by
            have := hq.getVert_injOn (by omega : i + 2 ≤ q.length) (by omega : i ≤ q.length) h
            omega
          exact hprev.step hT (q.adj_getVert_succ hi).symm hne
      intro x hxK y hyK p hp z hz
      by_cases hxy : x = y
      · subst hxy
        have hnil : p = Walk.nil := Subtype.ext_iff.mp
          ((hT.isAcyclic.subsingleton_path x x).elim ⟨p, hp⟩ ⟨Walk.nil, Walk.IsPath.nil⟩)
        subst hnil
        have hzx : z = x := by simpa using hz
        rwa [hzx]
      · obtain ⟨i, rfl, hiLe⟩ := Walk.mem_support_iff_exists_getVert.mp hz
        have hlenPos : 0 < p.length := by
          cases p with
          | nil => exact (hxy rfl).elim
          | cons _ _ => simp
        have hrev : ∀ j, j < p.length → IsKNeighbor T k (p.getVert j) (p.getVert (j + 1)) := by
          intro j hj
          have hpr := hprop p.reverse hp.reverse hyK (p.length - 1 - j) (by simp; omega)
          have h1 : p.reverse.getVert (p.length - 1 - j + 1) = p.getVert j := by
            rw [Walk.getVert_reverse]
            congr 1; omega
          have h2 : p.reverse.getVert (p.length - 1 - j) = p.getVert (j + 1) := by
            rw [Walk.getVert_reverse]
            congr 1; omega
          rwa [h1, h2] at hpr
        by_cases hilt : i < p.length
        · exact ⟨p.getVert (i + 1), hrev i hilt, hprop p hp hxK i hilt⟩
        · have hiEq : i = p.length := by omega
          subst hiEq
          exact ⟨p.getVert (p.length - 1),
            by simpa [Nat.sub_add_cancel hlenPos] using hprop p hp hxK (p.length - 1) (by omega),
            by simpa [Nat.sub_add_cancel hlenPos] using hrev (p.length - 1) (by omega)⟩
    have _ : Nonempty K := hKne.to_subtype
    have hK_tree : (T.induce K).IsTree := by
      refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩, hT.isAcyclic.induce K⟩
      obtain ⟨p⟩ := hT.connected x y
      let pP := p.toPath
      exact ⟨pP.1.induce K (hK_path x hx y hy pP.1 pP.2)⟩
    have hK_adj_kN : ∀ {x y : V}, x ∈ K → y ∈ K → T.Adj x y → IsKNeighbor T k x y := by
      intro x y _ hyK hxy
      obtain ⟨w, hyw, hwy⟩ := hyK
      by_cases hxw : x = w
      · rwa [hxw]
      · exact hyw.step hT hxy hxw
    have hK_deg : ∀ x y₁ y₂ y₃ : K,
        (T.induce K).Adj x y₁ → (T.induce K).Adj x y₂ → (T.induce K).Adj x y₃ →
        y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃ := by
      intro x y₁ y₂ y₃ h1 h2 h3
      rcases hle2 x.1 y₁.1 y₂.1 y₃.1 (hK_adj_kN x.2 y₁.2 h1) (hK_adj_kN x.2 y₂.2 h2)
        (hK_adj_kN x.2 y₃.2 h3) with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    obtain ⟨aK, bK, pK, hpK, hpK_all⟩ := exists_hamiltonian_path_of_degree_le_two hK_tree hK_deg
    let pT : T.Walk aK.1 bK.1 := pK.map (Embedding.induce (G := T) K).toHom
    have hpT : pT.IsPath := hpK.map (Embedding.induce (G := T) K).injective
    have hpT_supp : ∀ w : V, w ∈ pT.support ↔ w ∈ K := by
      intro w
      change w ∈ (pK.map (Embedding.induce (G := T) K).toHom).support ↔ w ∈ K
      rw [Walk.support_map, List.mem_map]
      constructor
      · rintro ⟨z, -, rfl⟩; exact z.2
      · intro hwK; exact ⟨⟨w, hwK⟩, hpK_all ⟨w, hwK⟩, rfl⟩
    have hle := hfinish aK.1 bK.1 pT hpT fun x hxP v hvOut hxv hxk ↦ by
      have hxK : x ∈ K := (hpT_supp x).mp hxP
      have hvNotK : v ∉ K := fun h ↦ hvOut ((hpT_supp v).mpr h)
      obtain ⟨w, hxw, hwx⟩ := hxK
      have hvw : v ≠ w := fun h ↦ hvNotK (h ▸ ⟨x, hwx, hxw⟩)
      have hvk : IsKNeighbor T k v x := hxw.step hT hxv.symm hvw
      exact hvNotK ⟨x, hvk, hxk⟩
    omega

/-- **Case-1 Formalization Note Counterexample for Lemma 2 at `k = 0`** (`main.tex:99-101`):
`pathGraph 2` is a finite tree with `linearMimWidth (pathGraph 2) = 1 ≥ 0 + 1`, yet no vertex
of `pathGraph 2` has three `0`-neighbors (indeed, `pathGraph 2` has only two vertices). -/
theorem lemma2_counterexample_k_zero :
    (pathGraph 2).IsTree ∧
    0 + 1 ≤ linearMimWidth (pathGraph 2) ∧
    ¬ ∃ x : Fin 2, 3 ≤ Nat.card {v : Fin 2 | IsKNeighbor (pathGraph 2) 0 x v} := by
  have htree : (pathGraph 2).IsTree := by
    refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
    · fin_cases a <;> fin_cases b
      · exact Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [pathGraph_adj])
      · exact SimpleGraph.Adj.reachable (by simp [pathGraph_adj])
      · exact Reachable.refl _
    · rw [isAcyclic_iff_forall_not_isCycle]
      intro v c hc
      have hlen : 3 ≤ c.length := hc.three_le_length
      have hnd : c.support.tail.Nodup := hc.support_nodup
      have hcard : c.support.tail.length ≤ Fintype.card (Fin 2) := hnd.length_le_card
      rw [List.length_tail, Walk.length_support, Fintype.card_fin] at hcard
      omega
  refine ⟨htree, ?_, ?_⟩
  · rw [one_le_linearMimWidth_iff]
    exact ⟨0, 1, by simp [pathGraph_adj]⟩
  · rintro ⟨x, h3⟩
    have hle : Nat.card {v : Fin 2 | IsKNeighbor (pathGraph 2) 0 x v} ≤ Nat.card (Fin 2) :=
      Finite.card_subtype_le _
    rw [Nat.card_fin] at hle
    omega

end Lemma2

end Papers.arxiv_2310_15754
