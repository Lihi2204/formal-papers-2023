module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10600.KernelCommon

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Spanning Forest and Path-Kernel Algorithm for `BRAC`

Implements the executable polynomial-time routines underlying the feedback-edge kernelization
`feKernel` of Section 4 (`main.tex:359-567`) of arXiv:2308.10600:

* Kruskal component-merge spanning forest (`spanningForest`) producing an acyclic spanning forest
  `T` and minimum-size feedback edge list `F` (`spanningForest_polyTime`, `spanningForest_spec`,
  `spanningForest_F_length_le`).
* Maximal degree-`2` forest-path tracing (`tracePath`, `rawPaths`), length-preserving insertion
  sort (`sortPathsByLen`), repaired Lemma 3 cutoff (`shortEdgeSumList`, `cutoffList`), and
  complete polynomial-time kernelization `feKernel` (`feKernel_polyTime`).

## Main definitions

* `feParam`: feedback edge number `feedbackEdgeNum inst.graph.induced`.
* `kruskalStep`, `spanningForest`: polynomial-time Kruskal spanning forest and feedback edges.
* `edgeListAdj`, `edgeListNbrs`, `isFEndpt`, `isSpecialVert`, `traceStep`, `tracePath`,
  `rawPaths`, `insertPathSorted`, `sortPathsByLen`, `shortEdgeSumList`, `cutoffList`,
  `keptIdxList`, `feKernelVerts`, `feKernel`.

## Main results

* `feedbackEdgeNum_le_card_edgeFinset`, `feedbackEdgeNum_induce_le`.
* `spanningForest_polyTime`, `spanningForest_spec`, `spanningForest_F_length_le`.
* `sortPathsByLen_perm`, `sortPathsByLen_pairwise`.
* `feKernelVerts_polyTime`, `feKernel_polyTime`.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Complexity Cslib.Polygonal Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Feedback-Edge Parameter and Basic Graph Helpers -/

/-- Feedback edge number parameter `fe(G)` of a `BRACInstance`. -/
@[expose] noncomputable def feParam (inst : BRACInstance) : ℕ :=
  feedbackEdgeNum inst.graph.induced

/-- Formula for `feParam`. -/
theorem feParam_eq (inst : BRACInstance) :
    feParam inst = feedbackEdgeNum inst.graph.induced := by rfl

/-- `feedbackEdgeNum G ≤ G.edgeFinset.card` for every finite graph `G`. -/
theorem feedbackEdgeNum_le_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    feedbackEdgeNum G ≤ G.edgeFinset.card := by
  refine feedbackEdgeNum_le_card (F := G.edgeFinset) ((isFeedbackEdgeSet_iff G _).mpr ⟨by simp, ?_⟩)
  have hbot : G.deleteEdges (G.edgeFinset : Set (Sym2 V)) = ⊥ := by ext u v; simp
  rw [hbot]
  exact SimpleGraph.isAcyclic_bot

/-- Passing to an induced subgraph does not increase `feedbackEdgeNum`. -/
theorem feedbackEdgeNum_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    feedbackEdgeNum (G.induce S) ≤ feedbackEdgeNum G := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite S
  obtain ⟨F, hF, hcard⟩ := exists_finset_isFeedbackEdgeSet_card_eq G
  let F' : Finset (Sym2 S) :=
    Finset.univ.filter fun e => Sym2.map Subtype.val e ∈ F ∧ e ∈ (G.induce S).edgeSet
  have hF'_is : IsFeedbackEdgeSet (G.induce S) (F' : Set (Sym2 S)) := by
    refine (isFeedbackEdgeSet_iff (G.induce S) _).mpr
      ⟨fun e he => (Finset.mem_filter.mp he).2.2, fun u c hc => ?_⟩
    let hom : (G.induce S).deleteEdges (F' : Set (Sym2 S)) →g G.deleteEdges (F : Set (Sym2 V)) :=
      { toFun := Subtype.val
        map_rel' := fun {x y} hxy => SimpleGraph.deleteEdges_adj.mpr
          ⟨show G.Adj x.1 y.1 from hxy.1, fun hm => by
            apply hxy.2
            exact ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.mem_coe.mp hm,
                show s(x, y) ∈ (G.induce S).edgeSet from hxy.1⟩, hxy.1.ne⟩⟩ }
    exact ((isFeedbackEdgeSet_iff G _).mp hF).2 (c.map hom) (hc.map Subtype.val_injective)
  have hF'_le : F'.card ≤ F.card := by
    calc F'.card = (F'.image (Sym2.map Subtype.val)).card :=
          (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ ≤ F.card := Finset.card_le_card fun e he => by
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
          exact (Finset.mem_filter.mp he').2.1
  exact (feedbackEdgeNum_le_card hF'_is).trans (hF'_le.trans hcard.le)

/-- Adding one edge between distinct connected components of an acyclic graph keeps it acyclic. -/
private theorem isAcyclic_sup_single_edge {W : Type*} {T₀ : SimpleGraph W}
    (hT₀ : T₀.IsAcyclic) {a b : W} (hnot : ¬ T₀.Reachable a b) :
    (T₀ ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsAcyclic := by
  set T' := T₀ ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have hwalk0 : ∀ {x y : W} (w : T'.Walk x y), (∀ e ∈ w.edges, e ≠ s(a, b)) →
      ∃ w₀ : T₀.Walk x y, w₀.support = w.support ∧ w₀.edges = w.edges := by
    intro x y w hw
    induction w with
    | nil => exact ⟨.nil, rfl, rfl⟩
    | @cons x z y hadj tail ih =>
      have hne' : s(x, z) ≠ s(a, b) := hw _ (by simp)
      have hadj0 : T₀.Adj x z := by
        rcases hadj with h0 | ⟨hm', _⟩
        · exact h0
        · exact absurd hm' hne'
      obtain ⟨w₀, hsup, hed⟩ := ih fun e he => hw e (List.mem_cons_of_mem _ he)
      exact ⟨.cons hadj0 w₀, by simp [hsup], by simp [hed]⟩
  have hsplit : ∀ {x y : W} (w : T'.Walk x y), w.edges.Nodup → s(a, b) ∈ w.edges →
      (T₀.Reachable x a ∧ T₀.Reachable b y) ∨ (T₀.Reachable x b ∧ T₀.Reachable a y) := by
    intro x y w hnd hmem
    induction w with
    | nil => simp at hmem
    | @cons x z y hadj tail ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hmem
      rcases hmem with heq | htail
      · have hno : ∀ e ∈ tail.edges, e ≠ s(a, b) := fun e he hm =>
          hnd.1 (by rw [← heq, ← hm]; exact he)
        obtain ⟨w₀, _, _⟩ := hwalk0 tail hno
        rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨SimpleGraph.Reachable.refl _, ⟨w₀⟩⟩
        · exact Or.inr ⟨SimpleGraph.Reachable.refl _, ⟨w₀⟩⟩
      · have hne' : s(x, z) ≠ s(a, b) := fun hm => hnd.1 (hm ▸ htail)
        have hadj0 : T₀.Adj x z := by
          rcases hadj with h0 | ⟨hm', _⟩
          · exact h0
          · exact absurd hm' hne'
        rcases ih hnd.2 htail with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(SimpleGraph.Adj.reachable hadj0).trans h1, h2⟩
        · exact Or.inr ⟨(SimpleGraph.Adj.reachable hadj0).trans h1, h2⟩
  intro u c hc
  by_cases hmem : s(a, b) ∈ c.edges
  · rcases hsplit c hc.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot (h1.symm.trans h2.symm)
    · exact hnot (h2.trans h1)
  · obtain ⟨c₀, hsup, hed⟩ := hwalk0 c fun e he hm => hmem (hm ▸ he)
    have hne_nil : c₀ ≠ SimpleGraph.Walk.nil := by
      intro hnil
      have hnil_c : c.Nil := by
        have := congrArg List.length hsup; simpa [hnil] using this
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => cases hnil_c
    have hcyc0 : c₀.IsCycle :=
      ⟨⟨⟨by rw [hed]; exact hc.edges_nodup⟩, hne_nil⟩, by rw [hsup]; exact hc.support_nodup⟩
    exact hT₀ c₀ hcyc0

/-! ### 2. Polynomial-Time Spanning Forest (`spanningForest`) -/

/-- One step of Kruskal's component-merge spanning-forest algorithm on indices `0..n-1`. -/
@[expose] def kruskalStep (st : List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) (e : ℕ × ℕ) :
    List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  let comp := st.1
  let T := st.2.1
  let F := st.2.2
  let ca := comp.getD e.1 0
  let cb := comp.getD e.2 0
  if decide (ca = cb) then (comp, (T, e :: F))
  else (comp.map fun c => if decide (c = cb) then ca else c, (e :: T, F))

/-- Polynomial-time Kruskal spanning-forest and feedback-edge partition `(comp, (T, F))`. -/
@[expose] def spanningForest (n : ℕ) (E : List (ℕ × ℕ)) :
    List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  E.foldl kruskalStep (List.range n, ([], []))

/-- Unary tuple encoding for `spanningForest` state `(comp, (T, F))`. -/
abbrev encKruskal : (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) ↪ List Bool :=
  encPair (encList encUnary)
    (encPair (encList (encPair encUnary encUnary)) (encList (encPair encUnary encUnary)))

private theorem length_encUnary_eq (k : ℕ) : (encUnary k).length = k :=
  List.length_replicate

private theorem polyBounded_of_polyTime_unary {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    PolyBounded (fun x => (enc x).length) f := by
  simpa only [length_encUnary_eq] using hf.polyBounded_length

section KruskalPolyTime

attribute [local fun_prop] listGetD_comp

private theorem kruskalStep_polyTime :
    ComputableInPolyTime
      (fun p : (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ) => kruskalStep p.1 p.2)
      (encPair encKruskal (encPair encUnary encUnary)) encKruskal := by
  unfold kruskalStep
  let encIn := encPair encKruskal (encPair encUnary encUnary)
  have hcomp : ComputableInPolyTime
      (fun p : (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ) => p.1.1)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hT : ComputableInPolyTime
      (fun p : (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ) => p.1.2.1)
      encIn (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hF : ComputableInPolyTime
      (fun p : (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ) => p.1.2.2)
      encIn (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have he : ComputableInPolyTime
      (fun p : (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ) => p.2)
      encIn (encPair encUnary encUnary) :=
    ComputableInPolyTime.snd _ _
  have he1 : ComputableInPolyTime
      (fun p : (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ) => p.2.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp he
  have he2 : ComputableInPolyTime
      (fun p : (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ) => p.2.2)
      encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp he
  have hca := listGetDWithInput hcomp he1 0
  have hcb := listGetDWithInput hcomp he2 0
  have hcond : ComputableInPolyTime
      (fun p : (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ) =>
        decide (p.1.1.getD p.2.1 0 = p.1.1.getD p.2.2 0))
      encIn encBool := by
    polytime
  have hthen : ComputableInPolyTime
      (fun p : (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ) =>
        (p.1.1, (p.1.2.1, p.2 :: p.1.2.2)))
      encIn encKruskal :=
    hcomp.prod (hT.prod ((cons (encPair encUnary encUnary)).comp (he.prod hF)))
  have hmap : ComputableInPolyTime
      (fun p : (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ) =>
        p.1.1.map fun c =>
          if decide (c = p.1.1.getD p.2.2 0) then p.1.1.getD p.2.1 0 else c)
      encIn (encList encUnary) := by
    refine mapWithInput hcomp ?_
    have hca' := hca.comp (ComputableInPolyTime.fst encIn encUnary)
    have hcb' := hcb.comp (ComputableInPolyTime.fst encIn encUnary)
    have hc' : ComputableInPolyTime
        (fun q : ((List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ => q.2)
        (encPair encIn encUnary) encUnary :=
      ComputableInPolyTime.snd encIn encUnary
    have hceq : ComputableInPolyTime
        (fun q : ((List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ =>
          decide (q.2 = q.1.1.1.getD q.1.2.2 0))
        (encPair encIn encUnary) encBool := by
      polytime
    exact ComputableInPolyTime.ite hceq hca' hc'
  have helse : ComputableInPolyTime
      (fun p : (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ) =>
        (p.1.1.map fun c =>
            if decide (c = p.1.1.getD p.2.2 0) then p.1.1.getD p.2.1 0 else c,
          (p.2 :: p.1.2.1, p.1.2.2)))
      encIn encKruskal :=
    hmap.prod (((cons (encPair encUnary encUnary)).comp (he.prod hT)).prod hF)
  exact ComputableInPolyTime.ite hcond hthen helse

private theorem kruskalStep_inv {n : ℕ} {pref : List (ℕ × ℕ)}
    {st : List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))} {e : ℕ × ℕ}
    (he_lt : e.1 < n ∧ e.2 < n)
    (hinv : st.1.length = n ∧ (∀ c ∈ st.1, c < n) ∧
      st.2.1.length + st.2.2.length = pref.length ∧
      (∀ e' ∈ st.2.1, e'.1 < n ∧ e'.2 < n) ∧
      (∀ e' ∈ st.2.2, e'.1 < n ∧ e'.2 < n)) :
    (kruskalStep st e).1.length = n ∧ (∀ c ∈ (kruskalStep st e).1, c < n) ∧
      (kruskalStep st e).2.1.length + (kruskalStep st e).2.2.length = (pref ++ [e]).length ∧
      (∀ e' ∈ (kruskalStep st e).2.1, e'.1 < n ∧ e'.2 < n) ∧
      (∀ e' ∈ (kruskalStep st e).2.2, e'.1 < n ∧ e'.2 < n) := by
  rcases hinv with ⟨hlen, hclt, hsum, hTlt, hFlt⟩
  have hca : st.1.getD e.1 0 < n := by
    rw [List.getD_eq_getElem st.1 0 (by omega)]
    exact hclt _ (List.getElem_mem _)
  unfold kruskalStep
  dsimp only
  split_ifs
  · refine ⟨hlen, hclt, by simp; omega, hTlt, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | h'
    · exact he_lt
    · exact hFlt e' h'
  · refine ⟨by simp [hlen], fun c hc => ?_, by simp; omega, fun e' he' => ?_, hFlt⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      split_ifs
      · exact hca
      · exact hclt c₀ hc₀
    · rcases List.mem_cons.mp he' with rfl | h'
      · exact he_lt
      · exact hTlt e' h'

private theorem length_encKruskal_le {n m : ℕ}
    {st : List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))}
    (hlen : st.1.length = n) (hclt : ∀ c ∈ st.1, c < n)
    (hsum : st.2.1.length + st.2.2.length ≤ m)
    (hTlt : ∀ e ∈ st.2.1, e.1 < n ∧ e.2 < n)
    (hFlt : ∀ e ∈ st.2.2, e.1 < n ∧ e.2 < n) :
    (encKruskal st).length ≤
      2 * (n * (2 * n + 1)) + 1 +
        (2 * (m * (2 * (2 * n + 1 + n) + 1)) + 1 + m * (2 * (2 * n + 1 + n) + 1)) := by
  have hcomp_len : (encList encUnary st.1).length ≤ n * (2 * n + 1) := by
    refine (length_encList_le encUnary st.1 (b := n) fun c hc => ?_).trans (by rw [hlen])
    rw [length_encUnary_eq]; exact (hclt c hc).le
  have hT_len : (encList (encPair encUnary encUnary) st.2.1).length ≤
      m * (2 * (2 * n + 1 + n) + 1) := by
    refine (length_encList_le _ st.2.1 (b := 2 * n + 1 + n) fun e he => ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    have := hTlt e he
    rw [length_encPair, length_encUnary_eq, length_encUnary_eq]
    omega
  have hF_len : (encList (encPair encUnary encUnary) st.2.2).length ≤
      m * (2 * (2 * n + 1 + n) + 1) := by
    refine (length_encList_le _ st.2.2 (b := 2 * n + 1 + n) fun e he => ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    have := hFlt e he
    rw [length_encPair, length_encUnary_eq, length_encUnary_eq]
    omega
  change (encPair _ _ st).length ≤ _
  rw [length_encPair, length_encPair]
  omega

/-- `spanningForest` is computable in polynomial time whenever all edge endpoints are `< n`. -/
theorem spanningForest_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {E : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hE : ComputableInPolyTime E enc (encList (encPair encUnary encUnary)))
    (hE_lt : ∀ x, ∀ e ∈ E x, e.1 < n x ∧ e.2 < n x) :
    ComputableInPolyTime (fun x => spanningForest (n x) (E x)) enc encKruskal := by
  unfold spanningForest
  have hinit : ComputableInPolyTime
      (fun x => (List.range (n x), (([] : List (ℕ × ℕ)), ([] : List (ℕ × ℕ)))))
      enc encKruskal :=
    (range.comp hn).prod
      ((const (encIn := enc) (encOut := encList (encPair encUnary encUnary)) []).prod
        (const (encIn := enc) (encOut := encList (encPair encUnary encUnary)) []))
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (List ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ)))) × (ℕ × ℕ) =>
        kruskalStep p.1.2 p.2)
      (encPair (encPair encUnary encKruskal) (encPair encUnary encUnary)) encKruskal :=
    (kruskalStep_polyTime.comp
      (((ComputableInPolyTime.snd encUnary encKruskal).comp
        (ComputableInPolyTime.fst (encPair encUnary encKruskal) (encPair encUnary encUnary))).prod
        (ComputableInPolyTime.snd (encPair encUnary encKruskal)
          (encPair encUnary encUnary)))).of_enc_eq fun _ => rfl
  let sizeFn : γ → ℕ := fun x =>
    2 * (n x * (2 * n x + 1)) + 1 +
      (2 * ((E x).length * (2 * (2 * n x + 1 + n x) + 1)) + 1 +
        (E x).length * (2 * (2 * n x + 1 + n x) + 1))
  have hsize_pt : ComputableInPolyTime sizeFn enc encUnary := by
    dsimp only [sizeFn]; polytime
  have hfold := foldlWith_spec
    (par := n) (list := E)
    (init := fun x => (List.range (n x), ([], [])))
    (step := fun _ st e => kruskalStep st e)
    hn hE hinit hstep
    (invariant := fun x pref st =>
      st.1.length = n x ∧ (∀ c ∈ st.1, c < n x) ∧
      st.2.1.length + st.2.2.length = pref.length ∧
      (∀ e ∈ st.2.1, e.1 < n x ∧ e.2 < n x) ∧
      (∀ e ∈ st.2.2, e.1 < n x ∧ e.2 < n x))
    (fun x => ⟨List.length_range, fun c hc => List.mem_range.mp hc, rfl,
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
    (fun x _ _ e hpref hinv => by
      have he_mem : e ∈ E x := by obtain ⟨suf, hsuf⟩ := hpref; rw [← hsuf]; simp
      exact kruskalStep_inv (hE_lt x e he_mem) hinv)
    (size := sizeFn)
    (polyBounded_of_polyTime_unary hsize_pt)
    (fun x _ _ hpref hinv => by
      rcases hinv with ⟨hlen, hclt, hsum, hTlt, hFlt⟩
      exact length_encKruskal_le hlen hclt (hsum.trans_le hpref.length_le) hTlt hFlt)
  exact hfold.1

end KruskalPolyTime

/-- Full structural correctness of `spanningForest n E` on duplicate-free valid canonical edges. -/
theorem spanningForest_spec (n : ℕ) (E : List (ℕ × ℕ))
    (hvalid : ValidCanonEdges n E) (hnd : E.Nodup) :
    let st := spanningForest n E
    let T := st.2.1
    let F := st.2.2
    T.Nodup ∧ F.Nodup ∧
      (∀ e, e ∈ T → e ∈ E) ∧ (∀ e, e ∈ F → e ∈ E) ∧
      (∀ e, e ∈ T → e ∉ F) ∧ (∀ e, e ∈ E → e ∈ T ∨ e ∈ F) ∧
      (canonGraph n T).IsAcyclic ∧
      (∀ u v : Fin n, (canonGraph n E).Reachable u v ↔ (canonGraph n T).Reachable u v) := by
  have hgen : ∀ L : List (ℕ × ℕ), ValidCanonEdges n L → L.Nodup →
      let st := L.foldl kruskalStep (List.range n, ([], []))
      st.1.length = n ∧ st.2.1.Nodup ∧ st.2.2.Nodup ∧
      (∀ e, e ∈ st.2.1 → e ∈ L) ∧ (∀ e, e ∈ st.2.2 → e ∈ L) ∧
      (∀ e, e ∈ st.2.1 → e ∉ st.2.2) ∧ (∀ e, e ∈ L → e ∈ st.2.1 ∨ e ∈ st.2.2) ∧
      (canonGraph n st.2.1).IsAcyclic ∧
      (∀ u v : Fin n, st.1.getD u.val 0 = st.1.getD v.val 0 ↔
        (canonGraph n st.2.1).Reachable u v) ∧
      (∀ u v : Fin n, (canonGraph n L).Reachable u v ↔
        (canonGraph n st.2.1).Reachable u v) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ _
      dsimp only [List.foldl]
      have hbot : canonGraph n [] = ⊥ := by
        ext u v; rw [canonGraph_adj_iff]; simp
      have hbot_reach : ∀ u v : Fin n, (⊥ : SimpleGraph (Fin n)).Reachable u v ↔ u = v := by
        intro u v
        refine ⟨fun ⟨w⟩ => ?_, fun h => h ▸ SimpleGraph.Reachable.refl u⟩
        cases w with
        | nil => rfl
        | cons h _ => exact False.elim h
      refine ⟨List.length_range, List.nodup_nil, List.nodup_nil,
        (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
        (fun _ h => nomatch h), by rw [hbot]; exact SimpleGraph.isAcyclic_bot,
        fun u v => ?_, fun _ _ => Iff.rfl⟩
      rw [hbot, hbot_reach, List.getD_eq_getElem _ _ (by simp [u.isLt]),
        List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_range, List.getElem_range,
        Fin.ext_iff]
    | append_singleton L e ih =>
      intro hv hndL
      have hvL : ValidCanonEdges n L := (validCanonEdges_iff n L).mpr fun e' he' =>
        (validCanonEdges_iff n _).mp hv e' (by simp [he'])
      have hev : e.1 < e.2 ∧ e.2 < n := (validCanonEdges_iff n _).mp hv e (by simp)
      have hnd_parts := List.nodup_append.mp hndL
      have hnd_L : L.Nodup := hnd_parts.1
      have he_not_L : e ∉ L := fun h => hnd_parts.2.2 e h e List.mem_cons_self rfl
      obtain ⟨hlen, hndT, hndF, hTin, hFin, hdisj, hcov, hacyc, hcomp, hreach⟩ := ih hvL hnd_L
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := L.foldl kruskalStep (List.range n, ([], []))
      set comp := st.1
      set T := st.2.1
      set F := st.2.2
      let a : Fin n := ⟨e.1, lt_trans hev.1 hev.2⟩
      let b : Fin n := ⟨e.2, hev.2⟩
      have hab_ne : a ≠ b := fun h => Nat.ne_of_lt hev.1 (congrArg Fin.val h)
      have hge_adj : ∀ u v : Fin n,
          (canonGraph n (L ++ [e])).Adj u v ↔
            (canonGraph n L).Adj u v ∨ s(u, v) = s(a, b) := by
        intro u v
        rw [canonGraph_adj_iff, canonGraph_adj_iff]
        simp only [List.mem_append, List.mem_singleton, Sym2.eq_iff, Fin.ext_iff, a, b]
        constructor
        · rintro ⟨hne, (hL | hE) | (hL | hE)⟩
          · exact Or.inl ⟨hne, Or.inl hL⟩
          · right; left; exact Prod.mk.inj hE
          · exact Or.inl ⟨hne, Or.inr hL⟩
          · right; right; exact (Prod.mk.inj hE).symm
        · rintro (⟨hne, h1 | h1⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩))
          · exact ⟨hne, Or.inl (Or.inl h1)⟩
          · exact ⟨hne, Or.inr (Or.inl h1)⟩
          · exact ⟨fun h => hab_ne (Fin.ext (by simp [a, b, ← h1, ← h2, h])),
              Or.inl (Or.inr (Prod.ext h1 h2))⟩
          · exact ⟨fun h => hab_ne (Fin.ext (by simp [a, b, ← h1, ← h2, h])),
              Or.inr (Or.inr (Prod.ext h2 h1))⟩
      have he_not_T : e ∉ T := fun h => he_not_L (hTin e h)
      have he_not_F : e ∉ F := fun h => he_not_L (hFin e h)
      unfold kruskalStep
      dsimp only
      split_ifs with hif
      · have hca : comp.getD e.1 0 = comp.getD e.2 0 := of_decide_eq_true hif
        have hab_T : (canonGraph n T).Reachable a b := (hcomp a b).mp hca
        refine ⟨hlen, hndT, List.nodup_cons.mpr ⟨he_not_F, hndF⟩,
          fun e' he' => List.mem_append_left _ (hTin e' he'),
          fun e' he' => by
            rcases List.mem_cons.mp he' with rfl | h'
            · simp
            · exact List.mem_append_left _ (hFin e' h'),
          fun e' he' hmemF => by
            rcases List.mem_cons.mp hmemF with rfl | h'
            · exact he_not_T he'
            · exact hdisj e' he' h',
          fun e' he' => by
            rcases List.mem_append.mp he' with h' | h'
            · rcases hcov e' h' with hT' | hF'
              · exact Or.inl hT'
              · exact Or.inr (List.mem_cons_of_mem _ hF')
            · simp only [List.mem_singleton] at h'; subst h'; exact Or.inr List.mem_cons_self,
          hacyc, hcomp, fun u v => ?_⟩
        constructor
        · rintro ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x z y hxz _ ihw =>
            have hxz_T : (canonGraph n T).Reachable x z := by
              rcases (hge_adj x z).mp hxz with hL | hE
              · exact (hreach x z).mp (SimpleGraph.Adj.reachable hL)
              · rcases Sym2.eq_iff.mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hab_T
                · exact hab_T.symm
            exact hxz_T.trans ihw
        · intro hr
          have hL_le : canonGraph n L ≤ canonGraph n (L ++ [e]) := fun x y hxy =>
            (hge_adj x y).mpr (Or.inl hxy)
          exact ((hreach u v).mpr hr).mono hL_le
      · have hca : comp.getD e.1 0 ≠ comp.getD e.2 0 := fun h => hif (decide_eq_true h)
        have hnot_ab : ¬ (canonGraph n T).Reachable a b := fun hr => hca ((hcomp a b).mpr hr)
        have hT'_eq : canonGraph n (e :: T) =
            canonGraph n T ⊔ SimpleGraph.fromEdgeSet {s(a, b)} := by
          ext u v
          rw [canonGraph_adj_iff, SimpleGraph.sup_adj, canonGraph_adj_iff,
            SimpleGraph.fromEdgeSet_adj]
          simp only [List.mem_cons, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, a, b]
          constructor
          · rintro ⟨hne, (h1 | h1) | (h1 | h1)⟩
            · right; exact ⟨Or.inl (Prod.mk.inj h1), hne⟩
            · left; exact ⟨hne, Or.inl h1⟩
            · right; exact ⟨Or.inr (Prod.mk.inj h1).symm, hne⟩
            · left; exact ⟨hne, Or.inr h1⟩
          · rintro (⟨hne, h1 | h1⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩)
            · exact ⟨hne, Or.inl (Or.inr h1)⟩
            · exact ⟨hne, Or.inr (Or.inr h1)⟩
            · exact ⟨hne, Or.inl (Or.inl (Prod.ext h1 h2))⟩
            · exact ⟨hne, Or.inr (Or.inl (Prod.ext h2 h1))⟩
        have hacyc' : (canonGraph n (e :: T)).IsAcyclic := by
          rw [hT'_eq]; exact isAcyclic_sup_single_edge hacyc hnot_ab
        have hcomp'_get : ∀ u : Fin n,
            (comp.map fun c => if decide (c = comp.getD e.2 0) then comp.getD e.1 0 else c).getD
              u.val 0 =
            if comp.getD u.val 0 = comp.getD e.2 0 then comp.getD e.1 0
            else comp.getD u.val 0 := by
          intro u
          have hu : u.val < comp.length := by omega
          rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_map,
            List.getD_eq_getElem _ _ hu]
          by_cases h : comp[u.val] = comp.getD e.2 0 <;> simp [h]
        have hT_le_T' : canonGraph n T ≤ canonGraph n (e :: T) := by
          rw [hT'_eq]; exact le_sup_left
        have hab_T' : (canonGraph n (e :: T)).Adj a b := by
          rw [hT'_eq]; exact Or.inr ⟨rfl, hab_ne⟩
        have hcomp' : ∀ u v : Fin n,
            (comp.map fun c => if decide (c = comp.getD e.2 0) then comp.getD e.1 0 else c).getD
              u.val 0 =
            (comp.map fun c => if decide (c = comp.getD e.2 0) then comp.getD e.1 0 else c).getD
              v.val 0 ↔
            (canonGraph n (e :: T)).Reachable u v := by
          intro u v
          rw [hcomp'_get u, hcomp'_get v]
          constructor
          · intro heq
            by_cases hu : comp.getD u.val 0 = comp.getD e.2 0 <;>
            by_cases hv : comp.getD v.val 0 = comp.getD e.2 0
            · exact ((hcomp u v).mp (hu.trans hv.symm)).mono hT_le_T'
            · simp only [hu, hv, ↓reduceIte] at heq
              have hub : (canonGraph n T).Reachable u b := (hcomp u b).mp hu
              have hva : (canonGraph n T).Reachable a v := (hcomp a v).mp heq
              exact ((hub.mono hT_le_T').trans (SimpleGraph.Adj.reachable hab_T'.symm)).trans
                (hva.mono hT_le_T')
            · simp only [hu, hv, ↓reduceIte] at heq
              have hua : (canonGraph n T).Reachable u a := (hcomp u a).mp heq
              have hbv : (canonGraph n T).Reachable b v := (hcomp b v).mp hv.symm
              exact ((hua.mono hT_le_T').trans (SimpleGraph.Adj.reachable hab_T')).trans
                (hbv.mono hT_le_T')
            · simp only [hu, hv, ↓reduceIte] at heq
              exact ((hcomp u v).mp heq).mono hT_le_T'
          · rintro ⟨w⟩
            induction w with
            | nil => rfl
            | @cons x z y hxz _ ihw =>
              have hstep_eq :
                  (if comp.getD x.val 0 = comp.getD e.2 0 then comp.getD e.1 0
                    else comp.getD x.val 0) =
                  (if comp.getD z.val 0 = comp.getD e.2 0 then comp.getD e.1 0
                    else comp.getD z.val 0) := by
                rw [hT'_eq] at hxz
                rcases hxz with hT | ⟨hE, _⟩
                · have hcz : comp.getD x.val 0 = comp.getD z.val 0 :=
                    (hcomp x z).mpr (SimpleGraph.Adj.reachable hT)
                  rw [hcz]
                · rcases Sym2.eq_iff.mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · simp [a, b]
                  · simp [a, b]
              exact hstep_eq.trans ihw
        refine ⟨by rw [List.length_map]; exact hlen, List.nodup_cons.mpr ⟨he_not_T, hndT⟩, hndF,
          fun e' he' => by
            rcases List.mem_cons.mp he' with rfl | h'
            · simp
            · exact List.mem_append_left _ (hTin e' h'),
          fun e' he' => List.mem_append_left _ (hFin e' he'),
          fun e' he' hmemF => by
            rcases List.mem_cons.mp he' with rfl | h'
            · exact he_not_F hmemF
            · exact hdisj e' h' hmemF,
          fun e' he' => by
            rcases List.mem_append.mp he' with h' | h'
            · rcases hcov e' h' with hT' | hF'
              · exact Or.inl (List.mem_cons_of_mem _ hT')
              · exact Or.inr hF'
            · simp only [List.mem_singleton] at h'; subst h'; exact Or.inl List.mem_cons_self,
          hacyc', hcomp', fun u v => ?_⟩
        constructor
        · rintro ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x z y hxz _ ihw =>
            have hxz_T' : (canonGraph n (e :: T)).Reachable x z := by
              rcases (hge_adj x z).mp hxz with hL | hE
              · exact ((hreach x z).mp (SimpleGraph.Adj.reachable hL)).mono hT_le_T'
              · rcases Sym2.eq_iff.mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact SimpleGraph.Adj.reachable hab_T'
                · exact SimpleGraph.Adj.reachable hab_T'.symm
            exact hxz_T'.trans ihw
        · rintro ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x z y hxz _ ihw =>
            have hxz_G : (canonGraph n (L ++ [e])).Reachable x z := by
              rw [hT'_eq] at hxz
              rcases hxz with hT | ⟨hE, _⟩
              · have hL_le : canonGraph n L ≤ canonGraph n (L ++ [e]) := fun p q hpq =>
                  (hge_adj p q).mpr (Or.inl hpq)
                exact ((hreach x z).mpr (SimpleGraph.Adj.reachable hT)).mono hL_le
              · exact SimpleGraph.Adj.reachable ((hge_adj x z).mpr (Or.inr hE))
            exact hxz_G.trans ihw
  obtain ⟨_, hndT, hndF, hTin, hFin, hdisj, hcov, hacyc, _, hreach⟩ := hgen E hvalid hnd
  exact ⟨hndT, hndF, hTin, hFin, hdisj, hcov, hacyc, hreach⟩

/-- Cardinality of the feedback-edge list produced by `spanningForest` is at most
`feedbackEdgeNum (canonGraph n E)`. -/
theorem spanningForest_F_length_le (n : ℕ) (E : List (ℕ × ℕ))
    (hvalid : ValidCanonEdges n E) (hnd : E.Nodup) :
    (spanningForest n E).2.2.length ≤ feedbackEdgeNum (canonGraph n E) := by
  classical
  set G := canonGraph n E
  set T := (spanningForest n E).2.1
  set F := (spanningForest n E).2.2
  obtain ⟨hndT, hndF, hTin, hFin, hdisj, hcov, hacyc, hreach⟩ := spanningForest_spec n E hvalid hnd
  have hcard_canon : ∀ L : List (ℕ × ℕ), ValidCanonEdges n L → L.Nodup →
      (canonGraph n L).edgeFinset.card = L.length := by
    intro L hvL hndL
    rw [← List.toFinset_card_of_nodup hndL]
    symm
    refine Finset.card_bij
      (fun p hp =>
        let h := (validCanonEdges_iff n L).mp hvL p (List.mem_toFinset.mp hp)
        s((⟨p.1, lt_trans h.1 h.2⟩ : Fin n), ⟨p.2, h.2⟩))
      (fun p hp => by
        have h := (validCanonEdges_iff n L).mp hvL p (List.mem_toFinset.mp hp)
        exact SimpleGraph.mem_edgeFinset.mpr ((canonGraph_adj_iff n L _ _).mpr
          ⟨fun hEq => Nat.ne_of_lt h.1 (congrArg Fin.val hEq),
            Or.inl (List.mem_toFinset.mp hp)⟩))
      (fun p1 hp1 p2 hp2 heq => by
        have h1 := (validCanonEdges_iff n L).mp hvL p1 (List.mem_toFinset.mp hp1)
        have h2 := (validCanonEdges_iff n L).mp hvL p2 (List.mem_toFinset.mp hp2)
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
        · have hfst := congrArg Fin.val ha; have hsnd := congrArg Fin.val hb
          dsimp only at hfst hsnd; omega)
      (fun e he => by
        induction e using Sym2.ind with | _ u v =>
        have hadj := (canonGraph_adj_iff n L u v).mp (SimpleGraph.mem_edgeFinset.mp he)
        rcases hadj.2 with h | h
        · exact ⟨(u.val, v.val), List.mem_toFinset.mpr h, rfl⟩
        · exact ⟨(v.val, u.val), List.mem_toFinset.mpr h, Sym2.eq_swap⟩)
  have hvT : ValidCanonEdges n T := (validCanonEdges_iff n T).mpr fun e he =>
    (validCanonEdges_iff n E).mp hvalid e (hTin e he)
  have hE_eq : E.length = T.length + F.length := by
    rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup hndT,
      ← List.toFinset_card_of_nodup hndF]
    have hunion : E.toFinset = T.toFinset ∪ F.toFinset := by
      ext e; simp only [List.mem_toFinset, Finset.mem_union]
      exact ⟨hcov e, fun h => h.elim (hTin e) (hFin e)⟩
    have hdisjF : Disjoint T.toFinset F.toFinset :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        hdisj e (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
    rw [hunion, Finset.card_union_of_disjoint hdisjF]
  have hcc_eq : Nat.card (canonGraph n T).ConnectedComponent = Nat.card G.ConnectedComponent := by
    refine Nat.card_congr
      { toFun := Quot.lift (fun v => G.connectedComponentMk v) fun u v huv =>
          SimpleGraph.ConnectedComponent.eq.mpr ((hreach u v).mpr huv)
        invFun := Quot.lift (fun v => (canonGraph n T).connectedComponentMk v) fun u v huv =>
          SimpleGraph.ConnectedComponent.eq.mpr ((hreach u v).mp huv)
        left_inv := fun c => by induction c using Quot.ind with | _ v => rfl
        right_inv := fun c => by induction c using Quot.ind with | _ v => rfl }
  obtain ⟨F₀, hF₀, hF₀_card⟩ := exists_finset_isFeedbackEdgeSet_card_eq G
  have hT_cc := card_edgeFinset_add_card_cc_of_isAcyclic hacyc
  have hF0_acyc := ((isFeedbackEdgeSet_iff G _).mp hF₀).2
  have hF0_cc := card_edgeFinset_add_card_cc_of_isAcyclic hF0_acyc
  have hcc_le : Nat.card G.ConnectedComponent ≤
      Nat.card (G.deleteEdges (F₀ : Set (Sym2 (Fin n)))).ConnectedComponent := by
    let f : (G.deleteEdges (F₀ : Set (Sym2 (Fin n)))).ConnectedComponent → G.ConnectedComponent :=
      Quot.lift (fun v => G.connectedComponentMk v) fun u v huv =>
        SimpleGraph.ConnectedComponent.eq.mpr (huv.mono (SimpleGraph.deleteEdges_le _))
    have hsurj : Function.Surjective f := fun c => by
      induction c using Quot.ind with | _ v =>
      exact ⟨(G.deleteEdges (F₀ : Set (Sym2 (Fin n)))).connectedComponentMk v, rfl⟩
    exact Nat.card_le_card_of_surjective f hsurj
  have hdel_card : (G.deleteEdges (F₀ : Set (Sym2 (Fin n)))).edgeFinset.card + F₀.card =
      G.edgeFinset.card := by
    have hsub : F₀ ⊆ G.edgeFinset := fun e he =>
      SimpleGraph.mem_edgeFinset.mpr (((isFeedbackEdgeSet_iff G _).mp hF₀).1 he)
    have heq : (G.deleteEdges (F₀ : Set (Sym2 (Fin n)))).edgeFinset = G.edgeFinset \ F₀ := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_sdiff, Finset.mem_coe]
    rw [heq, Finset.card_sdiff_add_card_eq_card hsub]
  have hG_c : G.edgeFinset.card = E.length := hcard_canon E hvalid hnd
  have hT_c : (canonGraph n T).edgeFinset.card = T.length := hcard_canon T hvT hndT
  change (canonGraph n T).edgeFinset.card + Nat.card (canonGraph n T).ConnectedComponent =
    Fintype.card (Fin n) at hT_cc
  rw [hG_c] at hdel_card
  rw [hT_c] at hT_cc
  omega

/-! ### 3. Polynomial-Time Path Decomposition, Sorting, Cutoff, and `feKernel` -/

/-- Boolean adjacency predicate in an undirected canonical edge list `E`. -/
@[expose] def edgeListAdj (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

/-- Neighbor list of `u` in `canonGraph n E` over canonical indices `0, ..., n - 1`. -/
@[expose] def edgeListNbrs (n : ℕ) (E : List (ℕ × ℕ)) (u : ℕ) : List ℕ :=
  (List.range n).filter fun v => decide (u ≠ v) && edgeListAdj E u v

/-- Boolean test for whether `u` is an endpoint of some feedback edge in `F`. -/
@[expose] def isFEndpt (F : List (ℕ × ℕ)) (u : ℕ) : Bool :=
  F.any fun e => decide (e.1 = u) || decide (e.2 = u)

/-- Boolean test for whether `u` is a special vertex relative to `(T, F)`. -/
@[expose] def isSpecialVert (n : ℕ) (T F : List (ℕ × ℕ)) (u : ℕ) : Bool :=
  isFEndpt F u || decide (3 ≤ (edgeListNbrs n T u).length)

/-- One step of maximal-path tracing along degree-`2` forest vertices. -/
@[expose] def traceStep (n : ℕ) (T F : List (ℕ × ℕ)) (st : ℕ × (ℕ × List ℕ)) :
    ℕ × (ℕ × List ℕ) :=
  let prev := st.1
  let cur := st.2.1
  let path := st.2.2
  if isSpecialVert n T F cur then (prev, (cur, path))
  else
    let next := ((edgeListNbrs n T cur).filter fun x => decide (x ≠ prev)).getD 0 0
    (cur, (next, next :: path))

/-- Trace the maximal degree-`2` forest path starting at special vertex `s` via neighbor `w`,
returning its vertex list in reverse order `[end, ..., w, s]`. -/
@[expose] def tracePath (n : ℕ) (T F : List (ℕ × ℕ)) (s w : ℕ) : List ℕ :=
  ((List.range n).foldl (fun st _ => traceStep n T F st) (s, (w, [w, s]))).2.2

/-- Collect one orientation (`start < end`) of every maximal path between special vertices. -/
@[expose] def rawPaths (n : ℕ) (T F : List (ℕ × ℕ)) : List (List ℕ) :=
  ((List.range n).filter (isSpecialVert n T F)).flatMap fun s =>
    ((edgeListNbrs n T s).map (tracePath n T F s)).filter fun p => decide (s < p.headD 0)

/-- Insert a path `p` into a length-sorted accumulator `acc`. -/
@[expose] def insertPathSorted (acc : List (List ℕ)) (p : List ℕ) : List (List ℕ) :=
  (acc.filter fun q => decide (q.length ≤ p.length)) ++ [p] ++
    (acc.filter fun q => decide (p.length < q.length))

/-- Sort a list of paths in nondecreasing order of vertex length. -/
@[expose] def sortPathsByLen (ps : List (List ℕ)) : List (List ℕ) :=
  ps.foldl insertPathSorted []

/-- Cumulative short-edge count `p0 + ∑_{j < i} (ps[j].length - 1)` computed via `tail` +
`flatten`. -/
@[expose] def shortEdgeSumList (p0 : ℕ) (ps : List (List ℕ)) (i : ℕ) : ℕ :=
  p0 + ((ps.take i).map List.tail).flatten.length

/-- Computable repaired Lemma 3 cutoff index `i₀ ≤ ps.length`. -/
@[expose] def cutoffList (p0 : ℕ) (ps : List (List ℕ)) : ℕ :=
  ((List.range ps.length).filter fun i =>
    decide (12 * shortEdgeSumList p0 ps i + 6 * ps.length + 2 ≤
      (ps.getD i []).length - 1)).getD 0 ps.length

/-- Canonical indices in `0..n-1` retained by the feedback-edge kernel at cutoff `i₀`. -/
@[expose] def keptIdxList (n : ℕ) (T F : List (ℕ × ℕ)) (ps : List (List ℕ)) (i0 : ℕ) : List ℕ :=
  (List.range n).filter fun u =>
    isSpecialVert n T F u || (ps.take i0).any fun p => p.any fun x => decide (x = u)

/-- Vertex subset of `inst.graph` kept by the polynomial-time feedback-edge kernel. -/
@[expose] def feKernelVerts (inst : BRACInstance) : List ℕ :=
  let V2 := twoCoreList inst.graph
  let n2 := V2.length
  let E2 := kernelEdges inst.graph V2
  let st := spanningForest n2 E2
  let T := st.2.1
  let F := st.2.2
  if F.isEmpty then []
  else
    let ps := sortPathsByLen (rawPaths n2 T F)
    let i0 := cutoffList F.length ps
    (keptIdxList n2 T F ps i0).map fun idx => V2.getD idx 0

/-- Polynomial-time feedback-edge kernelization for `BRAC` (`main.tex:549-567`). -/
@[expose] def feKernel (inst : BRACInstance) : BRACInstance :=
  rebuildKernelInstance inst (feKernelVerts inst)

/-- Characterization of `edgeListAdj E u v = true`. -/
theorem edgeListAdj_eq_true_iff_mem (E : List (ℕ × ℕ)) (u v : ℕ) :
    edgeListAdj E u v = true ↔ ∃ e ∈ E, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
  simp only [edgeListAdj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- Membership characterization for `edgeListNbrs`. -/
theorem mem_edgeListNbrs_iff_adj (n : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) :
    v ∈ edgeListNbrs n E u ↔ v < n ∧ u ≠ v ∧ edgeListAdj E u v = true := by
  simp only [edgeListNbrs, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]

/-- Characterization of `isFEndpt F u = true`. -/
theorem isFEndpt_eq_true_iff (F : List (ℕ × ℕ)) (u : ℕ) :
    isFEndpt F u = true ↔ ∃ e ∈ F, e.1 = u ∨ e.2 = u := by
  simp only [isFEndpt, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]

/-- Characterization of `isSpecialVert n T F u = true`. -/
theorem isSpecialVert_eq_true_iff (n : ℕ) (T F : List (ℕ × ℕ)) (u : ℕ) :
    isSpecialVert n T F u = true ↔ isFEndpt F u = true ∨ 3 ≤ (edgeListNbrs n T u).length := by
  simp only [isSpecialVert, Bool.or_eq_true, decide_eq_true_eq]

/-- `traceStep` is stationary once `cur` is a special vertex. -/
theorem traceStep_of_special {n : ℕ} {T F : List (ℕ × ℕ)} {st : ℕ × (ℕ × List ℕ)}
    (h : isSpecialVert n T F st.2.1 = true) : traceStep n T F st = st := by
  rcases st with ⟨prev, cur, path⟩
  simp [traceStep, h]

/-- `traceStep` advances along the unique other neighbor when `cur` is not special. -/
theorem traceStep_of_not_special {n : ℕ} {T F : List (ℕ × ℕ)} {st : ℕ × (ℕ × List ℕ)}
    (h : isSpecialVert n T F st.2.1 = false) :
    traceStep n T F st =
      let next := ((edgeListNbrs n T st.2.1).filter fun x => decide (x ≠ st.1)).getD 0 0
      (st.2.1, (next, next :: st.2.2)) := by
  rcases st with ⟨prev, cur, path⟩
  simp [traceStep, h]

/-- Expansion of `tracePath` as an `n`-step `foldl` of `traceStep`. -/
theorem tracePath_eq_foldl (n : ℕ) (T F : List (ℕ × ℕ)) (s w : ℕ) :
    tracePath n T F s w =
      ((List.range n).foldl (fun st _ => traceStep n T F st) (s, (w, [w, s]))).2.2 := by rfl

/-- Explicit `flatMap` formula for `rawPaths`. -/
theorem rawPaths_eq_flatMap (n : ℕ) (T F : List (ℕ × ℕ)) :
    rawPaths n T F =
      ((List.range n).filter (isSpecialVert n T F)).flatMap fun s =>
        ((edgeListNbrs n T s).map (tracePath n T F s)).filter fun p =>
          decide (s < p.headD 0) := by rfl

/-- Membership characterization for `rawPaths`. -/
theorem mem_rawPaths_iff (n : ℕ) (T F : List (ℕ × ℕ)) (p : List ℕ) :
    p ∈ rawPaths n T F ↔
      ∃ s, (s < n ∧ isSpecialVert n T F s = true) ∧
        (∃ w ∈ edgeListNbrs n T s, tracePath n T F s w = p) ∧ s < p.headD 0 := by
  simp only [rawPaths, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
    decide_eq_true_eq]

/-- `shortEdgeSumList` at index `0` equals `p0`. -/
theorem shortEdgeSumList_zero (p0 : ℕ) (ps : List (List ℕ)) :
    shortEdgeSumList p0 ps 0 = p0 := by
  simp [shortEdgeSumList]

/-- Formula for `shortEdgeSumList`. -/
theorem shortEdgeSumList_eq (p0 : ℕ) (ps : List (List ℕ)) (i : ℕ) :
    shortEdgeSumList p0 ps i = p0 + ((ps.take i).map List.tail).flatten.length := by rfl

/-- Formula for `cutoffList`. -/
theorem cutoffList_eq_getD (p0 : ℕ) (ps : List (List ℕ)) :
    cutoffList p0 ps =
      ((List.range ps.length).filter fun i =>
        decide (12 * shortEdgeSumList p0 ps i + 6 * ps.length + 2 ≤
          (ps.getD i []).length - 1)).getD 0 ps.length := by rfl

/-- Membership characterization for `keptIdxList`. -/
theorem mem_keptIdxList_iff (n : ℕ) (T F : List (ℕ × ℕ)) (ps : List (List ℕ)) (i0 u : ℕ) :
    u ∈ keptIdxList n T F ps i0 ↔
      u < n ∧ (isSpecialVert n T F u = true ∨ ∃ p ∈ ps.take i0, u ∈ p) := by
  simp only [keptIdxList, List.mem_filter, List.mem_range, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hu, hsp | ⟨p, hp, x, hx, rfl⟩⟩
    · exact ⟨hu, Or.inl hsp⟩
    · exact ⟨hu, Or.inr ⟨p, hp, hx⟩⟩
  · rintro ⟨hu, hsp | ⟨p, hp, hx⟩⟩
    · exact ⟨hu, Or.inl hsp⟩
    · exact ⟨hu, Or.inr ⟨p, hp, u, hx, rfl⟩⟩

/-- Formula for `feKernelVerts` when the feedback edge list is non-empty. -/
theorem feKernelVerts_of_not_isEmpty (inst : BRACInstance)
    (h : (spanningForest (twoCoreList inst.graph).length
      (kernelEdges inst.graph (twoCoreList inst.graph))).2.2.isEmpty = false) :
    let V2 := twoCoreList inst.graph
    let st := spanningForest V2.length (kernelEdges inst.graph V2)
    let ps := sortPathsByLen (rawPaths V2.length st.2.1 st.2.2)
    feKernelVerts inst =
      (keptIdxList V2.length st.2.1 st.2.2 ps (cutoffList st.2.2.length ps)).map
        fun idx => V2.getD idx 0 := by
  unfold feKernelVerts
  dsimp only
  rw [h]
  rfl

/-- `feKernel` as `rebuildKernelInstance` on `feKernelVerts`. -/
theorem feKernel_eq (inst : BRACInstance) :
    feKernel inst = rebuildKernelInstance inst (feKernelVerts inst) := by rfl

private theorem filter_append_filter_not_perm {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter fun x => !p x).Perm l := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases h : p a
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (List.Perm.cons a ih)
    · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact List.Perm.cons a ih

private theorem insertPathSorted_perm (acc : List (List ℕ)) (p : List ℕ) :
    (insertPathSorted acc p).Perm (p :: acc) := by
  unfold insertPathSorted
  have hsplit : ((acc.filter fun q => decide (q.length ≤ p.length)) ++
      (acc.filter fun q => decide (p.length < q.length))).Perm acc := by
    have hnot : (fun q : List ℕ => decide (p.length < q.length)) =
        (fun q : List ℕ => !(decide (q.length ≤ p.length))) := by
      funext q
      by_cases h : q.length ≤ p.length
      · have h2 : ¬ p.length < q.length := by omega
        simp [h, h2]
      · have h2 : p.length < q.length := by omega
        simp [h, h2]
    rw [hnot]
    exact filter_append_filter_not_perm _ acc
  have hmid :
      ((acc.filter fun q => decide (q.length ≤ p.length)) ++ [p] ++
        (acc.filter fun q => decide (p.length < q.length))).Perm
      (p :: ((acc.filter fun q => decide (q.length ≤ p.length)) ++
        (acc.filter fun q => decide (p.length < q.length)))) := by
    simp only [List.append_assoc, List.singleton_append]
    exact List.perm_middle
  exact hmid.trans (List.Perm.cons p hsplit)

/-- `sortPathsByLen ps` is a permutation of `ps`. -/
theorem sortPathsByLen_perm (ps : List (List ℕ)) : (sortPathsByLen ps).Perm ps := by
  have hgen : ∀ (L acc : List (List ℕ)), (L.foldl insertPathSorted acc).Perm (L ++ acc) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons p tl ih =>
      intro acc
      simp only [List.foldl_cons, List.cons_append]
      exact (ih (insertPathSorted acc p)).trans
        ((List.Perm.append_left tl (insertPathSorted_perm acc p)).trans
          (List.perm_middle (a := p) (l₁ := tl) (l₂ := acc)))
  simpa [sortPathsByLen] using hgen ps []

private theorem insertPathSorted_pairwise {acc : List (List ℕ)}
    (hacc : acc.Pairwise fun a b => a.length ≤ b.length) (p : List ℕ) :
    (insertPathSorted acc p).Pairwise fun a b => a.length ≤ b.length := by
  unfold insertPathSorted
  rw [List.pairwise_append]
  refine ⟨?_, hacc.filter _, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hacc.filter _, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  · intro a ha b hb
    have hb_gt : p.length < b.length := of_decide_eq_true (List.mem_filter.mp hb).2
    rcases List.mem_append.mp ha with ha1 | ha2
    · have ha_le : a.length ≤ p.length := of_decide_eq_true (List.mem_filter.mp ha1).2
      omega
    · simp only [List.mem_singleton] at ha2; subst ha2; omega

/-- `sortPathsByLen ps` is sorted in nondecreasing order of path length. -/
theorem sortPathsByLen_pairwise (ps : List (List ℕ)) :
    (sortPathsByLen ps).Pairwise fun a b => a.length ≤ b.length := by
  have hgen : ∀ (L acc : List (List ℕ)),
      (acc.Pairwise fun a b => a.length ≤ b.length) →
      (L.foldl insertPathSorted acc).Pairwise fun a b => a.length ≤ b.length := by
    intro L
    induction L with
    | nil => intro acc hacc; exact hacc
    | cons p tl ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih (insertPathSorted acc p) (insertPathSorted_pairwise hacc p)
  exact hgen ps [] List.Pairwise.nil

private theorem length_encList_perm {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (encList enc l₁).length = (encList enc l₂).length := by
  rw [length_encList, length_encList]
  exact (hp.map fun a => 2 * (enc a).length + 1).sum_eq

section PathPolyTime

attribute [local fun_prop] listGetD_comp

private abbrev encTrace : (ℕ × (ℕ × List ℕ)) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList encUnary))

private theorem isSpecialVert_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {T F : γ → List (ℕ × ℕ)} {u : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hT : ComputableInPolyTime T enc (encList (encPair encUnary encUnary)))
    (hF : ComputableInPolyTime F enc (encList (encPair encUnary encUnary)))
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x => isSpecialVert (n x) (T x) (F x) (u x)) enc encBool := by
  unfold isSpecialVert isFEndpt edgeListNbrs edgeListAdj
  polytime

private theorem traceStep_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × (ℕ × List ℕ))) =>
        traceStep p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair
        (encPair encUnary (encPair (encList (encPair encUnary encUnary))
          (encList (encPair encUnary encUnary))))
        encTrace)
      encTrace := by
  unfold traceStep isSpecialVert isFEndpt edgeListNbrs edgeListAdj
  polytime

private theorem tracePath_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {T F : γ → List (ℕ × ℕ)} {s w : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hT : ComputableInPolyTime T enc (encList (encPair encUnary encUnary)))
    (hF : ComputableInPolyTime F enc (encList (encPair encUnary encUnary)))
    (hs : ComputableInPolyTime s enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun x => tracePath (n x) (T x) (F x) (s x) (w x)) enc
      (encList encUnary) := by
  unfold tracePath
  have hpar : ComputableInPolyTime (fun x => (n x, (T x, F x))) enc
      (encPair encUnary (encPair (encList (encPair encUnary encUnary))
        (encList (encPair encUnary encUnary)))) := by
    polytime
  have hinit : ComputableInPolyTime (fun x => (s x, (w x, [w x, s x]))) enc encTrace := by
    polytime
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ))) × (ℕ × (ℕ × List ℕ))) × ℕ =>
        traceStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2)
      (encPair
        (encPair
          (encPair encUnary (encPair (encList (encPair encUnary encUnary))
            (encList (encPair encUnary encUnary))))
          encTrace)
        encUnary)
      encTrace :=
    traceStep_polyTime.comp (ComputableInPolyTime.fst _ _)
  let Mfn : γ → ℕ := fun x => n x + s x + w x
  let sizeFn : γ → ℕ := fun x =>
    2 * Mfn x + 1 + (2 * Mfn x + 1 + (n x + 2) * (2 * Mfn x + 1))
  have hsize_pt : ComputableInPolyTime sizeFn enc encUnary := by
    dsimp only [sizeFn, Mfn]; polytime
  have hfold := foldlWith_spec
    (par := fun x => (n x, (T x, F x)))
    (list := fun x => List.range (n x))
    (init := fun x => (s x, (w x, [w x, s x])))
    (step := fun p st _ => traceStep p.1 p.2.1 p.2.2 st)
    hpar (by polytime) hinit hstep
    (invariant := fun x pref st =>
      st.1 ≤ Mfn x ∧ st.2.1 ≤ Mfn x ∧ st.2.2.length ≤ pref.length + 2 ∧
      ∀ v ∈ st.2.2, v ≤ Mfn x)
    (fun x => ⟨by dsimp only [Mfn]; omega, by dsimp only [Mfn]; omega, by simp, fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      dsimp only [Mfn]
      rcases hv with rfl | rfl <;> omega⟩)
    (fun x pref st _ _ hinv => by
      rcases hinv with ⟨h1, h2, hlen, hv⟩
      unfold traceStep
      dsimp only
      split_ifs
      · exact ⟨h1, h2, by simp; omega, hv⟩
      · set cand := (edgeListNbrs (n x) (T x) st.2.1).filter fun y => decide (y ≠ st.1)
        have hnext_le : cand.getD 0 0 ≤ Mfn x := by
          dsimp only [Mfn]
          by_cases hc : 0 < cand.length
          · rw [List.getD_eq_getElem _ _ hc]
            have hr := List.mem_range.mp
              (List.mem_of_mem_filter (List.mem_of_mem_filter (List.getElem_mem hc)))
            omega
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hc)]; omega
        refine ⟨h2, hnext_le, by simp; omega, fun v hv' => ?_⟩
        rcases List.mem_cons.mp hv' with rfl | hv''
        · exact hnext_le
        · exact hv v hv'')
    (size := sizeFn)
    (polyBounded_of_polyTime_unary hsize_pt)
    (fun x pref st hpref hinv => by
      rcases hinv with ⟨h1, h2, hlen, hv⟩
      have hpref_le : pref.length ≤ n x := by simpa using hpref.length_le
      have hp_len : (encList encUnary st.2.2).length ≤ (n x + 2) * (2 * Mfn x + 1) := by
        refine (length_encList_le encUnary st.2.2 (b := Mfn x) fun v hv' => ?_).trans
          (Nat.mul_le_mul_right _ (by omega))
        rw [length_encUnary_eq]; exact hv v hv'
      change (encPair _ _ st).length ≤ sizeFn x
      rw [length_encPair, length_encPair, length_encUnary_eq, length_encUnary_eq]
      dsimp only [sizeFn]
      omega)
  exact ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hfold.1))

private theorem rawPaths_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {T F : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hT : ComputableInPolyTime T enc (encList (encPair encUnary encUnary)))
    (hF : ComputableInPolyTime F enc (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun x => rawPaths (n x) (T x) (F x)) enc
      (encList (encList encUnary)) := by
  unfold rawPaths
  have hspec_list : ComputableInPolyTime
      (fun x => (List.range (n x)).filter (isSpecialVert (n x) (T x) (F x)))
      enc (encList encUnary) := by
    refine filterWithInput (by polytime) ?_
    exact isSpecialVert_polyTime (hn.comp (ComputableInPolyTime.fst _ _))
      (hT.comp (ComputableInPolyTime.fst _ _)) (hF.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  refine flatMapWithInput hspec_list ?_
  have hnbrs : ComputableInPolyTime
      (fun p : γ × ℕ => edgeListNbrs (n p.1) (T p.1) p.2)
      (encPair enc encUnary) (encList encUnary) := by
    unfold edgeListNbrs edgeListAdj; polytime
  have htr : ComputableInPolyTime
      (fun q : (γ × ℕ) × ℕ => tracePath (n q.1.1) (T q.1.1) (F q.1.1) q.1.2 q.2)
      (encPair (encPair enc encUnary) encUnary) (encList encUnary) :=
    tracePath_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  have htr_map : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (edgeListNbrs (n p.1) (T p.1) p.2).map (tracePath (n p.1) (T p.1) (F p.1) p.2))
      (encPair enc encUnary) (encList (encList encUnary)) :=
    mapWithInput hnbrs htr
  refine filterWithInput htr_map ?_
  have hhd : ComputableInPolyTime (fun r : (γ × ℕ) × List ℕ => r.2.headD 0)
      (encPair (encPair enc encUnary) (encList encUnary)) encUnary :=
    (headD 0).comp (ComputableInPolyTime.snd _ _)
  polytime

private theorem insertPathSorted_polyTime :
    ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ => insertPathSorted p.1 p.2)
      (encPair (encList (encList encUnary)) (encList encUnary))
      (encList (encList encUnary)) := by
  unfold insertPathSorted
  have h1 : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ => p.1.filter fun q => decide (q.length ≤ p.2.length))
      (encPair (encList (encList encUnary)) (encList encUnary))
      (encList (encList encUnary)) := by
    polytime
  have h2 : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ => p.1.filter fun q => decide (p.2.length < q.length))
      (encPair (encList (encList encUnary)) (encList encUnary))
      (encList (encList encUnary)) := by
    polytime
  have hsingle : ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => [p.2])
      (encPair (encList (encList encUnary)) (encList encUnary))
      (encList (encList encUnary)) := by
    polytime
  have happ1 : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ =>
        (p.1.filter fun q => decide (q.length ≤ p.2.length)) ++ [p.2])
      (encPair (encList (encList encUnary)) (encList encUnary))
      (encList (encList encUnary)) :=
    (listAppend (encList encUnary)).comp (h1.prod hsingle)
  exact (listAppend (encList encUnary)).comp (happ1.prod h2)

private theorem sortPathsByLen_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {ps : γ → List (List ℕ)}
    (hps : ComputableInPolyTime ps enc (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => sortPathsByLen (ps x)) enc
      (encList (encList encUnary)) := by
  unfold sortPathsByLen
  have hstep : ComputableInPolyTime
      (fun p : (Unit × List (List ℕ)) × List ℕ => insertPathSorted p.1.2 p.2)
      (encPair (encPair encUnit (encList (encList encUnary))) (encList encUnary))
      (encList (encList encUnary)) :=
    insertPathSorted_polyTime.comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have hfold := foldlWith_spec
    (par := fun _ : γ => ()) (list := ps)
    (init := fun _ : γ => ([] : List (List ℕ)))
    (step := fun _ acc p => insertPathSorted acc p)
    (const (encIn := enc) (encOut := encUnit) ()) hps (const []) hstep
    (invariant := fun _ pref acc => acc.Perm pref)
    (fun _ => List.Perm.refl _)
    (fun _ pref acc p _ hperm =>
      (insertPathSorted_perm acc p).trans
        ((List.Perm.cons p hperm).trans (List.perm_append_singleton p pref).symm))
    (size := fun x => (encList (encList encUnary) (ps x)).length)
    hps.polyBounded_length
    (fun x pref acc hpref hperm => by
      rw [length_encList_perm (encList encUnary) hperm]
      exact length_encList_sublist (encList encUnary) hpref.sublist)
  exact hfold.1

private theorem shortEdgeSumList_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {p0 i : γ → ℕ} {ps : γ → List (List ℕ)}
    (hp0 : ComputableInPolyTime p0 enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList (encList encUnary)))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => shortEdgeSumList (p0 x) (ps x) (i x)) enc encUnary := by
  unfold shortEdgeSumList
  have htake : ComputableInPolyTime (fun x => (ps x).take (i x)) enc
      (encList (encList encUnary)) :=
    listTakeWithInput hps hi
  have hmap : ComputableInPolyTime (fun x => ((ps x).take (i x)).map List.tail) enc
      (encList (encList encUnary)) :=
    (map (listTail encUnary)).comp htake
  have hflat : ComputableInPolyTime (fun x => (((ps x).take (i x)).map List.tail).flatten) enc
      (encList encUnary) :=
    (flatten encUnary).comp hmap
  have hlen : ComputableInPolyTime (fun L : List ℕ => L.length) (encList encUnary) encUnary := by
    polytime
  have hadd : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
      (encPair encUnary encUnary) encUnary := by
    polytime
  exact hadd.comp (hp0.prod (hlen.comp hflat))

private theorem cutoffList_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {p0 : γ → ℕ} {ps : γ → List (List ℕ)}
    (hp0 : ComputableInPolyTime p0 enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => cutoffList (p0 x) (ps x)) enc encUnary := by
  unfold cutoffList
  have hfilt : ComputableInPolyTime
      (fun x => (List.range (ps x).length).filter fun i =>
        decide (12 * shortEdgeSumList (p0 x) (ps x) i + 6 * (ps x).length + 2 ≤
          ((ps x).getD i []).length - 1))
      enc (encList encUnary) := by
    refine filterWithInput (by polytime) ?_
    have hsum := shortEdgeSumList_polyTime (hp0.comp (ComputableInPolyTime.fst _ _))
      (hps.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    have hget : ComputableInPolyTime (fun p : γ × ℕ => (ps p.1).getD p.2 [])
        (encPair enc encUnary) (encList encUnary) :=
      listGetDWithInput (hps.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) []
    polytime
  have hlen : ComputableInPolyTime (fun x => (ps x).length) enc encUnary := by polytime
  exact (listHeadDWithInput hfilt hlen).of_enc_eq fun x => by
    cases h : ((List.range (ps x).length).filter fun i =>
      decide (12 * shortEdgeSumList (p0 x) (ps x) i + 6 * (ps x).length + 2 ≤
        ((ps x).getD i []).length - 1)) <;> rfl

private theorem keptIdxList_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {n i0 : γ → ℕ} {T F : γ → List (ℕ × ℕ)} {ps : γ → List (List ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hT : ComputableInPolyTime T enc (encList (encPair encUnary encUnary)))
    (hF : ComputableInPolyTime F enc (encList (encPair encUnary encUnary)))
    (hps : ComputableInPolyTime ps enc (encList (encList encUnary)))
    (hi0 : ComputableInPolyTime i0 enc encUnary) :
    ComputableInPolyTime (fun x => keptIdxList (n x) (T x) (F x) (ps x) (i0 x)) enc
      (encList encUnary) := by
  unfold keptIdxList
  refine filterWithInput (by polytime) ?_
  have hsp := isSpecialVert_polyTime (hn.comp (ComputableInPolyTime.fst _ _))
    (hT.comp (ComputableInPolyTime.fst _ _)) (hF.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _)
  have htake : ComputableInPolyTime (fun p : γ × ℕ => (ps p.1).take (i0 p.1))
      (encPair enc encUnary) (encList (encList encUnary)) :=
    listTakeWithInput (hps.comp (ComputableInPolyTime.fst _ _))
      (hi0.comp (ComputableInPolyTime.fst _ _))
  have hany : ComputableInPolyTime
      (fun p : γ × ℕ => ((ps p.1).take (i0 p.1)).any fun q => q.any fun y => decide (y = p.2))
      (encPair enc encUnary) encBool := by
    refine anyWithInput htake ?_
    polytime
  polytime

/-- `feKernelVerts` is computable in polynomial time. -/
theorem feKernelVerts_polyTime :
    ComputableInPolyTime feKernelVerts encBRAC (encList encNat) := by
  unfold feKernelVerts
  have hV2 : ComputableInPolyTime (fun inst : BRACInstance => twoCoreList inst.graph)
      encBRAC (encList encNat) :=
    twoCoreList_polyTime (encBRAC_graph_polyTime id')
  have hn2 : ComputableInPolyTime (fun inst : BRACInstance => (twoCoreList inst.graph).length)
      encBRAC encUnary := by
    polytime
  have hE2 : ComputableInPolyTime
      (fun inst : BRACInstance => kernelEdges inst.graph (twoCoreList inst.graph))
      encBRAC (encList (encPair encUnary encUnary)) :=
    kernelEdges_unary_polyTime (encBRAC_graph_polyTime id') hV2
  have hE2_lt : ∀ inst : BRACInstance,
      ∀ e ∈ kernelEdges inst.graph (twoCoreList inst.graph),
        e.1 < (twoCoreList inst.graph).length ∧ e.2 < (twoCoreList inst.graph).length := by
    intro inst e he
    have h := (mem_kernelEdges_iff inst.graph (twoCoreList inst.graph) e.1 e.2).mp he
    exact ⟨lt_trans h.1 h.2.1, h.2.1⟩
  have hst := spanningForest_polyTime hn2 hE2 hE2_lt
  have hT : ComputableInPolyTime
      (fun inst : BRACInstance =>
        (spanningForest (twoCoreList inst.graph).length
          (kernelEdges inst.graph (twoCoreList inst.graph))).2.1)
      encBRAC (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hst)
  have hF : ComputableInPolyTime
      (fun inst : BRACInstance =>
        (spanningForest (twoCoreList inst.graph).length
          (kernelEdges inst.graph (twoCoreList inst.graph))).2.2)
      encBRAC (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hst)
  have hps : ComputableInPolyTime
      (fun inst : BRACInstance =>
        sortPathsByLen (rawPaths (twoCoreList inst.graph).length
          (spanningForest (twoCoreList inst.graph).length
            (kernelEdges inst.graph (twoCoreList inst.graph))).2.1
          (spanningForest (twoCoreList inst.graph).length
            (kernelEdges inst.graph (twoCoreList inst.graph))).2.2))
      encBRAC (encList (encList encUnary)) :=
    sortPathsByLen_polyTime (rawPaths_polyTime hn2 hT hF)
  have hi0 := cutoffList_polyTime (by polytime : ComputableInPolyTime
    (fun inst : BRACInstance =>
      (spanningForest (twoCoreList inst.graph).length
        (kernelEdges inst.graph (twoCoreList inst.graph))).2.2.length) encBRAC encUnary) hps
  have hkeptIdx := keptIdxList_polyTime hn2 hT hF hps hi0
  have hmapped : ComputableInPolyTime
      (fun inst : BRACInstance =>
        (keptIdxList (twoCoreList inst.graph).length
          (spanningForest (twoCoreList inst.graph).length
            (kernelEdges inst.graph (twoCoreList inst.graph))).2.1
          (spanningForest (twoCoreList inst.graph).length
            (kernelEdges inst.graph (twoCoreList inst.graph))).2.2
          (sortPathsByLen (rawPaths (twoCoreList inst.graph).length
            (spanningForest (twoCoreList inst.graph).length
              (kernelEdges inst.graph (twoCoreList inst.graph))).2.1
            (spanningForest (twoCoreList inst.graph).length
              (kernelEdges inst.graph (twoCoreList inst.graph))).2.2))
          (cutoffList
            (spanningForest (twoCoreList inst.graph).length
              (kernelEdges inst.graph (twoCoreList inst.graph))).2.2.length
            (sortPathsByLen (rawPaths (twoCoreList inst.graph).length
              (spanningForest (twoCoreList inst.graph).length
                (kernelEdges inst.graph (twoCoreList inst.graph))).2.1
              (spanningForest (twoCoreList inst.graph).length
                (kernelEdges inst.graph (twoCoreList inst.graph))).2.2)))).map
          fun idx => (twoCoreList inst.graph).getD idx 0)
      encBRAC (encList encNat) := by
    refine mapWithInput hkeptIdx ?_
    exact listGetDWithInput (hV2.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _) 0
  have hempty : ComputableInPolyTime
      (fun inst : BRACInstance =>
        (spanningForest (twoCoreList inst.graph).length
          (kernelEdges inst.graph (twoCoreList inst.graph))).2.2.isEmpty)
      encBRAC encBool :=
    (listIsEmpty' (encPair encUnary encUnary)).comp hF
  exact ComputableInPolyTime.ite hempty (const []) hmapped

/-- `feKernel` is computable in polynomial time. -/
theorem feKernel_polyTime : ComputableInPolyTime feKernel encBRAC encBRAC :=
  rebuildKernelInstance_polyTime id' feKernelVerts_polyTime

end PathPolyTime

end Papers.arxiv_2308_10600
