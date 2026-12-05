module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.SinglePathAux
public import Papers.arxiv_2307_07222.CycleSides

import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
import PaperLib.Topology.JordanCurve.ArcCrossing

/-!
# Secondary Fault-Tolerant Labeling Along a Known Directed Path (Section 4.2)

This module formalizes Section 4.2 (*The labeling*, `main.tex` lines 402--444): given a planar
digraph `G₀` embedded inside a planar supergraph `M` and a directed path `P` forming a strict
contiguous subpath of a simple cycle `C` of `M` such that `G₀` avoids `V(C) \ V(P)`, every vertex
of `P` receives an $O(\log |P|)$-word `SecondaryVertexLabel` answering all four fault-tolerant
reachability queries (`f < b` / `b < f` × first vertex `< f` / `> f` reachable from `b` in
`G₀ \ {f}`).

## Main definitions

* `Papers.arxiv_2307_07222.SinglePathEmbed`: planar embedding of `G₀` with `P` a strict
  contiguous subpath of a simple cycle `C` of `M` and `G₀` disjoint from `V(C) \ V(P)`.
* `Papers.arxiv_2307_07222.SecondaryVertexLabel`: pure-data $O(\log |P|)$-word secondary label
  combining forward/reverse Section 4.1 auxiliary chains with left/right largest bypass and smallest
  byway records.
* `Papers.arxiv_2307_07222.secondaryLabel` and `Papers.arxiv_2307_07222.secondaryQuery`:
  label assignment and pure-data query routine for all four cases of Section 4.2.

## Main results

* `Papers.arxiv_2307_07222.maxBypass_dominates`: every bypass of `f` on a given side of `P` is
  nested inside the largest bypass on that side (`main.tex` L405).
* `Papers.arxiv_2307_07222.minByway_dominates`: every byway of `f` on a given side of `P`
  contains the smallest byway on that side (`main.tex` L426).
* `Papers.arxiv_2307_07222.secondaryQuery_correct`: exact correctness of `secondaryQuery`
  for all four cases (`b < f` and `f < b`, target `< f` and `> f`).

## References

* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open Complex Function Set SimpleGraph TauCeti ChenYuPlanar
open scoped unitInterval

section SinglePathSetup

variable {V : Type*}

/-- Planar embedding context for Section 4.2: a digraph `G₀` whose underlying undirected graph is a
subgraph of a planar graph `(M, ν, γ)`, and a directed path `P` in `G₀` appearing as a strict
contiguous sublist of a simple cycle `C` of `M` (at offset `off`), such that every vertex incident
to an edge of `G₀` that lies on `C` belongs to `P`. -/
structure SinglePathEmbed (G₀ : Digraph V) (P : DirectedPath G₀) where
  /-- Ambient planar simple supergraph containing `G₀`. -/
  M : SimpleGraph V
  le_M : G₀.toSimpleGraphInclusive ≤ M
  /-- Vertex positions in `ℂ` for the planar drawing of `M`. -/
  ν : V → ℂ
  /-- Edge curves in `ℂ` for the planar drawing of `M`. -/
  γ : ∀ ⦃u v : V⦄, M.Adj u v → _root_.Path (ν u) (ν v)
  planar : M.IsPlanarDrawing ν γ
  /-- Ambient simple cycle of `M` containing `P.verts` as a contiguous sublist. -/
  C : List V
  hC : IsSimpleCycle M C
  /-- Starting index of `P.verts` within `C`. -/
  off : ℕ
  strict_len : P.verts.length < C.length
  sub_C : off + P.verts.length ≤ C.length
  get_eq : ∀ i, ∀ hi : i < P.verts.length, C[off + i]'(by omega) = P.verts[i]'hi
  avoid_rest : ∀ u v : V, G₀.Adj u v → (u ∈ P.verts ∨ u ∉ C) ∧ (v ∈ P.verts ∨ v ∉ C)

lemma SinglePathEmbed.adj_M {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) {u v : V} (hne : u ≠ v) (h : G₀.Adj u v) : E.M.Adj u v :=
  E.le_M (by rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inl h⟩)

lemma SinglePathEmbed.mem_C_of_mem_P {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) {x : V} (hx : x ∈ P.verts) : x ∈ E.C := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [← E.get_eq i hi]
  exact List.getElem_mem _

lemma SinglePathEmbed.notMem_cycleEdgeSet_of_gap {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) {a b : ℕ} (ha : a < P.verts.length) (hb : b < P.verts.length)
    (hgap : a + 2 ≤ b ∨ b + 2 ≤ a) :
    s(P.verts[a]'ha, P.verts[b]'hb) ∉ cycleEdgeSet E.C := by
  rintro ⟨i, hi, heq⟩
  have hnd := E.hC.1
  have hlenC := E.hC.2.1
  have hstrict := E.strict_len
  have hsub := E.sub_C
  have hgeta := E.get_eq a ha
  have hgetb := E.get_eq b hb
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hi_eq : i = E.off + a :=
      (List.Nodup.getElem_inj_iff hnd).mp (h1.symm.trans hgeta.symm)
    have hsucc_eq : (i + 1) % E.C.length = E.off + b :=
      (List.Nodup.getElem_inj_iff hnd).mp (h2.symm.trans hgetb.symm)
    rw [hi_eq] at hsucc_eq
    by_cases hwrap : E.off + a + 1 < E.C.length
    · rw [Nat.mod_eq_of_lt hwrap] at hsucc_eq; omega
    · have heqL : E.off + a + 1 = E.C.length := by omega
      rw [heqL, Nat.mod_self] at hsucc_eq
      -- `E.off + b = 0`, so `E.off = 0` and `b = 0`, so `a + 1 = E.C.length`, contradicting `a <
      -- P.length < C.length`!
      omega
  · have hi_eq : i = E.off + b :=
      (List.Nodup.getElem_inj_iff hnd).mp (h2.symm.trans hgetb.symm)
    have hsucc_eq : (i + 1) % E.C.length = E.off + a :=
      (List.Nodup.getElem_inj_iff hnd).mp (h1.symm.trans hgeta.symm)
    rw [hi_eq] at hsucc_eq
    by_cases hwrap : E.off + b + 1 < E.C.length
    · rw [Nat.mod_eq_of_lt hwrap] at hsucc_eq; omega
    · have heqL : E.off + b + 1 = E.C.length := by omega
      rw [heqL, Nat.mod_self] at hsucc_eq
      omega

/-- Loop erasure on a directed list `l` preserving `head?`, `getLast?`, vertex subset, AND
consecutive-edge subset. -/
private lemma simplify_list_preserve_edges {G₀ : Digraph V} (l : List V) (hch : l.IsChain G₀.Adj) :
    ∃ l' : List V, l'.Nodup ∧ l'.IsChain G₀.Adj ∧
      l'.head? = l.head? ∧ l'.getLast? = l.getLast? ∧
      (∀ x ∈ l', x ∈ l) ∧
      (∀ i, ∀ hi : i + 1 < l'.length,
        ∃ j, ∃ hj : j + 1 < l.length,
          l'[i]'(by omega) = l[j]'(by omega) ∧ l'[i + 1]'hi = l[j + 1]'hj) := by
  classical
  suffices h : ∀ n : ℕ, ∀ l : List V, l.length ≤ n → l.IsChain G₀.Adj →
      ∃ l' : List V, l'.Nodup ∧ l'.IsChain G₀.Adj ∧
        l'.head? = l.head? ∧ l'.getLast? = l.getLast? ∧
        (∀ x ∈ l', x ∈ l) ∧
        (∀ i, ∀ hi : i + 1 < l'.length,
          ∃ j, ∃ hj : j + 1 < l.length,
            l'[i]'(by omega) = l[j]'(by omega) ∧ l'[i + 1]'hi = l[j + 1]'hj) from
    h l.length l le_rfl hch
  intro n
  induction n with
  | zero =>
    intro l hl _
    cases l with
    | nil => exact ⟨[], List.nodup_nil, by simp, rfl, rfl, fun _ h ↦ h, fun _ hi ↦ by simp at hi⟩
    | cons _ _ => simp at hl
  | succ k ih =>
    intro l hl hch
    cases l with
    | nil => exact ⟨[], List.nodup_nil, by simp, rfl, rfl, fun _ h ↦ h, fun _ hi ↦ by simp at hi⟩
    | cons a tl =>
      have htl_ch : tl.IsChain G₀.Adj := (List.isChain_cons.mp hch).2
      obtain ⟨tl', hnd', hch', hh', hl', hsub', hedge'⟩ := ih tl (by simp at hl; omega) htl_ch
      by_cases ha : a ∈ tl'
      · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ha
        let r := tl'.drop idx
        have hr_ne : r ≠ [] := by
          intro h0; have := congrArg List.length h0; simp [r] at this; omega
        refine ⟨r, hnd'.sublist (List.drop_sublist idx tl'), ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.isChain_iff_getElem] at hch' ⊢
          intro i hi
          simp only [r, List.length_drop] at hi
          simp only [r, List.getElem_drop]
          simpa [Nat.add_assoc] using hch' (idx + i) (by omega)
        · simp only [r, List.head?_drop, List.getElem?_eq_getElem hidx, hget, List.head?_cons]
        · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun _ ↦ by omega), hl']
          cases tl with
          | nil => simp at hh'; exfalso; cases tl' <;> simp at ha hh'
          | cons _ _ => simp
        · intro x hx
          exact List.mem_cons_of_mem a (hsub' x (List.mem_of_mem_drop hx))
        · intro i hi
          simp only [r, List.length_drop] at hi
          simp only [r, List.getElem_drop]
          obtain ⟨j, hj, h1, h2⟩ := hedge' (idx + i) (by omega)
          refine ⟨j + 1, by simp; omega, ?_, ?_⟩
          · simpa using h1
          · simpa [Nat.add_assoc] using h2
      · refine ⟨a :: tl', List.nodup_cons.mpr ⟨ha, hnd'⟩, ?_, rfl, ?_, ?_, ?_⟩
        · cases htl' : tl' with
          | nil => simp
          | cons b bs =>
            rw [List.isChain_cons_cons]
            have hhead_tl : tl.head? = some b := by rw [← hh', htl']; rfl
            have hadj_ab : G₀.Adj a b := by
              cases tl with
              | nil => simp at hhead_tl
              | cons c cs =>
                simp only [List.head?_cons, Option.some.injEq] at hhead_tl
                subst hhead_tl
                exact (List.isChain_cons_cons.mp hch).1
            exact ⟨hadj_ab, htl' ▸ hch'⟩
        · cases htl' : tl' with
          | nil =>
            have htl_nil : tl = [] := by
              cases tl with
              | nil => rfl
              | cons _ _ => rw [htl'] at hh'; simp at hh'
            simp [htl_nil]
          | cons b bs =>
            cases tl with
            | nil => rw [htl'] at hh'; simp at hh'
            | cons c cs =>
              simpa [htl'] using hl'
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem a (hsub' x hx')
        · intro i hi
          cases i with
          | zero =>
            cases tl' with
            | nil => simp at hi
            | cons b bs =>
              have hhead_tl : tl.head? = some b := by rw [← hh']; rfl
              cases tl with
              | nil => simp at hhead_tl
              | cons c cs =>
                simp only [List.head?_cons, Option.some.injEq] at hhead_tl
                exact ⟨0, by simp, rfl, by simp [hhead_tl]⟩
          | succ m =>
            obtain ⟨j, hj, h1, h2⟩ := hedge' m (by simp at hi; omega)
            exact ⟨j + 1, by simp; omega, by simpa using h1, by simpa using h2⟩

/-- Convert a simple directed `G₀`-list `l` into an `E.M`-walk with the same support. -/
private def walkMOfList {G₀ : Digraph V} {P : DirectedPath G₀} (E : SinglePathEmbed G₀ P)
    (l : List V) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G₀.Adj) :
    E.M.Walk (l.head hne) (l.getLast hne) :=
  walkOfAdjChain l hne fun i hi ↦ by
    have hadj := List.isChain_iff_getElem.mp hch i hi
    have hne_uv : l[i]'(by omega) ≠ l[i + 1]'hi := fun heq ↦ by
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
    exact E.adj_M hne_uv hadj

private lemma walkMOfList_support {G₀ : Digraph V} {P : DirectedPath G₀} (E : SinglePathEmbed G₀ P)
    (l : List V) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G₀.Adj) :
    (walkMOfList E l hne hnd hch).support = l :=
  walkOfAdjChain_support l hne _

private lemma walkMOfList_isPath {G₀ : Digraph V} {P : DirectedPath G₀} (E : SinglePathEmbed G₀ P)
    (l : List V) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G₀.Adj) :
    (walkMOfList E l hne hnd hch).IsPath :=
  walkOfAdjChain_isPath hne _ hnd

private lemma mem_edges_walkMOfList_iff {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) (l : List V) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G₀.Adj)
    (e : Sym2 V) :
    e ∈ (walkMOfList E l hne hnd hch).edges ↔
      ∃ i, ∃ hi : i + 1 < l.length, e = s(l[i]'(by omega), l[i + 1]'hi) :=
  mem_edges_walkOfAdjChain_iff l hne _ e

/-- The side region of `cycleCurve E.ν E.γ E.C`: `jordanInside` for `side = true`,
`jordanOutside` for `side = false`. -/
noncomputable def sideRegion {G₀ : Digraph V} {P : DirectedPath G₀} (E : SinglePathEmbed G₀ P)
    (side : Bool) : Set ℂ :=
  if side then jordanInside (cycleCurve E.ν E.γ E.C) else jordanOutside (cycleCurve E.ν E.γ E.C)

/-- Existence of a simple directed `G₀`-path from `P[a]` to `P[b]` (`a ≠ b`), internally disjoint
from `P`, whose open trace lies inside `E.sideRegion side`. -/
def IsSideWalk {G₀ : Digraph V} {P : DirectedPath G₀} (E : SinglePathEmbed G₀ P)
    (side : Bool) (a b : ℕ) : Prop :=
  ∃ (ha : a < P.verts.length) (hb : b < P.verts.length) (l : List V) (hne : l ≠ [])
    (hnd : l.Nodup) (hch : l.IsChain G₀.Adj),
    2 ≤ l.length ∧
    l.head hne = P.verts[a]'ha ∧
    l.getLast hne = P.verts[b]'hb ∧
    (∀ k, ∀ hk : k < l.length, 0 < k → k + 1 < l.length → l[k]'hk ∉ P.verts) ∧
    walkPath E.γ (walkMOfList E l hne hnd hch) '' Ioo (0 : unitInterval) 1 ⊆ sideRegion E side

lemma IsSideWalk.left_lt {G₀ : Digraph V} {P : DirectedPath G₀} {E : SinglePathEmbed G₀ P}
    {side : Bool} {a b : ℕ} (h : IsSideWalk E side a b) : a < P.verts.length :=
  h.choose

lemma IsSideWalk.right_lt {G₀ : Digraph V} {P : DirectedPath G₀} {E : SinglePathEmbed G₀ P}
    {side : Bool} {a b : ℕ} (h : IsSideWalk E side a b) : b < P.verts.length :=
  h.choose_spec.choose

/-- Every internally-disjoint-from-`P` simple directed `G₀`-path between indices `a, b` with
`|a - b| ≥ 2` lies strictly in `jordanInside` (`side = true`) or `jordanOutside` (`side = false`).
-/
lemma isSideWalk_of_internally_disjoint {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) {a b : ℕ} (ha : a < P.verts.length) (hb : b < P.verts.length)
    (hgap : a + 2 ≤ b ∨ b + 2 ≤ a)
    {l : List V} (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G₀.Adj)
    (hlen2 : 2 ≤ l.length) (hh : l.head hne = P.verts[a]'ha)
    (hl : l.getLast hne = P.verts[b]'hb)
    (hint : ∀ k, ∀ hk : k < l.length, 0 < k → k + 1 < l.length → l[k]'hk ∉ P.verts) :
    IsSideWalk E true a b ∨ IsSideWalk E false a b := by
  let w := walkMOfList E l hne hnd hch
  have hw_path : w.IsPath := walkMOfList_isPath E l hne hnd hch
  have hw_supp : w.support = l := walkMOfList_support E l hne hnd hch
  have hab_ne : l.head hne ≠ l.getLast hne := by
    rw [hh, hl]
    intro heq
    have := (List.Nodup.getElem_inj_iff P.nodup).mp heq; omega
  have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve E.planar E.hC
  set J := cycleCurve E.ν E.γ E.C
  -- Show `walkPath E.γ w '' Ioo 0 1` is disjoint from `J`!
  have hdisj : Disjoint (walkPath E.γ w '' Ioo (0 : unitInterval) 1) J := by
    refine Set.disjoint_left.mpr fun z hz_w hz_J ↦ ?_
    rw [E.planar.mem_walkPath_image_Ioo_iff hw_path hab_ne] at hz_w
    rcases hz_w with ⟨x, hx_supp, hx_ne1, hx_ne2, rfl⟩ | ⟨u, v, huv, he_w, hz_ioo⟩
    · rw [hw_supp] at hx_supp
      obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx_supp
      have hk0 : 0 < k := by
        by_contra h0; have hk0' : k = 0 := by omega
        exact hx_ne1 (by rw [← hxk, List.head_eq_getElem_zero]; congr 1)
      have hkl : k + 1 < l.length := by
        by_contra hge
        have hkeq : k = l.length - 1 := by omega
        exact hx_ne2 (by rw [← hxk, List.getLast_eq_getElem]; congr 1)
      have hx_notP : x ∉ P.verts := hxk ▸ hint k hk hk0 hkl
      -- Since `x` is an internal vertex of `l`, `x` is incident to a `G₀`-edge, so `x ∉ E.C`!
      have hx_notC : x ∉ E.C := by
        have hadj := List.isChain_iff_getElem.mp hch (k - 1) (by omega)
        have hstep := (E.avoid_rest _ _ hadj).2
        have hget : l[k - 1 + 1]'(by omega) = x := by
          convert hxk using 2; omega
        rw [hget] at hstep
        exact hstep.resolve_left hx_notP
      exact hx_notC ((ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff E.planar E.hC).mp hz_J)
    · -- Edge `s(u, v) ∈ w.edges` cannot belong to `cycleEdgeSet E.C`!
      have hnotC : s(u, v) ∉ cycleEdgeSet E.C := by
        intro heC
        have hmem_e := (mem_edges_walkOfAdjChain_iff l hne _ s(u, v)).mp he_w
        rcases hmem_e with ⟨k, hk, heq⟩
        have hu_C : u ∈ E.C := (mem_of_mem_cycleEdgeSet heC).1
        have hv_C : v ∈ E.C := (mem_of_mem_cycleEdgeSet heC).2
        have hadj_k : G₀.Adj (l[k]'(by omega)) (l[k + 1]'hk) :=
          List.isChain_iff_getElem.mp hch k hk
        have hlk_C : l[k]'(by omega) ∈ E.C := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> assumption
        have hlk1_C : l[k + 1]'hk ∈ E.C := by
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
        have hlk_P : l[k]'(by omega) ∈ P.verts :=
          (E.avoid_rest _ _ hadj_k).1.resolve_right (not_not.mpr hlk_C)
        have hlk1_P : l[k + 1]'hk ∈ P.verts :=
          (E.avoid_rest _ _ hadj_k).2.resolve_right (not_not.mpr hlk1_C)
        -- So `k` cannot be internal (`k = 0`) and `k + 1` cannot be internal (`k + 1 = l.length -
        -- 1`)!
        have hk0 : k = 0 := by
          by_contra hpos; exact hint k (by omega) (by omega) (by omega) hlk_P
        have hkl : k + 1 = l.length - 1 := by
          by_contra hlt; exact hint (k + 1) hk (by omega) (by omega) hlk1_P
        have h0_eq : l[k]'(by omega) = P.verts[a]'ha := by
          rw [← hh, List.head_eq_getElem_zero]; congr 1
        have h1_eq : l[k + 1]'hk = P.verts[b]'hb := by
          rw [← hl, List.getLast_eq_getElem]; congr 1
        rw [h0_eq, h1_eq] at heq
        exact E.notMem_cycleEdgeSet_of_gap ha hb hgap (heq ▸ heC)
      exact Set.disjoint_left.mp
        (ChenYuPlanar.IsPlanarDrawing.disjoint_image_Ioo_cycleCurve E.planar huv hnotC) hz_ioo hz_J
  have hconn : IsPreconnected (walkPath E.γ w '' Ioo (0 : unitInterval) 1) :=
    isPreconnected_Ioo.image (walkPath E.γ w) (walkPath E.γ w).continuous.continuousOn
  rcases hJC.subset_jordanInside_or_jordanOutside hconn hdisj with hin | hout
  · left; exact ⟨ha, hb, l, hne, hnd, hch, hlen2, hh, hl, hint, hin⟩
  · right; exact ⟨ha, hb, l, hne, hnd, hch, hlen2, hh, hl, hint, hout⟩

/-- **Core Planar Crossing Lemma for Section 4.2**: if two `IsSideWalk`s on the SAME `side` have
endpoints `(a₁, b₁)` and `(a₂, b₂)` whose 4 indices alternate along `P` (i.e.
`CurveSeparates J (ν P[a₁]) (ν P[b₁]) (ν P[a₂]) (ν P[b₂])`), then they share an internal vertex
`x ∉ P.verts`, yielding a new `IsSideWalk` on the SAME `side` from `a₁` to `b₂` (and from `a₂` to
`b₁`), provided the target gap is `≥ 1` (`a₁ ≠ b₂` and `a₂ ≠ b₁`). -/
lemma isSideWalk_cross_recombine {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) {side : Bool} {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : IsSideWalk E side a₁ b₁) (h2 : IsSideWalk E side a₂ b₂)
    (hsep : ∀ (ha1 : a₁ < P.verts.length) (hb1 : b₁ < P.verts.length)
        (ha2 : a₂ < P.verts.length) (hb2 : b₂ < P.verts.length),
      CurveSeparates (cycleCurve E.ν E.γ E.C)
        (E.ν (P.verts[a₁]'ha1)) (E.ν (P.verts[b₁]'hb1))
        (E.ν (P.verts[a₂]'ha2)) (E.ν (P.verts[b₂]'hb2))) :
    IsSideWalk E side a₁ b₂ ∧ IsSideWalk E side a₂ b₁ := by
  obtain ⟨ha1, hb1, l1, hne1, hnd1, hch1, hlen1, hh1, hl1, hint1, hside1⟩ := h1
  obtain ⟨ha2, hb2, l2, hne2, hnd2, hch2, hlen2, hh2, hl2, hint2, hside2⟩ := h2
  have hsep' := hsep ha1 hb1 ha2 hb2
  have hpair_ne := hsep'.pairwise_ne
  let w1 := walkMOfList E l1 hne1 hnd1 hch1
  let w2 := walkMOfList E l2 hne2 hnd2 hch2
  let α1 : _root_.Path (E.ν (P.verts[a₁]'ha1)) (E.ν (P.verts[b₁]'hb1)) :=
    (walkPath E.γ w1).cast (by rw [hh1]) (by rw [hl1])
  let α2 : _root_.Path (E.ν (P.verts[a₂]'ha2)) (E.ν (P.verts[b₂]'hb2)) :=
    (walkPath E.γ w2).cast (by rw [hh2]) (by rw [hl2])
  have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve E.planar E.hC
  -- Extract an intersection point in `Ioo 0 1 × Ioo 0 1` via `ArcCrossing`!
  have hex_ioo : ∃ s ∈ Ioo (0 : unitInterval) 1, ∃ t ∈ Ioo (0 : unitInterval) 1,
      walkPath E.γ w1 s = walkPath E.γ w2 t := by
    cases side
    · simp only [sideRegion, Bool.false_eq_true, ↓reduceIte, jordanOutside_def] at hside1 hside2
      have hside1' : α1 '' Ioo (0 : unitInterval) 1 ⊆
          (filledHull (cycleCurve E.ν E.γ E.C))ᶜ := by simpa [α1] using hside1
      have hside2' : α2 '' Ioo (0 : unitInterval) 1 ⊆
          (filledHull (cycleCurve E.ν E.γ E.C))ᶜ := by simpa [α2] using hside2
      obtain ⟨s, hs, t, ht, heq⟩ :=
        hJC.exists_mem_Ioo_eq_of_curveSeparates_compl_filledHull hsep' hside1' hside2'
      exact ⟨s, hs, t, ht, by simpa [α1, α2] using heq.1⟩
    · simp only [sideRegion, ↓reduceIte, jordanInside_def] at hside1 hside2
      have hside1' : α1 '' Ioo (0 : unitInterval) 1 ⊆
          filledHull (cycleCurve E.ν E.γ E.C) \ cycleCurve E.ν E.γ E.C := by
        simpa [α1] using hside1
      have hside2' : α2 '' Ioo (0 : unitInterval) 1 ⊆
          filledHull (cycleCurve E.ν E.γ E.C) \ cycleCurve E.ν E.γ E.C := by
        simpa [α2] using hside2
      obtain ⟨s, hs, t, ht, heq⟩ :=
        hJC.exists_mem_Ioo_eq_of_curveSeparates_filledHull_sdiff hsep' hside1' hside2'
      exact ⟨s, hs, t, ht, by simpa [α1, α2] using heq.1⟩
  -- Since endpoints are pairwise distinct, `range (walkPath w1) ∩ range (walkPath w2)` yields a
  -- shared vertex `x ∈ l1 ∩ l2` (necessarily internal to BOTH `l1` and `l2`!)
  obtain ⟨s0, hs0, t0, ht0, heq0⟩ := hex_ioo
  obtain ⟨x, hx1, hx2⟩ :=
    ChenYuPlanar.IsPlanarDrawing.exists_mem_support_of_range_walkPath_inter_nonempty E.planar
      (p := w1) (q := w2) ⟨walkPath E.γ w1 s0, ⟨s0, rfl⟩, ⟨t0, heq0.symm⟩⟩
  rw [walkMOfList_support] at hx1 hx2
  obtain ⟨i1, hi1, hx1_eq⟩ := List.getElem_of_mem hx1
  obtain ⟨i2, hi2, hx2_eq⟩ := List.getElem_of_mem hx2
  have hx_notP : x ∉ P.verts := by
    by_cases hi1_0 : i1 = 0
    · exfalso
      have hx_a1 : x = P.verts[a₁]'ha1 := by
        rw [← hx1_eq, ← hh1, List.head_eq_getElem_zero]; congr 1
      by_cases hi2_0 : i2 = 0
      · have hx_a2 : x = P.verts[a₂]'ha2 := by
          rw [← hx2_eq, ← hh2, List.head_eq_getElem_zero]; congr 1
        exact hpair_ne.2.1 (congrArg E.ν (hx_a1.symm.trans hx_a2))
      · by_cases hi2_l : i2 + 1 = l2.length
        · have hx_b2 : x = P.verts[b₂]'hb2 := by
            rw [← hx2_eq, ← hl2, List.getLast_eq_getElem]; congr 1; omega
          exact hpair_ne.2.2.1 (congrArg E.ν (hx_a1.symm.trans hx_b2))
        · exact hint2 i2 hi2 (by omega) (by omega) (hx2_eq.trans hx_a1 ▸ List.getElem_mem ha1)
    · by_cases hi1_l : i1 + 1 = l1.length
      · exfalso
        have hx_b1 : x = P.verts[b₁]'hb1 := by
          rw [← hx1_eq, ← hl1, List.getLast_eq_getElem]; congr 1; omega
        by_cases hi2_0 : i2 = 0
        · have hx_a2 : x = P.verts[a₂]'ha2 := by
            rw [← hx2_eq, ← hh2, List.head_eq_getElem_zero]; congr 1
          exact hpair_ne.2.2.2.1 (congrArg E.ν (hx_b1.symm.trans hx_a2))
        · by_cases hi2_l : i2 + 1 = l2.length
          · have hx_b2 : x = P.verts[b₂]'hb2 := by
              rw [← hx2_eq, ← hl2, List.getLast_eq_getElem]; congr 1; omega
            exact hpair_ne.2.2.2.2.1 (congrArg E.ν (hx_b1.symm.trans hx_b2))
          · exact hint2 i2 hi2 (by omega) (by omega) (hx2_eq.trans hx_b1 ▸ List.getElem_mem hb1)
      · exact hx1_eq ▸ hint1 i1 hi1 (by omega) (by omega)
  have hbd : ∀ (l : List V) (hne : l ≠ []) {i a b : ℕ} (hi : i < l.length)
      (ha : a < P.verts.length) (hb : b < P.verts.length),
      l[i]'hi = x → l.head hne = P.verts[a]'ha → l.getLast hne = P.verts[b]'hb →
      0 < i ∧ i + 1 < l.length := fun l hne i a b hi ha hb hx hh hl ↦ by
    refine ⟨?_, ?_⟩
    · by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      exact hx_notP (by rw [← hx, ← List.head_eq_getElem_zero hne, hh]; exact List.getElem_mem ha)
    · by_contra hge; have hil : i = l.length - 1 := by omega
      exact hx_notP (by
        rw [← hx, show l[i]'hi = l.getLast hne by rw [List.getLast_eq_getElem]; congr 1, hl]
        exact List.getElem_mem hb)
  have hi1_bounds := hbd l1 hne1 hi1 ha1 hb1 hx1_eq hh1 hl1
  have hi2_bounds := hbd l2 hne2 hi2 ha2 hb2 hx2_eq hh2 hl2
  -- Splice `la[0..ia]` with `lb[ib..end]` to build `IsSideWalk E side startIdx endIdx`.
  have splice : ∀ {sIdx eIdx : ℕ} (hs : sIdx < P.verts.length) (he : eIdx < P.verts.length)
      (hne_se : P.verts[sIdx]'hs ≠ P.verts[eIdx]'he)
      (la lb : List V) (hnea : la ≠ []) (hneb : lb ≠ [])
      (hnda : la.Nodup) (hndb : lb.Nodup) (hcha : la.IsChain G₀.Adj) (hchb : lb.IsChain G₀.Adj)
      (hna_ne : la.head hnea ≠ la.getLast hnea) (hnb_ne : lb.head hneb ≠ lb.getLast hneb)
      (hha : la.head hnea = P.verts[sIdx]'hs) (hlb : lb.getLast hneb = P.verts[eIdx]'he)
      (hinta : ∀ k, ∀ hk : k < la.length, 0 < k → k + 1 < la.length → la[k]'hk ∉ P.verts)
      (hintb : ∀ k, ∀ hk : k < lb.length, 0 < k → k + 1 < lb.length → lb[k]'hk ∉ P.verts)
      (hsidea : walkPath E.γ (walkMOfList E la hnea hnda hcha) '' Ioo 0 1 ⊆ sideRegion E side)
      (hsideb : walkPath E.γ (walkMOfList E lb hneb hndb hchb) '' Ioo 0 1 ⊆ sideRegion E side)
      (ia ib : ℕ) (hia : ia < la.length) (hib : ib < lb.length)
      (hia_b : 0 < ia ∧ ia + 1 < la.length) (hib_b : 0 < ib ∧ ib + 1 < lb.length)
      (hxa : la[ia]'hia = x) (hxb : lb[ib]'hib = x),
      IsSideWalk E side sIdx eIdx := by
    intro sIdx eIdx hs he hne_se la lb hnea hneb hnda hndb hcha hchb hna_ne hnb_ne hha hlb
      hinta hintb hsidea hsideb ia ib hia hib hia_b hib_b hxa hxb
    let raw := la.take ia ++ lb.drop ib
    have htlen : (la.take ia).length = ia := by rw [List.length_take, Nat.min_eq_left hia.le]
    have htake_ne : la.take ia ≠ [] := fun h0 ↦ by
      have := congrArg List.length h0; simp [htlen] at this; omega
    have hraw_head : raw.head? = some (P.verts[sIdx]'hs) := by
      dsimp only [raw]
      rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_take,
        ite_eq_right_iff.mpr (fun _ ↦ by omega), List.head?_eq_some_head hnea, hha]
    have hraw_last : raw.getLast? = some (P.verts[eIdx]'he) := by
      have hdrop_ne : lb.drop ib ≠ [] := fun h0 ↦ by
        have := congrArg List.length h0; simp at this; omega
      dsimp only [raw]
      rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop,
        ite_eq_right_iff.mpr (fun _ ↦ by omega), List.getLast?_eq_some_getLast hneb, hlb]
    have hraw_chain : raw.IsChain G₀.Adj := by
      rw [List.isChain_iff_getElem]
      intro k hk
      simp only [raw, List.length_append, htlen, List.length_drop] at hk
      dsimp only [raw]
      by_cases h1 : k + 1 < ia
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take, List.getElem_take]
        exact List.isChain_iff_getElem.mp hcha k (by omega)
      · by_cases h2 : k + 1 = ia
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            List.getElem_take, List.getElem_drop]
          have hsub0 : k + 1 - (la.take ia).length = 0 := by omega
          simp only [hsub0, add_zero, hxb]
          have hprev := List.isChain_iff_getElem.mp hcha k (by omega)
          simpa [h2, hxa] using hprev
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_drop, List.getElem_drop]
          have hprev := List.isChain_iff_getElem.mp hchb (ib + (k - ia)) (by omega)
          convert hprev using 2 <;> omega
    obtain ⟨l, hnd, hch, hh, hl, hsub, hedge⟩ := simplify_list_preserve_edges raw hraw_chain
    rw [hraw_head] at hh; rw [hraw_last] at hl
    have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hh
    have hh' : l.head hne = P.verts[sIdx]'hs :=
      Option.some.inj ((List.head?_eq_some_head hne).symm.trans hh)
    have hl' : l.getLast hne = P.verts[eIdx]'he :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hl)
    have hlen2 : 2 ≤ l.length := by
      cases l with
      | nil => exact (hne rfl).elim
      | cons u tl =>
        cases tl with
        | nil =>
          simp only [List.head_cons, List.getLast_singleton] at hh' hl'
          exact (hne_se (hh'.symm.trans hl')).elim
        | cons _ _ => simp
    have hint : ∀ k, ∀ hk : k < l.length, 0 < k → k + 1 < l.length → l[k]'hk ∉ P.verts := by
      intro k hk hk0 hkl
      rcases List.mem_append.mp (hsub (l[k]'hk) (List.getElem_mem hk)) with hmem_a | hmem_b
      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem_a
        rw [htlen] at hj; rw [List.getElem_take] at hget
        by_cases hj0 : j = 0
        · exfalso; subst hj0
          have heq : l[k]'hk = l[0]'(by omega) := by
            rw [← hget, ← List.head_eq_getElem_zero hnea, hha, ← hh', List.head_eq_getElem_zero hne]
          have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        · exact hget ▸ hinta j (by omega) (by omega) (by omega)
      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem_b
        rw [List.length_drop] at hj; rw [List.getElem_drop] at hget
        by_cases hj_last : ib + j + 1 = lb.length
        · exfalso
          have hjl : ib + j = lb.length - 1 := by omega
          have heq : l[k]'hk = l[l.length - 1]'(by omega) := by
            rw [← hget, show lb[ib + j]'(by omega) = lb.getLast hneb by
              rw [List.getLast_eq_getElem]; congr 1, hlb, ← hl', List.getLast_eq_getElem]
          have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        · exact hget ▸ hintb (ib + j) (by omega) (by omega) (by omega)
    refine ⟨hs, he, l, hne, hnd, hch, hlen2, hh', hl', hint, ?_⟩
    intro z hz
    let wl := walkMOfList E l hne hnd hch
    let wa := walkMOfList E la hnea hnda hcha
    let wb := walkMOfList E lb hneb hndb hchb
    have hwl_ne : l.head hne ≠ l.getLast hne := by rw [hh', hl']; exact hne_se
    rw [E.planar.mem_walkPath_image_Ioo_iff (walkMOfList_isPath E l hne hnd hch) hwl_ne] at hz
    rcases hz with ⟨y, hy_supp, hy_ne1, hy_ne2, rfl⟩ | ⟨u, v, huv, he_wl, hz_ioo⟩
    · rw [walkMOfList_support] at hy_supp
      rcases List.mem_append.mp (hsub y hy_supp) with hy_a | hy_b
      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hy_a
        rw [htlen] at hj; rw [List.getElem_take] at hget
        have hj0 : 0 < j := by
          by_contra h0
          have hj0' : j = 0 := by omega
          subst hj0'
          exact hy_ne1 (by rw [← hget, ← List.head_eq_getElem_zero hnea, hha, ← hh'])
        have hy_a_supp : y ∈ wa.support := by
          rw [walkMOfList_support]; exact hget ▸ List.getElem_mem (by omega)
        have hy_ne_a1 : y ≠ la.head hnea := fun h ↦ by
          rw [← hget, List.head_eq_getElem_zero] at h
          have := (List.Nodup.getElem_inj_iff hnda).mp h; omega
        have hy_ne_a2 : y ≠ la.getLast hnea := fun h ↦ by
          rw [← hget, List.getLast_eq_getElem] at h
          have := (List.Nodup.getElem_inj_iff hnda).mp h; omega
        exact hsidea ((E.planar.mem_walkPath_image_Ioo_iff
          (walkMOfList_isPath E la hnea hnda hcha) hna_ne).mpr
          (Or.inl ⟨y, hy_a_supp, hy_ne_a1, hy_ne_a2, rfl⟩))
      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hy_b
        rw [List.length_drop] at hj; rw [List.getElem_drop] at hget
        have hj_last : ib + j + 1 < lb.length := by
          by_contra hge; have hjl : ib + j = lb.length - 1 := by omega
          exact hy_ne2 (by
            rw [← hget, show lb[ib + j]'(by omega) = lb.getLast hneb by
              rw [List.getLast_eq_getElem]; congr 1, hlb, ← hl'])
        have hy_b_supp : y ∈ wb.support := by
          rw [walkMOfList_support]; exact hget ▸ List.getElem_mem (by omega)
        have hy_ne_b1 : y ≠ lb.head hneb := fun h ↦ by
          rw [← hget, List.head_eq_getElem_zero] at h
          have := (List.Nodup.getElem_inj_iff hndb).mp h; omega
        have hy_ne_b2 : y ≠ lb.getLast hneb := fun h ↦ by
          rw [← hget, List.getLast_eq_getElem] at h
          have := (List.Nodup.getElem_inj_iff hndb).mp h; omega
        exact hsideb ((E.planar.mem_walkPath_image_Ioo_iff
          (walkMOfList_isPath E lb hneb hndb hchb) hnb_ne).mpr
          (Or.inl ⟨y, hy_b_supp, hy_ne_b1, hy_ne_b2, rfl⟩))
    · obtain ⟨k, hk, heq_e⟩ := (mem_edges_walkOfAdjChain_iff l hne _ s(u, v)).mp he_wl
      obtain ⟨j, hj, h1j, h2j⟩ := hedge k hk
      simp only [raw, List.length_append, htlen, List.length_drop] at hj
      have he_or : s(u, v) ∈ wa.edges ∨ s(u, v) ∈ wb.edges := by
        by_cases h1 : j + 1 < ia
        · left; rw [mem_edges_walkMOfList_iff]
          refine ⟨j, by omega, ?_⟩
          rw [heq_e, h1j, h2j]; dsimp only [raw]
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_take, List.getElem_take]
        · by_cases h2 : j + 1 = ia
          · left; rw [mem_edges_walkMOfList_iff]
            refine ⟨j, by omega, ?_⟩
            rw [heq_e, h1j, h2j]; dsimp only [raw]
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
              List.getElem_take, List.getElem_drop]
            simp only [h2, htlen, Nat.sub_self, add_zero, hxb, ← hxa]
          · right; rw [mem_edges_walkMOfList_iff]
            refine ⟨ib + (j - ia), by omega, ?_⟩
            rw [heq_e, h1j, h2j]; dsimp only [raw]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
            have h1' : ib + (j - (la.take ia).length) = ib + (j - ia) := by omega
            have h2' : ib + (j + 1 - (la.take ia).length) = ib + (j - ia) + 1 := by omega
            simp only [h1', h2']
      rcases he_or with hea | heb
      · exact hsidea ((E.planar.mem_walkPath_image_Ioo_iff
          (walkMOfList_isPath E la hnea hnda hcha) hna_ne).mpr
          (Or.inr ⟨u, v, huv, hea, hz_ioo⟩))
      · exact hsideb ((E.planar.mem_walkPath_image_Ioo_iff
          (walkMOfList_isPath E lb hneb hndb hchb) hnb_ne).mpr
          (Or.inr ⟨u, v, huv, heb, hz_ioo⟩))
  have h1_ne : l1.head hne1 ≠ l1.getLast hne1 := by
    rw [hh1, hl1]; exact fun h ↦ hpair_ne.1 (congrArg E.ν h)
  have h2_ne : l2.head hne2 ≠ l2.getLast hne2 := by
    rw [hh2, hl2]; exact fun h ↦ hpair_ne.2.2.2.2.2 (congrArg E.ν h)
  exact ⟨splice ha1 hb2 (fun h ↦ hpair_ne.2.2.1 (congrArg E.ν h))
      l1 l2 hne1 hne2 hnd1 hnd2 hch1 hch2 h1_ne h2_ne hh1 hl2 hint1 hint2 hside1 hside2
      i1 i2 hi1 hi2 hi1_bounds hi2_bounds hx1_eq hx2_eq,
    splice ha2 hb1 (fun h ↦ hpair_ne.2.2.2.1 (congrArg E.ν h.symm))
      l2 l1 hne2 hne1 hnd2 hnd1 hch2 hch1 h2_ne h1_ne hh2 hl1 hint2 hint1 hside2 hside1
      i2 i1 hi2 hi1 hi2_bounds hi1_bounds hx2_eq hx1_eq⟩

/-- Helper: four indices `i < j < k < l` along `P` satisfy `CurveSeparates` on `cycleCurve E.C`. -/
lemma SinglePathEmbed.curveSeparates_of_lt4 {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < P.verts.length) :
    CurveSeparates (cycleCurve E.ν E.γ E.C)
      (E.ν (P.verts[i]'(by omega))) (E.ν (P.verts[k]'(by omega)))
      (E.ν (P.verts[j]'(by omega))) (E.ν (P.verts[l]'hl)) := by
  have h := ChenYuPlanar.IsPlanarDrawing.curveSeparates_cycleCurve E.planar E.hC
    (i := E.off + i) (j := E.off + j) (k := E.off + k) (l := E.off + l)
    (by omega) (by omega) (by omega) (by have := E.sub_C; omega)
  simpa only [E.get_eq i (by omega), E.get_eq j (by omega), E.get_eq k (by omega),
    E.get_eq l hl] using h

end SinglePathSetup

section BypassAndByway

variable {V : Type*}

/-- Reachability from `P[u]` to `P[v]` in `G₀ \ {P[f]}` from an `IsSideWalk`. -/
lemma ftReachable_of_isSideWalk {G₀ : Digraph V} {P : DirectedPath G₀}
    {E : SinglePathEmbed G₀ P} {side : Bool} {a b fi : ℕ}
    (hsw : IsSideWalk E side a b) (hfi : fi < P.verts.length) (haf : a ≠ fi) (hbf : b ≠ fi) :
    FTReachable G₀ (P.verts[a]'hsw.left_lt) (P.verts[b]'hsw.right_lt) (P.verts[fi]'hfi) := by
  obtain ⟨ha, hb, l, hne, hnd, hch, _, hh, hl, hint, _⟩ := hsw
  rw [ftReachable_iff, reachableIn_iff_exists_list]
  refine ⟨l, hch, (List.head?_eq_some_head hne).trans (congrArg some hh),
    (List.getLast?_eq_some_getLast hne).trans (congrArg some hl), fun v hv heq ↦ ?_⟩
  have hveq : v = P.verts[fi]'hfi := heq
  subst hveq
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hv
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : P.verts[a]'ha = P.verts[fi]'hfi := by
      rw [← hh, List.head_eq_getElem_zero, hget]
    exact haf ((List.Nodup.getElem_inj_iff P.nodup).mp h0)
  · by_cases hkl : k + 1 = l.length
    · have hl' : P.verts[b]'hb = P.verts[fi]'hfi := by
        rw [← hl, List.getLast_eq_getElem]; simpa [show l.length - 1 = k by omega] using hget
      exact hbf ((List.Nodup.getElem_inj_iff P.nodup).mp hl')
    · exact hint k hk (by omega) (by omega) (hget ▸ List.getElem_mem hfi)

/-- Finite set of all bypasses `(u, v)` (`v < fi < u`) on `side` of `P`. -/
noncomputable def bypassSet {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) (side : Bool) (fi : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range P.verts.length) ×ˢ (Finset.range P.verts.length)).filter fun p ↦
    p.2 < fi ∧ fi < p.1 ∧ IsSideWalk E side p.1 p.2

/-- The largest bypass `(u_*, v_*)` (`v_* < fi < u_*`) on `side` maximizing `u_* - v_*`. -/
noncomputable def maxBypass {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) (side : Bool) (fi : ℕ) : Option (ℕ × ℕ) :=
  if h : (bypassSet E side fi).Nonempty then
    some (Finset.exists_max_image (bypassSet E side fi) (fun p ↦ p.1 - p.2) h).choose
  else none

/-- **Bypass Dominance (`main.tex` L405)**: every bypass `(r', r)` (`r < fi < r'`) on `side` is
completely nested inside `maxBypass E side fi = some (u_*, v_*)`, i.e., `v_* ≤ r` and `r' ≤ u_*`. -/
theorem maxBypass_dominates {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) {side : Bool} {fi r' r : ℕ}
    (hr : r < fi) (hr' : fi < r') (hsw : IsSideWalk E side r' r) :
    ∃ u v : ℕ, maxBypass E side fi = some (u, v) ∧
      v < fi ∧ fi < u ∧ u < P.verts.length ∧ IsSideWalk E side u v ∧
      v ≤ r ∧ r' ≤ u := by
  classical
  have hr'_lt : r' < P.verts.length := hsw.left_lt
  have hr_lt : r < P.verts.length := hsw.right_lt
  have hmem_r : (r', r) ∈ bypassSet E side fi :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr'_lt,
      Finset.mem_range.mpr hr_lt⟩, hr, hr', hsw⟩
  have hne : (bypassSet E side fi).Nonempty := ⟨(r', r), hmem_r⟩
  set best := (Finset.exists_max_image (bypassSet E side fi) (fun p ↦ p.1 - p.2) hne).choose
  have hspec := (Finset.exists_max_image (bypassSet E side fi) (fun p ↦ p.1 - p.2) hne).choose_spec
  change best ∈ bypassSet E side fi ∧
      ∀ y ∈ bypassSet E side fi, y.1 - y.2 ≤ best.1 - best.2 at hspec
  have hbest_eq : maxBypass E side fi = some best := by simp [maxBypass, hne, best]
  have hbest_f := Finset.mem_filter.mp hspec.1
  have hu_lt : best.1 < P.verts.length := (Finset.mem_range.mp (Finset.mem_product.mp hbest_f.1).1)
  have hv_lt : best.2 < P.verts.length := (Finset.mem_range.mp (Finset.mem_product.mp hbest_f.1).2)
  obtain ⟨hv_f, hf_u, hsw_best⟩ := hbest_f.2
  have hmax : ∀ a b, b < fi → fi < a → IsSideWalk E side a b → a - b ≤ best.1 - best.2 := by
    intro a b hbf hfa hsw'
    have hmem' : (a, b) ∈ bypassSet E side fi :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hsw'.left_lt,
        Finset.mem_range.mpr hsw'.right_lt⟩, hbf, hfa, hsw'⟩
    exact hspec.2 (a, b) hmem'
  refine ⟨best.1, best.2, hbest_eq, hv_f, hf_u, hu_lt, hsw_best, ?_, ?_⟩
  · by_contra hgt
    have hrv : r < best.2 := by omega
    by_cases hru : r' < best.1
    · -- `r < best.2 < r' < best.1`: crossing gives bypass `(best.1, r)` larger than `best`!
      have hcross := (isSideWalk_cross_recombine E hsw_best hsw fun _ _ _ _ ↦ by
        have h := E.curveSeparates_of_lt4 hrv (lt_trans hv_f hr') hru hu_lt
        rw [curveSeparates_swap_left, curveSeparates_swap_right] at h
        exact (ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve E.planar E.hC)
          |>.curveSeparates_comm.mp h).1
      have := hmax best.1 r hr hf_u hcross
      omega
    · have := hmax r' r hr hr' hsw; omega
  · by_contra hgt
    have hur' : best.1 < r' := by omega
    by_cases hvr : best.2 < r
    · -- `best.2 < r < best.1 < r'`: crossing gives bypass `(r', best.2)` larger than `best`!
      have hcross := (isSideWalk_cross_recombine E hsw_best hsw fun _ _ _ _ ↦ by
        have h := E.curveSeparates_of_lt4 hvr (lt_trans hr hf_u) hur' hr'_lt
        rwa [curveSeparates_swap_left, curveSeparates_swap_right] at h).2
      have := hmax r' best.2 hv_f hr' hcross
      omega
    · have := hmax r' r hr hr' hsw; omega

/-- Finite set of all byways `(u, v)` (`u < fi < v`) on `side` of `P`. -/
noncomputable def bywaySet {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) (side : Bool) (fi : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range P.verts.length) ×ˢ (Finset.range P.verts.length)).filter fun p ↦
    p.1 < fi ∧ fi < p.2 ∧ IsSideWalk E side p.1 p.2

/-- The smallest byway `(u_*, v_*)` (`u_* < fi < v_*`) on `side` minimizing `v_* - u_*`. -/
noncomputable def minByway {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) (side : Bool) (fi : ℕ) : Option (ℕ × ℕ) :=
  if h : (bywaySet E side fi).Nonempty then
    some (Finset.exists_min_image (bywaySet E side fi) (fun p ↦ p.2 - p.1) h).choose
  else none

/-- **Byway Dominance (`main.tex` L426)**: every byway `(r', r)` (`r' < fi < r`) on `side` contains
`minByway E side fi = some (u_*, v_*)`, i.e., `r' ≤ u_*` and `v_* ≤ r`. -/
theorem minByway_dominates {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) {side : Bool} {fi r' r : ℕ}
    (hr' : r' < fi) (hr : fi < r) (hsw : IsSideWalk E side r' r) :
    ∃ u v : ℕ, minByway E side fi = some (u, v) ∧
      u < fi ∧ fi < v ∧ v < P.verts.length ∧ IsSideWalk E side u v ∧
      r' ≤ u ∧ v ≤ r := by
  classical
  have hne : (bywaySet E side fi).Nonempty :=
    ⟨(r', r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hsw.left_lt,
      Finset.mem_range.mpr hsw.right_lt⟩, hr', hr, hsw⟩⟩
  set best := (Finset.exists_min_image (bywaySet E side fi) (fun p ↦ p.2 - p.1) hne).choose
  have hspec := (Finset.exists_min_image (bywaySet E side fi) (fun p ↦ p.2 - p.1) hne).choose_spec
  change best ∈ bywaySet E side fi ∧ ∀ y ∈ bywaySet E side fi, best.2 - best.1 ≤ y.2 - y.1 at hspec
  have hbest_f := Finset.mem_filter.mp hspec.1
  have hv_lt : best.2 < P.verts.length := Finset.mem_range.mp (Finset.mem_product.mp hbest_f.1).2
  obtain ⟨hu_f, hf_v, hsw_best⟩ := hbest_f.2
  have hmin : ∀ a b, a < fi → fi < b → IsSideWalk E side a b → best.2 - best.1 ≤ b - a :=
    fun a b haf hfb hsw' ↦ hspec.2 (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hsw'.left_lt, Finset.mem_range.mpr hsw'.right_lt⟩, haf, hfb, hsw'⟩)
  refine ⟨best.1, best.2, by simp [minByway, hne, best], hu_f, hf_v, hv_lt, hsw_best, ?_, ?_⟩
  · by_contra hgt; have hur' : best.1 < r' := by omega
    by_cases hvr : best.2 < r
    · have := hmin r' best.2 hr' hf_v (isSideWalk_cross_recombine E hsw_best hsw fun _ _ _ _ ↦
        E.curveSeparates_of_lt4 hur' (lt_trans hr' hf_v) hvr hsw.right_lt).2
      omega
    · have := hmin r' r hr' hr hsw; omega
  · by_contra hgt; have hrv : r < best.2 := by omega
    by_cases hru : r' < best.1
    · have := hmin best.1 r hu_f hr (isSideWalk_cross_recombine E hsw_best hsw fun _ _ _ _ ↦
        (ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve E.planar E.hC)
          |>.curveSeparates_comm.mp
          (E.curveSeparates_of_lt4 hru (lt_trans hu_f hr) hrv hv_lt)).1
      omega
    · have := hmin r' r hr' hr hsw; omega

end BypassAndByway

section SecondaryLabel

variable {V : Type*}

/-- Pure-data summary of a bypass or byway stored in `f`'s secondary label:
`(testEnd, firstBefore, firstAfter)`, where `testEnd` is the endpoint compared against `p'`
(`u_*` for a bypass or byway), `firstBefore` is the first index `< f` reachable in `G₀ \ {f}` from
the bypass/byway, and `firstAfter` is the first index `> f` reachable in `G₀ \ {f}`. -/
structure CrossingEntry where
  /-- Reachability threshold index `u_*` on `P` for entering this bypass or byway. -/
  testEnd : ℕ
  /-- Earliest vertex index `< f` on `P` reachable in `G₀ \ {f}` from the bypass or byway. -/
  firstBefore : Option ℕ
  /-- Earliest vertex index `> f` on `P` reachable in `G₀ \ {f}` from the bypass or byway. -/
  firstAfter : Option ℕ
  deriving DecidableEq

/-- Pure-data $O(\log |P|)$-word secondary label for a vertex at index `idx` on `P`
(Section 4.2, `main.tex` L402--444). -/
structure SecondaryVertexLabel where
  /-- Index of the vertex along `P`. -/
  idx : ℕ
  /-- Forward Section 4.1 nested detour chain on `P`. -/
  auxFwd : List ((ℕ × ℕ) × Option (ℕ × ℕ))
  /-- Reversed Section 4.1 nested detour chain on `P`. -/
  auxRev : List ((ℕ × ℕ) × Option (ℕ × ℕ))
  /-- Crossing entry for the largest left-side bypass of this vertex. -/
  bypassLeft : Option CrossingEntry
  /-- Crossing entry for the largest right-side bypass of this vertex. -/
  bypassRight : Option CrossingEntry
  /-- Crossing entry for the smallest left-side byway of this vertex. -/
  bywayLeft : Option CrossingEntry
  /-- Crossing entry for the smallest right-side byway of this vertex. -/
  bywayRight : Option CrossingEntry
  deriving DecidableEq

/-- First index `< fi` on `P` reachable from `u` in `G₀ \ {P[fi]}`. -/
noncomputable def firstBeforeFT (G₀ : Digraph V) (P : DirectedPath G₀) (u : V) (fi : ℕ)
    (hfi : fi < P.verts.length) : Option ℕ := by
  classical
  exact if h : ∃ i, ∃ hi : i < P.verts.length, i < fi ∧
      FTReachable G₀ u (P.verts[i]'hi) (P.verts[fi]'hfi) then some (Nat.find h) else none

/-- First index `> fi` on `P` reachable from `u` in `G₀ \ {P[fi]}`. -/
noncomputable def firstAfterFT (G₀ : Digraph V) (P : DirectedPath G₀) (u : V) (fi : ℕ)
    (hfi : fi < P.verts.length) : Option ℕ := by
  classical
  exact if h : ∃ i, ∃ hi : i < P.verts.length, fi < i ∧
      FTReachable G₀ u (P.verts[i]'hi) (P.verts[fi]'hfi) then some (Nat.find h) else none

lemma firstBeforeFT_eq_some_iff {G₀ : Digraph V} {P : DirectedPath G₀} {u : V} {fi i : ℕ}
    (hfi : fi < P.verts.length) :
    firstBeforeFT G₀ P u fi hfi = some i ↔
      ∃ hi : i < P.verts.length, i < fi ∧ FTReachable G₀ u (P.verts[i]'hi) (P.verts[fi]'hfi) ∧
        ∀ j, ∀ hj : j < P.verts.length, j < fi →
          FTReachable G₀ u (P.verts[j]'hj) (P.verts[fi]'hfi) → i ≤ j := by
  classical
  simp only [firstBeforeFT]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      obtain ⟨hi, hlt, hr⟩ := Nat.find_spec h
      exact ⟨hi, hlt, hr, fun j hj hjl hrj ↦ Nat.find_min' h ⟨hj, hjl, hrj⟩⟩
    · rintro ⟨hi, hlt, hr, hmin⟩
      exact le_antisymm (Nat.find_min' h ⟨hi, hlt, hr⟩)
        (hmin _ (Nat.find_spec h).1 (Nat.find_spec h).2.1 (Nat.find_spec h).2.2)
  · simp only [false_iff]
    rintro ⟨hi, hlt, hr, _⟩
    exact h ⟨i, hi, hlt, hr⟩

lemma firstAfterFT_eq_some_iff {G₀ : Digraph V} {P : DirectedPath G₀} {u : V} {fi i : ℕ}
    (hfi : fi < P.verts.length) :
    firstAfterFT G₀ P u fi hfi = some i ↔
      ∃ hi : i < P.verts.length, fi < i ∧ FTReachable G₀ u (P.verts[i]'hi) (P.verts[fi]'hfi) ∧
        ∀ j, ∀ hj : j < P.verts.length, fi < j →
          FTReachable G₀ u (P.verts[j]'hj) (P.verts[fi]'hfi) → i ≤ j := by
  classical
  simp only [firstAfterFT]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      obtain ⟨hi, hgt, hr⟩ := Nat.find_spec h
      exact ⟨hi, hgt, hr, fun j hj hjg hrj ↦ Nat.find_min' h ⟨hj, hjg, hrj⟩⟩
    · rintro ⟨hi, hgt, hr, hmin⟩
      exact le_antisymm (Nat.find_min' h ⟨hi, hgt, hr⟩)
        (hmin _ (Nat.find_spec h).1 (Nat.find_spec h).2.1 (Nat.find_spec h).2.2)
  · simp only [false_iff]
    rintro ⟨hi, hgt, hr, _⟩
    exact h ⟨i, hi, hgt, hr⟩

lemma firstBeforeFT_eq_none_iff {G₀ : Digraph V} {P : DirectedPath G₀} {u : V} {fi : ℕ}
    (hfi : fi < P.verts.length) :
    firstBeforeFT G₀ P u fi hfi = none ↔
      ∀ j, ∀ hj : j < P.verts.length, j < fi →
        ¬ FTReachable G₀ u (P.verts[j]'hj) (P.verts[fi]'hfi) := by
  classical
  simp only [firstBeforeFT]
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨i, hi, hlt, hr⟩ := h
    exact ⟨i, hi, hlt, hr⟩
  · simp only [true_iff]
    intro j hj hlt hr
    exact h ⟨j, hj, hlt, hr⟩

lemma firstAfterFT_eq_none_iff {G₀ : Digraph V} {P : DirectedPath G₀} {u : V} {fi : ℕ}
    (hfi : fi < P.verts.length) :
    firstAfterFT G₀ P u fi hfi = none ↔
      ∀ j, ∀ hj : j < P.verts.length, fi < j →
        ¬ FTReachable G₀ u (P.verts[j]'hj) (P.verts[fi]'hfi) := by
  classical
  simp only [firstAfterFT]
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨i, hi, hgt, hr⟩ := h
    exact ⟨i, hi, hgt, hr⟩
  · simp only [true_iff]
    intro j hj hgt hr
    exact h ⟨j, hj, hgt, hr⟩

private noncomputable def mkBypassEntry {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) (side : Bool) (fi : ℕ) (hfi : fi < P.verts.length) :
    Option CrossingEntry :=
  match maxBypass E side fi with
  | none => none
  | some (u, _) =>
    if hu : u < P.verts.length then
      some ⟨u, firstBeforeFT G₀ P (P.verts[u]'hu) fi hfi,
        firstAfterFT G₀ P (P.verts[u]'hu) fi hfi⟩
    else none

private noncomputable def mkBywayEntry {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) (side : Bool) (fi : ℕ) (hfi : fi < P.verts.length) :
    Option CrossingEntry :=
  match minByway E side fi with
  | none => none
  | some (u, v) =>
    if hv : v < P.verts.length then
      some ⟨u, firstBeforeFT G₀ P (P.verts[v]'hv) fi hfi,
        firstAfterFT G₀ P (P.verts[v]'hv) fi hfi⟩
    else none

/-- Construct the $O(\log |P|)$-word `SecondaryVertexLabel` of `P[x]` (Section 4.2). -/
noncomputable def secondaryLabel {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) (x : ℕ) (hx : x < P.verts.length) : SecondaryVertexLabel where
  idx := x
  auxFwd := nestedChain (detourIntervals G₀ P) P.verts.length x
  auxRev := nestedChain (detourIntervalsRev G₀ P) P.verts.length x
  bypassLeft := mkBypassEntry E true x hx
  bypassRight := mkBypassEntry E false x hx
  bywayLeft := mkBywayEntry E true x hx
  bywayRight := mkBywayEntry E false x hx

/-- Pure-data Section 4.2 query (`main.tex` L418, L422, L431, L443): given `SecondaryVertexLabel`s
`lb` of `b` and `lf` of `f` (`b ≠ f`) and `wantAfter : Bool` (`false` for first vertex `< f`,
`true` for first vertex `> f`), returns the exact index on `P` (or `none`). -/
@[expose] def secondaryQuery (lb lf : SecondaryVertexLabel) (wantAfter : Bool) : Option ℕ :=
  if lf.idx < lb.idx then
    let p' := auxQuery (lb.idx, lb.auxFwd) (lf.idx, lf.auxFwd)
    let cL := match lf.bypassLeft with
      | none => none
      | some e => if p' ≤
        e.testEnd then (if wantAfter then e.firstAfter else e.firstBefore) else none
    let cR := match lf.bypassRight with
      | none => none
      | some e => if p' ≤
        e.testEnd then (if wantAfter then e.firstAfter else e.firstBefore) else none
    let best := optMin cL cR
    if wantAfter then optMin (some p') best else best
  else
    let p' := auxQuery (lb.idx, lb.auxRev) (lf.idx, lf.auxRev)
    let cL := match lf.bywayLeft with
      | none => none
      | some e => if p' ≤
        e.testEnd then (if wantAfter then e.firstAfter else e.firstBefore) else none
    let cR := match lf.bywayRight with
      | none => none
      | some e => if p' ≤
        e.testEnd then (if wantAfter then e.firstAfter else e.firstBefore) else none
    let best := optMin cL cR
    if wantAfter then best else optMin (some p') best

/-- Unified path-splitting helper: given a simple `G₀ \ {P[fi]}` path from `P[bi]` (`bi ≠ fi`) to
`P[q]`, either it never visits the opposite side of `fi` (characterized by `cross : ℕ → Prop`), or
it decomposes at its first visit to the opposite side into a same-side prefix, a side-walk crossing
`fi`, and a `G₀ \ {P[fi]}` suffix. -/
private lemma split_first_cross {G₀ : Digraph V} {P : DirectedPath G₀}
    {E : SinglePathEmbed G₀ P} {bi fi q : ℕ} {cross : ℕ → Prop}
    (hbi : bi < P.verts.length) (hfi : fi < P.verts.length) (hq : q < P.verts.length)
    (hbi_nc : ¬ cross bi) (hgap : ∀ r' r, ¬ cross r' → r' ≠ fi → cross r → r' + 2 ≤ r ∨ r + 2 ≤ r')
    (hreach : FTReachable G₀ (P.verts[bi]'hbi) (P.verts[q]'hq) (P.verts[fi]'hfi)) :
    ReachableIn G₀
      {v | ∀ j, ∀ hj : j < P.verts.length, (j = fi ∨ cross j) → v ≠ P.verts[j]'hj}
      (P.verts[bi]'hbi) (P.verts[q]'hq) ∨
    ∃ (r' r : ℕ) (hr' : r' < P.verts.length) (hr : r < P.verts.length),
      ¬ cross r' ∧ r' ≠ fi ∧ cross r ∧
      ReachableIn G₀
        {v | ∀ j, ∀ hj : j < P.verts.length, (j = fi ∨ cross j) → v ≠ P.verts[j]'hj}
        (P.verts[bi]'hbi) (P.verts[r']'hr') ∧
      (IsSideWalk E true r' r ∨ IsSideWalk E false r' r) ∧
      FTReachable G₀ (P.verts[r]'hr) (P.verts[q]'hq) (P.verts[fi]'hfi) := by
  classical
  rw [ftReachable_iff] at hreach
  obtain ⟨l, hnd, hch, hh, hl, hS⟩ := reachableIn_iff_exists_simple_list.mp hreach
  have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hh
  by_cases hex : ∃ k, ∃ hk : k < l.length, ∃ j, ∃ hj : j < P.verts.length,
      cross j ∧ l[k]'hk = P.verts[j]'hj
  · right
    set k_r := Nat.find hex
    obtain ⟨hkr_lt, r, hr_lt, hcr, hlkr⟩ := Nat.find_spec hex
    change k_r < l.length at hkr_lt
    change l[k_r]'hkr_lt = P.verts[r]'hr_lt at hlkr
    have h0_eq : l[0]'(List.length_pos_of_ne_nil hne) = P.verts[bi]'hbi := by
      have := List.head?_eq_getElem? (l := l)
      rw [hh, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne)] at this
      exact Option.some.inj this.symm
    have hkr_pos : 0 < k_r := by
      by_contra h0; have hk0 : k_r = 0 := by omega
      have : P.verts[bi]'hbi = P.verts[r]'hr_lt := by simpa [hk0, h0_eq] using hlkr
      exact hbi_nc (((List.Nodup.getElem_inj_iff P.nodup).mp this) ▸ hcr)
    let prevSet : Finset ℕ := (Finset.range k_r).filter fun k ↦
      ∃ hk : k < l.length, l[k]'hk ∈ P.verts
    have h0_prev : 0 ∈ prevSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkr_pos, List.length_pos_of_ne_nil hne,
        h0_eq ▸ List.getElem_mem hbi⟩
    set k_prev := prevSet.max' ⟨0, h0_prev⟩
    have hkp_mem := Finset.mem_filter.mp (Finset.max'_mem prevSet ⟨0, h0_prev⟩)
    have hkp_lt_kr : k_prev < k_r := Finset.mem_range.mp hkp_mem.1
    obtain ⟨hkp_len, hkp_inP⟩ := hkp_mem.2
    change k_prev < l.length at hkp_len
    change l[k_prev]'hkp_len ∈ P.verts at hkp_inP
    obtain ⟨r', hr'_lt, hget_r'⟩ := List.getElem_of_mem hkp_inP
    have hr'_ne : r' ≠ fi := fun heq ↦ by
      subst heq; exact hS _ (hget_r' ▸ List.getElem_mem hkp_len) rfl
    have hr'_nc : ¬ cross r' := fun hc ↦
      Nat.find_min hex hkp_lt_kr ⟨hkp_len, r', hr'_lt, hc, hget_r'.symm⟩
    have hpref : ReachableIn G₀
        {v | ∀ j, ∀ hj : j < P.verts.length, (j = fi ∨ cross j) → v ≠ P.verts[j]'hj}
        (P.verts[bi]'hbi) (P.verts[r']'hr'_lt) := by
      rw [reachableIn_iff_exists_list]
      have hlen_t : (l.take (k_prev + 1)).length = k_prev + 1 := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      refine ⟨l.take (k_prev + 1), ?_, ?_, ?_, fun v hv j hj hjor heq_v ↦ ?_⟩
      · rw [List.isChain_iff_getElem] at hch ⊢
        intro m hm; rw [hlen_t] at hm; simp only [List.getElem_take]; exact hch m (by omega)
      · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]
      · rw [List.getLast?_eq_getElem?, hlen_t, Nat.add_sub_cancel,
          List.getElem?_eq_getElem (by omega : k_prev < (l.take (k_prev + 1)).length),
          List.getElem_take, hget_r']
      · rcases hjor with rfl | hcj
        · exact hS v (List.mem_of_mem_take hv) heq_v
        · obtain ⟨t, ht, hvt⟩ := List.getElem_of_mem hv
          rw [hlen_t] at ht; rw [List.getElem_take] at hvt
          exact Nat.find_min hex (show t < k_r by omega) ⟨by omega, j, hj, hcj,
            hvt.trans heq_v⟩
    let mid := (l.drop k_prev).take (k_r - k_prev + 1)
    have hmid_len : mid.length = k_r - k_prev + 1 := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    have hmid_ne : mid ≠ [] := by intro h0; rw [h0] at hmid_len; simp at hmid_len
    have hmid_nd : mid.Nodup :=
      (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
    have hmid_ch : mid.IsChain G₀.Adj := by
      rw [List.isChain_iff_getElem] at hch ⊢
      intro m hm; rw [hmid_len] at hm
      simp only [mid, List.getElem_take, List.getElem_drop]
      simpa [Nat.add_assoc] using hch (k_prev + m) (by omega)
    have hmid_head : mid.head hmid_ne = P.verts[r']'hr'_lt := by
      rw [List.head_eq_getElem_zero]
      simp only [mid, List.getElem_take, List.getElem_drop, add_zero, hget_r']
    have hmid_last : mid.getLast hmid_ne = P.verts[r]'hr_lt := by
      rw [List.getLast_eq_getElem]
      have hidx : k_prev + (mid.length - 1) = k_r := by omega
      calc mid[mid.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hmid_ne) zero_lt_one)
          = l[k_prev + (mid.length - 1)]'(by omega) := by
            simp only [mid, List.getElem_take, List.getElem_drop]
        _ = l[k_r]'hkr_lt := by congr 1
        _ = P.verts[r]'hr_lt := hlkr
    have hmid_int : ∀ m, ∀ hm : m < mid.length, 0 < m → m + 1 < mid.length →
      mid[m]'hm ∉ P.verts := by
      intro m hm hm0 hml hinP
      simp only [mid, List.getElem_take, List.getElem_drop] at hinP
      have hmem_p : k_prev + m ∈ prevSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hinP⟩
      have := Finset.le_max' prevSet (k_prev + m) hmem_p
      omega
    have hmid_sw := isSideWalk_of_internally_disjoint E hr'_lt hr_lt (hgap r' r hr'_nc hr'_ne hcr)
      hmid_ne hmid_nd hmid_ch (by omega) hmid_head hmid_last hmid_int
    have hsuff : FTReachable G₀ (P.verts[r]'hr_lt) (P.verts[q]'hq) (P.verts[fi]'hfi) := by
      rw [ftReachable_iff, reachableIn_iff_exists_list]
      refine ⟨l.drop k_r, ?_, ?_, ?_, fun v hv ↦ hS v (List.mem_of_mem_drop hv)⟩
      · rw [List.isChain_iff_getElem] at hch ⊢
        intro m hm; simp only [List.length_drop] at hm; simp only [List.getElem_drop]
        simpa [Nat.add_assoc] using hch (k_r + m) (by omega)
      · rw [List.head?_drop, List.getElem?_eq_getElem hkr_lt, hlkr]
      · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun _ ↦ by omega), hl]
    exact ⟨r', r, hr'_lt, hr_lt, hr'_nc, hr'_ne, hcr, hpref, hmid_sw, hsuff⟩
  · left
    push Not at hex
    rw [reachableIn_iff_exists_list]
    refine ⟨l, hch, hh, hl, fun v hv j hj hjor heq_v ↦ ?_⟩
    rcases hjor with rfl | hcj
    · exact hS v hv heq_v
    · obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
      exact hex k hk j hj hcj (hvk.trans heq_v)

private lemma split_first_cross_lt {G₀ : Digraph V} {P : DirectedPath G₀}
    {E : SinglePathEmbed G₀ P} {bi fi q : ℕ}
    (hfb : fi < bi) (hbi : bi < P.verts.length) (hfi : fi < P.verts.length)
    (hq : q < P.verts.length)
    (hreach : FTReachable G₀ (P.verts[bi]'hbi) (P.verts[q]'hq) (P.verts[fi]'hfi)) :
    AvoidPrefixReach G₀ P (fi + 1) (P.verts[bi]'hbi) (P.verts[q]'hq) ∨
    ∃ (r' r : ℕ) (hr' : r' < P.verts.length) (hr : r < P.verts.length),
      fi < r' ∧ r < fi ∧
      AvoidPrefixReach G₀ P (fi + 1) (P.verts[bi]'hbi) (P.verts[r']'hr') ∧
      (IsSideWalk E true r' r ∨ IsSideWalk E false r' r) ∧
      FTReachable G₀ (P.verts[r]'hr) (P.verts[q]'hq) (P.verts[fi]'hfi) := by
  have hmono : ∀ a b, ReachableIn G₀
      {v | ∀ j, ∀ hj : j < P.verts.length, (j = fi ∨ j < fi) → v ≠ P.verts[j]'hj} a b →
      AvoidPrefixReach G₀ P (fi + 1) a b := by
    intro _ _ h
    rw [avoidPrefixReach_iff]
    refine h.mono_set ?_
    intro v hv j hj hlt heq
    exact hv j hj (by omega) heq.symm
  rcases split_first_cross (cross := (· < fi)) hbi hfi hq (by omega)
      (fun _ _ h1 h2 h3 ↦ Or.inr (by omega)) hreach with
    h1 | ⟨r', r, hr', hr, hnc, hne, hlt, hpref, hsw, hsuff⟩
  · exact Or.inl (hmono _ _ h1)
  · exact Or.inr ⟨r', r, hr', hr, by omega, hlt, hmono _ _ hpref, hsw, hsuff⟩

private lemma split_first_cross_gt {G₀ : Digraph V} {P : DirectedPath G₀}
    {E : SinglePathEmbed G₀ P} {bi fi q : ℕ}
    (hbf : bi < fi) (hfi : fi < P.verts.length) (hq : q < P.verts.length)
    (hreach : FTReachable G₀ (P.verts[bi]'(lt_trans hbf hfi)) (P.verts[q]'hq) (P.verts[fi]'hfi)) :
    AvoidGeReach G₀ P fi (P.verts[bi]'(lt_trans hbf hfi)) (P.verts[q]'hq) ∨
    ∃ (r' r : ℕ) (hr' : r' < P.verts.length) (hr : r < P.verts.length),
      r' < fi ∧ fi < r ∧
      AvoidGeReach G₀ P fi (P.verts[bi]'(lt_trans hbf hfi)) (P.verts[r']'hr') ∧
      (IsSideWalk E true r' r ∨ IsSideWalk E false r' r) ∧
      FTReachable G₀ (P.verts[r]'hr) (P.verts[q]'hq) (P.verts[fi]'hfi) := by
  have hmono : ∀ a b, ReachableIn G₀
      {v | ∀ j, ∀ hj : j < P.verts.length, (j = fi ∨ fi < j) → v ≠ P.verts[j]'hj} a b →
      AvoidGeReach G₀ P fi a b := by
    intro _ _ h
    rw [avoidGeReach_iff]
    refine h.mono_set ?_
    intro v hv j hj hge heq
    exact hv j hj (by omega) heq.symm
  rcases split_first_cross (cross := (fi < ·)) (lt_trans hbf hfi) hfi hq (by omega)
      (fun _ _ h1 h2 h3 ↦ Or.inl (by omega)) hreach with
    h1 | ⟨r', r, hr', hr, hnc, hne, hgt, hpref, hsw, hsuff⟩
  · exact Or.inl (hmono _ _ h1)
  · exact Or.inr ⟨r', r, hr', hr, by omega, hgt, hmono _ _ hpref, hsw, hsuff⟩

/-- **Exact Correctness of Section 4.2 Secondary Labeling (`main.tex` L402--444)** for all four
cases (`bi ≠ fi`, target `< fi` when `wantAfter = false` and `> fi` when `wantAfter = true`). -/
theorem secondaryQuery_correct {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) {bi fi : ℕ}
    (hbi : bi < P.verts.length) (hfi : fi < P.verts.length) (hne : bi ≠ fi) (wantAfter : Bool) :
    secondaryQuery (secondaryLabel E bi hbi) (secondaryLabel E fi hfi) wantAfter =
      if wantAfter then firstAfterFT G₀ P (P.verts[bi]'hbi) fi hfi
      else firstBeforeFT G₀ P (P.verts[bi]'hbi) fi hfi := by
  classical
  -- Helper: prove `opt = target` by showing soundness (`some i ⟹ reachable & side`) and
  -- completeness (`reachable & side at q ⟹ ∃ i ≤ q, opt = some i`)!
  have eq_of_sound_complete : ∀ (res : Option ℕ),
      (∀ i, res = some i → ∃ hi : i < P.verts.length,
        (if wantAfter then fi < i else i < fi) ∧
        FTReachable G₀ (P.verts[bi]'hbi) (P.verts[i]'hi) (P.verts[fi]'hfi)) →
      (∀ q, ∀ hq : q < P.verts.length, (if wantAfter then fi < q else q < fi) →
        FTReachable G₀ (P.verts[bi]'hbi) (P.verts[q]'hq) (P.verts[fi]'hfi) →
        ∃ i, res = some i ∧ i ≤ q) →
      res = if wantAfter then firstAfterFT G₀ P (P.verts[bi]'hbi) fi hfi
            else firstBeforeFT G₀ P (P.verts[bi]'hbi) fi hfi := by
    intro res hsound hcomp
    cases wantAfter <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsound hcomp ⊢
    · cases hres : res with
      | none =>
        symm; rw [firstBeforeFT_eq_none_iff]; intro q hq hqf hr
        obtain ⟨_, hi, _⟩ := hcomp q hq hqf hr; rw [hres] at hi; simp at hi
      | some i =>
        symm; rw [firstBeforeFT_eq_some_iff]; obtain ⟨hi, hlt, hr⟩ := hsound i hres
        refine ⟨hi, hlt, hr, fun j hj hjl hrj ↦ ?_⟩
        obtain ⟨_, hi', hle⟩ := hcomp j hj hjl hrj
        rw [hres] at hi'; exact Option.some.inj hi' ▸ hle
    · cases hres : res with
      | none =>
        symm; rw [firstAfterFT_eq_none_iff]; intro q hq hqf hr
        obtain ⟨_, hi, _⟩ := hcomp q hq hqf hr; rw [hres] at hi; simp at hi
      | some i =>
        symm; rw [firstAfterFT_eq_some_iff]; obtain ⟨hi, hgt, hr⟩ := hsound i hres
        refine ⟨hi, hgt, hr, fun j hj hjg hrj ↦ ?_⟩
        obtain ⟨_, hi', hle⟩ := hcomp j hj hjg hrj
        rw [hres] at hi'; exact Option.some.inj hi' ▸ hle
  have optMin_mem : ∀ {a b : Option ℕ} {i : ℕ}, optMin a b = some i → a = some i ∨ b = some i := by
    rintro (_ | x) (_ | y) i h <;>
      simp only [optMin_none_left, optMin_none_right, optMin_some_some] at h
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inl h
    · rcases min_choice x y with hm | hm <;> [left; right] <;> rwa [hm] at h
  have optMin_le_left : ∀ {a b : Option ℕ} {i : ℕ}, a = some i →
      ∃ j, optMin a b = some j ∧ j ≤ i := by
    rintro a (_ | k) i rfl
    · exact ⟨i, optMin_none_right _, le_rfl⟩
    · exact ⟨min i k, optMin_some_some i k, min_le_left _ _⟩
  have optMin_le_right : ∀ {a b : Option ℕ} {i : ℕ}, b = some i →
      ∃ j, optMin a b = some j ∧ j ≤ i := by
    rintro (_ | k) b i rfl
    · exact ⟨i, optMin_none_left _, le_rfl⟩
    · exact ⟨min k i, optMin_some_some k i, min_le_right _ _⟩
  have ft_trans : ∀ {x y z : V}, FTReachable G₀ x y (P.verts[fi]'hfi) →
      FTReachable G₀ y z (P.verts[fi]'hfi) → FTReachable G₀ x z (P.verts[fi]'hfi) := fun h1 h2 ↦
    ftReachable_iff.mpr ((ftReachable_iff.mp h1).trans (ftReachable_iff.mp h2))
  have avoidGe_to_ft : ∀ {x y : V}, AvoidGeReach G₀ P fi x y →
      FTReachable G₀ x y (P.verts[fi]'hfi) := fun h ↦ by
    rw [ftReachable_iff]; refine (avoidGeReach_iff.mp h).mono_set ?_
    intro _ hw heq; exact hw fi hfi le_rfl (Set.mem_singleton_iff.mp heq).symm
  have avoidPrefix_to_ft : ∀ {x y : V}, AvoidPrefixReach G₀ P (fi + 1) x y →
      FTReachable G₀ x y (P.verts[fi]'hfi) := fun h ↦ by
    rw [ftReachable_iff]; refine (avoidPrefixReach_iff.mp h).mono_set ?_
    intro _ hw heq; exact hw fi hfi (by omega) (Set.mem_singleton_iff.mp heq).symm
  apply eq_of_sound_complete
  · -- SOUNDNESS
    rcases lt_or_gt_of_ne hne with hbf | hfb
    · -- Case `bi < fi` (byways)
      have hnot : ¬ fi < bi := by omega
      simp only [secondaryQuery, secondaryLabel, ← auxRevLabel_eq, hnot, ↓reduceIte]
      set p' := auxQuery (auxRevLabel G₀ P bi) (auxRevLabel G₀ P fi)
      obtain ⟨hp'_lt, hp'_leb, hp'_ltf, hp'_reach, _⟩ := auxRevQuery_correct hbf hfi
      have hp'_ft : FTReachable G₀ (P.verts[bi]'hbi) (P.verts[p']'hp'_lt) (P.verts[fi]'hfi) :=
        avoidGe_to_ft hp'_reach
      have hcand_sound : ∀ (side : Bool) (i : ℕ),
          (match mkBywayEntry E side fi hfi with
            | none => none
            | some e => if p' ≤ e.testEnd then (if wantAfter then e.firstAfter else e.firstBefore)
              else none) = some i →
          ∃ hi : i < P.verts.length, (if wantAfter then fi < i else i < fi) ∧
            FTReachable G₀ (P.verts[bi]'hbi) (P.verts[i]'hi) (P.verts[fi]'hfi) := by
        intro side i hcand
        simp only [mkBywayEntry] at hcand
        cases hmin : minByway E side fi with
        | none => simp [hmin] at hcand
        | some uv =>
          rcases uv with ⟨u, v⟩
          simp only [hmin] at hcand
          have huv_mem : (u, v) ∈ bywaySet E side fi := by
            simp only [minByway] at hmin; split_ifs at hmin with hne_s
            exact (Option.some.inj hmin) ▸ (Finset.exists_min_image _ _ hne_s).choose_spec.1
          have ⟨huf, hfv, hsw_uv⟩ := (Finset.mem_filter.mp huv_mem).2
          have hu_lt := hsw_uv.left_lt; have hv_lt := hsw_uv.right_lt
          simp only [hv_lt, ↓reduceDIte] at hcand
          by_cases hp'u : p' ≤ u
          · simp only [hp'u, ↓reduceIte] at hcand
            have hbv : FTReachable G₀ (P.verts[bi]'hbi) (P.verts[v]'hv_lt) (P.verts[fi]'hfi) :=
              ft_trans (ft_trans hp'_ft (avoidGe_to_ft (avoidGeReach_subpath hp'u huf hu_lt)))
                (ftReachable_of_isSideWalk hsw_uv hfi (by omega) (by omega))
            cases wantAfter
            · simp only [Bool.false_eq_true, ↓reduceIte] at hcand ⊢
              obtain ⟨hi, hilt, hvi, _⟩ := (firstBeforeFT_eq_some_iff hfi).mp hcand
              exact ⟨hi, hilt, ft_trans hbv hvi⟩
            · simp only [↓reduceIte] at hcand ⊢
              obtain ⟨hi, higt, hvi, _⟩ := (firstAfterFT_eq_some_iff hfi).mp hcand
              exact ⟨hi, higt, ft_trans hbv hvi⟩
          · simp [hp'u] at hcand
      intro i hi; cases wantAfter
      · simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢
        rcases optMin_mem hi with h1 | h2
        · have heq := Option.some.inj h1
          exact ⟨heq ▸ hp'_lt, heq ▸ hp'_ltf, by simpa [heq] using hp'_ft⟩
        · rcases optMin_mem h2 with hL | hR <;>
            [exact hcand_sound true i (by simpa using hL);
             exact hcand_sound false i (by simpa using hR)]
      · simp only [↓reduceIte] at hi ⊢
        rcases optMin_mem hi with hL | hR <;>
          [exact hcand_sound true i (by simpa using hL);
           exact hcand_sound false i (by simpa using hR)]
    · -- Case `fi < bi` (bypasses)
      simp only [secondaryQuery, secondaryLabel, ← auxLabel_eq, hfb, ↓reduceIte]
      set p' := auxQuery (auxLabel G₀ P bi) (auxLabel G₀ P fi)
      obtain ⟨hp'_lt, hp'_gtf, hp'_leb, hp'_reach, _⟩ := auxQuery_correct hfb hbi
      have hp'_ft : FTReachable G₀ (P.verts[bi]'hbi) (P.verts[p']'hp'_lt) (P.verts[fi]'hfi) :=
        avoidPrefix_to_ft hp'_reach
      have hcand_sound : ∀ (side : Bool) (i : ℕ),
          (match mkBypassEntry E side fi hfi with
            | none => none
            | some e => if p' ≤ e.testEnd then (if wantAfter then e.firstAfter else e.firstBefore)
              else none) = some i →
          ∃ hi : i < P.verts.length, (if wantAfter then fi < i else i < fi) ∧
            FTReachable G₀ (P.verts[bi]'hbi) (P.verts[i]'hi) (P.verts[fi]'hfi) := by
        intro side i hcand; simp only [mkBypassEntry] at hcand
        cases hmax : maxBypass E side fi with
        | none => simp [hmax] at hcand
        | some uv =>
          rcases uv with ⟨u, v⟩; simp only [hmax] at hcand
          have huv_mem : (u, v) ∈ bypassSet E side fi := by
            simp only [maxBypass] at hmax; split_ifs at hmax with hne_s
            exact (Option.some.inj hmax) ▸ (Finset.exists_max_image _ _ hne_s).choose_spec.1
          have ⟨_, _, hsw_uv⟩ := (Finset.mem_filter.mp huv_mem).2
          have hu_lt := hsw_uv.left_lt; simp only [hu_lt, ↓reduceDIte] at hcand
          by_cases hp'u : p' ≤ u
          · simp only [hp'u, ↓reduceIte] at hcand
            have hbu : FTReachable G₀ (P.verts[bi]'hbi) (P.verts[u]'hu_lt) (P.verts[fi]'hfi) :=
              ft_trans hp'_ft (avoidPrefix_to_ft
                (avoidPrefixReach_subpath (k := fi + 1) (by omega) hp'u hu_lt))
            cases wantAfter
            · simp only [Bool.false_eq_true, ↓reduceIte] at hcand ⊢
              obtain ⟨hi, hilt, hui, _⟩ := (firstBeforeFT_eq_some_iff hfi).mp hcand
              exact ⟨hi, hilt, ft_trans hbu hui⟩
            · simp only [↓reduceIte] at hcand ⊢
              obtain ⟨hi, higt, hui, _⟩ := (firstAfterFT_eq_some_iff hfi).mp hcand
              exact ⟨hi, higt, ft_trans hbu hui⟩
          · simp [hp'u] at hcand
      intro i hi; cases wantAfter
      · simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢
        rcases optMin_mem hi with hL | hR <;>
          [exact hcand_sound true i (by simpa using hL);
           exact hcand_sound false i (by simpa using hR)]
      · simp only [↓reduceIte] at hi ⊢
        rcases optMin_mem hi with h1 | h2
        · have heq := Option.some.inj h1
          exact ⟨heq ▸ hp'_lt, heq ▸ hp'_gtf, by simpa [heq] using hp'_ft⟩
        · rcases optMin_mem h2 with hL | hR <;>
            [exact hcand_sound true i (by simpa using hL);
             exact hcand_sound false i (by simpa using hR)]
  · -- COMPLETENESS
    intro q hq hq_side hreach
    have hopt_either : ∀ (a b : Option ℕ),
        (∃ j, a = some j ∧ j ≤ q) ∨ (∃ j, b = some j ∧ j ≤ q) →
        ∃ k, optMin a b = some k ∧ k ≤ q := by
      rintro a b (⟨j, hj, hle⟩ | ⟨j, hj, hle⟩)
      · obtain ⟨k, hk, hkle⟩ := optMin_le_left (b := b) hj; exact ⟨k, hk, le_trans hkle hle⟩
      · obtain ⟨k, hk, hkle⟩ := optMin_le_right (a := a) hj; exact ⟨k, hk, le_trans hkle hle⟩
    have hside_ft : ∀ (w : V), FTReachable G₀ w (P.verts[q]'hq) (P.verts[fi]'hfi) →
        ∃ j, (if wantAfter then firstAfterFT G₀ P w fi hfi else firstBeforeFT G₀ P w fi hfi) =
          some j ∧ j ≤ q := by
      intro w hwq; cases wantAfter
      · simp only [Bool.false_eq_true, ↓reduceIte] at hq_side ⊢
        cases hfb_w : firstBeforeFT G₀ P w fi hfi with
        | none => exact ((firstBeforeFT_eq_none_iff hfi).mp hfb_w q hq hq_side hwq).elim
        | some j =>
          exact ⟨j, rfl, ((firstBeforeFT_eq_some_iff hfi).mp hfb_w).2.2.2 q hq hq_side hwq⟩
      · simp only [↓reduceIte] at hq_side ⊢
        cases hfa_w : firstAfterFT G₀ P w fi hfi with
        | none => exact ((firstAfterFT_eq_none_iff hfi).mp hfa_w q hq hq_side hwq).elim
        | some j =>
          exact ⟨j, rfl, ((firstAfterFT_eq_some_iff hfi).mp hfa_w).2.2.2 q hq hq_side hwq⟩
    rcases lt_or_gt_of_ne hne with hbf | hfb
    · -- Case `bi < fi` (byways)
      have hnot : ¬ fi < bi := by omega
      simp only [secondaryQuery, secondaryLabel, ← auxRevLabel_eq, hnot, ↓reduceIte]
      set p' := auxQuery (auxRevLabel G₀ P bi) (auxRevLabel G₀ P fi)
      obtain ⟨hp'_lt, hp'_leb, hp'_ltf, _, hp'_min⟩ := auxRevQuery_correct hbf hfi
      rcases split_first_cross_gt hbf hfi hq hreach with hstay | ⟨r', r, hr'_lt, hr_lt, hr'f, hfr,
        hpref, hsw_or, hsuff⟩
      · -- Path never touches `≥ fi`: so `q < fi` (`wantAfter = false`) and `p' ≤ q`!
        cases wantAfter
        · simp only [Bool.false_eq_true, ↓reduceIte] at hq_side ⊢
          have hp'_leq : p' ≤ q := hp'_min q hq hq_side hstay
          obtain ⟨j, hj, hjle⟩ := optMin_le_left (a := some p') (b := _) rfl
          exact ⟨j, hj, le_trans hjle hp'_leq⟩
        · simp only [↓reduceIte] at hq_side
          -- Contradiction: `P[q]` is visited by `hstay` avoiding `≥ fi`, yet `fi < q`!
          exact ((avoidGeReach_iff.mp hstay).right_mem q hq hq_side.le rfl).elim
      · -- Path crosses via byway `(r', r)` on some `side ∈ {true, false}`!
        have hp'_ler' : p' ≤ r' := hp'_min r' hr'_lt hr'f hpref
        have hdom_side : ∀ (side : Bool), IsSideWalk E side r' r →
            ∃ j, (match mkBywayEntry E side fi hfi with
              | none => none
              | some e => if p' ≤ e.testEnd then (if wantAfter then e.firstAfter else e.firstBefore)
                else none) = some j ∧ j ≤ q := by
          intro side hsw
          obtain ⟨u, v, hmin_eq, huf, hfv, hv_lt, _, hr'u, hvr⟩ := minByway_dominates E hr'f hfr hsw
          have hp'u : p' ≤ u := le_trans hp'_ler' hr'u
          have hvr_ft : FTReachable G₀ (P.verts[v]'hv_lt) (P.verts[r]'hr_lt) (P.verts[fi]'hfi) :=
            avoidPrefix_to_ft (avoidPrefixReach_subpath (k := fi + 1) (by omega) hvr hr_lt)
          simp only [mkBywayEntry, hmin_eq, hv_lt, ↓reduceDIte, hp'u, ↓reduceIte]
          exact hside_ft (P.verts[v]'hv_lt) (ft_trans hvr_ft hsuff)
        obtain ⟨k, hk, hkle⟩ := hopt_either _ _ (hsw_or.imp (hdom_side true) (hdom_side false))
        cases wantAfter
        · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
          obtain ⟨m, hm, hmle⟩ := optMin_le_right (a := some p') hk
          exact ⟨m, hm, le_trans hmle hkle⟩
        · simpa only [↓reduceIte] using ⟨k, hk, hkle⟩
    · -- Case `fi < bi` (bypasses)
      simp only [secondaryQuery, secondaryLabel, ← auxLabel_eq, hfb, ↓reduceIte]
      set p' := auxQuery (auxLabel G₀ P bi) (auxLabel G₀ P fi)
      obtain ⟨hp'_lt, hp'_gtf, hp'_leb, _, hp'_min⟩ := auxQuery_correct hfb hbi
      rcases split_first_cross_lt hfb hbi hfi hq hreach with
        hstay | ⟨r', r, hr'_lt, hr_lt, hfr', hrf, hpref, hsw_or, hsuff⟩
      · cases wantAfter
        · simp only [Bool.false_eq_true, ↓reduceIte] at hq_side
          exact ((avoidPrefixReach_iff.mp hstay).right_mem q hq (by omega) rfl).elim
        · simp only [↓reduceIte] at hq_side ⊢
          have hp'_leq : p' ≤ q := hp'_min q hq hq_side hstay
          obtain ⟨j, hj, hjle⟩ := optMin_le_left (a := some p') (b := _) rfl
          exact ⟨j, hj, le_trans hjle hp'_leq⟩
      · have hp'_ler' : p' ≤ r' := hp'_min r' hr'_lt hfr' hpref
        have hdom_side : ∀ (side : Bool), IsSideWalk E side r' r →
            ∃ j, (match mkBypassEntry E side fi hfi with
              | none => none
              | some e => if p' ≤ e.testEnd then (if wantAfter then e.firstAfter else e.firstBefore)
                else none) = some j ∧ j ≤ q := by
          intro side hsw
          obtain ⟨u, v, hmax_eq, hvf, hfu, hu_lt, hsw_uv, hvr, hr'u⟩ :=
            maxBypass_dominates E hrf hfr' hsw
          have hp'u : p' ≤ u := le_trans hp'_ler' hr'u
          have huv_ft : FTReachable G₀ (P.verts[u]'hu_lt) (P.verts[v]'hsw_uv.right_lt)
              (P.verts[fi]'hfi) :=
            ftReachable_of_isSideWalk hsw_uv hfi (by omega) (by omega)
          have hvr_ft : FTReachable G₀ (P.verts[v]'hsw_uv.right_lt) (P.verts[r]'hr_lt)
              (P.verts[fi]'hfi) :=
            avoidGe_to_ft (avoidGeReach_subpath hvr hrf hr_lt)
          simp only [mkBypassEntry, hmax_eq, hu_lt, ↓reduceDIte, hp'u, ↓reduceIte]
          exact hside_ft (P.verts[u]'hu_lt) (ft_trans (ft_trans huv_ft hvr_ft) hsuff)
        obtain ⟨k, hk, hkle⟩ := hopt_either _ _ (hsw_or.imp (hdom_side true) (hdom_side false))
        cases wantAfter
        · simpa only [Bool.false_eq_true, ↓reduceIte] using ⟨k, hk, hkle⟩
        · simp only [↓reduceIte] at hk ⊢
          obtain ⟨m, hm, hmle⟩ := optMin_le_right (a := some p') hk
          exact ⟨m, hm, le_trans hmle hkle⟩

/-- Explicit value and list-length bounds for `secondaryLabel E x hx`. -/
lemma secondaryLabel_bounds {G₀ : Digraph V} {P : DirectedPath G₀}
    (E : SinglePathEmbed G₀ P) {x : ℕ} (hx : x < P.verts.length) :
    let l := secondaryLabel E x hx
    l.idx ≤ P.verts.length ∧
    l.auxFwd.length ≤ Nat.log 2 P.verts.length + 1 ∧
    l.auxRev.length ≤ Nat.log 2 P.verts.length + 1 ∧
    (∀ p ∈ l.auxFwd, p.1.1 ≤ P.verts.length ∧ p.1.2 ≤ P.verts.length ∧
      ∀ d, p.2 = some d → d.1 ≤ P.verts.length ∧ d.2 ≤ P.verts.length) ∧
    (∀ p ∈ l.auxRev, p.1.1 ≤ P.verts.length ∧ p.1.2 ≤ P.verts.length ∧
      ∀ d, p.2 = some d → d.1 ≤ P.verts.length ∧ d.2 ≤ P.verts.length) ∧
    (∀ c ∈ [l.bypassLeft, l.bypassRight, l.bywayLeft, l.bywayRight], ∀ e, c = some e →
      e.testEnd ≤ P.verts.length ∧ (∀ a, e.firstBefore = some a → a ≤ P.verts.length) ∧
      (∀ a, e.firstAfter = some a → a ≤ P.verts.length)) := by
  classical
  have hft_b := fun {u a} (h : firstBeforeFT G₀ P u x hx = some a) ↦
    le_of_lt ((firstBeforeFT_eq_some_iff hx).mp h).1
  have hft_a := fun {u a} (h : firstAfterFT G₀ P u x hx = some a) ↦
    le_of_lt ((firstAfterFT_eq_some_iff hx).mp h).1
  have hbp : ∀ side e, mkBypassEntry E side x hx = some e →
      e.testEnd ≤ P.verts.length ∧ (∀ a, e.firstBefore = some a → a ≤ P.verts.length) ∧
      (∀ a, e.firstAfter = some a → a ≤ P.verts.length) := by
    intro side e he; simp only [mkBypassEntry] at he
    cases hm : maxBypass E side x with
    | none => simp [hm] at he
    | some uv =>
      simp only [hm] at he; split_ifs at he with hu
      obtain rfl := Option.some.inj he; exact ⟨le_of_lt hu, fun _ ↦ hft_b, fun _ ↦ hft_a⟩
  have hbw : ∀ side e, mkBywayEntry E side x hx = some e →
      e.testEnd ≤ P.verts.length ∧ (∀ a, e.firstBefore = some a → a ≤ P.verts.length) ∧
      (∀ a, e.firstAfter = some a → a ≤ P.verts.length) := by
    intro side e he; simp only [mkBywayEntry] at he
    cases hm : minByway E side x with
    | none => simp [hm] at he
    | some uv =>
      have huv : uv ∈ bywaySet E side x := by
        simp only [minByway] at hm; split_ifs at hm with hne
        exact (Option.some.inj hm) ▸ (Finset.exists_min_image _ _ hne).choose_spec.1
      have hu_lt := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1
      simp only [hm] at he; split_ifs at he with hv
      obtain rfl := Option.some.inj he; exact ⟨le_of_lt hu_lt, fun _ ↦ hft_b, fun _ ↦ hft_a⟩
  refine ⟨le_of_lt hx, length_nestedChain_le _ _ _, length_nestedChain_le _ _ _, fun p hp ↦ ?_,
    fun p hp ↦ ?_, fun c hc e he ↦ ?_⟩
  · have h1 := (isStrictlyLaminar_detourIntervals G₀ P).bounds (nestedChain_mem_D p hp).1
    exact ⟨by omega, by omega, fun d hd ↦ by
      have h2 := (isStrictlyLaminar_detourIntervals G₀ P).bounds ((nestedChain_mem_D p hp).2 d hd)
      omega⟩
  · have h1 := (isStrictlyLaminar_detourIntervalsRev G₀ P).bounds (nestedChain_mem_D p hp).1
    exact ⟨by omega, by omega, fun d hd ↦ by
      have h2 := (isStrictlyLaminar_detourIntervalsRev G₀ P).bounds
        ((nestedChain_mem_D p hp).2 d hd)
      omega⟩
  · simp only [secondaryLabel, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> [exact hbp true e he; exact hbp false e he;
      exact hbw true e he; exact hbw false e he]

end SecondaryLabel

end Papers.arxiv_2307_07222
