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

public import Papers.arxiv_2308_10600.RouteSimplify

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-Subdivision Equivalence for Bend-Restricted RAC Drawings

Formalizes the bend-allocation edge-subdivision reduction used in Section 3 (`main.tex:304-306`)
of arXiv:2308.10600: a finite graph `G` admits a $b$-bend $\beta$-restricted RAC drawing if and
only if there exists a bend allocation `k : Sym2 V → Fin 4` respecting `β` and total budget `b`
such that the edge subdivision `subdivideGraph G k` admits a straight-line RAC drawing.

The reverse direction handles both orthogonal self-crossings along a subdivided edge (via
`exists_simple_shortcut_of_racRoute`) and redundant `180°` collinear bends (via
`exists_noCollinearBend_of_isSimple`).

## Main definitions

* `edgeEndpoints`: canonical ordered endpoint pair for each undirected edge `e ∈ G.edgeSet`.
* `SubdivideVert`, `subdividePathVertex`, `subdivideGraph`: edge subdivision replacing each edge
  `e` by a path of `k e + 1` segments.
* `totalSubdivBends`: total number of bends `∑ e ∈ G.edgeSet, (k e : ℕ)` allocated by `k`.

## Main results

* `hasBRACDrawing_iff_exists_subdivision`: exact equivalence between `HasBRACDrawing G b β` and
  existence of a feasible straight-line RAC drawing of `subdivideGraph G k`.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Polygonal
open scoped BigOperators

private theorem edgeEndpoints_exists {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ p : V × V, s(p.1, p.2) = e.1 ∧ G.Adj p.1 p.2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => exact ⟨(u, v), rfl, he⟩

/-- Canonical ordered endpoints chosen for each undirected edge `e ∈ G.edgeSet`. -/
noncomputable def edgeEndpoints {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) : V × V :=
  Classical.choose (edgeEndpoints_exists e)

/-- Specification of `edgeEndpoints`: `s(u, v) = e.1` and `G.Adj u v`. -/
theorem edgeEndpoints_spec {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    s((edgeEndpoints e).1, (edgeEndpoints e).2) = e.1 ∧
      G.Adj (edgeEndpoints e).1 (edgeEndpoints e).2 :=
  Classical.choose_spec (edgeEndpoints_exists e)

/-- Vertex set of the subdivision of `G` replacing each edge `e` by a path with `k e` internal
subdivision vertices (`main.tex:305`). -/
abbrev SubdivideVert {V : Type*} (G : SimpleGraph V) (k : Sym2 V → Fin 4) :=
  V ⊕ (e : G.edgeSet) × Fin (k e.1 : ℕ)

/-- Directed step along the subdivision path of edge `e ∈ G.edgeSet`. -/
noncomputable def subdividePathVertex {V : Type*} {G : SimpleGraph V} (k : Sym2 V → Fin 4)
    (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 2)) : SubdivideVert G k :=
  if h0 : i.val = 0 then Sum.inl (edgeEndpoints e).1
  else if hlast : i.val = (k e.1 : ℕ) + 1 then Sum.inl (edgeEndpoints e).2
  else Sum.inr ⟨e, ⟨i.val - 1, by omega⟩⟩

/-- Semantic equation for `subdividePathVertex`. -/
theorem subdividePathVertex_eq {V : Type*} {G : SimpleGraph V} (k : Sym2 V → Fin 4)
    (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 2)) :
    subdividePathVertex k e i =
      if h0 : i.val = 0 then Sum.inl (edgeEndpoints e).1
      else if hlast : i.val = (k e.1 : ℕ) + 1 then Sum.inl (edgeEndpoints e).2
      else Sum.inr ⟨e, ⟨i.val - 1, by omega⟩⟩ := by rfl

/-- Every step of `subdividePathVertex` connects two distinct vertices. -/
theorem subdividePathVertex_ne_succ {V : Type*} {G : SimpleGraph V} (k : Sym2 V → Fin 4)
    (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 1)) :
    subdividePathVertex k e i.castSucc ≠ subdividePathVertex k e i.succ := by
  unfold subdividePathVertex
  have hi := i.isLt
  by_cases h1 : i.val = 0
  · simp only [Fin.val_castSucc, h1, ↓reduceDIte, Fin.val_succ, zero_add]
    by_cases h2 : (k e.1 : ℕ) = 0
    · simp only [Nat.one_ne_zero, h2, zero_add, ↓reduceDIte]
      intro h; exact (edgeEndpoints_spec e).2.ne (Sum.inl.inj h)
    · have h2' : ¬ ((1 : ℕ) = (k e.1 : ℕ) + 1) := by omega
      simp only [Nat.one_ne_zero, h2', ↓reduceDIte]
      intro h; cases h
  · have hn2 : ¬ (i.val = (k e.1 : ℕ) + 1) := by omega
    have hn3 : ¬ (i.val + 1 = 0) := by omega
    simp only [Fin.val_castSucc, h1, hn2, ↓reduceDIte, Fin.val_succ, hn3]
    by_cases h4 : i.val + 1 = (k e.1 : ℕ) + 1
    · simp only [h4, ↓reduceDIte]
      intro h; cases h
    · simp only [h4, ↓reduceDIte]
      intro h
      have hfin := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
      have : i.val - 1 = i.val := by simpa [Fin.ext_iff] using hfin
      omega

/-- The edge subdivision `subdivideGraph G k` obtained by subdividing each edge `e` of `G` exactly
`k e` times (`main.tex:305`). -/
noncomputable def subdivideGraph {V : Type*} (G : SimpleGraph V) (k : Sym2 V → Fin 4) :
    SimpleGraph (SubdivideVert G k) where
  Adj x y :=
    ∃ (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 1)),
      (x = subdividePathVertex k e i.castSucc ∧ y = subdividePathVertex k e i.succ) ∨
      (x = subdividePathVertex k e i.succ ∧ y = subdividePathVertex k e i.castSucc)
  symm := ⟨by
    rintro _ _ ⟨e, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨e, i, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨e, i, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨by
    rintro x ⟨e, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact subdividePathVertex_ne_succ k e i (h1.symm.trans h2)
    · exact subdividePathVertex_ne_succ k e i (h2.symm.trans h1)⟩

/-- Semantic characterization of adjacency in `subdivideGraph G k`. -/
theorem subdivideGraph_adj_iff {V : Type*} (G : SimpleGraph V) (k : Sym2 V → Fin 4)
    (x y : SubdivideVert G k) :
    (subdivideGraph G k).Adj x y ↔
      ∃ (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 1)),
        (x = subdividePathVertex k e i.castSucc ∧ y = subdividePathVertex k e i.succ) ∨
        (x = subdividePathVertex k e i.succ ∧ y = subdividePathVertex k e i.castSucc) := by rfl

/-- Each step `(i, i + 1)` along `subdividePathVertex k e` is an edge of `subdivideGraph G k`. -/
theorem subdivideGraph_adj_step {V : Type*} {G : SimpleGraph V} (k : Sym2 V → Fin 4)
    (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 1)) :
    (subdivideGraph G k).Adj (subdividePathVertex k e i.castSucc)
      (subdividePathVertex k e i.succ) :=
  ⟨e, i, Or.inl ⟨rfl, rfl⟩⟩

/-- For any edge `e`, the path vertex map `subdividePathVertex k e` is injective. -/
theorem subdividePathVertex_injective {V : Type*} {G : SimpleGraph V} (k : Sym2 V → Fin 4)
    (e : G.edgeSet) : Function.Injective (subdividePathVertex k e) := by
  intro a b h
  unfold subdividePathVertex at h
  have ha := a.isLt; have hb := b.isLt
  by_cases ha0 : a.val = 0
  · simp only [ha0, ↓reduceDIte] at h
    by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · by_cases hbl : b.val = (k e.1 : ℕ) + 1
      · simp only [hbl, ↓reduceDIte] at h
        exact absurd (Sum.inl.inj h) (edgeEndpoints_spec e).2.ne
      · simp only [hb0, hbl, ↓reduceDIte] at h; cases h
  · by_cases hal : a.val = (k e.1 : ℕ) + 1
    · simp only [hal, ↓reduceDIte] at h
      by_cases hb0 : b.val = 0
      · simp only [hb0, ↓reduceDIte] at h
        exact absurd (Sum.inl.inj h).symm (edgeEndpoints_spec e).2.ne
      · by_cases hbl : b.val = (k e.1 : ℕ) + 1
        · exact Fin.ext (by omega)
        · simp only [hb0, hbl, ↓reduceDIte] at h; cases h
    · simp only [ha0, hal, ↓reduceDIte] at h
      by_cases hb0 : b.val = 0
      · simp only [hb0, ↓reduceDIte] at h; cases h
      · by_cases hbl : b.val = (k e.1 : ℕ) + 1
        · simp only [hbl, ↓reduceDIte] at h; cases h
        · simp only [hb0, hbl, ↓reduceDIte] at h
          have hfin := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
          have : a.val - 1 = b.val - 1 := by simpa [Fin.ext_iff] using hfin
          exact Fin.ext (by omega)

/-- Two distinct original edges `e₁ ≠ e₂` produce disjoint undirected edges in
`subdivideGraph G k`. -/
theorem subdivideGraph_edge_ne_of_ne {V : Type*} {G : SimpleGraph V} (k : Sym2 V → Fin 4)
    {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂)
    (i₁ : Fin ((k e₁.1 : ℕ) + 1)) (i₂ : Fin ((k e₂.1 : ℕ) + 1)) :
    s(subdividePathVertex k e₁ i₁.castSucc, subdividePathVertex k e₁ i₁.succ) ≠
      s(subdividePathVertex k e₂ i₂.castSucc, subdividePathVertex k e₂ i₂.succ) := by
  intro h
  have hmem : ∀ (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 1)),
      ((k e.1 : ℕ) = 0 ∧
        s(subdividePathVertex k e i.castSucc, subdividePathVertex k e i.succ) =
          Sym2.map Sum.inl e.1) ∨
      ∃ j : Fin (k e.1 : ℕ), Sum.inr ⟨e, j⟩ ∈
        s(subdividePathVertex k e i.castSucc, subdividePathVertex k e i.succ) := by
    intro e i
    by_cases hk0 : (k e.1 : ℕ) = 0
    · left
      refine ⟨hk0, ?_⟩
      have hi0 : i.val = 0 := by have := i.isLt; omega
      have hv0 : subdividePathVertex k e i.castSucc = Sum.inl (edgeEndpoints e).1 := by
        simp [subdividePathVertex, hi0]
      have hv1 : subdividePathVertex k e i.succ = Sum.inl (edgeEndpoints e).2 := by
        simp [subdividePathVertex, hi0, hk0]
      rw [hv0, hv1, ← (edgeEndpoints_spec e).1]; rfl
    · right
      by_cases hi0 : i.val = 0
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have hv1 : subdividePathVertex k e i.succ = Sum.inr ⟨e, ⟨0, by omega⟩⟩ := by
          unfold subdividePathVertex
          have h1 : ¬ ((i.succ : Fin ((k e.1 : ℕ) + 2)).val = 0) := by simp
          have h2 : ¬ ((i.succ : Fin ((k e.1 : ℕ) + 2)).val = (k e.1 : ℕ) + 1) := by
            simp [hi0]; omega
          simp only [h1, h2, ↓reduceDIte]
          congr 2; ext; simp [hi0]
        rw [hv1]; exact Sym2.mem_mk_right _ _
      · refine ⟨⟨i.val - 1, by have := i.isLt; omega⟩, ?_⟩
        have hv0 : subdividePathVertex k e i.castSucc =
            Sum.inr ⟨e, ⟨i.val - 1, by have := i.isLt; omega⟩⟩ := by
          unfold subdividePathVertex
          have h1 : ¬ ((i.castSucc : Fin ((k e.1 : ℕ) + 2)).val = 0) := by simp [hi0]
          have h2 : ¬ ((i.castSucc : Fin ((k e.1 : ℕ) + 2)).val = (k e.1 : ℕ) + 1) := by
            have := i.isLt; simp; omega
          simp only [h1, h2, ↓reduceDIte]; rfl
        rw [hv0]; exact Sym2.mem_mk_left _ _
  have hnot_inr : ∀ (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 2)) (j : Fin (k e₁.1 : ℕ)),
      Sum.inr ⟨e₁, j⟩ = subdividePathVertex k e i → e₁ = e := by
    intro e i j heq
    unfold subdividePathVertex at heq
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte] at heq; cases heq
    · by_cases hl : i.val = (k e.1 : ℕ) + 1
      · simp only [hl, ↓reduceDIte] at heq; cases heq
      · simp only [h0, hl, ↓reduceDIte] at heq
        exact congrArg Sigma.fst (Sum.inr.inj heq)
  rcases hmem e₁ i₁ with ⟨_, heq1⟩ | ⟨j₁, hj1⟩
  · rcases hmem e₂ i₂ with ⟨_, heq2⟩ | ⟨j₂, hj2⟩
    · rw [heq1, heq2] at h
      exact hne (Subtype.ext (Sym2.map.injective Sum.inl_injective h))
    · rw [← h, heq1] at hj2
      rcases Sym2.mem_map.mp hj2 with ⟨_, _, habs⟩
      cases habs
  · rw [h] at hj1
    rcases Sym2.mem_iff.mp hj1 with h' | h'
    · exact hne (hnot_inr e₂ i₂.castSucc j₁ h')
    · exact hne (hnot_inr e₂ i₂.succ j₁ h')

/-- Total number of subdivision bends allocated by `k` across all edges of a finite graph `G`. -/
noncomputable def totalSubdivBends {V : Type*} [Finite V] (G : SimpleGraph V)
    (k : Sym2 V → Fin 4) : ℕ := by
  classical
  let _ := Fintype.ofFinite V
  exact ∑ e : G.edgeSet, (k e.1 : ℕ)

/-- Express `totalSubdivBends` with an explicit `Fintype G.edgeSet`. -/
theorem totalSubdivBends_eq_sum {V : Type*} [Finite V] (G : SimpleGraph V)
    (k : Sym2 V → Fin 4) [Fintype G.edgeSet] :
    totalSubdivBends G k = ∑ e : G.edgeSet, (k e.1 : ℕ) := by
  classical
  unfold totalSubdivBends
  exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)

/-- Equivalence between $b$-bend $\beta$-restricted RAC drawings of `G` and straight-line RAC
drawings of edge subdivisions `subdivideGraph G k` (`main.tex:304-306`). -/
theorem hasBRACDrawing_iff_exists_subdivision {V : Type*} [Finite V]
    (G : SimpleGraph V) (b : ℕ) (β : Sym2 V → Fin 4) :
    HasBRACDrawing G b β ↔
      ∃ k : Sym2 V → Fin 4,
        (∀ e ∈ G.edgeSet, (k e : ℕ) ≤ (β e : ℕ)) ∧
        totalSubdivBends G k ≤ b ∧
        HasStraightLineRACDrawing (subdivideGraph G k) := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · intro hbrac
    obtain ⟨D, hD⟩ := (hasBRACDrawing_iff G b β).mp hbrac
    let k : Sym2 V → Fin 4 := fun e =>
      if he : e ∈ G.edgeSet then
        ⟨D.edgeBends ⟨e, he⟩, by
          induction e using Sym2.ind with
          | _ u v =>
            have hle := hD.edge_le he
            have h4 := (β s(u, v)).isLt
            have hmk : D.edgeBends ⟨s(u, v), he⟩ = (D.route he).bends := D.edgeBends_mk he
            omega⟩
      else 0
    have hk_eq : ∀ e : G.edgeSet, (k e.1 : ℕ) = (D.route (edgeEndpoints_spec e).2).bends := by
      intro e
      have hmem : e.1 ∈ G.edgeSet := e.2
      have heq : s((edgeEndpoints e).1, (edgeEndpoints e).2) = e.1 := (edgeEndpoints_spec e).1
      have hmk : D.edgeBends e = (D.route (edgeEndpoints_spec e).2).bends := by
        have hsub : e = ⟨s((edgeEndpoints e).1, (edgeEndpoints e).2), (edgeEndpoints_spec e).2⟩ :=
          Subtype.ext heq.symm
        conv_lhs => rw [hsub]
        exact D.edgeBends_mk (edgeEndpoints_spec e).2
      simp [k, hmem, hmk]
    refine ⟨k, ?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [k, he, ↓reduceDIte]
        rw [D.edgeBends_mk he]
        exact hD.edge_le he
    · rw [totalSubdivBends_eq_sum]
      calc ∑ e : G.edgeSet, (k e.1 : ℕ)
          = ∑ e : G.edgeSet, D.edgeBends e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            simp [k, e.2]
        _ = D.totalBends := (D.totalBends_eq_sum).symm
        _ ≤ b := hD.total_le
    · let vtx : SubdivideVert G k → ℂ := fun x =>
        match x with
        | Sum.inl v => D.vertex v
        | Sum.inr ⟨e, j⟩ =>
          (D.route (edgeEndpoints_spec e).2).point ⟨j.val + 1, by rw [← hk_eq e]; omega⟩
      have hvtx_path : ∀ (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 2)),
          vtx (subdividePathVertex k e i) =
            (D.route (edgeEndpoints_spec e).2).point ⟨i.val, by rw [← hk_eq e]; exact i.isLt⟩ := by
        intro e i
        unfold subdividePathVertex
        split_ifs with h0 hlast
        · simp only [vtx]
          have hst := D.route_start (edgeEndpoints_spec e).2
          rw [← hst, Route.start]
          congr 1; ext; simp [h0]
        · simp only [vtx]
          have hfn := D.route_finish (edgeEndpoints_spec e).2
          rw [← hfn, Route.finish]
          congr 1; ext; simp [Route.segments, hlast, hk_eq e]
        · simp only [vtx]
          congr 1; ext; dsimp; omega
      have hbend_int : ∀ (e : G.edgeSet) (j : Fin (k e.1 : ℕ)),
          vtx (Sum.inr ⟨e, j⟩) ∈ routeInterior (D.route (edgeEndpoints_spec e).2) := by
        intro e j
        rw [mem_routeInterior_iff]
        let i : Fin (D.route (edgeEndpoints_spec e).2).segments :=
          ⟨j.val + 1, by rw [Route.segments, ← hk_eq e]; omega⟩
        refine ⟨i, 0, Set.left_mem_Icc.mpr zero_le_one, ?_, ?_, ?_⟩
        · simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte, i, add_zero]
          exact_mod_cast (Nat.succ_ne_zero j.val)
        · simp only [Route.AtEnd, Route.position, Route.segments, ↓reduceIte, i, add_zero]
          have hlt : j.val + 1 < (D.route (edgeEndpoints_spec e).2).bends + 1 := by
            rw [← hk_eq e]; omega
          exact_mod_cast hlt.ne
        · simp [Route.eval, vtx, i]
      have hopen_int : ∀ (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 1)) (t : ℝ),
          t ∈ Set.Ioo (0 : ℝ) 1 →
          segPt (vtx (subdividePathVertex k e i.castSucc))
            (vtx (subdividePathVertex k e i.succ)) t =
            (D.route (edgeEndpoints_spec e).2).eval
              ⟨i.val, by rw [Route.segments, ← hk_eq e]; exact i.isLt⟩ t ∧
          (D.route (edgeEndpoints_spec e).2).eval
              ⟨i.val, by rw [Route.segments, ← hk_eq e]; exact i.isLt⟩ t ∈
            routeInterior (D.route (edgeEndpoints_spec e).2) := by
        intro e i t ht
        let i' : Fin (D.route (edgeEndpoints_spec e).2).segments :=
          ⟨i.val, by rw [Route.segments, ← hk_eq e]; exact i.isLt⟩
        have hev : segPt (vtx (subdividePathVertex k e i.castSucc))
            (vtx (subdividePathVertex k e i.succ)) t =
            (D.route (edgeEndpoints_spec e).2).eval i' t := by
          rw [hvtx_path, hvtx_path, Route.eval, segPt_eq_lineMap]; rfl
        refine ⟨hev, (mem_routeInterior_iff _ _).mpr ⟨i', t, ⟨ht.1.le, ht.2.le⟩, ?_, ?_, rfl⟩⟩
        · simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte, i']
          have : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
          linarith [ht.1]
        · simp only [Route.AtEnd, Route.position, Route.segments, ↓reduceIte, i']
          have hlt : (i.val : ℝ) + 1 ≤ (D.route (edgeEndpoints_spec e).2).bends + 1 := by
            exact_mod_cast (show i.val + 1 ≤ (D.route (edgeEndpoints_spec e).2).bends + 1 by
              rw [← hk_eq e]; omega)
          intro heq'; push_cast at heq'; linarith [ht.2]
      have hvtx_inj : Function.Injective vtx := by
        intro x y hxy
        cases x with
        | inl u =>
          cases y with
          | inl v => exact congrArg Sum.inl (D.vertex_injective hxy)
          | inr ey =>
            exfalso
            have hint := hbend_int ey.1 ey.2
            rw [← hxy] at hint
            exact D.vertex_notMem_interior (edgeEndpoints_spec ey.1).2 u hint
        | inr ex =>
          cases y with
          | inl v =>
            exfalso
            have hint := hbend_int ex.1 ex.2
            rw [hxy] at hint
            exact D.vertex_notMem_interior (edgeEndpoints_spec ex.1).2 v hint
          | inr ey =>
            by_cases he : ex.1 = ey.1
            · rcases ex with ⟨e₁, j₁⟩; rcases ey with ⟨e₂, j₂⟩
              dsimp at he; subst he
              have hsim := D.route_simple (edgeEndpoints_spec e₁).2
              let i₁ : Fin (D.route (edgeEndpoints_spec e₁).2).segments :=
                ⟨j₁.val + 1, by rw [Route.segments, ← hk_eq e₁]; omega⟩
              let i₂ : Fin (D.route (edgeEndpoints_spec e₁).2).segments :=
                ⟨j₂.val + 1, by rw [Route.segments, ← hk_eq e₁]; omega⟩
              have hev : (D.route (edgeEndpoints_spec e₁).2).eval i₁ 0 =
                  (D.route (edgeEndpoints_spec e₁).2).eval i₂ 0 := by
                simpa [Route.eval, vtx, i₁, i₂] using hxy
              rcases hsim i₁ i₂ 0 0 (Set.left_mem_Icc.mpr zero_le_one)
                  (Set.left_mem_Icc.mpr zero_le_one) hev with hpos | ⟨h0, _⟩ | ⟨_, h0⟩
              · simp only [Route.position, i₁, i₂, add_zero] at hpos
                have hj : j₁.val = j₂.val := by
                  have : (j₁.val + 1 : ℕ) = j₂.val + 1 := by exact_mod_cast hpos
                  omega
                exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hj)))
              · simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte,
                  i₁, add_zero] at h0
                exact absurd (by exact_mod_cast h0 : j₁.val + 1 = 0) (Nat.succ_ne_zero _)
              · simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte,
                  i₂, add_zero] at h0
                exact absurd (by exact_mod_cast h0 : j₂.val + 1 = 0) (Nat.succ_ne_zero _)
            · exfalso
              have hne_s : s((edgeEndpoints ex.1).1, (edgeEndpoints ex.1).2) ≠
                  s((edgeEndpoints ey.1).1, (edgeEndpoints ey.1).2) := by
                rw [(edgeEndpoints_spec ex.1).1, (edgeEndpoints_spec ey.1).1]
                exact fun h => he (Subtype.ext h)
              let i₁ : Fin (D.route (edgeEndpoints_spec ex.1).2).segments :=
                ⟨ex.2.val + 1, by rw [Route.segments, ← hk_eq ex.1]; omega⟩
              let i₂ : Fin (D.route (edgeEndpoints_spec ey.1).2).segments :=
                ⟨ey.2.val + 1, by rw [Route.segments, ← hk_eq ey.1]; omega⟩
              have hev : (D.route (edgeEndpoints_spec ex.1).2).eval i₁ 0 =
                  (D.route (edgeEndpoints_spec ey.1).2).eval i₂ 0 := by
                simpa [Route.eval, vtx, i₁, i₂] using hxy
              have hrac := (D.isRAC_iff.mp hD.rac) (edgeEndpoints_spec ex.1).2
                (edgeEndpoints_spec ey.1).2 hne_s i₁ i₂ 0 0
                (Set.left_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one) hev
                (by simpa [Route.eval, vtx, i₁] using hbend_int ex.1 ex.2)
                (by simpa [Route.eval, vtx, i₂] using hbend_int ey.1 ey.2)
              exact lt_irrefl 0 hrac.1.1
      have hnot_open_core : ∀ (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 1))
          (w : SubdivideVert G k),
          ¬ OnOpenSeg (vtx (subdividePathVertex k e i.castSucc))
            (vtx (subdividePathVertex k e i.succ)) (vtx w) := by
        intro e i w hw
        obtain ⟨t, ht, hseg⟩ := (onOpenSeg_iff _ _ _).mp hw
        obtain ⟨hev, hint⟩ := hopen_int e i t ht
        have hw_eq : (D.route (edgeEndpoints_spec e).2).eval
            ⟨i.val, by rw [Route.segments, ← hk_eq e]; exact i.isLt⟩ t = vtx w :=
          hev.symm.trans hseg
        cases w with
        | inl u =>
          rw [hw_eq] at hint
          exact D.vertex_notMem_interior (edgeEndpoints_spec e).2 u hint
        | inr ew =>
          by_cases he : e = ew.1
          · rcases ew with ⟨e', j'⟩; dsimp at he; subst he
            have hsim := D.route_simple (edgeEndpoints_spec e).2
            let i₁ : Fin (D.route (edgeEndpoints_spec e).2).segments :=
              ⟨i.val, by rw [Route.segments, ← hk_eq e]; exact i.isLt⟩
            let i₂ : Fin (D.route (edgeEndpoints_spec e).2).segments :=
              ⟨j'.val + 1, by rw [Route.segments, ← hk_eq e]; omega⟩
            have hev2 : (D.route (edgeEndpoints_spec e).2).eval i₁ t =
                (D.route (edgeEndpoints_spec e).2).eval i₂ 0 := by
              simpa [Route.eval, vtx, i₁, i₂] using hw_eq
            rcases hsim i₁ i₂ t 0 ⟨ht.1.le, ht.2.le⟩ (Set.left_mem_Icc.mpr zero_le_one)
                hev2 with hpos | ⟨_, h1⟩ | ⟨_, h0⟩
            · simp only [Route.position, i₁, i₂, add_zero] at hpos
              have h1' : i.val < j'.val + 1 := by
                exact_mod_cast (show (i.val : ℝ) < ((j'.val + 1 : ℕ) : ℝ) by
                  push_cast at hpos ⊢; linarith [ht.1, hpos])
              have h2' : j'.val + 1 < i.val + 1 := by
                exact_mod_cast (show ((j'.val + 1 : ℕ) : ℝ) < ((i.val + 1 : ℕ) : ℝ) by
                  push_cast at hpos ⊢; linarith [ht.2, hpos])
              omega
            · simp only [Route.AtEnd, Route.position, Route.segments, ↓reduceIte,
                i₂, add_zero] at h1
              have : j'.val + 1 < (D.route (edgeEndpoints_spec e).2).bends + 1 := by
                rw [← hk_eq e]; omega
              exact (Nat.cast_lt (α := ℝ)).mpr this |>.ne h1
            · simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte,
                i₂, add_zero] at h0
              exact absurd (by exact_mod_cast h0 : j'.val + 1 = 0) (Nat.succ_ne_zero _)
          · have hne_s : s((edgeEndpoints e).1, (edgeEndpoints e).2) ≠
                s((edgeEndpoints ew.1).1, (edgeEndpoints ew.1).2) := by
              rw [(edgeEndpoints_spec e).1, (edgeEndpoints_spec ew.1).1]
              exact fun h => he (Subtype.ext h)
            let i₁ : Fin (D.route (edgeEndpoints_spec e).2).segments :=
              ⟨i.val, by rw [Route.segments, ← hk_eq e]; exact i.isLt⟩
            let i₂ : Fin (D.route (edgeEndpoints_spec ew.1).2).segments :=
              ⟨ew.2.val + 1, by rw [Route.segments, ← hk_eq ew.1]; omega⟩
            have hev2 : (D.route (edgeEndpoints_spec e).2).eval i₁ t =
                (D.route (edgeEndpoints_spec ew.1).2).eval i₂ 0 := by
              simpa [Route.eval, vtx, i₁, i₂] using hw_eq
            have hrac := (D.isRAC_iff.mp hD.rac) (edgeEndpoints_spec e).2
              (edgeEndpoints_spec ew.1).2 hne_s i₁ i₂ t 0 ⟨ht.1.le, ht.2.le⟩
              (Set.left_mem_Icc.mpr zero_le_one) hev2 hint
              (by simpa [Route.eval, vtx, i₂] using hbend_int ew.1 ew.2)
            exact lt_irrefl 0 hrac.2.1.1
      let S : StraightLineDrawing (subdivideGraph G k) :=
        { vertex := vtx
          vertex_injective := hvtx_inj
          vertex_notMem_openSeg := fun x y hxy w hw => by
            rcases hxy with ⟨e, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact hnot_open_core e i w hw
            · exact hnot_open_core e i w (onOpenSeg_comm.mp hw) }
      refine (hasStraightLineRACDrawing_iff _).mpr ⟨S, (S.isRAC_iff).mpr ?_⟩
      intro x₁ y₁ x₂ y₂ h₁ h₂ hne_e hc
      obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hc
      have hextract : ∀ {x y : SubdivideVert G k}, (subdivideGraph G k).Adj x y →
          ∃ (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 1)) (dir : Bool),
            (if dir then x = subdividePathVertex k e i.castSucc ∧
                y = subdividePathVertex k e i.succ
              else x = subdividePathVertex k e i.succ ∧
                y = subdividePathVertex k e i.castSucc) := by
        rintro x y ⟨e, i, h | h⟩
        · exact ⟨e, i, true, h⟩
        · exact ⟨e, i, false, h⟩
      obtain ⟨e₁, i₁, dir₁, hdir₁⟩ := hextract h₁
      obtain ⟨e₂, i₂, dir₂, hdir₂⟩ := hextract h₂
      have horient : ∀ (e : G.edgeSet) (i : Fin ((k e.1 : ℕ) + 1)) (dir : Bool)
          {x y : SubdivideVert G k}
          (_ : if dir then x = subdividePathVertex k e i.castSucc ∧
                y = subdividePathVertex k e i.succ
              else x = subdividePathVertex k e i.succ ∧
                y = subdividePathVertex k e i.castSucc)
          (r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 →
          ∃ r' ∈ Set.Ioo (0 : ℝ) 1,
            segPt (vtx x) (vtx y) r =
              (D.route (edgeEndpoints_spec e).2).eval
                ⟨i.val, by rw [Route.segments, ← hk_eq e]; exact i.isLt⟩ r' ∧
            (D.route (edgeEndpoints_spec e).2).eval
                ⟨i.val, by rw [Route.segments, ← hk_eq e]; exact i.isLt⟩ r' ∈
              routeInterior (D.route (edgeEndpoints_spec e).2) ∧
            (vtx y - vtx x =
              segVec (D.route (edgeEndpoints_spec e).2)
                ⟨i.val, by rw [Route.segments, ← hk_eq e]; exact i.isLt⟩ ∨
             vtx y - vtx x =
              -segVec (D.route (edgeEndpoints_spec e).2)
                ⟨i.val, by rw [Route.segments, ← hk_eq e]; exact i.isLt⟩) := by
        intro e i dir x y hd r hr
        cases dir
        · rcases hd with ⟨rfl, rfl⟩
          have hr' : 1 - r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
          obtain ⟨hev, hint⟩ := hopen_int e i (1 - r) hr'
          refine ⟨1 - r, hr', ?_, hint, Or.inr ?_⟩
          · rw [← segPt_one_sub]; exact hev
          · rw [hvtx_path, hvtx_path, segVec_eq]
            have h0 : (⟨i.castSucc.val, by rw [← hk_eq e]; exact i.castSucc.isLt⟩ :
                Fin ((D.route (edgeEndpoints_spec e).2).bends + 2)) =
                (⟨i.val, by rw [Route.segments, ← hk_eq e]; exact i.isLt⟩ :
                  Fin (D.route (edgeEndpoints_spec e).2).segments).castSucc := rfl
            have h1 : (⟨i.succ.val, by rw [← hk_eq e]; exact i.succ.isLt⟩ :
                Fin ((D.route (edgeEndpoints_spec e).2).bends + 2)) =
                (⟨i.val, by rw [Route.segments, ← hk_eq e]; exact i.isLt⟩ :
                  Fin (D.route (edgeEndpoints_spec e).2).segments).succ := rfl
            rw [h0, h1]; ring
        · rcases hd with ⟨rfl, rfl⟩
          obtain ⟨hev, hint⟩ := hopen_int e i r hr
          refine ⟨r, hr, hev, hint, Or.inl ?_⟩
          rw [hvtx_path, hvtx_path, segVec_eq]; rfl
      obtain ⟨s', hs', hev1, hint1, hvec1⟩ := horient e₁ i₁ dir₁ hdir₁ s hs
      obtain ⟨t', ht', hev2, hint2, hvec2⟩ := horient e₂ i₂ dir₂ hdir₂ t ht
      by_cases he : e₁ = e₂
      · subst he
        exfalso
        have hne_i : i₁ ≠ i₂ := by
          intro hi; subst hi
          apply hne_e
          cases dir₁ <;> cases dir₂ <;>
            rcases hdir₁ with ⟨rfl, rfl⟩ <;> rcases hdir₂ with ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
          · exact Sym2.eq_swap
          · rfl
        have hsim := D.route_simple (edgeEndpoints_spec e₁).2
        let j₁ : Fin (D.route (edgeEndpoints_spec e₁).2).segments :=
          ⟨i₁.val, by rw [Route.segments, ← hk_eq e₁]; exact i₁.isLt⟩
        let j₂ : Fin (D.route (edgeEndpoints_spec e₁).2).segments :=
          ⟨i₂.val, by rw [Route.segments, ← hk_eq e₁]; exact i₂.isLt⟩
        rcases hsim j₁ j₂ s' t' ⟨hs'.1.le, hs'.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩
            (hev1.symm.trans (heq.trans hev2)) with hpos | ⟨h0, _⟩ | ⟨h1, _⟩
        · simp only [Route.position, j₁, j₂] at hpos
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_i) with hlt | hgt
          · have : (i₁.val : ℝ) + 1 ≤ i₂.val := by
              exact_mod_cast (show i₁.val + 1 ≤ i₂.val by omega)
            linarith [hs'.2, ht'.1]
          · have : (i₂.val : ℝ) + 1 ≤ i₁.val := by
              exact_mod_cast (show i₂.val + 1 ≤ i₁.val by omega)
            linarith [hs'.1, ht'.2]
        · simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte, j₁] at h0
          have : (0 : ℝ) ≤ i₁.val := Nat.cast_nonneg _
          linarith [hs'.1]
        · simp only [Route.AtEnd, Route.position, Route.segments, ↓reduceIte, j₁] at h1
          have : (i₁.val : ℝ) + 1 ≤ (D.route (edgeEndpoints_spec e₁).2).bends + 1 := by
            exact_mod_cast (show i₁.val + 1 ≤ (D.route (edgeEndpoints_spec e₁).2).bends + 1 by
              rw [← hk_eq e₁]; omega)
          push_cast at h1; linarith [hs'.2]
      · have hne_s : s((edgeEndpoints e₁).1, (edgeEndpoints e₁).2) ≠
            s((edgeEndpoints e₂).1, (edgeEndpoints e₂).2) := by
          rw [(edgeEndpoints_spec e₁).1, (edgeEndpoints_spec e₂).1]
          exact fun h => he (Subtype.ext h)
        let j₁ : Fin (D.route (edgeEndpoints_spec e₁).2).segments :=
          ⟨i₁.val, by rw [Route.segments, ← hk_eq e₁]; exact i₁.isLt⟩
        let j₂ : Fin (D.route (edgeEndpoints_spec e₂).2).segments :=
          ⟨i₂.val, by rw [Route.segments, ← hk_eq e₂]; exact i₂.isLt⟩
        have hrac := (D.isRAC_iff.mp hD.rac) (edgeEndpoints_spec e₁).2 (edgeEndpoints_spec e₂).2
          hne_s j₁ j₂ s' t' ⟨hs'.1.le, hs'.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩
          (hev1.symm.trans (heq.trans hev2)) hint1 hint2
        change Orthogonal (vtx y₁ - vtx x₁) (vtx y₂ - vtx x₂)
        rcases hvec1 with h1 | h1 <;> rcases hvec2 with h2 | h2 <;> rw [h1, h2]
        · exact hrac.2.2
        · exact hrac.2.2.neg_right
        · exact hrac.2.2.neg_left
        · exact hrac.2.2.neg_left.neg_right
  · rintro ⟨k, hkβ, hksum, hS_ex⟩
    obtain ⟨S, hS⟩ := (hasStraightLineRACDrawing_iff _).mp hS_ex
    have hS' := S.isRAC_iff.mp hS
    let r₀ : G.edgeSet → Route := fun e =>
      { bends := (k e.1 : ℕ)
        point := fun i => S.vertex (subdividePathVertex k e i) }
    have hr₀_props : ∀ e : G.edgeSet,
        ∃ q : Route, q.bends ≤ (k e.1 : ℕ) ∧
          q.start = S.vertex (Sum.inl (edgeEndpoints e).1) ∧
          q.finish = S.vertex (Sum.inl (edgeEndpoints e).2) ∧
          q.IsSimple ∧ NoCollinearBend q ∧
          (∀ m : Fin q.bends,
            (∃ j : Fin (k e.1 : ℕ), q.point m.succ.castSucc = S.vertex (Sum.inr ⟨e, j⟩)) ∨
            (∃ (i₁ i₂ : Fin ((k e.1 : ℕ) + 1)), i₁ ≠ i₂ ∧
              OnOpenSeg (S.vertex (subdividePathVertex k e i₁.castSucc))
                (S.vertex (subdividePathVertex k e i₁.succ)) (q.point m.succ.castSucc) ∧
              OnOpenSeg (S.vertex (subdividePathVertex k e i₂.castSucc))
                (S.vertex (subdividePathVertex k e i₂.succ)) (q.point m.succ.castSucc) ∧
              Orthogonal (S.vertex (subdividePathVertex k e i₁.succ) -
                  S.vertex (subdividePathVertex k e i₁.castSucc))
                (S.vertex (subdividePathVertex k e i₂.succ) -
                  S.vertex (subdividePathVertex k e i₂.castSucc)))) ∧
          (∀ (a : Fin q.segments) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
            (∀ (j : Fin (k e.1 : ℕ)), q.eval a t ≠ S.vertex (Sum.inr ⟨e, j⟩)) →
            (∀ (i₁ i₂ : Fin ((k e.1 : ℕ) + 1)), i₁ ≠ i₂ →
              ¬ (OnOpenSeg (S.vertex (subdividePathVertex k e i₁.castSucc))
                  (S.vertex (subdividePathVertex k e i₁.succ)) (q.eval a t) ∧
                OnOpenSeg (S.vertex (subdividePathVertex k e i₂.castSucc))
                  (S.vertex (subdividePathVertex k e i₂.succ)) (q.eval a t))) →
            ∃ (i : Fin ((k e.1 : ℕ) + 1)) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 ∧
              q.eval a t = segPt (S.vertex (subdividePathVertex k e i.castSucc))
                (S.vertex (subdividePathVertex k e i.succ)) s ∧
              cross2 (segVec q a)
                (S.vertex (subdividePathVertex k e i.succ) -
                  S.vertex (subdividePathVertex k e i.castSucc)) = 0) := by
      intro e
      have h_inj : Function.Injective (r₀ e).point :=
        S.vertex_injective.comp (subdividePathVertex_injective k e)
      have h_not_open : ∀ (i : Fin (r₀ e).segments) (m : Fin ((r₀ e).bends + 2)),
          ¬ OnOpenSeg ((r₀ e).point i.castSucc) ((r₀ e).point i.succ) ((r₀ e).point m) := by
        intro i m
        exact S.vertex_notMem_openSeg (subdivideGraph_adj_step k e i) (subdividePathVertex k e m)
      have h_rac : ∀ (i j : Fin (r₀ e).segments), i ≠ j →
          SegProperCrosses ((r₀ e).point i.castSucc) ((r₀ e).point i.succ)
            ((r₀ e).point j.castSucc) ((r₀ e).point j.succ) →
          Orthogonal (segVec (r₀ e) i) (segVec (r₀ e) j) := by
        intro i j hne hc
        have hne_e : s(subdividePathVertex k e i.castSucc, subdividePathVertex k e i.succ) ≠
            s(subdividePathVertex k e j.castSucc, subdividePathVertex k e j.succ) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have : i.val = j.val := by
              simpa [Fin.ext_iff] using subdividePathVertex_injective k e h1
            exact hne (Fin.ext this)
          · have h1' : i.val = j.val + 1 := by
              simpa [Fin.ext_iff] using subdividePathVertex_injective k e h1
            have h2' : i.val + 1 = j.val := by
              simpa [Fin.ext_iff] using subdividePathVertex_injective k e h2
            omega
        rw [segVec_eq, segVec_eq]
        exact hS' (subdivideGraph_adj_step k e i) (subdivideGraph_adj_step k e j) hne_e hc
      obtain ⟨r₁, hr1_b, hr1_s, hr1_f, hr1_sim, hr1_bends, hr1_open⟩ :=
        exists_simple_shortcut_of_racRoute (r₀ e) h_inj h_not_open h_rac
      have hr0_s : (r₀ e).start = S.vertex (Sum.inl (edgeEndpoints e).1) := by
        simp [r₀, Route.start, subdividePathVertex]
      have hr0_f : (r₀ e).finish = S.vertex (Sum.inl (edgeEndpoints e).2) := by
        simp only [r₀, Route.finish, Route.segments, Fin.last, subdividePathVertex]
        simp
      obtain ⟨q, hqb, hqs, hqf, hqsim, hqnc, _, _, hqbends, hqopen⟩ :=
        exists_noCollinearBend_of_isSimple r₁ hr1_sim
      have hr1_bend_classify : ∀ m : Fin r₁.bends,
          (∃ j : Fin (k e.1 : ℕ), r₁.point m.succ.castSucc = S.vertex (Sum.inr ⟨e, j⟩)) ∨
          (∃ (i₁ i₂ : Fin ((k e.1 : ℕ) + 1)), i₁ ≠ i₂ ∧
            OnOpenSeg (S.vertex (subdividePathVertex k e i₁.castSucc))
              (S.vertex (subdividePathVertex k e i₁.succ)) (r₁.point m.succ.castSucc) ∧
            OnOpenSeg (S.vertex (subdividePathVertex k e i₂.castSucc))
              (S.vertex (subdividePathVertex k e i₂.succ)) (r₁.point m.succ.castSucc) ∧
            Orthogonal (S.vertex (subdividePathVertex k e i₁.succ) -
                S.vertex (subdividePathVertex k e i₁.castSucc))
              (S.vertex (subdividePathVertex k e i₂.succ) -
                S.vertex (subdividePathVertex k e i₂.castSucc))) := by
        intro m
        rcases hr1_bends m with ⟨j, hj⟩ | ⟨i₁, i₂, hne, ho₁, ho₂, horth⟩
        · left
          refine ⟨j, ?_⟩
          rw [hj]; simp only [r₀, subdividePathVertex]
          have hjlt : j.val < (k e.1 : ℕ) := j.isLt
          have h1 : ¬ ((j.succ.castSucc : Fin ((k e.1 : ℕ) + 2)).val = 0) := by simp
          have h2 : ¬ ((j.succ.castSucc : Fin ((k e.1 : ℕ) + 2)).val = (k e.1 : ℕ) + 1) := by
            simp; omega
          simp only [h1, h2, ↓reduceDIte]
          congr 3
        · right
          rw [segVec_eq, segVec_eq] at horth
          exact ⟨i₁, i₂, hne, ho₁, ho₂, horth⟩
      refine ⟨q, hqb.trans hr1_b, hqs.trans (hr1_s.trans hr0_s), hqf.trans (hr1_f.trans hr0_f),
        hqsim, hqnc, ?_, ?_⟩
      · intro m
        obtain ⟨m', hm'⟩ := hqbends m
        rw [hm']
        exact hr1_bend_classify m'
      · intro a t ht hnotv hnotx
        have hnot_r1b : ∀ m : Fin r₁.bends, q.eval a t ≠ r₁.point m.succ.castSucc := by
          intro m hmeq
          rcases hr1_bend_classify m with ⟨j, hj⟩ | ⟨i₁, i₂, hne, ho₁, ho₂, _⟩
          · exact hnotv j (hmeq.trans hj)
          · exact hnotx i₁ i₂ hne ⟨hmeq ▸ ho₁, hmeq ▸ ho₂⟩
        obtain ⟨a₁, t₁, ht₁, hev₁, hcr₁⟩ := hqopen a t ht hnot_r1b
        obtain ⟨i, s, hs, hev₂, hcr₂⟩ := hr1_open a₁ t₁ ht₁
        have hvne : segVec r₁ a₁ ≠ 0 := by
          rw [segVec_eq]; exact sub_ne_zero.mpr (hr1_sim.segment_ne a₁).symm
        have hev₂' : r₁.eval a₁ t₁ =
            segPt (S.vertex (subdividePathVertex k e i.castSucc))
              (S.vertex (subdividePathVertex k e i.succ)) s :=
          hev₂.trans (by rw [Route.eval, ← segPt_eq_lineMap])
        have hcr₂' : cross2 (segVec r₁ a₁)
            (S.vertex (subdividePathVertex k e i.succ) -
              S.vertex (subdividePathVertex k e i.castSucc)) = 0 := by
          rw [← segVec_eq (p := r₀ e) (i := i)]; exact hcr₂
        exact ⟨i, s, hs, hev₁.trans hev₂', cross2_eq_zero_trans hvne hcr₁ hcr₂'⟩
    let chosen : G.edgeSet → Route := fun e => Classical.choose (hr₀_props e)
    have hchosen := fun e => Classical.choose_spec (hr₀_props e)
    have hchosen_pt : ∀ (e : G.edgeSet) (a : Fin (chosen e).segments) (t : ℝ),
        t ∈ Set.Icc (0 : ℝ) 1 → (chosen e).eval a t ∈ routeInterior (chosen e) →
        (∃ m : Fin (chosen e).bends, (chosen e).eval a t = (chosen e).point m.succ.castSucc) ∨
        t ∈ Set.Ioo (0 : ℝ) 1 := by
      intro e a t ht hint
      by_cases ht0 : t = 0
      · subst ht0
        left
        have ha0 : a.val ≠ 0 := by
          intro ha
          have hst : (chosen e).eval a 0 = (chosen e).start := by
            simp only [Route.eval, Route.start, AffineMap.lineMap_apply_zero]
            congr 1; ext; simp [ha]
          rw [routeInterior_eq_support_diff (hchosen e).2.2.2.1, hst] at hint
          exact hint.2 (Or.inl rfl)
        refine ⟨⟨a.val - 1, by have := a.isLt; simp [Route.segments] at this; omega⟩, ?_⟩
        simp only [Route.eval, AffineMap.lineMap_apply_zero]
        congr 1; ext; simp; omega
      · by_cases ht1 : t = 1
        · subst ht1
          left
          have ha1 : a.val ≠ (chosen e).bends := by
            intro ha
            have hfn : (chosen e).eval a 1 = (chosen e).finish := by
              simp only [Route.eval, Route.finish, Route.segments, AffineMap.lineMap_apply_one]
              congr 1; ext; simp [ha]
            rw [routeInterior_eq_support_diff (hchosen e).2.2.2.1, hfn] at hint
            exact hint.2 (Or.inr rfl)
          refine ⟨⟨a.val, by have := a.isLt; simp [Route.segments] at this; omega⟩, ?_⟩
          simp only [Route.eval, AffineMap.lineMap_apply_one]; rfl
        · exact Or.inr ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    have hnot_vtx : ∀ (e : G.edgeSet) (w : V), S.vertex (Sum.inl w) ∉ routeInterior (chosen e) := by
      intro e w hw
      obtain ⟨a, t, ht, -, -, heq⟩ := (mem_routeInterior_iff _ _).mp hw
      have hint : (chosen e).eval a t ∈ routeInterior (chosen e) := heq ▸ hw
      rcases hchosen_pt e a t ht hint with ⟨m, hm⟩ | ht_oo
      · rcases (hchosen e).2.2.2.2.2.1 m with ⟨j, hj⟩ | ⟨i₁, _, _, ho₁, _, _⟩
        · have : S.vertex (Sum.inl w) = S.vertex (Sum.inr ⟨e, j⟩) := heq.symm.trans (hm.trans hj)
          cases S.vertex_injective this
        · rw [← hm, heq] at ho₁
          exact S.vertex_notMem_openSeg (subdivideGraph_adj_step k e i₁) (Sum.inl w) ho₁
      · have hnotv : ∀ j : Fin (k e.1 : ℕ), (chosen e).eval a t ≠ S.vertex (Sum.inr ⟨e, j⟩) := by
          intro j hj
          cases S.vertex_injective (heq.symm.trans hj)
        have hnotx : ∀ (i₁ i₂ : Fin ((k e.1 : ℕ) + 1)), i₁ ≠ i₂ →
            ¬ (OnOpenSeg (S.vertex (subdividePathVertex k e i₁.castSucc))
                (S.vertex (subdividePathVertex k e i₁.succ)) ((chosen e).eval a t) ∧
              OnOpenSeg (S.vertex (subdividePathVertex k e i₂.castSucc))
                (S.vertex (subdividePathVertex k e i₂.succ)) ((chosen e).eval a t)) := by
          intro i₁ _ _ ⟨ho₁, _⟩
          rw [heq] at ho₁
          exact S.vertex_notMem_openSeg (subdivideGraph_adj_step k e i₁) (Sum.inl w) ho₁
        obtain ⟨i, s, hs, hev, _⟩ := (hchosen e).2.2.2.2.2.2 a t ht_oo hnotv hnotx
        exact S.vertex_notMem_openSeg (subdivideGraph_adj_step k e i) (Sum.inl w)
          ((onOpenSeg_iff _ _ _).mpr ⟨s, hs, hev.symm.trans heq⟩)
    have hbend_disj : ∀ {e₁ e₂ : G.edgeSet}, e₁ ≠ e₂ →
        ∀ (m : Fin (chosen e₁).bends) (i : Fin ((k e₂.1 : ℕ) + 1)),
          ¬ OnOpenSeg (S.vertex (subdividePathVertex k e₂ i.castSucc))
            (S.vertex (subdividePathVertex k e₂ i.succ)) ((chosen e₁).point m.succ.castSucc) := by
      intro e₁ e₂ hne m i ho
      rcases (hchosen e₁).2.2.2.2.2.1 m with ⟨j, hj⟩ | ⟨i₁, i₂, _, ho₁, ho₂, horth12⟩
      · rw [hj] at ho
        exact S.vertex_notMem_openSeg (subdivideGraph_adj_step k e₂ i) (Sum.inr ⟨e₁, j⟩) ho
      · obtain ⟨s, hs, hse⟩ := (onOpenSeg_iff _ _ _).mp ho
        obtain ⟨s₁, hs₁, hse₁⟩ := (onOpenSeg_iff _ _ _).mp ho₁
        obtain ⟨s₂, hs₂, hse₂⟩ := (onOpenSeg_iff _ _ _).mp ho₂
        have horth_1 := hS' (subdivideGraph_adj_step k e₂ i) (subdivideGraph_adj_step k e₁ i₁)
          (subdivideGraph_edge_ne_of_ne k hne.symm i i₁)
          ((segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, s₁, hs₁, hse.trans hse₁.symm⟩)
        have horth_2 := hS' (subdivideGraph_adj_step k e₂ i) (subdivideGraph_adj_step k e₁ i₂)
          (subdivideGraph_edge_ne_of_ne k hne.symm i i₂)
          ((segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, s₂, hs₂, hse.trans hse₂.symm⟩)
        have hne_v : S.vertex (subdividePathVertex k e₂ i.succ) -
            S.vertex (subdividePathVertex k e₂ i.castSucc) ≠ 0 :=
          sub_ne_zero.mpr (fun h => subdividePathVertex_ne_succ k e₂ i (S.vertex_injective h).symm)
        have hne_v1 : S.vertex (subdividePathVertex k e₁ i₁.succ) -
            S.vertex (subdividePathVertex k e₁ i₁.castSucc) ≠ 0 :=
          sub_ne_zero.mpr (fun h => subdividePathVertex_ne_succ k e₁ i₁ (S.vertex_injective h).symm)
        have hne_v2 : S.vertex (subdividePathVertex k e₁ i₂.succ) -
            S.vertex (subdividePathVertex k e₁ i₂.castSucc) ≠ 0 :=
          sub_ne_zero.mpr (fun h => subdividePathVertex_ne_succ k e₁ i₂ (S.vertex_injective h).symm)
        exact cross2_ne_zero_of_orthogonal hne_v1 hne_v2 horth12
          (cross2_eq_zero_of_orthogonal hne_v horth_1.symm horth_2.symm)
    have hbend_ne_bend : ∀ {e₁ e₂ : G.edgeSet}, e₁ ≠ e₂ →
        ∀ (m₁ : Fin (chosen e₁).bends) (m₂ : Fin (chosen e₂).bends),
          (chosen e₁).point m₁.succ.castSucc ≠ (chosen e₂).point m₂.succ.castSucc := by
      intro e₁ e₂ hne m₁ m₂ heq
      rcases (hchosen e₁).2.2.2.2.2.1 m₁ with ⟨j₁, hj₁⟩ | ⟨i₁, _, _, ho₁, _, _⟩
      · rcases (hchosen e₂).2.2.2.2.2.1 m₂ with ⟨j₂, hj₂⟩ | ⟨i₂, _, _, ho₂, _, _⟩
        · exact hne (congrArg Sigma.fst (Sum.inr.inj (S.vertex_injective
            (hj₁.symm.trans (heq.trans hj₂)))))
        · rw [← heq, hj₁] at ho₂
          exact S.vertex_notMem_openSeg (subdivideGraph_adj_step k e₂ i₂) (Sum.inr ⟨e₁, j₁⟩) ho₂
      · rw [heq] at ho₁
        exact hbend_disj hne.symm m₂ i₁ ho₁
    have hchosen_rac_pair : ∀ {e₁ e₂ : G.edgeSet}, e₁ ≠ e₂ →
        ∀ (a₁ : Fin (chosen e₁).segments) (a₂ : Fin (chosen e₂).segments) (s t : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
          (chosen e₁).eval a₁ s = (chosen e₂).eval a₂ t →
          (chosen e₁).eval a₁ s ∈ routeInterior (chosen e₁) →
          (chosen e₂).eval a₂ t ∈ routeInterior (chosen e₂) →
          s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
            Orthogonal (segVec (chosen e₁) a₁) (segVec (chosen e₂) a₂) := by
      intro e₁ e₂ hne a₁ a₂ s t hs ht heq hint₁ hint₂
      have hpoint_disj_from_bend : ∀ {ea eb : G.edgeSet} (_ : ea ≠ eb)
          (ma : Fin (chosen ea).bends) (ab : Fin (chosen eb).segments) (tb : ℝ),
          tb ∈ Set.Icc (0 : ℝ) 1 → (chosen eb).eval ab tb ∈ routeInterior (chosen eb) →
          (chosen ea).point ma.succ.castSucc ≠ (chosen eb).eval ab tb := by
        intro ea eb hab ma ab tb htb hintb heqb
        rcases hchosen_pt eb ab tb htb hintb with ⟨mb, hmb⟩ | htb_oo
        · exact hbend_ne_bend hab ma mb (heqb.trans hmb)
        · have hnotv : ∀ j : Fin (k eb.1 : ℕ),
              (chosen eb).eval ab tb ≠ S.vertex (Sum.inr ⟨eb, j⟩) := by
            intro j hj
            have hpt : (chosen ea).point ma.succ.castSucc = S.vertex (Sum.inr ⟨eb, j⟩) :=
              heqb.trans hj
            rcases (hchosen ea).2.2.2.2.2.1 ma with ⟨ja, hja⟩ | ⟨i₁, _, _, ho₁, _, _⟩
            · exact hab (congrArg Sigma.fst (Sum.inr.inj (S.vertex_injective (hja.symm.trans hpt))))
            · rw [hpt] at ho₁
              exact S.vertex_notMem_openSeg (subdivideGraph_adj_step k ea i₁) (Sum.inr ⟨eb, j⟩) ho₁
          have hnotx : ∀ (i₁ i₂ : Fin ((k eb.1 : ℕ) + 1)), i₁ ≠ i₂ →
              ¬ (OnOpenSeg (S.vertex (subdividePathVertex k eb i₁.castSucc))
                  (S.vertex (subdividePathVertex k eb i₁.succ)) ((chosen eb).eval ab tb) ∧
                OnOpenSeg (S.vertex (subdividePathVertex k eb i₂.castSucc))
                  (S.vertex (subdividePathVertex k eb i₂.succ)) ((chosen eb).eval ab tb)) := by
            intro i₁ _ _ ⟨ho₁, _⟩
            rw [← heqb] at ho₁
            exact hbend_disj hab ma i₁ ho₁
          obtain ⟨i, u, hu, hevu, _⟩ := (hchosen eb).2.2.2.2.2.2 ab tb htb_oo hnotv hnotx
          exact hbend_disj hab ma i ((onOpenSeg_iff _ _ _).mpr ⟨u, hu, hevu.symm.trans heqb.symm⟩)
      have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 := by
        rcases hchosen_pt e₁ a₁ s hs hint₁ with ⟨m₁, hm₁⟩ | hs_oo
        · exact absurd (hm₁.symm.trans heq) (hpoint_disj_from_bend hne m₁ a₂ t ht hint₂)
        · exact hs_oo
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := by
        rcases hchosen_pt e₂ a₂ t ht hint₂ with ⟨m₂, hm₂⟩ | ht_oo
        · exact absurd (hm₂.symm.trans heq.symm) (hpoint_disj_from_bend hne.symm m₂ a₁ s hs hint₁)
        · exact ht_oo
      have hextract_open : ∀ {ea eb : G.edgeSet} (_ : ea ≠ eb)
          (aa : Fin (chosen ea).segments) (ab : Fin (chosen eb).segments)
          (sa sb : ℝ), sa ∈ Set.Ioo (0 : ℝ) 1 → sb ∈ Set.Ioo (0 : ℝ) 1 →
          (chosen ea).eval aa sa = (chosen eb).eval ab sb →
          ∃ (ia : Fin ((k ea.1 : ℕ) + 1)) (ua : ℝ), ua ∈ Set.Ioo (0 : ℝ) 1 ∧
            (chosen ea).eval aa sa =
              segPt (S.vertex (subdividePathVertex k ea ia.castSucc))
                (S.vertex (subdividePathVertex k ea ia.succ)) ua ∧
            cross2 (segVec (chosen ea) aa)
              (S.vertex (subdividePathVertex k ea ia.succ) -
                S.vertex (subdividePathVertex k ea ia.castSucc)) = 0 := by
        intro ea eb hab aa ab sa sb hsa hsb heqab
        by_contra hnone
        have hnotv_a : ∀ j : Fin (k ea.1 : ℕ),
            (chosen ea).eval aa sa ≠ S.vertex (Sum.inr ⟨ea, j⟩) := by
          intro j hj
          have hnotv_b : ∀ j' : Fin (k eb.1 : ℕ),
              (chosen eb).eval ab sb ≠ S.vertex (Sum.inr ⟨eb, j'⟩) := by
            intro j' hj'
            exact hab (congrArg Sigma.fst (Sum.inr.inj (S.vertex_injective
              (hj.symm.trans (heqab.trans hj')))))
          have hnotx_b : ∀ (i₁ i₂ : Fin ((k eb.1 : ℕ) + 1)), i₁ ≠ i₂ →
              ¬ (OnOpenSeg (S.vertex (subdividePathVertex k eb i₁.castSucc))
                  (S.vertex (subdividePathVertex k eb i₁.succ)) ((chosen eb).eval ab sb) ∧
                OnOpenSeg (S.vertex (subdividePathVertex k eb i₂.castSucc))
                  (S.vertex (subdividePathVertex k eb i₂.succ)) ((chosen eb).eval ab sb)) := by
            intro i₁ _ _ ⟨ho₁, _⟩
            rw [← heqab, hj] at ho₁
            exact S.vertex_notMem_openSeg (subdivideGraph_adj_step k eb i₁) (Sum.inr ⟨ea, j⟩) ho₁
          obtain ⟨ib, ub, hub, hevb, _⟩ := (hchosen eb).2.2.2.2.2.2 ab sb hsb hnotv_b hnotx_b
          exact S.vertex_notMem_openSeg (subdivideGraph_adj_step k eb ib) (Sum.inr ⟨ea, j⟩)
            ((onOpenSeg_iff _ _ _).mpr ⟨ub, hub, hevb.symm.trans (heqab.symm.trans hj)⟩)
        have hnotx_a : ∀ (i₁ i₂ : Fin ((k ea.1 : ℕ) + 1)), i₁ ≠ i₂ →
            ¬ (OnOpenSeg (S.vertex (subdividePathVertex k ea i₁.castSucc))
                (S.vertex (subdividePathVertex k ea i₁.succ)) ((chosen ea).eval aa sa) ∧
              OnOpenSeg (S.vertex (subdividePathVertex k ea i₂.castSucc))
                (S.vertex (subdividePathVertex k ea i₂.succ)) ((chosen ea).eval aa sa)) := by
          intro i₁ i₂ hne12 ⟨ho₁, ho₂⟩
          obtain ⟨s₁, hs₁, hse₁⟩ := (onOpenSeg_iff _ _ _).mp ho₁
          obtain ⟨s₂, hs₂, hse₂⟩ := (onOpenSeg_iff _ _ _).mp ho₂
          have hne_12e : s(subdividePathVertex k ea i₁.castSucc, subdividePathVertex k ea i₁.succ) ≠
              s(subdividePathVertex k ea i₂.castSucc, subdividePathVertex k ea i₂.succ) := by
            intro h
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact hne12 (Fin.ext (by
                simpa [Fin.ext_iff] using subdividePathVertex_injective k ea h1))
            · have h1' : i₁.val = i₂.val + 1 := by
                simpa [Fin.ext_iff] using subdividePathVertex_injective k ea h1
              have h2' : i₁.val + 1 = i₂.val := by
                simpa [Fin.ext_iff] using subdividePathVertex_injective k ea h2
              omega
          have horth12 := hS' (subdivideGraph_adj_step k ea i₁) (subdivideGraph_adj_step k ea i₂)
            hne_12e ((segProperCrosses_iff _ _ _ _).mpr ⟨s₁, hs₁, s₂, hs₂, hse₁.trans hse₂.symm⟩)
          have hno_eb_seg : ∀ (ib : Fin ((k eb.1 : ℕ) + 1)),
              ¬ OnOpenSeg (S.vertex (subdividePathVertex k eb ib.castSucc))
                (S.vertex (subdividePathVertex k eb ib.succ)) ((chosen eb).eval ab sb) := by
            intro ib ho_eb
            obtain ⟨ub, hub, hevb⟩ := (onOpenSeg_iff _ _ _).mp ho_eb
            have horth_1 := hS' (subdivideGraph_adj_step k eb ib) (subdivideGraph_adj_step k ea i₁)
              (subdivideGraph_edge_ne_of_ne k hab.symm ib i₁)
              ((segProperCrosses_iff _ _ _ _).mpr
                ⟨ub, hub, s₁, hs₁, hevb.trans (heqab.symm.trans hse₁.symm)⟩)
            have horth_2 := hS' (subdivideGraph_adj_step k eb ib) (subdivideGraph_adj_step k ea i₂)
              (subdivideGraph_edge_ne_of_ne k hab.symm ib i₂)
              ((segProperCrosses_iff _ _ _ _).mpr
                ⟨ub, hub, s₂, hs₂, hevb.trans (heqab.symm.trans hse₂.symm)⟩)
            have hne_v : S.vertex (subdividePathVertex k eb ib.succ) -
                S.vertex (subdividePathVertex k eb ib.castSucc) ≠ 0 :=
              sub_ne_zero.mpr (fun h => subdividePathVertex_ne_succ k eb ib
                (S.vertex_injective h).symm)
            have hne_v1 : S.vertex (subdividePathVertex k ea i₁.succ) -
                S.vertex (subdividePathVertex k ea i₁.castSucc) ≠ 0 :=
              sub_ne_zero.mpr (fun h => subdividePathVertex_ne_succ k ea i₁
                (S.vertex_injective h).symm)
            have hne_v2 : S.vertex (subdividePathVertex k ea i₂.succ) -
                S.vertex (subdividePathVertex k ea i₂.castSucc) ≠ 0 :=
              sub_ne_zero.mpr (fun h => subdividePathVertex_ne_succ k ea i₂
                (S.vertex_injective h).symm)
            exact cross2_ne_zero_of_orthogonal hne_v1 hne_v2 horth12
              (cross2_eq_zero_of_orthogonal hne_v horth_1.symm horth_2.symm)
          have hnotv_b : ∀ j' : Fin (k eb.1 : ℕ),
              (chosen eb).eval ab sb ≠ S.vertex (Sum.inr ⟨eb, j'⟩) := by
            intro j' hj'
            exact S.vertex_notMem_openSeg (subdivideGraph_adj_step k ea i₁) (Sum.inr ⟨eb, j'⟩)
              ((onOpenSeg_iff _ _ _).mpr ⟨s₁, hs₁, hse₁.trans (heqab.trans hj')⟩)
          have hnotx_b : ∀ (j₁ j₂ : Fin ((k eb.1 : ℕ) + 1)), j₁ ≠ j₂ →
              ¬ (OnOpenSeg (S.vertex (subdividePathVertex k eb j₁.castSucc))
                  (S.vertex (subdividePathVertex k eb j₁.succ)) ((chosen eb).eval ab sb) ∧
                OnOpenSeg (S.vertex (subdividePathVertex k eb j₂.castSucc))
                  (S.vertex (subdividePathVertex k eb j₂.succ)) ((chosen eb).eval ab sb)) :=
            fun j₁ _ _ ⟨ho, _⟩ => hno_eb_seg j₁ ho
          obtain ⟨ib, ub, hub, hevb, _⟩ := (hchosen eb).2.2.2.2.2.2 ab sb hsb hnotv_b hnotx_b
          exact hno_eb_seg ib ((onOpenSeg_iff _ _ _).mpr ⟨ub, hub, hevb.symm⟩)
        exact hnone ((hchosen ea).2.2.2.2.2.2 aa sa hsa hnotv_a hnotx_a)
      obtain ⟨i₁, u₁, hu₁, hev₁, hcr₁⟩ := hextract_open hne a₁ a₂ s t hs_oo ht_oo heq
      obtain ⟨i₂, u₂, hu₂, hev₂, hcr₂⟩ := hextract_open hne.symm a₂ a₁ t s ht_oo hs_oo heq.symm
      have horth := hS' (subdivideGraph_adj_step k e₁ i₁) (subdivideGraph_adj_step k e₂ i₂)
        (subdivideGraph_edge_ne_of_ne k hne i₁ i₂)
        ((segProperCrosses_iff _ _ _ _).mpr ⟨u₁, hu₁, u₂, hu₂, hev₁.symm.trans (heq.trans hev₂)⟩)
      have hne_v1 : S.vertex (subdividePathVertex k e₁ i₁.succ) -
          S.vertex (subdividePathVertex k e₁ i₁.castSucc) ≠ 0 :=
        sub_ne_zero.mpr (fun h => subdividePathVertex_ne_succ k e₁ i₁ (S.vertex_injective h).symm)
      have hne_v2 : S.vertex (subdividePathVertex k e₂ i₂.succ) -
          S.vertex (subdividePathVertex k e₂ i₂.castSucc) ≠ 0 :=
        sub_ne_zero.mpr (fun h => subdividePathVertex_ne_succ k e₂ i₂ (S.vertex_injective h).symm)
      have h1 := horth.of_cross2_left hne_v1 (by rw [cross2_antisymm, hcr₁, neg_zero])
      exact ⟨hs_oo, ht_oo,
        (h1.symm.of_cross2_left hne_v2 (by rw [cross2_antisymm, hcr₂, neg_zero])).symm⟩
    let mkRoute : ∀ ⦃u v : V⦄, G.Adj u v → Route := fun u v h =>
      let e : G.edgeSet := ⟨s(u, v), h⟩
      if (edgeEndpoints e).1 = u then chosen e else (chosen e).reverse
    have hmkRoute_end : ∀ ⦃u v : V⦄ (h : G.Adj u v),
        (mkRoute h).start = S.vertex (Sum.inl u) ∧
        (mkRoute h).finish = S.vertex (Sum.inl v) ∧
        mkRoute h.symm = (mkRoute h).reverse := by
      intro u v h
      let e : G.edgeSet := ⟨s(u, v), h⟩
      have heq : s((edgeEndpoints e).1, (edgeEndpoints e).2) = s(u, v) := (edgeEndpoints_spec e).1
      have hrev_start : ∀ p : Route, p.reverse.start = p.finish := fun p => by
        simp only [Route.start, Route.finish, Route.reverse, Route.segments]
        congr 1
      have hrev_finish : ∀ p : Route, p.reverse.finish = p.start := fun p => by
        simp [Route.start, Route.finish, Route.reverse, Route.segments]
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hes : (⟨s(v, u), h.symm⟩ : G.edgeSet) = e := Subtype.ext Sym2.eq_swap
        refine ⟨?_, ?_, ?_⟩
        · simp only [mkRoute, e, h1, ↓reduceIte]; rw [(hchosen e).2.1, h1]
        · simp only [mkRoute, e, h1, ↓reduceIte]; rw [(hchosen e).2.2.1, h2]
        · change (if (edgeEndpoints ⟨s(v, u), h.symm⟩).1 = v then
              chosen ⟨s(v, u), h.symm⟩ else (chosen ⟨s(v, u), h.symm⟩).reverse) =
            (if (edgeEndpoints e).1 = u then chosen e else (chosen e).reverse).reverse
          rw [hes, h1]; simp only [h.ne, ↓reduceIte]
      · have hne : (edgeEndpoints e).1 ≠ u := by rw [h1]; exact h.ne.symm
        have hes : (⟨s(v, u), h.symm⟩ : G.edgeSet) = e := Subtype.ext Sym2.eq_swap
        refine ⟨?_, ?_, ?_⟩
        · simp only [mkRoute, e, hne, ↓reduceIte, hrev_start]; rw [(hchosen e).2.2.1, h2]
        · simp only [mkRoute, e, hne, ↓reduceIte, hrev_finish]; rw [(hchosen e).2.1, h1]
        · change (if (edgeEndpoints ⟨s(v, u), h.symm⟩).1 = v then
              chosen ⟨s(v, u), h.symm⟩ else (chosen ⟨s(v, u), h.symm⟩).reverse) =
            (if (edgeEndpoints e).1 = u then chosen e else (chosen e).reverse).reverse
          rw [hes, h1]; simp only [h.ne.symm, ↓reduceIte, Route.reverse_reverse]
    let D : PolylineDrawing G :=
      { vertex := fun v => S.vertex (Sum.inl v)
        route := mkRoute
        vertex_injective := S.vertex_injective.comp Sum.inl_injective
        route_start := fun _ _ h => (hmkRoute_end h).1
        route_finish := fun _ _ h => (hmkRoute_end h).2.1
        route_symm := fun _ _ h => (hmkRoute_end h).2.2
        route_simple := fun u v h => by
          dsimp only [mkRoute]
          split_ifs
          · exact (hchosen ⟨s(u, v), h⟩).2.2.2.1
          · exact (hchosen ⟨s(u, v), h⟩).2.2.2.1.reverse
        route_noCollinear := fun u v h => by
          dsimp only [mkRoute]
          split_ifs
          · exact (hchosen ⟨s(u, v), h⟩).2.2.2.2.1
          · exact (hchosen ⟨s(u, v), h⟩).2.2.2.2.1.reverse
        vertex_notMem_interior := fun u v h w => by
          dsimp only [mkRoute]
          split_ifs
          · exact hnot_vtx ⟨s(u, v), h⟩ w
          · rw [routeInterior_reverse]; exact hnot_vtx ⟨s(u, v), h⟩ w }
    refine (hasBRACDrawing_iff G b β).mpr ⟨D, (D.isRAC_iff).mpr ?_, ?_, ?_⟩
    · intro u v u' v' h h' hne a₁ a₂ s t hs ht heq hint₁ hint₂
      let e₁ : G.edgeSet := ⟨s(u, v), h⟩
      let e₂ : G.edgeSet := ⟨s(u', v'), h'⟩
      have hne_e : e₁ ≠ e₂ := fun he => hne (congrArg Subtype.val he)
      have hrev_seg : ∀ (p : Route) (a : Fin p.segments),
          segVec p.reverse a = -segVec p a.rev := by
        intro p a
        rw [segVec_eq p.reverse a, segVec_eq p a.rev]
        change p.point a.succ.rev - p.point a.castSucc.rev =
          -(p.point a.rev.succ - p.point a.rev.castSucc)
        have h1 : a.succ.rev = a.rev.castSucc := by apply Fin.ext; simp [Fin.rev]
        have h2 : a.castSucc.rev = a.rev.succ := by apply Fin.ext; simp [Fin.rev]; omega
        rw [h1, h2]; exact (neg_sub _ _).symm
      have hrev_rac : ∀ {p₁ p₂ q₁ q₂ : Route},
          (p₁ = q₁ ∨ p₁ = q₁.reverse) → (p₂ = q₂ ∨ p₂ = q₂.reverse) →
          (∀ (b₁ : Fin q₁.segments) (b₂ : Fin q₂.segments) (s t : ℝ),
            s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
            q₁.eval b₁ s = q₂.eval b₂ t →
            q₁.eval b₁ s ∈ routeInterior q₁ → q₂.eval b₂ t ∈ routeInterior q₂ →
            s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
              Orthogonal (segVec q₁ b₁) (segVec q₂ b₂)) →
          ∀ (b₁ : Fin p₁.segments) (b₂ : Fin p₂.segments) (s t : ℝ),
            s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
            p₁.eval b₁ s = p₂.eval b₂ t →
            p₁.eval b₁ s ∈ routeInterior p₁ → p₂.eval b₂ t ∈ routeInterior p₂ →
            s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
              Orthogonal (segVec p₁ b₁) (segVec p₂ b₂) := by
        rintro p₁ p₂ q₁ q₂ (rfl | rfl) (rfl | rfl) hq b₁ b₂ s t hs ht heq' hi₁ hi₂
        · exact hq b₁ b₂ s t hs ht heq' hi₁ hi₂
        · rw [Route.eval_reverse] at heq' hi₂
          rw [routeInterior_reverse] at hi₂
          have hr := hq b₁ b₂.rev s (1 - t) hs (Set.Icc.one_sub_mem ht) heq' hi₁ hi₂
          refine ⟨hr.1, ⟨by linarith [hr.2.1.2], by linarith [hr.2.1.1]⟩, ?_⟩
          rw [hrev_seg q₂ b₂]; exact hr.2.2.neg_right
        · rw [Route.eval_reverse] at heq' hi₁
          rw [routeInterior_reverse] at hi₁
          have hr := hq b₁.rev b₂ (1 - s) t (Set.Icc.one_sub_mem hs) ht heq' hi₁ hi₂
          refine ⟨⟨by linarith [hr.1.2], by linarith [hr.1.1]⟩, hr.2.1, ?_⟩
          rw [hrev_seg q₁ b₁]; exact hr.2.2.neg_left
        · rw [Route.eval_reverse, Route.eval_reverse] at heq'
          rw [Route.eval_reverse, routeInterior_reverse] at hi₁
          rw [Route.eval_reverse, routeInterior_reverse] at hi₂
          have hr := hq b₁.rev b₂.rev (1 - s) (1 - t)
            (Set.Icc.one_sub_mem hs) (Set.Icc.one_sub_mem ht) heq' hi₁ hi₂
          refine ⟨⟨by linarith [hr.1.2], by linarith [hr.1.1]⟩,
            ⟨by linarith [hr.2.1.2], by linarith [hr.2.1.1]⟩, ?_⟩
          rw [hrev_seg q₁ b₁, hrev_seg q₂ b₂]; exact hr.2.2.neg_left.neg_right
      have hd1 : D.route h = chosen e₁ ∨ D.route h = (chosen e₁).reverse := by
        dsimp only [D, mkRoute, e₁]; split_ifs <;> simp
      have hd2 : D.route h' = chosen e₂ ∨ D.route h' = (chosen e₂).reverse := by
        dsimp only [D, mkRoute, e₂]; split_ifs <;> simp
      exact hrev_rac hd1 hd2 (hchosen_rac_pair hne_e) a₁ a₂ s t hs ht heq hint₁ hint₂
    · intro u v h
      dsimp only [D, mkRoute]
      split_ifs
      · exact (hchosen ⟨s(u, v), h⟩).1.trans (hkβ s(u, v) h)
      · exact (hchosen ⟨s(u, v), h⟩).1.trans (hkβ s(u, v) h)
    · rw [D.totalBends_eq_sum]
      rw [totalSubdivBends_eq_sum] at hksum
      calc ∑ e : G.edgeSet, D.edgeBends e
          ≤ ∑ e : G.edgeSet, (k e.1 : ℕ) := by
            refine Finset.sum_le_sum fun e _ => ?_
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with
            | _ u v =>
              change D.edgeBends ⟨s(u, v), he⟩ ≤ (k s(u, v) : ℕ)
              rw [D.edgeBends_mk he]
              dsimp only [D, mkRoute]
              split_ifs
              · exact (hchosen ⟨s(u, v), he⟩).1
              · exact (hchosen ⟨s(u, v), he⟩).1
        _ ≤ b := hksum

end Papers.arxiv_2308_10600
