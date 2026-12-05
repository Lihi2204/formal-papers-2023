module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.Defs
public import Papers.arxiv_2311_17010.ChainDecomposition
public import Papers.arxiv_2311_17010.DegreeReductionAux
import Papers.arxiv_2311_17010.Obstructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Degree Reduction for `4`-Obstruction Covering (`Lemma~\ref{lem:reducedegrees}`)

Formalizes Section 2 (`main.tex:203-239`) and **Lemma (`lem:reducedegrees`)**: transforms a
`4`-Obstruction Covering instance `(G, 4, L, c)` using the half-cost partial cover `F₁ ⊆ L` from
`DegreeReductionAux` into a reduced `4`-Obstruction Covering instance `(G'', 4, L'', c'')` on `2n`
vertices whose chain components all have cut degree at most `2`, whose optimum is at most `c(opt)`,
and whose feasible solutions lift directly to feasible solutions of `(G, 4, L, c)` of cost at most
`c''(F) + c(F₁)`.

## Main definitions

* `Papers.arxiv_2311_17010.isDetachedCorner`, `projVert`, `origVert`, `dummyVert`,
  `reducedAdj`, `reducedGraph`, `liftEdge`, `reducedLinks`, `reducedLinkCost`.
* `Papers.arxiv_2311_17010.reducedInstance`: builds the reduced `4`-Obstruction Covering instance
  `(G'', 4, L'', c'')` on `Fin (2 * inst.n)`.
* `Papers.arxiv_2311_17010.liftReducedCover`: lifts any feasible solution `F` of
  `reducedInstance inst F₁` back to a feasible solution `F.image liftEdge ∪ F₁` of `inst`.

## Main results

* `Papers.arxiv_2311_17010.reducedGraph_no_obstruction_five`: `reducedGraph inst F₁` has no
  `5`-obstruction.
* `Papers.arxiv_2311_17010.lemma_reducedegrees`: proves all claims of
  `Lemma~\ref{lem:reducedegrees}` (`main.tex:235-239`) together with the half-optimum cost
  guarantee `2 * c(F₁) ≤ c(opt)`.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Reduced Instance `(G'', 4, L'', c'')` and Lifting (`main.tex:231-239`) -/

/-- A vertex `u : Fin inst.n` is detached by `F₁` if it is a corner of a high-degree component
incident to some non-cut (internal) link `f ∈ F₁`. -/
@[expose] def isDetachedCorner (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (F₁ : Finset (Sym2 (Fin inst.n))) (u : Fin inst.n) : Bool :=
  decide (u ∈ highDegCorners inst) &&
    decide (∃ f ∈ F₁, u ∈ f ∧ isCutEdgeBool inst f = false)

/-- Projection `Fin (2 * n) → Fin n` sending both original vertex `v` and its dummy `n + v` to
`v`. -/
@[expose] def projVert {n : ℕ} (x : Fin (2 * n)) : Fin n :=
  if h : x.1 < n then ⟨x.1, h⟩ else ⟨x.1 - n, by omega⟩

/-- Embed an original vertex `v : Fin n` into `Fin (2 * n)` as `⟨v.1, _⟩`. -/
@[expose] def origVert {n : ℕ} (v : Fin n) : Fin (2 * n) :=
  ⟨v.1, by omega⟩

/-- Embed the dummy copy of `v : Fin n` into `Fin (2 * n)` as `⟨n + v.1, _⟩`. -/
@[expose] def dummyVert {n : ℕ} (v : Fin n) : Fin (2 * n) :=
  ⟨n + v.1, by omega⟩

/-- Adjacency relation of the reduced graph `G''` on `Fin (2 * inst.n)` (`main.tex:231-234`):
* non-cut edges of `G` remain unchanged on original vertices;
* cut edges in `F₁` are removed;
* cut edges `s(a, b) ∉ F₁` with neither endpoint detached remain on original vertices;
* cut edges `s(a, b) ∉ F₁` with exactly one endpoint `a` detached become
  `(dummyVert a, origVert b)`;
* cut edges `s(a, b) ∉ F₁` with both endpoints detached are removed. -/
@[expose] def reducedAdj (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (F₁ : Finset (Sym2 (Fin inst.n))) (x y : Fin (2 * inst.n)) : Prop :=
  let a := projVert x
  let b := projVert y
  inst.graph.Adj a b ∧
  if isCutEdgeBool inst s(a, b) = false then
    x.1 < inst.n ∧ y.1 < inst.n
  else
    s(a, b) ∉ F₁ ∧
    ((x.1 < inst.n ∧ y.1 < inst.n ∧
        isDetachedCorner inst F₁ a = false ∧ isDetachedCorner inst F₁ b = false) ∨
     (inst.n ≤ x.1 ∧ y.1 < inst.n ∧
        isDetachedCorner inst F₁ a = true ∧ isDetachedCorner inst F₁ b = false) ∨
     (x.1 < inst.n ∧ inst.n ≤ y.1 ∧
        isDetachedCorner inst F₁ a = false ∧ isDetachedCorner inst F₁ b = true))

instance instDecidableRelReducedAdj (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (F₁ : Finset (Sym2 (Fin inst.n))) :
    DecidableRel (reducedAdj inst F₁) := fun x y => by
  unfold reducedAdj; infer_instance

/-- The reduced simple graph `G''` on `Fin (2 * inst.n)`. -/
@[expose] def reducedGraph (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (F₁ : Finset (Sym2 (Fin inst.n))) : SimpleGraph (Fin (2 * inst.n)) where
  Adj := reducedAdj inst F₁
  symm := ⟨fun x y h => by
    unfold reducedAdj at h ⊢
    dsimp only at h ⊢
    obtain ⟨hadj, hrest⟩ := h
    refine ⟨hadj.symm, ?_⟩
    rw [Sym2.eq_swap]
    split_ifs at hrest ⊢
    · exact ⟨hrest.2, hrest.1⟩
    · refine ⟨by simpa [Sym2.eq_swap] using hrest.1, ?_⟩
      rcases hrest.2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inl ⟨h2, h1, h4, h3⟩
      · exact Or.inr (Or.inr ⟨h2, h1, h4, h3⟩)
      · exact Or.inr (Or.inl ⟨h2, h1, h4, h3⟩)⟩
  loopless := ⟨fun x h => inst.graph.loopless.irrefl (projVert x) h.1⟩

instance instDecidableRelReducedGraph (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (F₁ : Finset (Sym2 (Fin inst.n))) :
    DecidableRel (reducedGraph inst F₁).Adj :=
  instDecidableRelReducedAdj inst F₁

/-- Lift a single edge of `G''` back to `G` via `projVert`. -/
@[expose] def liftEdge {n : ℕ} (e : Sym2 (Fin (2 * n))) : Sym2 (Fin n) :=
  Sym2.map projVert e

/-- Available links `L''` of the reduced instance: edges of `G''` whose projection lies in
`inst.links`. -/
@[expose] def reducedLinks (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (F₁ : Finset (Sym2 (Fin inst.n))) : Finset (Sym2 (Fin (2 * inst.n))) :=
  (reducedGraph inst F₁).edgeFinset.filter fun e => liftEdge e ∈ inst.links

private lemma mem_reducedLinks_iff (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (F₁ : Finset (Sym2 (Fin inst.n)))
    (e : Sym2 (Fin (2 * inst.n))) :
    e ∈ reducedLinks inst F₁ ↔ e ∈ (reducedGraph inst F₁).edgeFinset ∧ liftEdge e ∈ inst.links :=
  Finset.mem_filter

/-- Link cost function `c''` of the reduced instance: `0` on edges belonging to `F₁`, and
`inst.cost (liftEdge e)` on all other edges (`main.tex:234`). -/
@[expose] def reducedLinkCost (inst : ObstructionCoverInstance 4) (F₁ : Finset (Sym2 (Fin inst.n)))
    (e : Sym2 (Fin (2 * inst.n))) : ℕ :=
  if liftEdge e ∈ F₁ then 0 else inst.cost (liftEdge e)

/-- Lift a feasible solution `F` of `reducedInstance inst F₁` back to a solution of `inst`
(`Lemma~\ref{lem:reducedegrees}` (3), `main.tex:238`). -/
@[expose] def liftReducedCover (inst : ObstructionCoverInstance 4) (F₁ : Finset (Sym2 (Fin inst.n)))
    (F : Finset (Sym2 (Fin (2 * inst.n)))) : Finset (Sym2 (Fin inst.n)) :=
  F.image liftEdge ∪ F₁

/-! ### Structural Properties of `highDegComps`, `isCutEdgeBool`, and `reducedGraph` -/

private lemma unique_out_neighbor_of_highDegCorner (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {u : Fin inst.n} (hu : u ∈ highDegCorners inst) :
    ∃! w : Fin inst.n, inst.graph.Adj u w ∧ isCutEdgeBool inst s(u, w) = true := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  obtain ⟨c, hc_hi, huc⟩ := (mem_highDegCorners_iff inst u).mp hu
  have hc_mem : c ∈ (findChainDecompositionData inst.graph).1 :=
    (List.mem_filter.mp hc_hi).1
  have hc_val : c.IsValid inst.graph := hspec.1 c hc_mem
  have huniq := (existsUnique_out_neighbor_of_mem_corners inst.degree_le_three hc_val huc).2
  obtain ⟨w, ⟨hwc, huw⟩, hw_uniq⟩ := huniq
  refine ⟨w, ⟨huw, ?_⟩, ?_⟩
  · rw [isCutEdgeBool_eq_true_iff]
    exact ⟨c, hc_mem, mem_cutEdges_iff.mpr ⟨huw, ⟨u, (mem_corners_iff.mp huc).1, by simp⟩,
      ⟨w, hwc, by simp⟩⟩⟩
  · intro w' ⟨huw', hcut'⟩
    refine hw_uniq w' ⟨?_, huw'⟩
    intro hw'c
    obtain ⟨c', hc'_mem, hcut_c'⟩ := (isCutEdgeBool_eq_true_iff inst s(u, w')).mp hcut'
    obtain ⟨-, ⟨x, hxc', hxe⟩, ⟨y, hyc', hye⟩⟩ := mem_cutEdges_iff.mp hcut_c'
    have huc_in : u ∈ c.verts := (mem_corners_iff.mp huc).1
    have hdisj : ∀ c₁ ∈ (findChainDecompositionData inst.graph).1,
        ∀ c₂ ∈ (findChainDecompositionData inst.graph).1,
        c₁.verts ≠ c₂.verts → Disjoint c₁.verts c₂.verts := by
      have hpw := hspec.2.1
      have haux : ∀ (L : List (ChainComponent (Fin inst.n))),
          (L.Pairwise fun a b => Disjoint a.verts b.verts) →
          ∀ a ∈ L, ∀ b ∈ L, a.verts ≠ b.verts → Disjoint a.verts b.verts := by
        intro L hL
        induction L with
        | nil => intro _ h; cases h
        | cons hd tl ih =>
          obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hL
          intro a ha b hb hne
          rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
          · exact absurd rfl hne
          · exact hhd b hbt
          · exact (hhd a hat).symm
          · exact ih htl a hat b hbt hne
      exact haux _ hpw
    have heqc : c'.verts = c.verts := by
      by_contra hne
      have hd := hdisj c' hc'_mem c hc_mem hne
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact Finset.disjoint_left.mp hd hxc' huc_in
      · exact Finset.disjoint_left.mp hd hxc' hw'c
    rw [heqc] at hyc'
    rcases Sym2.mem_iff.mp hye with rfl | rfl
    · exact hyc' huc_in
    · exact hyc' hw'c

private lemma projVert_origVert {n : ℕ} (v : Fin n) : projVert (origVert v) = v := by
  unfold projVert origVert; simp only [v.2, ↓reduceDIte]

private lemma projVert_dummyVert {n : ℕ} (v : Fin n) : projVert (dummyVert v) = v := by
  unfold projVert dummyVert
  have hnot : ¬ (n + v.1 < n) := by omega
  simp only [hnot, ↓reduceDIte]
  ext; dsimp only; omega

private lemma projVert_injOn_reduced_neighbors (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (F₁ : Finset (Sym2 (Fin inst.n))) (x : Fin (2 * inst.n)) :
    Set.InjOn projVert ((reducedGraph inst F₁).neighborFinset x : Set (Fin (2 * inst.n))) := by
  intro y₁ hy₁ y₂ hy₂ heq
  have ha1 : reducedAdj inst F₁ x y₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₁
  have ha2 : reducedAdj inst F₁ x y₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₂
  unfold reducedAdj at ha1 ha2
  -- Show `(y₁.1 < inst.n) ↔ (y₂.1 < inst.n)` since `projVert y₁ = projVert y₂` determines
  -- `isDetachedCorner inst F₁ (projVert y₁)` uniquely!
  have hside : y₁.1 < inst.n ↔ y₂.1 < inst.n := by
    have hcut1 := ha1.2
    have hcut2 := ha2.2
    rw [← heq] at hcut2
    split_ifs at hcut1 hcut2
    · exact ⟨fun _ => hcut2.2, fun _ => hcut1.2⟩
    · rcases hcut1.2 with ⟨_, h1, _, hd1⟩ | ⟨_, h1, _, hd1⟩ | ⟨_, h1, _, hd1⟩ <;>
        rcases hcut2.2 with ⟨_, h2, _, hd2⟩ | ⟨_, h2, _, hd2⟩ | ⟨_, h2, _, hd2⟩
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · rw [hd1] at hd2; cases hd2
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · rw [hd1] at hd2; cases hd2
      · rw [hd1] at hd2; cases hd2
      · rw [hd1] at hd2; cases hd2
      · exact ⟨fun h => absurd h (not_lt.mpr h1), fun h => absurd h (not_lt.mpr h2)⟩
  have hval := congrArg Fin.val heq
  unfold projVert at hval
  by_cases h1 : y₁.1 < inst.n
  · have h2 : y₂.1 < inst.n := hside.mp h1
    simp only [h1, h2, ↓reduceDIte] at hval
    exact Fin.ext hval
  · have h2 : ¬ y₂.1 < inst.n := fun h => h1 (hside.mpr h)
    simp only [h1, h2, ↓reduceDIte] at hval
    exact Fin.ext (by omega)

private lemma dummyVert_degree_le_one (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (F₁ : Finset (Sym2 (Fin inst.n))) (x : Fin (2 * inst.n))
    (hx : inst.n ≤ x.1) :
    (reducedGraph inst F₁).degree x ≤ 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
  have ha1 : reducedAdj inst F₁ x y₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₁
  have ha2 : reducedAdj inst F₁ x y₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₂
  have hnot_lt : ¬ x.1 < inst.n := by omega
  have hdet_cut : ∀ y, reducedAdj inst F₁ x y →
      isCutEdgeBool inst s(projVert x, projVert y) = true ∧
      isDetachedCorner inst F₁ (projVert x) = true ∧ y.1 < inst.n := by
    intro y hy
    unfold reducedAdj at hy
    dsimp only at hy
    split_ifs at hy with hc
    · exact absurd hy.2.1 hnot_lt
    · have hc' : isCutEdgeBool inst s(projVert x, projVert y) = true := by
        cases h : isCutEdgeBool inst s(projVert x, projVert y) with
        | true => rfl
        | false => exact absurd h hc
      rcases hy.2.2 with ⟨h, _, _, _⟩ | ⟨_, h2, h3, _⟩ | ⟨h, _, _, _⟩
      · exact absurd h hnot_lt
      · exact ⟨hc', h3, h2⟩
      · exact absurd h hnot_lt
  obtain ⟨hc1, hdet, hy1lt⟩ := hdet_cut y₁ ha1
  obtain ⟨hc2, _, hy2lt⟩ := hdet_cut y₂ ha2
  have hhi : projVert x ∈ highDegCorners inst := by
    unfold isDetachedCorner at hdet
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdet
    exact hdet.1
  obtain ⟨w, -, hw_uniq⟩ := unique_out_neighbor_of_highDegCorner inst hhi
  have hp1 : projVert y₁ = w := hw_uniq (projVert y₁) ⟨ha1.1, hc1⟩
  have hp2 : projVert y₂ = w := hw_uniq (projVert y₂) ⟨ha2.1, hc2⟩
  have hpeq : projVert y₁ = projVert y₂ := hp1.trans hp2.symm
  exact projVert_injOn_reduced_neighbors inst F₁ x hy₁ hy₂ hpeq

/-- The reduced graph `reducedGraph inst F₁` has no `5`-obstruction (`Δ ≤ 3` and `K_{2,3}`-free). -/
theorem reducedGraph_no_obstruction_five (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (F₁ : Finset (Sym2 (Fin inst.n))) :
    ∀ A B : Finset (Fin (2 * inst.n)), ¬ IsObstruction (reducedGraph inst F₁) 5 A B := by
  rw [no_obstruction_five_iff]
  constructor
  · intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ((reducedGraph inst F₁).neighborFinset x).image projVert ⊆
        inst.graph.neighborFinset (projVert x) := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hy).1
    have hcard_eq : (((reducedGraph inst F₁).neighborFinset x).image projVert).card =
        ((reducedGraph inst F₁).neighborFinset x).card :=
      Finset.card_image_of_injOn (projVert_injOn_reduced_neighbors inst F₁ x)
    have hle := Finset.card_le_card hsub
    rw [hcard_eq, SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact hle.trans (inst.degree_le_three (projVert x))
  · intro x y hxy
    by_cases hp : projVert x = projVert y
    · have hcase : inst.n ≤ x.1 ∨ inst.n ≤ y.1 := by
        by_contra h; push Not at h
        have hval := congrArg Fin.val hp
        unfold projVert at hval
        simp only [h.1, h.2, ↓reduceDIte] at hval
        exact hxy (Fin.ext hval)
      rcases hcase with hx | hy
      · exact (Finset.card_le_card Finset.inter_subset_left).trans
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]
              exact (dummyVert_degree_le_one inst F₁ x hx).trans (by omega))
      · exact (Finset.card_le_card Finset.inter_subset_right).trans
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]
              exact (dummyVert_degree_le_one inst F₁ y hy).trans (by omega))
    · have hinj : Set.InjOn projVert
          (((reducedGraph inst F₁).neighborFinset x ∩
            (reducedGraph inst F₁).neighborFinset y : Finset _) : Set (Fin (2 * inst.n))) :=
        (projVert_injOn_reduced_neighbors inst F₁ x).mono
          (Finset.coe_subset.mpr Finset.inter_subset_left)
      have hsub : ((reducedGraph inst F₁).neighborFinset x ∩
            (reducedGraph inst F₁).neighborFinset y).image projVert ⊆
          inst.graph.neighborFinset (projVert x) ∩ inst.graph.neighborFinset (projVert y) := by
        intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hzx, hzy⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((SimpleGraph.mem_neighborFinset _ _ _).mp hzx).1,
           (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((SimpleGraph.mem_neighborFinset _ _ _).mp hzy).1⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (inst.card_commonNeighbors_le_two hp)

/-- The reduced `4`-Obstruction Covering instance `(G'', 4, L'', c'')` (`main.tex:231-239`). -/
@[expose] def reducedInstance (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (F₁ : Finset (Sym2 (Fin inst.n))) : ObstructionCoverInstance 4 where
  n := 2 * inst.n
  hd := by have := inst.hd; omega
  graph := reducedGraph inst F₁
  no_larger_obstruction := reducedGraph_no_obstruction_five inst F₁
  links := reducedLinks inst F₁
  links_subset_edges := fun e he => by
    simp only [reducedLinks, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    exact he.1
  cost := reducedLinkCost inst F₁

instance instDecidableRelReducedInstance (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (F₁ : Finset (Sym2 (Fin inst.n))) :
    DecidableRel (reducedInstance inst F₁).graph.Adj :=
  instDecidableRelReducedAdj inst F₁

/-! ### Exact Correspondence of Squares and Chain Components Between `G` and `G''` -/

private lemma isSquare_reduced_iff (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (F₁ : Finset (Sym2 (Fin inst.n)))
    (a b c d : Fin (2 * inst.n)) :
    IsSquare (reducedGraph inst F₁) a b c d ↔
      a.1 < inst.n ∧ b.1 < inst.n ∧ c.1 < inst.n ∧ d.1 < inst.n ∧
      IsSquare inst.graph (projVert a) (projVert b) (projVert c) (projVert d) := by
  have hdeg_ge2 : ∀ x y z : Fin (2 * inst.n), y ≠ z →
      (reducedGraph inst F₁).Adj x y → (reducedGraph inst F₁).Adj x z → x.1 < inst.n := by
    intro x y z hyz hxy hxz
    by_contra hge; push Not at hge
    have h1 := dummyVert_degree_le_one inst F₁ x hge
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact hyz (Finset.card_le_one.mp h1 y ((SimpleGraph.mem_neighborFinset _ _ _).mpr hxy)
      z ((SimpleGraph.mem_neighborFinset _ _ _).mpr hxz))
  constructor
  · rintro ⟨hn, hab, hbc, hcd, hda⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hn
    have ha : a.1 < inst.n := hdeg_ge2 a b d hn.2.1.2 hab hda.symm
    have hb : b.1 < inst.n := hdeg_ge2 b a c hn.1.2.1 hab.symm hbc
    have hc : c.1 < inst.n := hdeg_ge2 c b d hn.2.1.2 hbc.symm hcd
    have hd : d.1 < inst.n := hdeg_ge2 d a c hn.1.2.1 hda hcd.symm
    have hpinj : ∀ x y : Fin (2 * inst.n), x.1 < inst.n → y.1 < inst.n →
        x ≠ y → projVert x ≠ projVert y := by
      intro x y hx hy hne heq
      have hv := congrArg Fin.val heq
      unfold projVert at hv; simp only [hx, hy, ↓reduceDIte] at hv
      exact hne (Fin.ext hv)
    refine ⟨ha, hb, hc, hd, ?_, hab.1, hbc.1, hcd.1, hda.1⟩
    simp [hpinj a b ha hb hn.1.1, hpinj a c ha hc hn.1.2.1, hpinj a d ha hd hn.1.2.2,
      hpinj b c hb hc hn.2.1.1, hpinj b d hb hd hn.2.1.2, hpinj c d hc hd hn.2.2]
  · rintro ⟨ha, hb, hc, hd, hsq⟩
    have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
    obtain ⟨comp, hcomp, hpa, hpb, hpc, hpd⟩ := hspec.2.2.2.2.2 _ _ _ _ hsq
    have hno_cut : ∀ u v : Fin inst.n, u ∈ comp.verts → v ∈ comp.verts →
        isCutEdgeBool inst s(u, v) = false := by
      intro u v hu hv
      rw [isCutEdgeBool_eq_false_iff]
      intro c' hc' hcut
      obtain ⟨-, ⟨x, hxc', hxe⟩, ⟨y, hyc', hye⟩⟩ := mem_cutEdges_iff.mp hcut
      have hdisj : ∀ a' ∈ (findChainDecompositionData inst.graph).1,
          ∀ b' ∈ (findChainDecompositionData inst.graph).1,
          a'.verts ≠ b'.verts → Disjoint a'.verts b'.verts := by
        have haux : ∀ (L : List (ChainComponent (Fin inst.n))),
            (L.Pairwise fun a' b' => Disjoint a'.verts b'.verts) →
            ∀ a' ∈ L, ∀ b' ∈ L, a'.verts ≠ b'.verts → Disjoint a'.verts b'.verts := by
          intro L hL
          induction L with
          | nil => intro _ h; cases h
          | cons hd tl ih =>
            obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hL
            intro a' ha' b' hb' hne
            rcases List.mem_cons.mp ha' with rfl | hat <;>
              rcases List.mem_cons.mp hb' with rfl | hbt
            · exact absurd rfl hne
            · exact hhd b' hbt
            · exact (hhd a' hat).symm
            · exact ih htl a' hat b' hbt hne
        exact haux _ hspec.2.1
      have heq : c'.verts = comp.verts := by
        by_contra hne
        have hdj := hdisj c' hc' comp hcomp hne
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact Finset.disjoint_left.mp hdj hxc' hu
        · exact Finset.disjoint_left.mp hdj hxc' hv
      rw [heq] at hyc'
      rcases Sym2.mem_iff.mp hye with rfl | rfl
      · exact hyc' hu
      · exact hyc' hv
    have hadj_red : ∀ x y : Fin (2 * inst.n), x.1 < inst.n → y.1 < inst.n →
        projVert x ∈ comp.verts → projVert y ∈ comp.verts →
        inst.graph.Adj (projVert x) (projVert y) → (reducedGraph inst F₁).Adj x y := by
      intro x y hx hy hxc hyc hadj
      change reducedAdj inst F₁ x y
      unfold reducedAdj
      refine ⟨hadj, ?_⟩
      simp only [hno_cut (projVert x) (projVert y) hxc hyc, ↓reduceIte]
      exact ⟨hx, hy⟩
    obtain ⟨hn, hab, hbc, hcd, hda⟩ := hsq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hn
    refine ⟨?_, hadj_red a b ha hb hpa hpb hab, hadj_red b c hb hc hpb hpc hbc,
      hadj_red c d hc hd hpc hpd hcd, hadj_red d a hd ha hpd hpa hda⟩
    have hne : ∀ x y : Fin (2 * inst.n), projVert x ≠ projVert y → x ≠ y := fun x y h heq =>
      h (congrArg projVert heq)
    simp [hne a b hn.1.1, hne a c hn.1.2.1, hne a d hn.1.2.2,
      hne b c hn.2.1.1, hne b d hn.2.1.2, hne c d hn.2.2]

private lemma sqComponent_reduced_eq_image (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (F₁ : Finset (Sym2 (Fin inst.n)))
    (v : Fin inst.n) :
    sqComponent (reducedGraph inst F₁) (origVert v) =
      (sqComponent inst.graph v).image origVert := by
  have hsh_iff : ∀ x y : Fin (2 * inst.n),
      sqShareBool (reducedGraph inst F₁) x y = true ↔
        x.1 < inst.n ∧ y.1 < inst.n ∧ sqShareBool inst.graph (projVert x) (projVert y) = true := by
    intro x y
    rw [sqShareBool_eq_true_iff, sqShareBool_eq_true_iff]
    constructor
    · rintro ⟨hxy, a, b, c, d, hsq, hx, hy⟩
      obtain ⟨ha, hb, hc, hd, hsq'⟩ := (isSquare_reduced_iff inst F₁ a b c d).mp hsq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      have hxlt : x.1 < inst.n := by rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hylt : y.1 < inst.n := by rcases hy with rfl | rfl | rfl | rfl <;> assumption
      have hpne : projVert x ≠ projVert y := fun heq => by
        have hv := congrArg Fin.val heq
        unfold projVert at hv; simp only [hxlt, hylt, ↓reduceDIte] at hv
        exact hxy (Fin.ext hv)
      refine ⟨hxlt, hylt, hpne, projVert a, projVert b, projVert c, projVert d, hsq', ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hx with rfl | rfl | rfl | rfl <;> tauto
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hy with rfl | rfl | rfl | rfl <;> tauto
    · rintro ⟨hxlt, hylt, hpne, a, b, c, d, hsq, hx, hy⟩
      have hxy : x ≠ y := fun h => hpne (congrArg projVert h)
      have hsq' : IsSquare (reducedGraph inst F₁)
          (origVert a) (origVert b) (origVert c) (origVert d) := by
        rw [isSquare_reduced_iff]
        refine ⟨a.2, b.2, c.2, d.2, ?_⟩
        simpa [projVert_origVert] using hsq
      have hx_orig : origVert (projVert x) = x := by
        ext; unfold origVert projVert; simp [hxlt]
      have hy_orig : origVert (projVert y) = y := by
        ext; unfold origVert projVert; simp [hylt]
      refine ⟨hxy, origVert a, origVert b, origVert c, origVert d, hsq', ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h | h <;> rw [← hx_orig, h] <;> tauto
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
        rcases hy with h | h | h | h <;> rw [← hy_orig, h] <;> tauto
  ext w
  rw [mem_sqComponent_iff, Finset.mem_image]
  constructor
  · intro hreach
    have hres : w.1 < inst.n ∧ Relation.ReflTransGen
        (fun a b => sqShareBool inst.graph a b = true) v (projVert w) := by
      induction hreach with
      | refl => exact ⟨v.2, by rw [projVert_origVert]⟩
      | @tail y z _ hyz ih =>
        obtain ⟨_, hzlt, hsh⟩ := (hsh_iff y z).mp hyz
        exact ⟨hzlt, ih.2.tail hsh⟩
    refine ⟨projVert w, (mem_sqComponent_iff inst.graph v (projVert w)).mpr hres.2, ?_⟩
    ext; unfold origVert projVert; simp [hres.1]
  · rintro ⟨u, hu, rfl⟩
    have hreach := (mem_sqComponent_iff inst.graph v u).mp hu
    clear hu
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
      refine ih.tail ((hsh_iff (origVert y) (origVert z)).mpr ⟨y.2, z.2, ?_⟩)
      simpa [projVert_origVert] using hyz


private lemma reducedInstance_opt_le (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (F₁ : Finset (Sym2 (Fin inst.n)))
    (opt : Finset (Sym2 (Fin inst.n))) (hopt : IsFeasibleObstructionCover inst opt) :
    ∃ opt'', IsFeasibleObstructionCover (reducedInstance inst F₁) opt'' ∧
      coverCost (reducedInstance inst F₁) opt'' ≤ coverCost inst opt := by
  obtain ⟨hopt_sub, hopt_deg3, hopt_sq⟩ := (isFeasibleObstructionCover_four_iff inst opt).mp hopt
  let opt'' : Finset (Sym2 (Fin (2 * inst.n))) :=
    (reducedLinks inst F₁).filter fun e => liftEdge e ∈ opt ∨ liftEdge e ∈ F₁
  have hmem_opt''_iff : ∀ e : Sym2 (Fin (2 * inst.n)),
      e ∈ opt'' ↔ e ∈ reducedLinks inst F₁ ∧ (liftEdge e ∈ opt ∨ liftEdge e ∈ F₁) :=
    fun _ => Finset.mem_filter
  refine ⟨opt'', (isFeasibleObstructionCover_four_iff (reducedInstance inst F₁) opt'').mpr
    ⟨Finset.filter_subset _ _, ?_, ?_⟩, ?_⟩
  · change ∀ x : Fin (2 * inst.n), (reducedGraph inst F₁).degree x = 3 → ∃ e ∈ opt'', x ∈ e
    intro x hx_deg3
    have hx_lt : x.1 < inst.n := by
      by_contra hge; push Not at hge
      have := dummyVert_degree_le_one inst F₁ x hge; omega
    set u := projVert x
    have hx_eq : x = origVert u := by ext; unfold origVert u projVert; simp [hx_lt]
    have hdeg_u_eq3 : inst.graph.degree u = 3 := by
      have hle3 := inst.degree_le_three u
      have hge : 3 ≤ inst.graph.degree u := by
        rw [← hx_deg3, ← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree,
          ← Finset.card_image_of_injOn (projVert_injOn_reduced_neighbors inst F₁ x)]
        refine Finset.card_le_card fun w hw => ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hy).1
      omega
    have hsurj : ((reducedGraph inst F₁).neighborFinset x).image projVert =
        inst.graph.neighborFinset u := by
      refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hy).1
      · rw [Finset.card_image_of_injOn (projVert_injOn_reduced_neighbors inst F₁ x),
          SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree, hx_deg3, hdeg_u_eq3]
    obtain ⟨e, he_opt, hue⟩ := hopt_deg3 u hdeg_u_eq3
    have he_adj := inst.links_subset_edges e (hopt_sub he_opt)
    revert he_opt hue he_adj
    refine Sym2.ind (fun p q he_opt hue he_adj => ?_) e
    have hex_v : ∃ v, inst.graph.Adj u v ∧ s(u, v) = s(p, q) := by
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact ⟨q, he_adj, rfl⟩
      · exact ⟨p, he_adj.symm, Sym2.eq_swap⟩
    obtain ⟨v, huv, hseq⟩ := hex_v
    have hv_in : v ∈ ((reducedGraph inst F₁).neighborFinset x).image projVert :=
      hsurj.symm ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
    obtain ⟨y, hy_nb, hyv⟩ := Finset.mem_image.mp hv_in
    have hxy : (reducedGraph inst F₁).Adj x y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy_nb
    refine ⟨s(x, y), (hmem_opt''_iff s(x, y)).mpr ⟨?_, Or.inl ?_⟩, by simp⟩
    · refine (mem_reducedLinks_iff inst F₁ s(x, y)).mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hxy, ?_⟩
      change s(u, projVert y) ∈ inst.links
      rw [hyv, hseq]; exact hopt_sub he_opt
    · change s(u, projVert y) ∈ opt
      rw [hyv, hseq]; exact he_opt
  · change ∀ a b c d : Fin (2 * inst.n), IsSquare (reducedGraph inst F₁) a b c d →
      s(a, b) ∈ opt'' ∨ s(b, c) ∈ opt'' ∨ s(c, d) ∈ opt'' ∨ s(d, a) ∈ opt''
    intro a b c d hsq''
    obtain ⟨ha, hb, hc, hd, hsq⟩ := (isSquare_reduced_iff inst F₁ a b c d).mp hsq''
    have hmem_opt'' : ∀ x y : Fin (2 * inst.n), (reducedGraph inst F₁).Adj x y →
        s(projVert x, projVert y) ∈ opt → s(x, y) ∈ opt'' := fun x y hxy hmem =>
      (hmem_opt''_iff s(x, y)).mpr
        ⟨(mem_reducedLinks_iff inst F₁ s(x, y)).mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr hxy, hopt_sub hmem⟩, Or.inl hmem⟩
    rcases hopt_sq _ _ _ _ hsq with h1 | h2 | h3 | h4
    · exact Or.inl (hmem_opt'' a b hsq''.2.1 h1)
    · exact Or.inr (Or.inl (hmem_opt'' b c hsq''.2.2.1 h2))
    · exact Or.inr (Or.inr (Or.inl (hmem_opt'' c d hsq''.2.2.2.1 h3)))
    · exact Or.inr (Or.inr (Or.inr (hmem_opt'' d a hsq''.2.2.2.2 h4)))
  · set opt''_pos := opt''.filter fun e => liftEdge e ∉ F₁
    have hcost_eq : coverCost (reducedInstance inst F₁) opt'' =
        ∑ e ∈ opt''_pos, inst.cost (liftEdge e) := by
      change ∑ e ∈ opt'', reducedLinkCost inst F₁ e = _
      rw [← Finset.sum_filter_add_sum_filter_not opt'' (fun e => liftEdge e ∉ F₁)]
      have hzero : ∑ e ∈ opt''.filter (fun e => ¬ liftEdge e ∉ F₁),
          reducedLinkCost inst F₁ e = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hmem : liftEdge e ∈ F₁ := not_not.mp (Finset.mem_filter.mp he).2
        unfold reducedLinkCost; simp [hmem]
      rw [hzero, Nat.add_zero]
      refine Finset.sum_congr rfl fun e he => ?_
      have hnot : liftEdge e ∉ F₁ := (Finset.mem_filter.mp he).2
      unfold reducedLinkCost; simp [hnot]
    have hlift_inj : Set.InjOn liftEdge
        ((reducedGraph inst F₁).edgeFinset : Set (Sym2 (Fin (2 * inst.n)))) := by
      intro e₁ he₁ e₂ he₂ heq
      revert he₁ he₂ heq
      refine Sym2.ind (fun x₁ y₁ => Sym2.ind (fun x₂ y₂ he₁ he₂ heq => ?_) e₂) e₁
      have ha1 : reducedAdj inst F₁ x₁ y₁ := SimpleGraph.mem_edgeFinset.mp he₁
      have ha2 : reducedAdj inst F₁ x₂ y₂ := SimpleGraph.mem_edgeFinset.mp he₂
      change s(projVert x₁, projVert y₁) = s(projVert x₂, projVert y₂) at heq
      have hvert_eq : ∀ u₁ v₁ u₂ v₂ : Fin (2 * inst.n),
          reducedAdj inst F₁ u₁ v₁ → reducedAdj inst F₁ u₂ v₂ →
          projVert u₁ = projVert u₂ → projVert v₁ = projVert v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
        intro u₁ v₁ u₂ v₂ h1 h2 hp1 hp2
        have hside : (u₁.1 < inst.n ↔ u₂.1 < inst.n) ∧ (v₁.1 < inst.n ↔ v₂.1 < inst.n) := by
          unfold reducedAdj at h1 h2
          have hc1 := h1.2; have hc2 := h2.2
          rw [← hp1, ← hp2] at hc2
          split_ifs at hc1 hc2
          · exact ⟨⟨fun _ => hc2.1, fun _ => hc1.1⟩, ⟨fun _ => hc2.2, fun _ => hc1.2⟩⟩
          · rcases hc1.2 with ⟨a1, b1, d1, e1⟩ | ⟨a1, b1, d1, e1⟩ | ⟨a1, b1, d1, e1⟩ <;>
              rcases hc2.2 with ⟨a2, b2, d2, e2⟩ | ⟨a2, b2, d2, e2⟩ | ⟨a2, b2, d2, e2⟩ <;>
              first
                | (rw [d1] at d2; exact absurd d2 (by decide))
                | (rw [e1] at e2; exact absurd e2 (by decide))
                | exact ⟨⟨fun _ => a2, fun _ => a1⟩, ⟨fun _ => b2, fun _ => b1⟩⟩
                | exact ⟨⟨fun h => absurd h (not_lt.mpr a1),
                    fun h => absurd h (not_lt.mpr a2)⟩, ⟨fun _ => b2, fun _ => b1⟩⟩
                | exact ⟨⟨fun _ => a2, fun _ => a1⟩,
                    ⟨fun h => absurd h (not_lt.mpr b1), fun h => absurd h (not_lt.mpr b2)⟩⟩
        have hfin : ∀ w₁ w₂ : Fin (2 * inst.n),
            projVert w₁ = projVert w₂ → (w₁.1 < inst.n ↔ w₂.1 < inst.n) → w₁ = w₂ := by
          intro w₁ w₂ hp hs
          have hv := congrArg Fin.val hp
          unfold projVert at hv
          by_cases h1w : w₁.1 < inst.n
          · have h2w := hs.mp h1w; simp only [h1w, h2w, ↓reduceDIte] at hv; exact Fin.ext hv
          · have h2w : ¬ w₂.1 < inst.n := fun h => h1w (hs.mpr h)
            simp only [h1w, h2w, ↓reduceDIte] at hv; exact Fin.ext (by omega)
        exact ⟨hfin u₁ u₂ hp1 hside.1, hfin v₁ v₂ hp2 hside.2⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := hvert_eq x₁ y₁ x₂ y₂ ha1 ha2 h1 h2; rfl
      · obtain ⟨rfl, rfl⟩ := hvert_eq x₁ y₁ y₂ x₂ ha1
          (SimpleGraph.Adj.symm (G := reducedGraph inst F₁) ha2) h1 h2
        exact Sym2.eq_swap
    have hsub_edges : opt''_pos ⊆ (reducedGraph inst F₁).edgeFinset := fun e he =>
      SimpleGraph.mem_edgeFinset.mpr
        ((reducedInstance inst F₁).links_subset_edges e
          (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
    have himg_sub : opt''_pos.image liftEdge ⊆ opt := by
      intro e' he'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
      obtain ⟨he_opt'', hnotF1⟩ := Finset.mem_filter.mp he
      rcases (Finset.mem_filter.mp he_opt'').2 with h | h
      · exact h
      · exact absurd h hnotF1
    rw [hcost_eq, ← Finset.sum_image (hlift_inj.mono (Finset.coe_subset.mpr hsub_edges))]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => Nat.zero_le _)

private lemma reducedInstance_lift_spec (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (F₁ : Finset (Sym2 (Fin inst.n)))
    (hF1_sub : F₁ ⊆ inst.links) :
    ∀ F : Finset (Sym2 (Fin (reducedInstance inst F₁).n)),
      IsFeasibleObstructionCover (reducedInstance inst F₁) F →
      IsFeasibleObstructionCover inst (liftReducedCover inst F₁ F) ∧
        coverCost inst (liftReducedCover inst F₁ F) ≤
          coverCost (reducedInstance inst F₁) F + coverCost inst F₁ := by
  intro F hF
  obtain ⟨hF_sub, hF_deg3, hF_sq⟩ :=
    (isFeasibleObstructionCover_four_iff (reducedInstance inst F₁) F).mp hF
  dsimp only [reducedInstance] at F hF_sub hF_deg3 hF_sq ⊢
  constructor
  · refine (isFeasibleObstructionCover_four_iff inst (liftReducedCover inst F₁ F)).mpr
      ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · obtain ⟨e'', he'', rfl⟩ := Finset.mem_image.mp h1
        exact ((mem_reducedLinks_iff inst F₁ e'').mp (hF_sub he'')).2
      · exact hF1_sub h2
    · intro u hu_deg3
      by_cases hred3 : (reducedGraph inst F₁).degree (origVert u) = 3
      · obtain ⟨e'', he''F, hu_in⟩ := hF_deg3 (origVert u) hred3
        refine ⟨liftEdge e'', Finset.mem_union_left _ (Finset.mem_image_of_mem liftEdge he''F),
          ?_⟩
        rw [← projVert_origVert u]
        exact Sym2.mem_map.mpr ⟨origVert u, hu_in, rfl⟩
      · -- `origVert u` has degree `< 3` in `G''`, so some edge incident to `u` in `G` was
        -- removed or detached — which implies `∃ f ∈ F₁, u ∈ f`!
        have hlt3 : (reducedGraph inst F₁).degree (origVert u) < 3 := by
          have hle : (reducedGraph inst F₁).degree (origVert u) ≤ 3 :=
            (reducedInstance inst F₁).degree_le_three (origVert u)
          omega
        have hnot_surj : ∃ v ∈ inst.graph.neighborFinset u,
            v ∉ ((reducedGraph inst F₁).neighborFinset (origVert u)).image projVert := by
          by_contra hall
          push Not at hall
          have hsub : inst.graph.neighborFinset u ⊆
              ((reducedGraph inst F₁).neighborFinset (origVert u)).image projVert := hall
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn
                (projVert_injOn_reduced_neighbors inst F₁ (origVert u)),
            SimpleGraph.card_neighborFinset_eq_degree,
            SimpleGraph.card_neighborFinset_eq_degree, hu_deg3] at hle
          omega
        obtain ⟨v, hv_nb, hv_miss⟩ := hnot_surj
        have huv : inst.graph.Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv_nb
        have hcut : isCutEdgeBool inst s(u, v) = true := by
          cases hc : isCutEdgeBool inst s(u, v) with
          | true => rfl
          | false =>
            exfalso; apply hv_miss
            refine Finset.mem_image.mpr ⟨origVert v, ?_, projVert_origVert v⟩
            rw [SimpleGraph.mem_neighborFinset]
            change reducedAdj inst F₁ (origVert u) (origVert v)
            unfold reducedAdj
            rw [projVert_origVert, projVert_origVert]
            refine ⟨huv, ?_⟩
            simp only [hc, ↓reduceIte]; exact ⟨u.2, v.2⟩
        by_cases huvF1 : s(u, v) ∈ F₁
        · exact ⟨s(u, v), Finset.mem_union_right _ huvF1, by simp⟩
        · by_cases hdu : isDetachedCorner inst F₁ u = true
          · unfold isDetachedCorner at hdu
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hdu
            obtain ⟨f, hf, huf, _⟩ := hdu.2
            exact ⟨f, Finset.mem_union_right _ hf, huf⟩
          · exfalso
            have hduf : isDetachedCorner inst F₁ u = false := Bool.eq_false_iff.mpr hdu
            cases hdv : isDetachedCorner inst F₁ v with
            | false =>
              apply hv_miss
              refine Finset.mem_image.mpr ⟨origVert v, ?_, projVert_origVert v⟩
              rw [SimpleGraph.mem_neighborFinset]
              change reducedAdj inst F₁ (origVert u) (origVert v)
              unfold reducedAdj
              rw [projVert_origVert, projVert_origVert]
              refine ⟨huv, ?_⟩
              simp only [hcut, Bool.true_eq_false, ↓reduceIte]
              exact ⟨huvF1, Or.inl ⟨u.2, v.2, hduf, hdv⟩⟩
            | true =>
              apply hv_miss
              refine Finset.mem_image.mpr ⟨dummyVert v, ?_, projVert_dummyVert v⟩
              rw [SimpleGraph.mem_neighborFinset]
              change reducedAdj inst F₁ (origVert u) (dummyVert v)
              unfold reducedAdj
              rw [projVert_origVert, projVert_dummyVert]
              refine ⟨huv, ?_⟩
              simp only [hcut, Bool.true_eq_false, ↓reduceIte]
              exact ⟨huvF1, Or.inr (Or.inr ⟨u.2, by unfold dummyVert; dsimp; omega, hduf, hdv⟩)⟩
    · -- Every square `(a, b, c, d)` of `G` lifts from `G''`:
      intro a b c d hsq
      have hsq'' : IsSquare (reducedGraph inst F₁)
          (origVert a) (origVert b) (origVert c) (origVert d) := by
        rw [isSquare_reduced_iff]
        refine ⟨a.2, b.2, c.2, d.2, ?_⟩
        simpa [projVert_origVert] using hsq
      have hl : ∀ x y : Fin inst.n, s(origVert x, origVert y) ∈ F →
          s(x, y) ∈ liftReducedCover inst F₁ F := fun x y hm =>
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(origVert x, origVert y), hm, by
          change s(projVert (origVert x), projVert (origVert y)) = s(x, y)
          rw [projVert_origVert, projVert_origVert]⟩)
      rcases hF_sq _ _ _ _ hsq'' with h1 | h2 | h3 | h4
      · exact Or.inl (hl a b h1)
      · exact Or.inr (Or.inl (hl b c h2))
      · exact Or.inr (Or.inr (Or.inl (hl c d h3)))
      · exact Or.inr (Or.inr (Or.inr (hl d a h4)))
  · -- Cost bound: `coverCost inst (F.image liftEdge ∪ F₁) ≤ coverCost G'' F + coverCost inst F₁`:
    unfold liftReducedCover; simp only [coverCost_eq_sum]
    have hunion : F.image liftEdge ∪ F₁ = (F.image liftEdge \ F₁) ∪ F₁ :=
      (Finset.sdiff_union_self_eq_union).symm
    rw [hunion, Finset.sum_union Finset.sdiff_disjoint]
    have hle_diff : ∑ e ∈ F.image liftEdge \ F₁, inst.cost e ≤
        ∑ e ∈ F, reducedLinkCost inst F₁ e := by
      have hsub_img : F.image liftEdge \ F₁ ⊆
          (F.filter fun e => liftEdge e ∉ F₁).image liftEdge := by
        intro e' he'
        obtain ⟨he'_img, he'_not⟩ := Finset.mem_sdiff.mp he'
        obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp he'_img
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, he'_not⟩, rfl⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_img
        (fun _ _ _ => Nat.zero_le _)).trans ?_
      refine (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_
      calc ∑ e ∈ F.filter (fun e => liftEdge e ∉ F₁), inst.cost (liftEdge e)
          = ∑ e ∈ F.filter (fun e => liftEdge e ∉ F₁), reducedLinkCost inst F₁ e := by
            refine Finset.sum_congr rfl fun e he => ?_
            unfold reducedLinkCost; simp [(Finset.mem_filter.mp he).2]
        _ ≤ ∑ e ∈ F, reducedLinkCost inst F₁ e :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.zero_le _)
    change _ ≤ (∑ e ∈ F, reducedLinkCost inst F₁ e) + _
    omega

/-- **Lemma (`lem:reducedegrees`, `main.tex:235-239`)** combined with the half-cost partial-cover
construction (`main.tex:203-229`):
1. If `computePartialCover inst = none`, then `inst` has no feasible `4`-obstruction cover.
2. If `computePartialCover inst = some F₁`, then:
   * `F₁ ⊆ inst.links` and `2 * coverCost inst F₁ ≤ coverCost inst opt` for every feasible `opt`;
   * every chain component of `reducedInstance inst F₁` has cut degree at most `2`;
   * every feasible `opt` of `inst` induces a feasible `opt''` of `reducedInstance inst F₁` of
     cost at most `coverCost inst opt`;
   * every feasible `F` of `reducedInstance inst F₁` lifts via `liftReducedCover inst F₁ F` to a
     feasible solution of `inst` of cost at most `coverCost (reducedInstance inst F₁) F +
     coverCost inst F₁`. -/
theorem lemma_reducedegrees (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj] :
    (computePartialCover inst = none → ¬ ∃ opt, IsFeasibleObstructionCover inst opt) ∧
    (∀ F₁, computePartialCover inst = some F₁ →
      F₁ ⊆ inst.links ∧
      (∀ opt, IsFeasibleObstructionCover inst opt → 2 * coverCost inst F₁ ≤ coverCost inst opt) ∧
      (∀ comp ∈ (findChainDecompositionData (reducedInstance inst F₁).graph).1,
        componentDegree (reducedInstance inst F₁).graph comp.verts ≤ 2) ∧
      (∀ opt, IsFeasibleObstructionCover inst opt →
        ∃ opt'', IsFeasibleObstructionCover (reducedInstance inst F₁) opt'' ∧
          coverCost (reducedInstance inst F₁) opt'' ≤ coverCost inst opt) ∧
      (∀ F, IsFeasibleObstructionCover (reducedInstance inst F₁) F →
        IsFeasibleObstructionCover inst (liftReducedCover inst F₁ F) ∧
        coverCost inst (liftReducedCover inst F₁ F) ≤
          coverCost (reducedInstance inst F₁) F + coverCost inst F₁)) := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  obtain ⟨hnone, hsome_spec⟩ := computePartialCover_spec inst
  refine ⟨hnone, fun F₁ hsome => ?_⟩
  obtain ⟨hF1_sub, hF1_half, hF1_cov_j⟩ := hsome_spec F₁ hsome
  set comps := highDegComps inst
  refine ⟨hF1_sub, hF1_half, ?_, ?_, ?_⟩
  -- Claim (b): every chain component of `G''` has `componentDegree ≤ 2`!
  · change ∀ comp' ∈ (findChainDecompositionData (reducedGraph inst F₁)).1,
      componentDegree (reducedGraph inst F₁) comp'.verts ≤ 2
    intro comp' hcomp'
    set G'' := reducedGraph inst F₁
    have hspec'' := findChainDecompositionData_spec G''
      (reducedGraph_no_obstruction_five inst F₁)
    have hval' := hspec''.1 comp' hcomp'
    have hdeg3_G'' : ∀ x : Fin (2 * inst.n), G''.degree x ≤ 3 :=
      (reducedInstance inst F₁).degree_le_three
    rw [componentDegree_eq_card_corners hdeg3_G'' hval']
    -- Pick a vertex `x0 ∈ comp'.verts`; since `comp'` is a valid ladder/hexagon, `x0` lies in
    -- some square of `G''`, so `x0 = origVert v0` and `comp'.verts = sqComponent G'' x0`:
    have hex_sq : ∃ x0 ∈ comp'.verts, ∃ b c d, IsSquare G'' x0 b c d := by
      cases comp' with
      | ladder S u v =>
        have h0 := hval'.2.2.2.2 0 (by have := hval'.1; omega)
          (by have := hval'.1; have := hval'.2.1; omega)
        exact ⟨u[0]'(by have := hval'.1; omega),
          (hval'.2.2.2.1 _).mpr (List.mem_append_left v (List.getElem_mem _)),
          _, _, _, h0⟩
      | hexagon S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ =>
        obtain ⟨hn, hmem, hz1, hz2, _, ha1, ha2, _, _, _, _⟩ := hval'
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true] at hn
        refine ⟨z, (hmem z).mpr (by simp), a₁, b₁₂, a₂, ⟨?_, hz1, ha1, ha2.symm, hz2.symm⟩⟩
        simp [hn.1.1, hn.1.2.2.2.1, hn.1.2.1, hn.2.1.1, Ne.symm hn.2.2.1.2.1, hn.2.1.2.2.1]
    obtain ⟨x0, hx0_c', b0, c0, d0, hsq0⟩ := hex_sq
    obtain ⟨hx0_lt, -, -, -, hsq0_G⟩ := (isSquare_reduced_iff inst F₁ x0 b0 c0 d0).mp hsq0
    set v0 : Fin inst.n := projVert x0
    have hx0_eq : x0 = origVert v0 := by ext; unfold origVert v0 projVert; simp [hx0_lt]
    -- Find the corresponding component `comp` of `G` containing `v0`:
    obtain ⟨comp, hcomp_G, hv0_c, -, -, -⟩ := hspec.2.2.2.2.2 _ _ _ _ hsq0_G
    -- Both `comp'.verts` and `comp.verts.image origVert` are `sqComponent G'' x0`:
    have hcomp_eq_sq : comp.verts = sqComponent inst.graph v0 := by
      have hsub1 : sqComponent inst.graph v0 ⊆ comp.verts := by
        intro w hw
        have hr := (mem_sqComponent_iff inst.graph v0 w).mp hw
        clear hw
        induction hr with
        | refl => exact hv0_c
        | @tail y z _ hyz ih =>
          obtain ⟨-, p, q, r, s, hsqP, hyP, hzP⟩ := (sqShareBool_eq_true_iff inst.graph y z).mp hyz
          obtain ⟨comp2, hcomp2, hp2, hq2, hr2, hs2⟩ := hspec.2.2.2.2.2 p q r s hsqP
          have hy2 : y ∈ comp2.verts := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hyP
            rcases hyP with rfl | rfl | rfl | rfl <;> assumption
          have hz2 : z ∈ comp2.verts := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hzP
            rcases hzP with rfl | rfl | rfl | rfl <;> assumption
          have heq2 : comp2.verts = comp.verts := by
            by_contra hne
            have hdisj : Disjoint comp2.verts comp.verts := by
              have haux : ∀ (L : List (ChainComponent (Fin inst.n))),
                  (L.Pairwise fun a b => Disjoint a.verts b.verts) →
                  ∀ a ∈ L, ∀ b ∈ L, a.verts ≠ b.verts → Disjoint a.verts b.verts := by
                intro L hL
                induction L with
                | nil => intro _ h; cases h
                | cons hd tl ihL =>
                  obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hL
                  intro a ha b hb hne'
                  rcases List.mem_cons.mp ha with rfl | hat <;>
                    rcases List.mem_cons.mp hb with rfl | hbt
                  · exact absurd rfl hne'
                  · exact hhd b hbt
                  · exact (hhd a hat).symm
                  · exact ihL htl a hat b hbt hne'
              exact haux _ hspec.2.1 comp2 hcomp2 comp hcomp_G hne
            exact Finset.disjoint_left.mp hdisj hy2 ih
          exact heq2 ▸ hz2
      have hsub2 : comp.verts ⊆ sqComponent inst.graph v0 := by
        -- Every vertex of `comp` is in `sqComponent inst.graph v0` because `comp` is valid!
        have hval_G := hspec.1 comp hcomp_G
        cases comp with
        | ladder S u v =>
          have hSeq : S = (u ++ v).toFinset := by ext w; simp [hval_G.2.2.2.1]
          rw [hSeq] at hval_G hv0_c ⊢
          exact ladder_subset_sqComponent inst.graph hval_G
            ⟨v0, List.mem_toFinset.mp hv0_c, self_mem_sqComponent _ v0⟩
        | hexagon S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ =>
          obtain ⟨hn, hmem, hz1, hz2, hz3, ha12, ha22, ha23, ha33, ha31, ha11⟩ := hval_G
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true] at hn
          have hs1 : IsSquare inst.graph z a₁ b₁₂ a₂ := by
            refine ⟨?_, hz1, ha12, ha22.symm, hz2.symm⟩
            simp [hn.1.1, hn.1.2.2.2.1, hn.1.2.1, hn.2.1.1, Ne.symm hn.2.2.1.2.1, hn.2.1.2.2.1]
          have hs2 : IsSquare inst.graph z a₂ b₂₃ a₃ := by
            refine ⟨?_, hz2, ha23, ha33.symm, hz3.symm⟩
            simp [hn.1.2.1, hn.1.2.2.2.2.1, hn.1.2.2.1, hn.2.2.1.2.2.1, hn.2.2.1.1,
              Ne.symm hn.2.2.2.1.2.1]
          have hs3 : IsSquare inst.graph z a₃ b₃₁ a₁ := by
            refine ⟨?_, hz3, ha31, ha11.symm, hz1.symm⟩
            simp [hn.1.2.2.1, hn.1.2.2.2.2.2, hn.1.1, hn.2.2.2.1.2.2, Ne.symm hn.2.1.2.1,
              Ne.symm hn.2.1.2.2.2.2]
          have hz_eq : ∀ w ∈ S, sqComponent inst.graph w = sqComponent inst.graph z := by
            intro w hw
            have hm := (hmem w).mp hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            have h1 := square_subset_sqComponent inst.graph hs1 (self_mem_sqComponent inst.graph z)
            have h2 := square_subset_sqComponent inst.graph hs2 (self_mem_sqComponent inst.graph z)
            have h3 := square_subset_sqComponent inst.graph hs3 (self_mem_sqComponent inst.graph z)
            refine sqComponent_eq_of_mem inst.graph ?_
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
          intro w hw
          rw [hz_eq v0 hv0_c]
          exact hz_eq w hw ▸ self_mem_sqComponent _ w
      exact Finset.Subset.antisymm hsub2 hsub1
    have hcomp'_eq_sq : comp'.verts = sqComponent G'' x0 := by
      have hsub1 : sqComponent G'' x0 ⊆ comp'.verts := by
        intro w hw
        have hr := (mem_sqComponent_iff G'' x0 w).mp hw
        clear hw
        induction hr with
        | refl => exact hx0_c'
        | @tail y z _ hyz ih =>
          obtain ⟨-, p, q, r, s, hsqP, hyP, hzP⟩ := (sqShareBool_eq_true_iff G'' y z).mp hyz
          obtain ⟨comp2, hcomp2, hp2, hq2, hr2, hs2⟩ := hspec''.2.2.2.2.2 p q r s hsqP
          have hy2 : y ∈ comp2.verts := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hyP
            rcases hyP with rfl | rfl | rfl | rfl <;> assumption
          have hz2 : z ∈ comp2.verts := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hzP
            rcases hzP with rfl | rfl | rfl | rfl <;> assumption
          have heq2 : comp2.verts = comp'.verts := by
            by_contra hne
            have hdisj : Disjoint comp2.verts comp'.verts := by
              have haux : ∀ (L : List (ChainComponent (Fin (2 * inst.n)))),
                  (L.Pairwise fun a b => Disjoint a.verts b.verts) →
                  ∀ a ∈ L, ∀ b ∈ L, a.verts ≠ b.verts → Disjoint a.verts b.verts := by
                intro L hL
                induction L with
                | nil => intro _ h; cases h
                | cons hd tl ihL =>
                  obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hL
                  intro a ha b hb hne'
                  rcases List.mem_cons.mp ha with rfl | hat <;>
                    rcases List.mem_cons.mp hb with rfl | hbt
                  · exact absurd rfl hne'
                  · exact hhd b hbt
                  · exact (hhd a hat).symm
                  · exact ihL htl a hat b hbt hne'
              exact haux _ hspec''.2.1 comp2 hcomp2 comp' hcomp' hne
            exact Finset.disjoint_left.mp hdisj hy2 ih
          exact heq2 ▸ hz2
      have hsub2 : comp'.verts ⊆ sqComponent G'' x0 := by
        cases comp' with
        | ladder S u v =>
          have hSeq : S = (u ++ v).toFinset := by ext w; simp [hval'.2.2.2.1]
          rw [hSeq] at hval' hx0_c' ⊢
          exact ladder_subset_sqComponent G'' hval'
            ⟨x0, List.mem_toFinset.mp hx0_c', self_mem_sqComponent _ x0⟩
        | hexagon S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ =>
          obtain ⟨hn, hmem, hz1, hz2, hz3, ha12, ha22, ha23, ha33, ha31, ha11⟩ := hval'
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true] at hn
          have hs1 : IsSquare G'' z a₁ b₁₂ a₂ := by
            refine ⟨?_, hz1, ha12, ha22.symm, hz2.symm⟩
            simp [hn.1.1, hn.1.2.2.2.1, hn.1.2.1, hn.2.1.1, Ne.symm hn.2.2.1.2.1, hn.2.1.2.2.1]
          have hs2 : IsSquare G'' z a₂ b₂₃ a₃ := by
            refine ⟨?_, hz2, ha23, ha33.symm, hz3.symm⟩
            simp [hn.1.2.1, hn.1.2.2.2.2.1, hn.1.2.2.1, hn.2.2.1.2.2.1, hn.2.2.1.1,
              Ne.symm hn.2.2.2.1.2.1]
          have hs3 : IsSquare G'' z a₃ b₃₁ a₁ := by
            refine ⟨?_, hz3, ha31, ha11.symm, hz1.symm⟩
            simp [hn.1.2.2.1, hn.1.2.2.2.2.2, hn.1.1, hn.2.2.2.1.2.2, Ne.symm hn.2.1.2.1,
              Ne.symm hn.2.1.2.2.2.2]
          have hz_eq : ∀ w ∈ S, sqComponent G'' w = sqComponent G'' z := by
            intro w hw
            have hm := (hmem w).mp hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            have h1 := square_subset_sqComponent G'' hs1 (self_mem_sqComponent G'' z)
            have h2 := square_subset_sqComponent G'' hs2 (self_mem_sqComponent G'' z)
            have h3 := square_subset_sqComponent G'' hs3 (self_mem_sqComponent G'' z)
            refine sqComponent_eq_of_mem G'' ?_
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
          intro w hw
          rw [hz_eq x0 hx0_c']
          exact hz_eq w hw ▸ self_mem_sqComponent _ w
      exact Finset.Subset.antisymm hsub2 hsub1
    have hverts_img : comp'.verts = comp.verts.image origVert := by
      rw [hcomp'_eq_sq, hx0_eq, sqComponent_reduced_eq_image, ← hcomp_eq_sq]
    -- Every corner `x` of `comp'` in `G''` projects to a corner `u` of `comp` in `G`!
    have hcorners_proj : (corners G'' comp'.verts).image projVert ⊆
        corners inst.graph comp.verts := by
      intro u hu
      obtain ⟨x, hx_c, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hx_v, y, hy_not, hxy⟩ := mem_corners_iff.mp hx_c
      rw [hverts_img] at hx_v hy_not
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hx_v
      rw [projVert_origVert]
      refine mem_corners_iff.mpr ⟨hu0, projVert y, ?_, by
        simpa [projVert_origVert] using hxy.1⟩
      intro hpy_in
      -- `projVert y ∈ comp.verts`, so `s(u0, projVert y)` is non-cut, hence `y = origVert _`:
      have hncut : isCutEdgeBool inst s(u0, projVert y) = false := by
        rw [isCutEdgeBool_eq_false_iff]
        intro c' hc' hcut
        obtain ⟨-, ⟨a', ha'c', ha'e⟩, ⟨b', hb'c', hb'e⟩⟩ := mem_cutEdges_iff.mp hcut
        have heqc : c'.verts = comp.verts := by
          by_contra hne
          have hdisj : Disjoint c'.verts comp.verts := by
            have haux : ∀ (L : List (ChainComponent (Fin inst.n))),
                (L.Pairwise fun a b => Disjoint a.verts b.verts) →
                ∀ a ∈ L, ∀ b ∈ L, a.verts ≠ b.verts → Disjoint a.verts b.verts := by
              intro L hL
              induction L with
              | nil => intro _ h; cases h
              | cons hd tl ihL =>
                obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hL
                intro a ha b hb hne'
                rcases List.mem_cons.mp ha with rfl | hat <;>
                  rcases List.mem_cons.mp hb with rfl | hbt
                · exact absurd rfl hne'
                · exact hhd b hbt
                · exact (hhd a hat).symm
                · exact ihL htl a hat b hbt hne'
            exact haux _ hspec.2.1 c' hc' comp hcomp_G hne
          rcases Sym2.mem_iff.mp ha'e with rfl | rfl
          · exact Finset.disjoint_left.mp hdisj ha'c' hu0
          · exact Finset.disjoint_left.mp hdisj ha'c' hpy_in
        rw [heqc] at hb'c'
        rcases Sym2.mem_iff.mp hb'e with rfl | rfl
        · exact hb'c' hu0
        · exact hb'c' hpy_in
      have hylt : y.1 < inst.n := by
        have hr := hxy.2
        rw [projVert_origVert] at hr
        simp only [hncut, ↓reduceIte] at hr
        exact hr.2
      have hy_eq : origVert (projVert y) = y := by ext; unfold origVert projVert; simp [hylt]
      exact hy_not (Finset.mem_image.mpr ⟨projVert y, hpy_in, hy_eq⟩)
    have hproj_inj : Set.InjOn projVert (corners G'' comp'.verts : Set (Fin (2 * inst.n))) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hm1 := (mem_corners_iff.mp hx₁).1; rw [hverts_img] at hm1
      have hm2 := (mem_corners_iff.mp hx₂).1; rw [hverts_img] at hm2
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hm1
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hm2
      rw [projVert_origVert, projVert_origVert] at heq
      rw [heq]
    rw [← Finset.card_image_of_injOn hproj_inj]
    by_cases hhi_c : 3 ≤ componentDegree inst.graph comp.verts
    · -- High-degree component: `comp = comps[j]` for some `j < k`, and every corner of `comp'`
      -- projects to a corner of `comp` NOT covered by `F₁`!
      have hmem_hi : comp ∈ comps := List.mem_filter.mpr ⟨hcomp_G, decide_eq_true hhi_c⟩
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hmem_hi
      have hsub_uncov : (corners G'' comp'.verts).image projVert ⊆
          (corners inst.graph comp.verts).filter fun u => ¬ ∃ f ∈ F₁, u ∈ f := by
        intro u hu
        refine Finset.mem_filter.mpr ⟨hcorners_proj hu, ?_⟩
        rintro ⟨f, hfF1, huf⟩
        obtain ⟨x, hx_c, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨hx_v, y, hy_not, hxy⟩ := mem_corners_iff.mp hx_c
        rw [hverts_img] at hx_v hy_not
        obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hx_v
        rw [projVert_origVert] at huf hu
        have hu0_hi : u0 ∈ highDegCorners inst :=
          (mem_highDegCorners_iff inst u0).mpr ⟨comp, hmem_hi, hcorners_proj hu⟩
        -- `s(u0, projVert y)` is a cut edge of `comp`!
        have hcut_y : isCutEdgeBool inst s(u0, projVert y) = true := by
          rw [isCutEdgeBool_eq_true_iff]
          refine ⟨comp, hcomp_G, mem_cutEdges_iff.mpr ⟨by simpa [projVert_origVert] using hxy.1,
            ⟨u0, hu0, by simp⟩, ⟨projVert y, ?_, by simp⟩⟩⟩
          intro hpy_in
          have hncut : isCutEdgeBool inst s(u0, projVert y) = false := by
            rw [isCutEdgeBool_eq_false_iff]
            intro c' hc' hcut
            obtain ⟨-, ⟨a', ha'c', ha'e⟩, ⟨b', hb'c', hb'e⟩⟩ := mem_cutEdges_iff.mp hcut
            have heqc : c'.verts = comp.verts := by
              by_contra hne
              have hdisj : Disjoint c'.verts comp.verts := by
                have haux : ∀ (L : List (ChainComponent (Fin inst.n))),
                    (L.Pairwise fun a b => Disjoint a.verts b.verts) →
                    ∀ a ∈ L, ∀ b ∈ L, a.verts ≠ b.verts → Disjoint a.verts b.verts := by
                  intro L hL
                  induction L with
                  | nil => intro _ h; cases h
                  | cons hd tl ihL =>
                    obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hL
                    intro a ha b hb hne'
                    rcases List.mem_cons.mp ha with rfl | hat <;>
                      rcases List.mem_cons.mp hb with rfl | hbt
                    · exact absurd rfl hne'
                    · exact hhd b hbt
                    · exact (hhd a hat).symm
                    · exact ihL htl a hat b hbt hne'
                exact haux _ hspec.2.1 c' hc' comp hcomp_G hne
              rcases Sym2.mem_iff.mp ha'e with rfl | rfl
              · exact Finset.disjoint_left.mp hdisj ha'c' hu0
              · exact Finset.disjoint_left.mp hdisj ha'c' hpy_in
            rw [heqc] at hb'c'
            rcases Sym2.mem_iff.mp hb'e with rfl | rfl
            · exact hb'c' hu0
            · exact hb'c' hpy_in
          have hylt : y.1 < inst.n := by
            have hr := hxy.2; rw [projVert_origVert] at hr
            simp only [hncut, ↓reduceIte] at hr; exact hr.2
          exact hy_not (Finset.mem_image.mpr
            ⟨projVert y, hpy_in, by ext; unfold origVert projVert; simp [hylt]⟩)
        have hr := hxy.2; rw [projVert_origVert] at hr
        simp only [hcut_y, Bool.true_eq_false, ↓reduceIte] at hr
        have hnot_det : isDetachedCorner inst F₁ u0 = false := by
          have hox : (origVert u0).1 < inst.n := u0.2
          rcases hr.2 with ⟨_, _, h3, _⟩ | ⟨h1, _, _, _⟩ | ⟨_, _, h3, _⟩
          · exact h3
          · omega
          · exact h3
        cases hcf : isCutEdgeBool inst f with
        | false =>
          have hdet_t : isDetachedCorner inst F₁ u0 = true := by
            unfold isDetachedCorner
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hu0_hi, f, hfF1, huf, hcf⟩
          rw [hdet_t] at hnot_det; cases hnot_det
        | true =>
          -- `f` is a cut edge incident to `u0`, so by uniqueness `f = s(u0, projVert y)`!
          have hf_adj := inst.links_subset_edges f (hF1_sub hfF1)
          have hf_eq : f = s(u0, projVert y) := by
            revert huf hf_adj hcf
            refine Sym2.ind (fun p q huf hcf hf_adj => ?_) f
            obtain ⟨w, -, hw_uniq⟩ := unique_out_neighbor_of_highDegCorner inst hu0_hi
            have hw1 : projVert y = w := hw_uniq (projVert y)
              ⟨by simpa [projVert_origVert] using hxy.1, hcut_y⟩
            rcases Sym2.mem_iff.mp huf with rfl | rfl
            · have hw2 : q = w := hw_uniq q ⟨hf_adj, hcf⟩
              rw [hw1, hw2]
            · have hw2 : p = w := hw_uniq p ⟨hf_adj.symm, by rwa [Sym2.eq_swap]⟩
              rw [hw1, hw2, Sym2.eq_swap]
          exact hr.1 (hf_eq ▸ hfF1)
      have hcov_card := hF1_cov_j j hj
      rw [hcj] at hcov_card
      have hpart := Finset.card_filter_add_card_filter_not (s := corners inst.graph comp.verts)
        (fun u => ∃ f ∈ F₁, u ∈ f)
      have hle := Finset.card_le_card hsub_uncov
      omega
    · have hval_G := hspec.1 comp hcomp_G
      have hdeg_le2 : (corners inst.graph comp.verts).card ≤ 2 := by
        rw [← componentDegree_eq_card_corners inst.degree_le_three hval_G]; omega
      exact (Finset.card_le_card hcorners_proj).trans hdeg_le2
  -- Claim (c): `∃ opt'', IsFeasibleObstructionCover (reducedInstance inst F₁) opt''`:
  · exact reducedInstance_opt_le inst F₁
  -- Claim (d): Lifting any feasible `F` of `G''` back to `inst`:
  · exact reducedInstance_lift_spec inst F₁ hF1_sub

/-! ### Semantic Characterization Lemmas -/

theorem isDetachedCorner_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (F₁ : Finset (Sym2 (Fin inst.n))) (u : Fin inst.n) :
    isDetachedCorner inst F₁ u =
      (decide (u ∈ highDegCorners inst) &&
        decide (∃ f ∈ F₁, u ∈ f ∧ isCutEdgeBool inst f = false)) :=
  rfl

theorem projVert_eq {n : ℕ} (x : Fin (2 * n)) :
    projVert x = if h : x.1 < n then ⟨x.1, h⟩ else ⟨x.1 - n, by omega⟩ :=
  rfl

theorem reducedAdj_iff (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (F₁ : Finset (Sym2 (Fin inst.n))) (x y : Fin (2 * inst.n)) :
    reducedAdj inst F₁ x y ↔
      let a := projVert x
      let b := projVert y
      inst.graph.Adj a b ∧
      if isCutEdgeBool inst s(a, b) = false then
        x.1 < inst.n ∧ y.1 < inst.n
      else
        s(a, b) ∉ F₁ ∧
        ((x.1 < inst.n ∧ y.1 < inst.n ∧
            isDetachedCorner inst F₁ a = false ∧ isDetachedCorner inst F₁ b = false) ∨
         (inst.n ≤ x.1 ∧ y.1 < inst.n ∧
            isDetachedCorner inst F₁ a = true ∧ isDetachedCorner inst F₁ b = false) ∨
         (x.1 < inst.n ∧ inst.n ≤ y.1 ∧
            isDetachedCorner inst F₁ a = false ∧ isDetachedCorner inst F₁ b = true)) :=
  Iff.rfl

theorem reducedGraph_adj (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (F₁ : Finset (Sym2 (Fin inst.n))) (x y : Fin (2 * inst.n)) :
    (reducedGraph inst F₁).Adj x y ↔ reducedAdj inst F₁ x y :=
  Iff.rfl

theorem liftReducedCover_eq (inst : ObstructionCoverInstance 4) (F₁ : Finset (Sym2 (Fin inst.n)))
    (F : Finset (Sym2 (Fin (2 * inst.n)))) :
    liftReducedCover inst F₁ F = F.image liftEdge ∪ F₁ :=
  rfl

end Papers.arxiv_2311_17010
