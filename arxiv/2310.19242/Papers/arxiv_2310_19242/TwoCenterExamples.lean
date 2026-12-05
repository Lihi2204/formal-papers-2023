module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Asthana, Shreev Goyal, "Rainbow Stars
   and Rota's Basis Conjecture for Graphic Matroids", arXiv:2310.19242,
   https://arxiv.org/abs/2310.19242v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19242.TwoCenters

/-!
# Stars-to-Stars Counterexample and Two-Center Worked Examples

Formalization of the 4-vertex counterexample to Stars-to-Stars (Section 3.4 `\label{sec:counter}`)
and the 5-vertex two-center worked example (Section 3.5) of Asthana and Goyal
(`arXiv:2310.19242v1`, *"Rainbow Stars and Rota's Basis Conjecture for Graphic Matroids"*).

`StarsToStars` already fails on the 4-vertex multigraph `starCounterexampleGraph` with two
monochromatic stars at `0` and one at `1`, where every rainbow spanning tree decomposition
contains at most one spanning star, even though `TreesToTrees` still holds.

## Main declarations

* `Papers.arxiv_2310_19242.starCounterexampleGraph`,
  `Papers.arxiv_2310_19242.starCounterexampleColoring`,
  `Papers.arxiv_2310_19242.connected_starCounterexampleGraph`,
  `Papers.arxiv_2310_19242.isSpanningStarAt_colorClass_starCounterexampleGraph`,
  `Papers.arxiv_2310_19242.isMonoSpanningStarColoring_starCounterexampleGraph`,
  `subsingleton_isSpanningStar_of_isRainbowSpanningTreeDecomp_starCounterexample`,
  `ncard_isSpanningStar_le_one_of_isRainbowSpanningTreeDecomp_starCounterexample`,
  `exists_isRainbowSpanningTreeDecomp_unique_star_starCounterexampleGraph`,
  `Papers.arxiv_2310_19242.not_starsToStars_starCounterexampleGraph`,
  `Papers.arxiv_2310_19242.treesToTrees_starCounterexampleGraph`: the 4-vertex multigraph
  counterexample to Stars-to-Stars, explicit decomposition with a unique spanning star, universal
  uniqueness bound across all rainbow spanning tree decompositions, failure of `StarsToStars`, and
  satisfaction of `TreesToTrees`.
* `Papers.arxiv_2310_19242.twoCenterFiveGraph`,
  `Papers.arxiv_2310_19242.twoCenterFiveColoring`,
  `Papers.arxiv_2310_19242.connected_twoCenterFiveGraph`,
  `Papers.arxiv_2310_19242.isSpanningStarAt_colorClass_twoCenterFiveGraph`,
  `Papers.arxiv_2310_19242.isMonoSpanningStarColoring_twoCenterFiveGraph`,
  `Papers.arxiv_2310_19242.treesToTrees_twoCenterFiveGraph`,
  `Papers.arxiv_2310_19242.twoCenterFiveGraph_witness`: the 5-vertex non-degenerate two-center
  example with two spanning stars centered at `0` and two centered at `1`.

## Source correspondence

Source paper: Anant Asthana and Shreev Goyal, `arXiv:2310.19242v1` (`main.tex`):

* Section 3.4 (`\label{sec:counter}`, lines 1191–1280): `starCounterexampleGraph`,
  `starCounterexampleColoring`, `connected_starCounterexampleGraph`,
  `isSpanningStarAt_colorClass_starCounterexampleGraph`,
  `isMonoSpanningStarColoring_starCounterexampleGraph`,
  `subsingleton_isSpanningStar_of_isRainbowSpanningTreeDecomp_starCounterexample`,
  `ncard_isSpanningStar_le_one_of_isRainbowSpanningTreeDecomp_starCounterexample`,
  `exists_isRainbowSpanningTreeDecomp_unique_star_starCounterexampleGraph`,
  `not_starsToStars_starCounterexampleGraph`, `treesToTrees_starCounterexampleGraph`.
* Section 3.5 (5-vertex example, lines 1834–2110): `twoCenterFiveGraph`, `twoCenterFiveColoring`,
  `connected_twoCenterFiveGraph`, `isSpanningStarAt_colorClass_twoCenterFiveGraph`,
  `isMonoSpanningStarColoring_twoCenterFiveGraph`, `treesToTrees_twoCenterFiveGraph`,
  `twoCenterFiveGraph_witness`.

## Formalization Notes

None.
-/

public section

open Set Function Graph
open scoped Graph

namespace Papers.arxiv_2310_19242

/-! ### 1. Star-Union Helper for Concrete Multigraph Examples -/

section StarUnionHelper

private lemma isSpanningStarAt_of_centers {n : ℕ} {ι : Type*}
    (G : Graph (Fin (n + 1)) (ι × Fin n)) (centers : ι → Fin (n + 1))
    (hV : V(G) = Set.univ)
    (hlink : ∀ (e : ι × Fin n) (x y : Fin (n + 1)),
      G.IsLink e x y ↔
        (x = centers e.1 ∧ y = (centers e.1).succAbove e.2) ∨
          (x = (centers e.1).succAbove e.2 ∧ y = centers e.1))
    (k : ι) :
    IsSpanningStarAt (colorClass G Prod.fst k) G (centers k) := by
  rw [colorClass_def]
  refine isSpanningStarAt_restrict (r := centers k) (by rw [hV]; trivial) ?_ ?_
  · rintro ⟨k₁, j⟩ hk₁
    have hk₁' : k₁ = k := hk₁
    rw [hk₁']
    refine ⟨(centers k).succAbove j, Fin.succAbove_ne (centers k) j, ?_⟩
    exact (hlink (k, j) (centers k) ((centers k).succAbove j)).mpr (Or.inl ⟨rfl, rfl⟩)
  · intro v _ hvk
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hvk
    refine ⟨(k, j), ⟨rfl, (hlink (k, j) (centers k) v).mpr (Or.inl ⟨rfl, hj.symm⟩)⟩, ?_⟩
    rintro ⟨k', j'⟩ ⟨hk', hlink'⟩
    have hk'' : k' = k := hk'
    rw [hk''] at hlink'
    rcases (hlink (k, j') (centers k) v).mp hlink' with ⟨_, hv'⟩ | ⟨_, hvc⟩
    · exact Prod.ext hk'' (Fin.succAbove_right_injective (hj.trans hv')).symm
    · exact False.elim (hvk hvc)

end StarUnionHelper

/-! ### 2. The 4-Vertex Stars-to-Stars Counterexample -/

section Counterexample

/-- The 4-vertex multigraph formed by three spanning stars: two centered at `0` (colors `0, 1`) and
one centered at `1` (color `2`). -/
def starCounterexampleGraph : Graph (Fin 4) (Fin 3 × Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    let r : Fin 4 := if e.1 = 2 then 1 else 0
    (x = r ∧ y = r.succAbove e.2) ∨ (x = r.succAbove e.2 ∧ y = r)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨if e.1 = 2 then 1 else 0, (if e.1 = 2 then (1 : Fin 4) else 0).succAbove e.2,
      Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- The vertex set of `starCounterexampleGraph` is `Set.univ : Set (Fin 4)`. -/
@[simp, grind =]
theorem vertexSet_starCounterexampleGraph : V(starCounterexampleGraph) = Set.univ := by
  rw [starCounterexampleGraph]

/-- The edge set of `starCounterexampleGraph` is `Set.univ : Set (Fin 3 × Fin 3)`. -/
@[simp, grind =]
theorem edgeSet_starCounterexampleGraph : E(starCounterexampleGraph) = Set.univ := by
  rw [starCounterexampleGraph]

/-- Link characterization of `starCounterexampleGraph`. -/
@[simp, grind =]
theorem starCounterexampleGraph_isLink_iff {e : Fin 3 × Fin 3} {x y : Fin 4} :
    starCounterexampleGraph.IsLink e x y ↔
      (x = (if e.1 = 2 then (1 : Fin 4) else 0) ∧
        y = (if e.1 = 2 then (1 : Fin 4) else 0).succAbove e.2) ∨
      (x = (if e.1 = 2 then (1 : Fin 4) else 0).succAbove e.2 ∧
        y = (if e.1 = 2 then (1 : Fin 4) else 0)) := by
  rw [starCounterexampleGraph]

/-- Edge coloring of `starCounterexampleGraph` assigning `e.1 : Fin 3` to `e : Fin 3 × Fin 3`. -/
def starCounterexampleColoring : Fin 3 × Fin 3 → Fin 3 := Prod.fst

/-- Unfolding characterization of `starCounterexampleColoring`. -/
theorem starCounterexampleColoring_def :
    starCounterexampleColoring = (Prod.fst : Fin 3 × Fin 3 → Fin 3) := by
  funext e; rw [starCounterexampleColoring]

/-- Evaluation of `starCounterexampleColoring`. -/
@[simp, grind =]
theorem starCounterexampleColoring_apply (e : Fin 3 × Fin 3) :
    starCounterexampleColoring e = e.1 := by
  rw [starCounterexampleColoring]

/-- In `starCounterexampleGraph`, colors `0` and `1` form spanning stars centered at `0`, while
color `2` forms a spanning star centered at `1`. -/
theorem isSpanningStarAt_colorClass_starCounterexampleGraph (k : Fin 3) :
    IsSpanningStarAt (colorClass starCounterexampleGraph starCounterexampleColoring k)
      starCounterexampleGraph (if k = 2 then (1 : Fin 4) else 0) :=
  isSpanningStarAt_of_centers starCounterexampleGraph (fun k : Fin 3 ↦ if k = 2 then 1 else 0)
    vertexSet_starCounterexampleGraph (fun _ _ _ ↦ starCounterexampleGraph_isLink_iff) k

/-- `starCounterexampleColoring` is a monochromatic spanning star coloring of
`starCounterexampleGraph`. -/
theorem isMonoSpanningStarColoring_starCounterexampleGraph :
    IsMonoSpanningStarColoring starCounterexampleGraph starCounterexampleColoring :=
  (isMonoSpanningStarColoring_def _ _).mpr fun k ↦
    (isSpanningStarAt_colorClass_starCounterexampleGraph k).isSpanningStar

/-- `starCounterexampleGraph` is connected. -/
theorem connected_starCounterexampleGraph : starCounterexampleGraph.Connected :=
  isMonoSpanningStarColoring_starCounterexampleGraph.isMonoSpanningTreeColoring.connected

private lemma starCounterexampleGraph_isLink_one_two_color {e : Fin 3 × Fin 3}
    (h : starCounterexampleGraph.IsLink e 1 2) : e.1 = 2 := by
  rcases e with ⟨k, j⟩
  rw [starCounterexampleGraph_isLink_iff] at h
  fin_cases k
  · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp at *
  · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp at *
  · rfl

private lemma starCounterexampleGraph_isLink_one_three_color {e : Fin 3 × Fin 3}
    (h : starCounterexampleGraph.IsLink e 1 3) : e.1 = 2 := by
  rcases e with ⟨k, j⟩
  rw [starCounterexampleGraph_isLink_iff] at h
  fin_cases k
  · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp at *
  · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp at *
  · rfl

private lemma not_starCounterexampleGraph_isLink_two_three (e : Fin 3 × Fin 3) :
    ¬ starCounterexampleGraph.IsLink e 2 3 := by
  intro h
  rcases e with ⟨k, j⟩
  rw [starCounterexampleGraph_isLink_iff] at h
  fin_cases k <;> rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp at *

private lemma isRainbowSpanningStarAt_starCounterexample_center_eq_zero
    {S : Graph (Fin 4) (Fin 3 × Fin 3)} {r : Fin 4}
    (hS : IsRainbowSpanningStarAt S starCounterexampleGraph starCounterexampleColoring r) :
    r = 0 := by
  fin_cases r
  · rfl
  · obtain ⟨e₂, he₂, -⟩ := hS.isSpanningStarAt.existsUnique_isLink (v := 2) (by simp) (by decide)
    obtain ⟨e₃, he₃, -⟩ := hS.isSpanningStarAt.existsUnique_isLink (v := 3) (by simp) (by decide)
    have hle := hS.isSpanningStarAt.le
    have hc₂ : starCounterexampleColoring e₂ = 2 :=
      starCounterexampleGraph_isLink_one_two_color (he₂.mono hle)
    have hc₃ : starCounterexampleColoring e₃ = 2 :=
      starCounterexampleGraph_isLink_one_three_color (he₃.mono hle)
    have heq : e₂ = e₃ := hS.isRainbow.eq_of_mem he₂.edge_mem he₃.edge_mem (hc₂.trans hc₃.symm)
    have h23 : (2 : Fin 4) = 3 := he₂.right_unique (heq ▸ he₃)
    exact absurd h23 (by decide)
  · obtain ⟨e, he, -⟩ := hS.isSpanningStarAt.existsUnique_isLink (v := 3) (by simp) (by decide)
    exact absurd (he.mono hS.isSpanningStarAt.le) (not_starCounterexampleGraph_isLink_two_three e)
  · obtain ⟨e, he, -⟩ := hS.isSpanningStarAt.existsUnique_isLink (v := 2) (by simp) (by decide)
    exact absurd (he.symm.mono hS.isSpanningStarAt.le)
      (not_starCounterexampleGraph_isLink_two_three e)

private lemma edge_two_zero_mem_of_isRainbowSpanningStar_starCounterexample
    {S : Graph (Fin 4) (Fin 3 × Fin 3)}
    (hS : IsRainbowSpanningStar S starCounterexampleGraph starCounterexampleColoring) :
    ((2 : Fin 3), (0 : Fin 3)) ∈ E(S) := by
  obtain ⟨r, hSr⟩ := isRainbowSpanningStar_iff_exists.mp hS
  have hr : r = 0 := isRainbowSpanningStarAt_starCounterexample_center_eq_zero hSr
  subst hr
  have hcard : Fintype.card (Fin 3) = V(starCounterexampleGraph).ncard - 1 := by simp
  obtain ⟨e, ⟨heS, hce⟩, -⟩ :=
    isRainbowSpanningTree_existsUnique_mem_edgeSet_color hcard hSr.isRainbowSpanningTree 2
  have hinc : starCounterexampleGraph.Inc e 0 :=
    (hSr.isStarAt.inc_center heS).mono hSr.isSpanningStarAt.le
  obtain ⟨y, hy⟩ := hinc
  rcases e with ⟨k, j⟩
  change k = 2 at hce
  subst hce
  have hj : j = 0 := by
    rw [starCounterexampleGraph_isLink_iff] at hy
    rcases hy with ⟨h0, _⟩ | ⟨h0, _⟩
    · simp at h0
    · fin_cases j
      · rfl
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
  subst hj
  exact heS

/-- In any rainbow spanning tree decomposition `D` of `starCounterexampleGraph`, at most one
member of `D` is a spanning star (every rainbow spanning star must be centered at `0` and use the
unique green edge `1 - 0`). -/
theorem subsingleton_isSpanningStar_of_isRainbowSpanningTreeDecomp_starCounterexample
    {D : Set (Graph (Fin 4) (Fin 3 × Fin 3))}
    (hD : IsRainbowSpanningTreeDecomp starCounterexampleGraph starCounterexampleColoring D) :
    {T ∈ D | IsSpanningStar T starCounterexampleGraph}.Subsingleton := by
  rintro T₁ ⟨hT₁D, hT₁star⟩ T₂ ⟨hT₂D, hT₂star⟩
  have hR₁ : IsRainbowSpanningStar T₁ starCounterexampleGraph starCounterexampleColoring :=
    (isRainbowSpanningStar_def _ _ _).mpr
      ⟨hT₁star, (hD.isRainbowSpanningTree_of_mem hT₁D).isRainbow⟩
  have hR₂ : IsRainbowSpanningStar T₂ starCounterexampleGraph starCounterexampleColoring :=
    (isRainbowSpanningStar_def _ _ _).mpr
      ⟨hT₂star, (hD.isRainbowSpanningTree_of_mem hT₂D).isRainbow⟩
  have he₁ := edge_two_zero_mem_of_isRainbowSpanningStar_starCounterexample hR₁
  have he₂ := edge_two_zero_mem_of_isRainbowSpanningStar_starCounterexample hR₂
  by_contra hne
  exact Set.disjoint_left.mp (hD.pairwise_disjoint hT₁D hT₂D hne) he₁ he₂

/-- In any rainbow spanning tree decomposition `D` of `starCounterexampleGraph`, the number of
spanning stars in `D` is at most `1`. -/
theorem ncard_isSpanningStar_le_one_of_isRainbowSpanningTreeDecomp_starCounterexample
    {D : Set (Graph (Fin 4) (Fin 3 × Fin 3))}
    (hD : IsRainbowSpanningTreeDecomp starCounterexampleGraph starCounterexampleColoring D) :
    {T ∈ D | IsSpanningStar T starCounterexampleGraph}.ncard ≤ 1 := by
  have hfin : {T ∈ D | IsSpanningStar T starCounterexampleGraph}.Finite :=
    hD.finite.subset fun _ h ↦ h.1
  exact (Set.ncard_le_one hfin).mpr fun T₁ hT₁ T₂ hT₂ ↦
    subsingleton_isSpanningStar_of_isRainbowSpanningTreeDecomp_starCounterexample hD hT₁ hT₂

/-- `StarsToStars` fails on `starCounterexampleGraph`. -/
theorem not_starsToStars_starCounterexampleGraph :
    ¬ StarsToStars starCounterexampleGraph starCounterexampleColoring := by
  intro hstars
  obtain ⟨D, hD⟩ := (starsToStars_def _ _).mp hstars
  have hDT := hD.isRainbowSpanningTreeDecomp
  have hsub_eq : {T ∈ D | IsSpanningStar T starCounterexampleGraph} = D := by
    ext T
    exact ⟨fun h ↦ h.1, fun hT ↦ ⟨hT, (hD.isRainbowSpanningStar_of_mem hT).isSpanningStar⟩⟩
  have hle : D.ncard ≤ 1 := by
    rw [← hsub_eq]
    exact ncard_isSpanningStar_le_one_of_isRainbowSpanningTreeDecomp_starCounterexample hDT
  have hcard : D.ncard = 3 := by simpa using hDT.ncard_eq
  omega

/-- `TreesToTrees` holds on `starCounterexampleGraph`. -/
theorem treesToTrees_starCounterexampleGraph :
    TreesToTrees starCounterexampleGraph starCounterexampleColoring := by
  refine treesToTrees_of_centers_in_pair connected_starCounterexampleGraph (by simp)
    (u := 0) (w := 1) fun k ↦ ?_
  fin_cases k
  · exact Or.inl (isSpanningStarAt_colorClass_starCounterexampleGraph 0)
  · exact Or.inl (isSpanningStarAt_colorClass_starCounterexampleGraph 1)
  · exact Or.inr (isSpanningStarAt_colorClass_starCounterexampleGraph 2)

private lemma isRainbowSpanningTree_counterexample_tree0 :
    let F₀ : Set (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
    let T₀ := starCounterexampleGraph.restrict F₀
    T₀.IsRainbowSpanningTree starCounterexampleGraph starCounterexampleColoring ∧ ¬ IsStar T₀ := by
  intro F₀ T₀
  have hF₀ : F₀ ⊆ E(starCounterexampleGraph) := subset_univ _
  have h00 : T₀.IsLink (0, 0) 0 1 := by
    rw [show T₀ = _ from rfl, restrict_isLink]
    exact ⟨by simp [F₀], starCounterexampleGraph_isLink_iff.mpr (by decide)⟩
  have h11 : T₀.IsLink (1, 1) 0 2 := by
    rw [show T₀ = _ from rfl, restrict_isLink]
    exact ⟨by simp [F₀], starCounterexampleGraph_isLink_iff.mpr (by decide)⟩
  have h22 : T₀.IsLink (2, 2) 1 3 := by
    rw [show T₀ = _ from rfl, restrict_isLink]
    exact ⟨by simp [F₀], starCounterexampleGraph_isLink_iff.mpr (by decide)⟩
  have hconn : T₀.Connected := by
    refine connected_iff_forall_reachable.mpr ⟨⟨0, by simp [T₀]⟩, fun x y _ _ ↦ ?_⟩
    have h0 : ∀ z : Fin 4, T₀.Reachable 0 z := fun z ↦ by
      fin_cases z
      · exact Reachable.refl (by simp [T₀])
      · exact h00.reachable
      · exact h11.reachable
      · exact h00.reachable.trans h22.reachable
    exact (h0 x).symm.trans (h0 y)
  have hE : E(T₀) = F₀ := by simp [T₀, edgeSet_restrict]
  have hEcard : E(T₀).ncard = 3 := by
    rw [hE, Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
  have hfinV : Finite V(T₀) := by
    rw [show V(T₀) = Set.univ from by simp [T₀]]; infer_instance
  have hfinE : Finite E(T₀) := by rw [hE]; exact Set.Finite.to_subtype (Set.toFinite F₀)
  have htree : T₀.IsTree :=
    (@isTree_iff_connected_and_ncard_vertexSet_eq _ _ T₀ hfinV hfinE).mpr
      ⟨hconn, by rw [show V(T₀) = Set.univ from by simp [T₀], ncard_univ, Nat.card_fin, hEcard]⟩
  have hrain : T₀.IsRainbow starCounterexampleColoring := by
    dsimp only [T₀]
    rw [isRainbow_restrict_of_subset hF₀]
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) h <;> simp at h ⊢
  refine ⟨⟨(isSpanningTree_def _ _).mpr
    ⟨starCounterexampleGraph.restrict_isSpanningSubgraph _, htree⟩, hrain⟩, ?_⟩
  rw [isStar_def]
  rintro ⟨r, hr⟩
  have hr01 : r = 0 ∨ r = 1 := ((hr.inc_center h00.edge_mem).eq_or_eq_of_isLink h00)
  have hr02 : r = 0 ∨ r = 2 := ((hr.inc_center h11.edge_mem).eq_or_eq_of_isLink h11)
  have hr13 : r = 1 ∨ r = 3 := ((hr.inc_center h22.edge_mem).eq_or_eq_of_isLink h22)
  fin_cases r <;> simp at hr01 hr02 hr13

private lemma isRainbowSpanningTree_counterexample_tree1 :
    let F₁ : Set (Fin 3 × Fin 3) := {(0, 2), (1, 0), (2, 1)}
    let T₁ := starCounterexampleGraph.restrict F₁
    T₁.IsRainbowSpanningTree starCounterexampleGraph starCounterexampleColoring ∧ ¬ IsStar T₁ := by
  intro F₁ T₁
  have hF₁ : F₁ ⊆ E(starCounterexampleGraph) := subset_univ _
  have h02 : T₁.IsLink (0, 2) 0 3 := by
    rw [show T₁ = _ from rfl, restrict_isLink]
    exact ⟨by simp [F₁], starCounterexampleGraph_isLink_iff.mpr (by decide)⟩
  have h10 : T₁.IsLink (1, 0) 0 1 := by
    rw [show T₁ = _ from rfl, restrict_isLink]
    exact ⟨by simp [F₁], starCounterexampleGraph_isLink_iff.mpr (by decide)⟩
  have h21 : T₁.IsLink (2, 1) 1 2 := by
    rw [show T₁ = _ from rfl, restrict_isLink]
    exact ⟨by simp [F₁], starCounterexampleGraph_isLink_iff.mpr (by decide)⟩
  have hconn : T₁.Connected := by
    refine connected_iff_forall_reachable.mpr ⟨⟨0, by simp [T₁]⟩, fun x y _ _ ↦ ?_⟩
    have h0 : ∀ z : Fin 4, T₁.Reachable 0 z := fun z ↦ by
      fin_cases z
      · exact Reachable.refl (by simp [T₁])
      · exact h10.reachable
      · exact h10.reachable.trans h21.reachable
      · exact h02.reachable
    exact (h0 x).symm.trans (h0 y)
  have hE : E(T₁) = F₁ := by simp [T₁, edgeSet_restrict]
  have hEcard : E(T₁).ncard = 3 := by
    rw [hE, Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
  have hfinV : Finite V(T₁) := by
    rw [show V(T₁) = Set.univ from by simp [T₁]]; infer_instance
  have hfinE : Finite E(T₁) := by rw [hE]; exact Set.Finite.to_subtype (Set.toFinite F₁)
  have htree : T₁.IsTree :=
    (@isTree_iff_connected_and_ncard_vertexSet_eq _ _ T₁ hfinV hfinE).mpr
      ⟨hconn, by rw [show V(T₁) = Set.univ from by simp [T₁], ncard_univ, Nat.card_fin, hEcard]⟩
  have hrain : T₁.IsRainbow starCounterexampleColoring := by
    dsimp only [T₁]
    rw [isRainbow_restrict_of_subset hF₁]
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) h <;> simp at h ⊢
  refine ⟨⟨(isSpanningTree_def _ _).mpr
    ⟨starCounterexampleGraph.restrict_isSpanningSubgraph _, htree⟩, hrain⟩, ?_⟩
  rw [isStar_def]
  rintro ⟨r, hr⟩
  have hr03 : r = 0 ∨ r = 3 := ((hr.inc_center h02.edge_mem).eq_or_eq_of_isLink h02)
  have hr01 : r = 0 ∨ r = 1 := ((hr.inc_center h10.edge_mem).eq_or_eq_of_isLink h10)
  have hr12 : r = 1 ∨ r = 2 := ((hr.inc_center h21.edge_mem).eq_or_eq_of_isLink h21)
  fin_cases r <;> simp at hr03 hr01 hr12

private lemma isRainbowSpanningStarAt_counterexample_tree2 :
    let F₂ : Set (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}
    let T₂ := starCounterexampleGraph.restrict F₂
    IsRainbowSpanningStarAt T₂ starCounterexampleGraph starCounterexampleColoring 0 := by
  intro F₂ T₂
  have hF₂ : F₂ ⊆ E(starCounterexampleGraph) := subset_univ _
  refine (isRainbowSpanningStarAt_def _ _ _ _).mpr
    ⟨isSpanningStarAt_restrict (by simp) ?_ ?_, ?_⟩
  · rintro e (rfl | rfl | rfl)
    · exact ⟨2, by decide, starCounterexampleGraph_isLink_iff.mpr (by decide)⟩
    · exact ⟨3, by decide, starCounterexampleGraph_isLink_iff.mpr (by decide)⟩
    · exact ⟨1, by decide, starCounterexampleGraph_isLink_iff.mpr (by decide)⟩
  · intro v _ hv0
    fin_cases v
    · exact absurd rfl hv0
    · refine ⟨(2, 0), ⟨by simp [F₂], starCounterexampleGraph_isLink_iff.mpr (by decide)⟩, ?_⟩
      rintro e ⟨rfl | rfl | rfl, hl⟩
      · exact absurd (starCounterexampleGraph_isLink_iff.mp hl) (by decide)
      · exact absurd (starCounterexampleGraph_isLink_iff.mp hl) (by decide)
      · rfl
    · refine ⟨(0, 1), ⟨by simp [F₂], starCounterexampleGraph_isLink_iff.mpr (by decide)⟩, ?_⟩
      rintro e ⟨rfl | rfl | rfl, hl⟩
      · rfl
      · exact absurd (starCounterexampleGraph_isLink_iff.mp hl) (by decide)
      · exact absurd (starCounterexampleGraph_isLink_iff.mp hl) (by decide)
    · refine ⟨(1, 2), ⟨by simp [F₂], starCounterexampleGraph_isLink_iff.mpr (by decide)⟩, ?_⟩
      rintro e ⟨rfl | rfl | rfl, hl⟩
      · exact absurd (starCounterexampleGraph_isLink_iff.mp hl) (by decide)
      · rfl
      · exact absurd (starCounterexampleGraph_isLink_iff.mp hl) (by decide)
  · dsimp only [T₂]
    rw [isRainbow_restrict_of_subset hF₂]
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) h <;> simp at h ⊢

/-- Explicit witness of a rainbow spanning tree decomposition of `starCounterexampleGraph` into
three edge-disjoint rainbow spanning trees, exactly one of which is a rainbow spanning star
(centered at `0`) while the other two are non-star spanning paths. -/
theorem exists_isRainbowSpanningTreeDecomp_unique_star_starCounterexampleGraph :
    ∃ T₀ T₁ T₂ : Graph (Fin 4) (Fin 3 × Fin 3),
      IsRainbowSpanningTreeDecomp starCounterexampleGraph starCounterexampleColoring {T₀, T₁, T₂} ∧
        IsRainbowSpanningStarAt T₂ starCounterexampleGraph starCounterexampleColoring 0 ∧
        ¬ IsStar T₀ ∧ ¬ IsStar T₁ := by
  let F₀ : Set (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
  let F₁ : Set (Fin 3 × Fin 3) := {(0, 2), (1, 0), (2, 1)}
  let F₂ : Set (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}
  let T₀ := starCounterexampleGraph.restrict F₀
  let T₁ := starCounterexampleGraph.restrict F₁
  let T₂ := starCounterexampleGraph.restrict F₂
  obtain ⟨hT₀_tree, hT₀_ns⟩ := isRainbowSpanningTree_counterexample_tree0
  obtain ⟨hT₁_tree, hT₁_ns⟩ := isRainbowSpanningTree_counterexample_tree1
  have hT₂_star := isRainbowSpanningStarAt_counterexample_tree2
  have hT₂_tree : T₂.IsRainbowSpanningTree starCounterexampleGraph starCounterexampleColoring :=
    hT₂_star.isRainbowSpanningTree
  have hE₀ : E(T₀) = F₀ := by simp [T₀, edgeSet_restrict]
  have hE₁ : E(T₁) = F₁ := by simp [T₁, edgeSet_restrict]
  have hE₂ : E(T₂) = F₂ := by simp [T₂, edgeSet_restrict]
  have hd₀₁ : Disjoint E(T₀) E(T₁) := by rw [hE₀, hE₁, Set.disjoint_left]; decide
  have hd₀₂ : Disjoint E(T₀) E(T₂) := by rw [hE₀, hE₂, Set.disjoint_left]; decide
  have hd₁₂ : Disjoint E(T₁) E(T₂) := by rw [hE₁, hE₂, Set.disjoint_left]; decide
  have hne₀₁ : T₀ ≠ T₁ := fun h ↦ by
    have he : (0, 0) ∈ E(T₁) := h ▸ (by simp [hE₀, F₀])
    simp [hE₁, F₁] at he
  have hne₀₂ : T₀ ≠ T₂ := fun h ↦ by
    have he : (0, 0) ∈ E(T₂) := h ▸ (by simp [hE₀, F₀])
    simp [hE₂, F₂] at he
  have hne₁₂ : T₁ ≠ T₂ := fun h ↦ by
    have he : (0, 2) ∈ E(T₂) := h ▸ (by simp [hE₁, F₁])
    simp [hE₂, F₂] at he
  let D : Set (Graph (Fin 4) (Fin 3 × Fin 3)) := {T₀, T₁, T₂}
  have hD_card : D.encard = (Fintype.card (Fin 3) : ℕ∞) := by
    rw [Fintype.card_fin]
    have hnot : T₀ ∉ ({T₁, T₂} : Set _) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨hne₀₁, hne₀₂⟩
    rw [encard_insert_of_notMem hnot, encard_pair hne₁₂]
    norm_num
  have hD_mem :
      ∀ T ∈ D, T.IsRainbowSpanningTree starCounterexampleGraph starCounterexampleColoring :=
    fun T hT ↦ by
      rcases hT with rfl | rfl | rfl
      · exact hT₀_tree
      · exact hT₁_tree
      · exact hT₂_tree
  have hD_disj : D.Pairwise fun A B ↦ Disjoint E(A) E(B) := by
    intro A hA B hB hAB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact absurd rfl hAB
    · exact hd₀₁
    · exact hd₀₂
    · exact hd₀₁.symm
    · exact absurd rfl hAB
    · exact hd₁₂
    · exact hd₀₂.symm
    · exact hd₁₂.symm
    · exact absurd rfl hAB
  have hD_cov : (⋃ T ∈ D, E(T)) = E(starCounterexampleGraph) := by
    ext ⟨k, j⟩
    simp only [mem_iUnion, exists_prop, edgeSet_starCounterexampleGraph, mem_univ, iff_true]
    fin_cases k <;> fin_cases j
    · exact ⟨T₀, mem_insert _ _, by simp [hE₀, F₀]⟩
    · exact ⟨T₂, mem_insert_of_mem _ (mem_insert_of_mem _ rfl), by simp [hE₂, F₂]⟩
    · exact ⟨T₁, mem_insert_of_mem _ (mem_insert _ _), by simp [hE₁, F₁]⟩
    · exact ⟨T₁, mem_insert_of_mem _ (mem_insert _ _), by simp [hE₁, F₁]⟩
    · exact ⟨T₀, mem_insert _ _, by simp [hE₀, F₀]⟩
    · exact ⟨T₂, mem_insert_of_mem _ (mem_insert_of_mem _ rfl), by simp [hE₂, F₂]⟩
    · exact ⟨T₂, mem_insert_of_mem _ (mem_insert_of_mem _ rfl), by simp [hE₂, F₂]⟩
    · exact ⟨T₁, mem_insert_of_mem _ (mem_insert _ _), by simp [hE₁, F₁]⟩
    · exact ⟨T₀, mem_insert _ _, by simp [hE₀, F₀]⟩
  exact ⟨T₀, T₁, T₂,
    (isRainbowSpanningTreeDecomp_def _ _ _).mpr ⟨hD_card, hD_mem, hD_disj, hD_cov⟩,
    hT₂_star, hT₀_ns, hT₁_ns⟩

end Counterexample

/-! ### 3. The 5-Vertex Two-Center Worked Example -/

section FiveVertexExample

/-- The 5-vertex multigraph formed by four monochromatic spanning stars: colors `0` and `1`
centered at vertex `0`, and colors `2` and `3` centered at vertex `1`. -/
def twoCenterFiveGraph : Graph (Fin 5) (Fin 4 × Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    let r : Fin 5 := if e.1.1 < 2 then 0 else 1
    (x = r ∧ y = r.succAbove e.2) ∨ (x = r.succAbove e.2 ∧ y = r)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨if e.1.1 < 2 then 0 else 1,
      (if e.1.1 < 2 then (0 : Fin 5) else 1).succAbove e.2, Or.inl ⟨rfl, rfl⟩⟩,
     fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- The vertex set of `twoCenterFiveGraph` is `Set.univ : Set (Fin 5)`. -/
@[simp, grind =]
theorem vertexSet_twoCenterFiveGraph : V(twoCenterFiveGraph) = Set.univ := by
  rw [twoCenterFiveGraph]

/-- The edge set of `twoCenterFiveGraph` is `Set.univ : Set (Fin 4 × Fin 4)`. -/
@[simp, grind =]
theorem edgeSet_twoCenterFiveGraph : E(twoCenterFiveGraph) = Set.univ := by
  rw [twoCenterFiveGraph]

/-- Link characterization of `twoCenterFiveGraph`. -/
@[simp, grind =]
theorem twoCenterFiveGraph_isLink_iff {e : Fin 4 × Fin 4} {x y : Fin 5} :
    twoCenterFiveGraph.IsLink e x y ↔
      (x = (if e.1.1 < 2 then (0 : Fin 5) else 1) ∧
        y = (if e.1.1 < 2 then (0 : Fin 5) else 1).succAbove e.2) ∨
      (x = (if e.1.1 < 2 then (0 : Fin 5) else 1).succAbove e.2 ∧
        y = (if e.1.1 < 2 then (0 : Fin 5) else 1)) := by
  rw [twoCenterFiveGraph]

/-- Edge coloring of `twoCenterFiveGraph` assigning `e.1 : Fin 4` to `e : Fin 4 × Fin 4`. -/
def twoCenterFiveColoring : Fin 4 × Fin 4 → Fin 4 := Prod.fst

/-- Unfolding characterization of `twoCenterFiveColoring`. -/
theorem twoCenterFiveColoring_def :
    twoCenterFiveColoring = (Prod.fst : Fin 4 × Fin 4 → Fin 4) := by
  funext e; rw [twoCenterFiveColoring]

/-- Evaluation of `twoCenterFiveColoring`. -/
@[simp, grind =]
theorem twoCenterFiveColoring_apply (e : Fin 4 × Fin 4) :
    twoCenterFiveColoring e = e.1 := by
  rw [twoCenterFiveColoring]

/-- In `twoCenterFiveGraph`, colors `0` and `1` form spanning stars centered at `0`, while colors
`2` and `3` form spanning stars centered at `1`. -/
theorem isSpanningStarAt_colorClass_twoCenterFiveGraph (k : Fin 4) :
    IsSpanningStarAt (colorClass twoCenterFiveGraph twoCenterFiveColoring k)
      twoCenterFiveGraph (if k.1 < 2 then (0 : Fin 5) else 1) :=
  isSpanningStarAt_of_centers twoCenterFiveGraph (fun k : Fin 4 ↦ if k.1 < 2 then 0 else 1)
    vertexSet_twoCenterFiveGraph (fun _ _ _ ↦ twoCenterFiveGraph_isLink_iff) k

/-- `twoCenterFiveColoring` is a monochromatic spanning star coloring of `twoCenterFiveGraph`. -/
theorem isMonoSpanningStarColoring_twoCenterFiveGraph :
    IsMonoSpanningStarColoring twoCenterFiveGraph twoCenterFiveColoring :=
  (isMonoSpanningStarColoring_def _ _).mpr fun k ↦
    (isSpanningStarAt_colorClass_twoCenterFiveGraph k).isSpanningStar

/-- `twoCenterFiveGraph` is connected. -/
theorem connected_twoCenterFiveGraph : twoCenterFiveGraph.Connected :=
  isMonoSpanningStarColoring_twoCenterFiveGraph.isMonoSpanningTreeColoring.connected

/-- `TreesToTrees` holds on `twoCenterFiveGraph`. -/
theorem treesToTrees_twoCenterFiveGraph :
    TreesToTrees twoCenterFiveGraph twoCenterFiveColoring := by
  refine treesToTrees_of_centers_in_pair connected_twoCenterFiveGraph (by simp)
    (u := 0) (w := 1) fun k ↦ ?_
  fin_cases k
  · exact Or.inl (isSpanningStarAt_colorClass_twoCenterFiveGraph 0)
  · exact Or.inl (isSpanningStarAt_colorClass_twoCenterFiveGraph 1)
  · exact Or.inr (isSpanningStarAt_colorClass_twoCenterFiveGraph 2)
  · exact Or.inr (isSpanningStarAt_colorClass_twoCenterFiveGraph 3)

/-- Non-degeneracy witness for `treesToTrees_of_centers_in_pair`: `twoCenterFiveGraph` is
connected on `5` vertices with `4` colors, uses two distinct star centers `(0 : Fin 5) ≠ 1` twice
each, and admits a rainbow spanning tree decomposition. -/
theorem twoCenterFiveGraph_witness :
    (0 : Fin 5) ≠ 1 ∧
      twoCenterFiveGraph.Connected ∧
      IsSpanningStarAt (colorClass twoCenterFiveGraph twoCenterFiveColoring 0)
        twoCenterFiveGraph 0 ∧
      IsSpanningStarAt (colorClass twoCenterFiveGraph twoCenterFiveColoring 1)
        twoCenterFiveGraph 0 ∧
      IsSpanningStarAt (colorClass twoCenterFiveGraph twoCenterFiveColoring 2)
        twoCenterFiveGraph 1 ∧
      IsSpanningStarAt (colorClass twoCenterFiveGraph twoCenterFiveColoring 3)
        twoCenterFiveGraph 1 ∧
      TreesToTrees twoCenterFiveGraph twoCenterFiveColoring :=
  ⟨by decide, connected_twoCenterFiveGraph,
    isSpanningStarAt_colorClass_twoCenterFiveGraph 0,
    isSpanningStarAt_colorClass_twoCenterFiveGraph 1,
    isSpanningStarAt_colorClass_twoCenterFiveGraph 2,
    isSpanningStarAt_colorClass_twoCenterFiveGraph 3,
    treesToTrees_twoCenterFiveGraph⟩

end FiveVertexExample

end Papers.arxiv_2310_19242
