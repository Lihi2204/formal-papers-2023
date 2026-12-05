module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keira Behal, Tien Chih, "Fundamental Groups
   of Hamming Graphs", arXiv:2308.02938 (v1), https://arxiv.org/abs/2308.02938. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02938.FundamentalGroups

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Worked Homotopy Covering Examples and Universal / Torus Covers of $H(2, 3)$ and $H(2, 4)$

This module formalizes the six worked homotopy and covering examples across Behal–Chih
(`arXiv:2308.02938v1`):

1. **Walk prune and spider move** (`E:prune`): the $5$-vertex $4$-cycle-with-pendant
   graph `pruneExampleGraph`, explicit walks $\alpha = (a, c, b, c, e)$, $\alpha' = (a, c, e)$,
   and $\beta = (a, d, e)$, the prune move $\alpha \to \alpha'$, the spider move
   $\alpha' \to \beta$, and $\alpha \simeq_\times \beta$.
2. **Double cover of the diamond-pentagon graph** (`Example:HCover`): the $6$-vertex
   diamond-pentagon graph `diamondPentagonGraph`, its connected $12$-vertex $2$-sheeted cover
   `diamondPentagonDoubleCover` cutting the $e$–$a$ edge, and verification that the projection
   `diamondPentagonCoverProj` is a homotopy covering map (and hence a covering map).
3. **Universal homotopy cover of $H(2, 3)$** (`E: universal`): the explicit $\mathbb{Z} \times
   \mathbb{Z}$ universal homotopy cover `hammingTwoThreeUniversalGraph` of $H(2, 3)$, its homotopy
   covering projection, connectivity, walk-lifting shifts for ground walks $U_1, U_2$, closed-lift
   characterization $W \simeq_\times \mathrm{nil}$, triviality of $\Pi(U)$, and pointed isomorphism
   with `universalHomotopyCover (uniformHammingGraph 2 3) (origin 2)`.
4. **Finite torus covers of $H(2, 3)$** (`E:2 horizontal`, `E:3 horiz 2 vert`): the
   unified $(\mathbb{Z}/m\mathbb{Z}) \times (\mathbb{Z}/n\mathbb{Z})$ torus homotopy covers
   `hammingTwoThreeTorusCover m n` of $H(2, 3)$, identification of the fundamental-group image with
   $\langle U_1^m, U_2^n \rangle$, classification isomorphisms with
   `homotopyCoverQuotient (uniformHammingGraph 2 3) (origin 2) ⟨U_1^m, U_2^n⟩`, and explicit
   specializations to $U / \langle U_1^2, U_2 \rangle$, $U / \langle U_1, U_2^2 \rangle$, and
   $U / \langle U_1^3, U_2^2 \rangle$.
5. **Finite universal homotopy cover of $H(2, 4)$** (`E:UCH24`): the explicit $64$-vertex
   $(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$ universal homotopy cover
   `hammingTwoFourUniversalGraph` of $H(2, 4)$, walk-lifting behavior of $U_1, U_2$ and $U_i^2$,
   closed-lift characterization, simple connectivity, pointed isomorphism with
   `universalHomotopyCover (uniformHammingGraph 2 4) (origin 2)`, and exact cardinalities
   $\lvert \Pi(H(2, 4)) \rvert = 4$ and $\lvert V(\widetilde{H}(2, 4)) \rvert = 64$.

## Main declarations

- `Papers.arxiv_2308_02938.pruneExampleGraph`, `Papers.arxiv_2308_02938.pruneExampleAlpha`,
  `Papers.arxiv_2308_02938.pruneExampleAlpha'`, `Papers.arxiv_2308_02938.pruneExampleBeta`,
  `Papers.arxiv_2308_02938.pruneExampleAlpha_pruneStep`,
  `Papers.arxiv_2308_02938.pruneExampleAlpha'_spiderStep`,
  `Papers.arxiv_2308_02938.pruneExampleAlpha_xHomotopic_beta`: prune-and-spider example.
- `Papers.arxiv_2308_02938.diamondPentagonGraph`,
  `Papers.arxiv_2308_02938.diamondPentagonDoubleCover`,
  `Papers.arxiv_2308_02938.diamondPentagonCoverProj`,
  `Papers.arxiv_2308_02938.diamondPentagonCoverProj_isHomotopyCoveringMap`,
  `Papers.arxiv_2308_02938.diamondPentagonCoverProj_isCoveringMap`,
  `Papers.arxiv_2308_02938.diamondPentagonDoubleCover_connected`: diamond-pentagon double cover.
- `Papers.arxiv_2308_02938.hammingTwoThreeUniversalGraph`,
  `Papers.arxiv_2308_02938.hammingTwoThreeUniversalProj`,
  `Papers.arxiv_2308_02938.hammingTwoThreeUniversalProj_isHomotopyCoveringMap`,
  `Papers.arxiv_2308_02938.hammingTwoThreeUniversalGraph_connected`,
  `Papers.arxiv_2308_02938.hammingTwoThreeUniversal_lift_groundWalk0`,
  `Papers.arxiv_2308_02938.hammingTwoThreeUniversal_lift_groundWalk1`,
  `Papers.arxiv_2308_02938.hammingTwoThreeUniversal_lift_closed_iff`,
  `Papers.arxiv_2308_02938.subsingleton_timesFundamentalGroup_hammingTwoThreeUniversal`,
  `Papers.arxiv_2308_02938.hammingTwoThreeUniversalIso`: universal cover of $H(2, 3)$.
- `Papers.arxiv_2308_02938.hammingTwoThreeTorusCover`,
  `Papers.arxiv_2308_02938.hammingTwoThreeTorusProj`,
  `Papers.arxiv_2308_02938.hammingTwoThreeTorusProj_isHomotopyCoveringMap`,
  `Papers.arxiv_2308_02938.hammingTwoThreeTorusCover_connected`,
  `Papers.arxiv_2308_02938.hammingTwoThreeTorus_range_eq`,
  `Papers.arxiv_2308_02938.hammingTwoThreeTorusIso`,
  `Papers.arxiv_2308_02938.example_twoHorizontal_iso`,
  `Papers.arxiv_2308_02938.example_twoVertical_iso`,
  `Papers.arxiv_2308_02938.example_threeHorizTwoVert_iso`: finite torus covers of $H(2, 3)$.
- `Papers.arxiv_2308_02938.hammingTwoFourUniversalGraph`,
  `Papers.arxiv_2308_02938.hammingTwoFourUniversalProj`,
  `Papers.arxiv_2308_02938.hammingTwoFourUniversalProj_isHomotopyCoveringMap`,
  `Papers.arxiv_2308_02938.hammingTwoFourUniversalGraph_connected`,
  `Papers.arxiv_2308_02938.hammingTwoFourUniversal_lift_groundWalk0`,
  `Papers.arxiv_2308_02938.hammingTwoFourUniversal_lift_groundWalk1`,
  `Papers.arxiv_2308_02938.hammingTwoFourUniversal_lift_groundWalk0_sq`,
  `Papers.arxiv_2308_02938.hammingTwoFourUniversal_lift_groundWalk1_sq`,
  `Papers.arxiv_2308_02938.hammingTwoFourUniversal_lift_closed_iff`,
  `Papers.arxiv_2308_02938.subsingleton_timesFundamentalGroup_hammingTwoFourUniversal`,
  `Papers.arxiv_2308_02938.hammingTwoFourUniversalIso`,
  `Papers.arxiv_2308_02938.card_timesFundamentalGroup_hammingTwoFour`,
  `Papers.arxiv_2308_02938.card_hammingTwoFourUniversal`: universal cover of $H(2, 4)$.

## Source correspondence

Formalized from `Template.tex` (`arXiv:2308.02938v1`):
- Section 2 (`\label{E:prune}`, lines 251–328; `\label{Example:HCover}`, lines 363–430).
- Section 4 (`\label{E: universal}`, lines 1403–1633; `\label{E:2 horizontal}`, lines 1637–1793;
  `\label{E:3 horiz 2 vert}`, lines 1796–1974; `\label{E:UCH24}`, lines 1976–2081).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02938

open SimpleGraph

private theorem fin2_eq_zero_or_one (k : Fin 2) : k = 0 ∨ k = 1 := by
  rcases (by omega : k.val = 0 ∨ k.val = 1) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h
  · left; rw [← ZMod.natCast_zmod_val a, h]; rfl
  · right; rw [← ZMod.natCast_zmod_val a, h]; rfl

/-! ### 1. Walk Prune and Spider Move Example -/

section PruneExample

/-- The $5$-vertex graph with vertices `0 = a`, `1 = b`, `2 = c`, `3 = d`, `4 = e` and edges
`{a, c}`, `{c, b}`, `{c, e}`, `{e, d}`, `{d, a}` (a $4$-cycle `a-c-e-d-a` with pendant edge
`c-b`). -/
@[expose] def pruneExampleGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Adjacency characterization in `pruneExampleGraph`. -/
@[simp] theorem pruneExampleGraph_adj_iff (u v : Fin 5) :
    pruneExampleGraph.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
      (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
      (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) := by rfl

/-- Decidable adjacency on `pruneExampleGraph`. -/
instance instDecidableRelPruneExampleGraphAdj : DecidableRel pruneExampleGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (pruneExampleGraph_adj_iff u v)

/-- The walk $\alpha = (a, c, b, c, e) = (0, 2, 1, 2, 4)$ in `pruneExampleGraph`. -/
def pruneExampleAlpha : pruneExampleGraph.Walk 0 4 :=
  Walk.cons (by decide)
    (Walk.cons (by decide : pruneExampleGraph.Adj 2 1)
      (Walk.cons (by decide : pruneExampleGraph.Adj 1 2)
        (Walk.cons (by decide : pruneExampleGraph.Adj 2 4) .nil)))

/-- The pruned walk $\alpha' = (a, c, e) = (0, 2, 4)$ in `pruneExampleGraph`. -/
def pruneExampleAlpha' : pruneExampleGraph.Walk 0 4 :=
  Walk.cons (by decide : pruneExampleGraph.Adj 0 2)
    (Walk.cons (by decide : pruneExampleGraph.Adj 2 4) .nil)

/-- The spider-moved walk $\beta = (a, d, e) = (0, 3, 4)$ in `pruneExampleGraph`. -/
def pruneExampleBeta : pruneExampleGraph.Walk 0 4 :=
  Walk.cons (by decide : pruneExampleGraph.Adj 0 3)
    (Walk.cons (by decide : pruneExampleGraph.Adj 3 4) .nil)

/-- The walk $\alpha = (a, c, b, c, e)$ prunes in one step to $\alpha' = (a, c, e)$ in
`pruneExampleGraph`. -/
theorem pruneExampleAlpha_pruneStep : pruneExampleAlpha.PruneStep pruneExampleAlpha' := by
  rw [Walk.pruneStep_def]
  exact ⟨2, 1, Walk.cons (by decide) .nil, by decide, Walk.cons (by decide) .nil, rfl, rfl⟩

/-- The walk $\alpha' = (a, c, e)$ transforms via one interior spider move to
$\beta = (a, d, e)$ in `pruneExampleGraph`. -/
theorem pruneExampleAlpha'_spiderStep : pruneExampleAlpha'.SpiderStep pruneExampleBeta := by
  rw [Walk.spiderStep_def]
  exact ⟨0, 2, 3, 4, .nil, by decide, by decide, by decide, by decide, .nil, by decide, rfl, rfl⟩

/-- The walk $\alpha = (a, c, b, c, e)$ is $\times$-homotopic rel endpoints to
$\beta = (a, d, e)$ in `pruneExampleGraph`. -/
theorem pruneExampleAlpha_xHomotopic_beta : pruneExampleAlpha.XHomotopic pruneExampleBeta :=
  (Walk.XHomotopic.prune pruneExampleAlpha_pruneStep).trans
    (Walk.XHomotopic.spider pruneExampleAlpha'_spiderStep)

end PruneExample

/-! ### 2. Double Cover of the Diamond-Pentagon Graph -/

section DiamondPentagonCover

/-- The $6$-vertex diamond-pentagon base graph with vertices `0 = a`, `1 = b`, `2 = c`, `3 = d`,
`4 = e`, `5 = b'` and edges `a-b`, `b-c`, `c-d`, `d-e`, `e-a`, `a-b'`, `b'-c`. -/
@[expose] def diamondPentagonGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨
    (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
    (u = 5 ∧ v = 2) ∨ (u = 2 ∧ v = 5)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Adjacency characterization in `diamondPentagonGraph`. -/
@[simp] theorem diamondPentagonGraph_adj_iff (u v : Fin 6) :
    diamondPentagonGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨
      (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
      (u = 5 ∧ v = 2) ∨ (u = 2 ∧ v = 5) := by rfl

/-- Decidable adjacency on `diamondPentagonGraph`. -/
instance instDecidableRelDiamondPentagonGraphAdj : DecidableRel diamondPentagonGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (diamondPentagonGraph_adj_iff u v)

/-- The $12$-vertex $2$-sheeted cover $\widetilde{G}$ of `diamondPentagonGraph`, swapping sheets
across the `e-a` (`4-0`) edge and preserving sheets on all other edges (in particular preserving
both diamonds over `a-b-c-b'`). -/
def diamondPentagonDoubleCover : SimpleGraph (Fin 6 × Fin 2) where
  Adj p q :=
    diamondPentagonGraph.Adj p.1 q.1 ∧
      if (p.1 = 4 ∧ q.1 = 0) ∨ (p.1 = 0 ∧ q.1 = 4) then q.2 = p.2 + 1 else q.2 = p.2
  symm := ⟨fun p q ⟨hadj, hsheet⟩ ↦ ⟨hadj.symm, by
    have hflip : ∀ s t : Fin 2, t = s + 1 → s = t + 1 := by decide
    by_cases hcut : (p.1 = 4 ∧ q.1 = 0) ∨ (p.1 = 0 ∧ q.1 = 4)
    · have hcut' : (q.1 = 4 ∧ p.1 = 0) ∨ (q.1 = 0 ∧ p.1 = 4) :=
        hcut.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)
      simp only [hcut, hcut', ↓reduceIte] at hsheet ⊢
      exact hflip p.2 q.2 hsheet
    · have hcut' : ¬ ((q.1 = 4 ∧ p.1 = 0) ∨ (q.1 = 0 ∧ p.1 = 4)) := fun h ↦
        hcut (h.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩))
      simp only [hcut, hcut', ↓reduceIte] at hsheet ⊢
      exact hsheet.symm⟩⟩
  loopless := ⟨fun p ⟨hadj, _⟩ ↦ diamondPentagonGraph.loopless.irrefl p.1 hadj⟩

/-- Adjacency characterization in `diamondPentagonDoubleCover`. -/
@[simp] theorem diamondPentagonDoubleCover_adj_iff (x y : Fin 6) (s t : Fin 2) :
    diamondPentagonDoubleCover.Adj (x, s) (y, t) ↔
      diamondPentagonGraph.Adj x y ∧
        (if (x = 4 ∧ y = 0) ∨ (x = 0 ∧ y = 4) then t = s + 1 else t = s) := by rfl

/-- The covering projection `f : diamondPentagonDoubleCover →g diamondPentagonGraph` (`Prod.fst`).
-/
@[expose] def diamondPentagonCoverProj :
    diamondPentagonDoubleCover →g diamondPentagonGraph where
  toFun := Prod.fst
  map_rel' {p q} h := ((diamondPentagonDoubleCover_adj_iff p.1 q.1 p.2 q.2).mp h).1

/-- Evaluation of `diamondPentagonCoverProj`. -/
@[simp] theorem diamondPentagonCoverProj_apply (p : Fin 6 × Fin 2) :
    diamondPentagonCoverProj p = p.1 := by rfl

private def diamondPentagonCut (x y : Fin 6) : Fin 2 :=
  if (x = 4 ∧ y = 0) ∨ (x = 0 ∧ y = 4) then 1 else 0

private theorem diamondPentagonDoubleCover_sheet_eq {p q : Fin 6 × Fin 2}
    (h : diamondPentagonDoubleCover.Adj p q) :
    q.2 = p.2 + diamondPentagonCut p.1 q.1 := by
  have h2 := ((diamondPentagonDoubleCover_adj_iff p.1 q.1 p.2 q.2).mp h).2
  dsimp only [diamondPentagonCut]
  split_ifs with hcut <;> simp_all

/-- The $2$-sheeted projection `diamondPentagonCoverProj` is a homotopy covering map. -/
theorem diamondPentagonCoverProj_isHomotopyCoveringMap :
    diamondPentagonCoverProj.IsHomotopyCoveringMap := by
  have htwo : ∀ a b₁ b₂ c : Fin 6,
      diamondPentagonGraph.Adj a b₁ → diamondPentagonGraph.Adj b₁ c →
      diamondPentagonGraph.Adj a b₂ → diamondPentagonGraph.Adj b₂ c →
      diamondPentagonCut a b₁ + diamondPentagonCut b₁ c =
        diamondPentagonCut a b₂ + diamondPentagonCut b₂ c := by decide
  rw [Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint, Hom.isCoveringMap_iff]
  refine ⟨⟨fun u ↦ ⟨(u, 0), rfl⟩, fun p u hpu ↦ ?_⟩, fun x y₁ y₂ z₁ z₂ h₁ h₂ h₃ h₄ hfz ↦ ?_⟩
  · refine ⟨(u, p.2 + diamondPentagonCut p.1 u),
      ⟨(diamondPentagonDoubleCover_adj_iff p.1 u p.2 _).mpr ⟨hpu, ?_⟩, rfl⟩, ?_⟩
    · dsimp only [diamondPentagonCut]
      split_ifs <;> simp
    · rintro ⟨y, t⟩ ⟨hadj, hy⟩
      change y = u at hy
      subst hy
      exact Prod.ext rfl (diamondPentagonDoubleCover_sheet_eq hadj)
  · change z₁.1 = z₂.1 at hfz
    have h₁' := ((diamondPentagonDoubleCover_adj_iff x.1 y₁.1 x.2 y₁.2).mp h₁).1
    have h₂' := ((diamondPentagonDoubleCover_adj_iff y₁.1 z₁.1 y₁.2 z₁.2).mp h₂).1
    have h₃' := ((diamondPentagonDoubleCover_adj_iff x.1 y₂.1 x.2 y₂.2).mp h₃).1
    have h₄' := ((diamondPentagonDoubleCover_adj_iff y₂.1 z₂.1 y₂.2 z₂.2).mp h₄).1
    refine Prod.ext hfz ?_
    rw [diamondPentagonDoubleCover_sheet_eq h₂, diamondPentagonDoubleCover_sheet_eq h₁,
      diamondPentagonDoubleCover_sheet_eq h₄, diamondPentagonDoubleCover_sheet_eq h₃,
      ← hfz, add_assoc, add_assoc, htwo x.1 y₁.1 y₂.1 z₁.1 h₁' h₂' h₃' (hfz ▸ h₄')]

/-- The $2$-sheeted projection `diamondPentagonCoverProj` is a graph covering map. -/
theorem diamondPentagonCoverProj_isCoveringMap : diamondPentagonCoverProj.IsCoveringMap :=
  diamondPentagonCoverProj_isHomotopyCoveringMap.isCoveringMap

/-- The $12$-vertex double cover `diamondPentagonDoubleCover` is connected. -/
theorem diamondPentagonDoubleCover_connected : diamondPentagonDoubleCover.Connected := by
  have hadj : ∀ x y : Fin 6, ∀ s t : Fin 2,
      diamondPentagonGraph.Adj x y →
      (if (x = 4 ∧ y = 0) ∨ (x = 0 ∧ y = 4) then t = s + 1 else t = s) →
      diamondPentagonDoubleCover.Reachable (x, s) (y, t) :=
    fun x y s t h₁ h₂ ↦ Adj.reachable ((diamondPentagonDoubleCover_adj_iff x y s t).mpr ⟨h₁, h₂⟩)
  have h01 : diamondPentagonDoubleCover.Reachable (0, 0) (1, 0) := hadj 0 1 0 0 (by decide) rfl
  have h02 : diamondPentagonDoubleCover.Reachable (0, 0) (2, 0) :=
    h01.trans (hadj 1 2 0 0 (by decide) rfl)
  have h03 : diamondPentagonDoubleCover.Reachable (0, 0) (3, 0) :=
    h02.trans (hadj 2 3 0 0 (by decide) rfl)
  have h04 : diamondPentagonDoubleCover.Reachable (0, 0) (4, 0) :=
    h03.trans (hadj 3 4 0 0 (by decide) rfl)
  have h00' : diamondPentagonDoubleCover.Reachable (0, 0) (0, 1) :=
    h04.trans (hadj 4 0 0 1 (by decide) (by decide))
  have hreach : ∀ p : Fin 6 × Fin 2, diamondPentagonDoubleCover.Reachable (0, 0) p := by
    rintro ⟨x, s⟩
    fin_cases s <;> fin_cases x
    · exact .refl _
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact hadj 0 5 0 0 (by decide) rfl
    · exact h00'
    · exact h00'.trans (hadj 0 1 1 1 (by decide) rfl)
    · exact (h00'.trans (hadj 0 1 1 1 (by decide) rfl)).trans (hadj 1 2 1 1 (by decide) rfl)
    · exact ((h00'.trans (hadj 0 1 1 1 (by decide) rfl)).trans
        (hadj 1 2 1 1 (by decide) rfl)).trans (hadj 2 3 1 1 (by decide) rfl)
    · exact (((h00'.trans (hadj 0 1 1 1 (by decide) rfl)).trans
        (hadj 1 2 1 1 (by decide) rfl)).trans (hadj 2 3 1 1 (by decide) rfl)).trans
        (hadj 3 4 1 1 (by decide) rfl)
    · exact h00'.trans (hadj 0 5 1 1 (by decide) rfl)
  exact @Connected.mk _ _ (fun p q ↦ (hreach p).symm.trans (hreach q)) ⟨(0, 0)⟩

end DiamondPentagonCover

/-! ### 3. Universal Homotopy Cover of $H(2, 3)$ -/

section HammingTwoThreeUniversal

private theorem fin3_unique_other :
    ∀ a b c d : Fin 3, a ≠ d → b ≠ a → b ≠ d → c ≠ a → c ≠ d → b = c := by decide

private theorem k3Step_twoStep_eq (i : Fin 2) {u v₁ v₂ w : Fin 2 → Fin 3}
    (h₁ : (uniformHammingGraph 2 3).Adj u v₁) (h₂ : (uniformHammingGraph 2 3).Adj v₁ w)
    (h₃ : (uniformHammingGraph 2 3).Adj u v₂) (h₄ : (uniformHammingGraph 2 3).Adj v₂ w) :
    k3Step (u i) (v₁ i) + k3Step (v₁ i) (w i) =
      k3Step (u i) (v₂ i) + k3Step (v₂ i) (w i) := by
  by_cases huw : u = w
  · subst huw
    rw [k3Step_symm (v₁ i), k3Step_symm (v₂ i)]
    omega
  · by_cases h12 : diffCoord h₁ = diffCoord h₂
    · obtain ⟨hd3, hd4⟩ := allowedSpider_sameCoord h₁ h₂ h₃ h₄ h12 huw
      by_cases hi : diffCoord h₁ = i
      · have h1i : u i ≠ v₁ i := hi ▸ diffCoord_ne h₁
        have h2i : v₁ i ≠ w i := (h12.symm.trans hi) ▸ diffCoord_ne h₂
        have h3i : u i ≠ v₂ i := (hd3.trans hi) ▸ diffCoord_ne h₃
        have h4i : v₂ i ≠ w i := (hd4.trans hi) ▸ diffCoord_ne h₄
        have huwi : u i ≠ w i := fun heq ↦ huw (funext fun k ↦ by
          by_cases hk : k = i
          · exact hk ▸ heq
          · exact (eq_of_ne_diffCoord h₁ (hi.symm ▸ hk)).trans
              (eq_of_ne_diffCoord h₂ ((h12.symm.trans hi).symm ▸ hk)))
        rw [fin3_unique_other (u i) (v₁ i) (v₂ i) (w i) huwi h1i.symm h2i h3i.symm h4i]
      · simp [eq_of_ne_diffCoord h₁ (Ne.symm hi), eq_of_ne_diffCoord h₂ (h12.symm ▸ Ne.symm hi),
          eq_of_ne_diffCoord h₄ (hd4.symm ▸ Ne.symm hi)]
    · by_cases hv12 : v₂ = v₁
      · subst hv12; rfl
      · obtain ⟨_, hd3, hd4⟩ := allowedSpider_diffCoord h₁ h₂ h₃ h₄ h12 hv12
        by_cases hi1 : i = diffCoord h₁
        · have hi2 : i ≠ diffCoord h₂ := hi1 ▸ h12
          rw [eq_of_ne_diffCoord h₂ hi2, ← eq_of_ne_diffCoord h₃ (hd3.symm ▸ hi2),
            k3Step_self, k3Step_self]
          omega
        · by_cases hi2 : i = diffCoord h₂
          · rw [← eq_of_ne_diffCoord h₁ hi1, eq_of_ne_diffCoord h₄ (hd4.symm ▸ hi1),
              k3Step_self, k3Step_self]
            omega
          · simp [eq_of_ne_diffCoord h₁ hi1, eq_of_ne_diffCoord h₂ hi2,
              eq_of_ne_diffCoord h₄ (hd4.symm ▸ hi1)]

/-- The explicit $\mathbb{Z} \times \mathbb{Z}$-sheeted universal homotopy cover graph $U$ of
`uniformHammingGraph 2 3`, with vertices `(x, (i, j))` and sheet transitions governed by
`k3Step` in coordinates `0` and `1`. -/
def hammingTwoThreeUniversalGraph : SimpleGraph ((Fin 2 → Fin 3) × (ℤ × ℤ)) where
  Adj p q :=
    (uniformHammingGraph 2 3).Adj p.1 q.1 ∧
      q.2.1 = p.2.1 + k3Step (p.1 0) (q.1 0) ∧
      q.2.2 = p.2.2 + k3Step (p.1 1) (q.1 1)
  symm := ⟨fun p q ⟨hadj, h0, h1⟩ ↦
    ⟨hadj.symm, by rw [h0, k3Step_symm, neg_add_cancel_right],
      by rw [h1, k3Step_symm, neg_add_cancel_right]⟩⟩
  loopless := ⟨fun p ⟨hadj, _⟩ ↦ (uniformHammingGraph 2 3).loopless.irrefl p.1 hadj⟩

/-- Adjacency characterization in `hammingTwoThreeUniversalGraph`. -/
@[simp] theorem hammingTwoThreeUniversalGraph_adj_iff
    (x y : Fin 2 → Fin 3) (i j i' j' : ℤ) :
    hammingTwoThreeUniversalGraph.Adj (x, (i, j)) (y, (i', j')) ↔
      (uniformHammingGraph 2 3).Adj x y ∧
        i' = i + k3Step (x 0) (y 0) ∧ j' = j + k3Step (x 1) (y 1) := by rfl

/-- The covering projection $\rho : U \to H(2, 3)$ sending `(x, (i, j))` to `x`. -/
@[expose] def hammingTwoThreeUniversalProj :
    hammingTwoThreeUniversalGraph →g uniformHammingGraph 2 3 where
  toFun := Prod.fst
  map_rel' {p q} h :=
    ((hammingTwoThreeUniversalGraph_adj_iff p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2).mp h).1

/-- Evaluation of `hammingTwoThreeUniversalProj`. -/
@[simp] theorem hammingTwoThreeUniversalProj_apply (p : (Fin 2 → Fin 3) × (ℤ × ℤ)) :
    hammingTwoThreeUniversalProj p = p.1 := by rfl

/-- The projection `hammingTwoThreeUniversalProj` onto $H(2, 3)$ is a homotopy covering map. -/
theorem hammingTwoThreeUniversalProj_isHomotopyCoveringMap :
    hammingTwoThreeUniversalProj.IsHomotopyCoveringMap := by
  rw [Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint, Hom.isCoveringMap_iff]
  refine ⟨⟨fun x ↦ ⟨(x, (0, 0)), rfl⟩, fun p u hpu ↦ ?_⟩, fun x y₁ y₂ z₁ z₂ h₁ h₂ h₃ h₄ hfz ↦ ?_⟩
  · refine ⟨(u, (p.2.1 + k3Step (p.1 0) (u 0), p.2.2 + k3Step (p.1 1) (u 1))),
      ⟨(hammingTwoThreeUniversalGraph_adj_iff p.1 u p.2.1 p.2.2 _ _).mpr ⟨hpu, rfl, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨y, i', j'⟩ ⟨hadj, hy⟩
    change y = u at hy
    subst hy
    obtain ⟨_, hi, hj⟩ :=
      (hammingTwoThreeUniversalGraph_adj_iff p.1 y p.2.1 p.2.2 i' j').mp hadj
    exact Prod.ext rfl (Prod.ext hi hj)
  · change z₁.1 = z₂.1 at hfz
    obtain ⟨h₁a, h₁0, h₁1⟩ :=
      (hammingTwoThreeUniversalGraph_adj_iff x.1 y₁.1 x.2.1 x.2.2 y₁.2.1 y₁.2.2).mp h₁
    obtain ⟨h₂a, h₂0, h₂1⟩ :=
      (hammingTwoThreeUniversalGraph_adj_iff y₁.1 z₁.1 y₁.2.1 y₁.2.2 z₁.2.1 z₁.2.2).mp h₂
    obtain ⟨h₃a, h₃0, h₃1⟩ :=
      (hammingTwoThreeUniversalGraph_adj_iff x.1 y₂.1 x.2.1 x.2.2 y₂.2.1 y₂.2.2).mp h₃
    obtain ⟨h₄a, h₄0, h₄1⟩ :=
      (hammingTwoThreeUniversalGraph_adj_iff y₂.1 z₂.1 y₂.2.1 y₂.2.2 z₂.2.1 z₂.2.2).mp h₄
    refine Prod.ext hfz (Prod.ext ?_ ?_)
    · have hsum := k3Step_twoStep_eq 0 h₁a h₂a h₃a (hfz ▸ h₄a)
      have hz1 : z₁.2.1 = x.2.1 + k3Step (x.1 0) (y₁.1 0) + k3Step (y₁.1 0) (z₁.1 0) := by
        rw [h₂0, h₁0]
      have hz2 : z₂.2.1 = x.2.1 + k3Step (x.1 0) (y₂.1 0) + k3Step (y₂.1 0) (z₁.1 0) := by
        rw [h₄0, h₃0, hfz]
      omega
    · have hsum := k3Step_twoStep_eq 1 h₁a h₂a h₃a (hfz ▸ h₄a)
      have hz1 : z₁.2.2 = x.2.2 + k3Step (x.1 1) (y₁.1 1) + k3Step (y₁.1 1) (z₁.1 1) := by
        rw [h₂1, h₁1]
      have hz2 : z₂.2.2 = x.2.2 + k3Step (x.1 1) (y₂.1 1) + k3Step (y₂.1 1) (z₁.1 1) := by
        rw [h₄1, h₃1, hfz]
      omega

private def walkK3Weight (k : Fin 2) :
    ∀ {u v : Fin 2 → Fin 3}, (uniformHammingGraph 2 3).Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := y) _ p => k3Step (u k) (y k) + walkK3Weight k p

private def universalTwoThreeLiftWalk :
    ∀ {u v : Fin 2 → Fin 3} (i j : ℤ) (w : (uniformHammingGraph 2 3).Walk u v),
      hammingTwoThreeUniversalGraph.Walk (u, (i, j))
        (v, (i + walkK3Weight 0 w, j + walkK3Weight 1 w))
  | _, _, _, _, .nil =>
    Walk.nil.copy rfl (Prod.ext rfl (by simp [walkK3Weight]))
  | u, _, i, j, .cons (v := y) h p =>
    have hstep : hammingTwoThreeUniversalGraph.Adj (u, (i, j))
        (y, (i + k3Step (u 0) (y 0), j + k3Step (u 1) (y 1))) :=
      (hammingTwoThreeUniversalGraph_adj_iff u y i j _ _).mpr ⟨h, rfl, rfl⟩
    (Walk.cons hstep (universalTwoThreeLiftWalk _ _ p)).copy rfl
      (Prod.ext rfl (by simp [walkK3Weight, add_assoc]))

private theorem universalTwoThreeLiftWalk_support_map :
    ∀ {u v : Fin 2 → Fin 3} (i j : ℤ) (w : (uniformHammingGraph 2 3).Walk u v),
      (universalTwoThreeLiftWalk i j w).support.map hammingTwoThreeUniversalProj = w.support
  | _, _, _, _, .nil => by simp [universalTwoThreeLiftWalk, Walk.support_copy]
  | _, _, i, j, .cons _ p => by
    dsimp only [universalTwoThreeLiftWalk]
    rw [Walk.support_copy, Walk.support_cons, Walk.support_cons, List.map_cons,
      hammingTwoThreeUniversalProj_apply, universalTwoThreeLiftWalk_support_map _ _ p]

private theorem liftWalkEndpoint_hammingTwoThreeUniversal_eq {u v : Fin 2 → Fin 3} (i j : ℤ)
    (w : (uniformHammingGraph 2 3).Walk u v) :
    hammingTwoThreeUniversalProj_isHomotopyCoveringMap.isCoveringMap.liftWalkEndpoint
        (u, (i, j)) w =
      (v, (i + walkK3Weight 0 w, j + walkK3Weight 1 w)) :=
  hammingTwoThreeUniversalProj_isHomotopyCoveringMap.isCoveringMap
    |>.liftWalkEndpoint_eq_of_support_map (u, (i, j)) (universalTwoThreeLiftWalk_support_map i j w)

private def universalToStripHom (k : Fin 2) :
    hammingTwoThreeUniversalGraph →g stripCoverGraph 2 k where
  toFun p := (p.1, if k = 0 then p.2.1 else p.2.2)
  map_rel' {p q} h := by
    obtain ⟨hadj, h0, h1⟩ :=
      (hammingTwoThreeUniversalGraph_adj_iff p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2).mp h
    rw [stripCoverGraph_adj_iff]
    refine ⟨hadj, ?_⟩
    rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [h0, h1]

private theorem coordWindingHom_two_mk_eq (k : Fin 2)
    (w : (uniformHammingGraph 2 3).Walk (origin 2) (origin 2)) :
    coordWindingHom 2 k (RelHomotopyClass.mk w) =
      Multiplicative.ofAdd (walkK3Weight k w) := by
  let q : (stripCoverGraph 2 k).Walk (origin 2, 0) (origin 2, walkK3Weight k w) :=
    ((universalTwoThreeLiftWalk 0 0 w).map (universalToStripHom k)).copy
      (Prod.ext rfl (by simp [universalToStripHom]))
      (Prod.ext rfl (by rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [universalToStripHom]))
  have hsupp : q.support.map (stripCoverProj 2 k) = w.support := by
    dsimp only [q]
    rw [Walk.support_copy, Walk.support_map, List.map_map]
    have hcomp : stripCoverProj 2 k ∘ universalToStripHom k = hammingTwoThreeUniversalProj := by
      funext p; rfl
    rw [hcomp, universalTwoThreeLiftWalk_support_map]
  have hend : (stripCoverProj_isHomotopyCoveringMap 2 k).isCoveringMap.liftWalkEndpoint
      (origin 2, 0) w = (origin 2, walkK3Weight k w) :=
    (stripCoverProj_isHomotopyCoveringMap 2 k).isCoveringMap.liftWalkEndpoint_eq_of_support_map
      (origin 2, 0) hsupp
  rw [coordWindingHom_mk, hend]

private theorem walkK3Weight_groundWalk (k m : Fin 2) :
    walkK3Weight k (groundWalk (by decide : 3 ≤ 3) m) = if k = m then 1 else 0 := by
  apply Multiplicative.ofAdd.injective
  rw [← coordWindingHom_two_mk_eq, ← groundWalkClass_def]
  by_cases hkm : k = m
  · subst hkm
    simp [coordWindingHom_groundWalkClass_self]
  · rw [coordWindingHom_groundWalkClass_of_ne 2 (Ne.symm hkm)]
    simp [hkm]

/-- Lifting the horizontal ground walk $U_1$ from `(origin 2, (0, 0))` in
`hammingTwoThreeUniversalGraph` ends at `(origin 2, (1, 0))`. -/
theorem hammingTwoThreeUniversal_lift_groundWalk0 :
    hammingTwoThreeUniversalProj_isHomotopyCoveringMap.isCoveringMap.liftWalkEndpoint
      (origin 2, (0, 0)) (groundWalk (by decide : 3 ≤ 3) (0 : Fin 2)) = (origin 2, (1, 0)) := by
  rw [liftWalkEndpoint_hammingTwoThreeUniversal_eq, walkK3Weight_groundWalk,
    walkK3Weight_groundWalk]
  exact Prod.ext rfl (by decide)

/-- Lifting the vertical ground walk $U_2$ from `(origin 2, (0, 0))` in
`hammingTwoThreeUniversalGraph` ends at `(origin 2, (0, 1))`. -/
theorem hammingTwoThreeUniversal_lift_groundWalk1 :
    hammingTwoThreeUniversalProj_isHomotopyCoveringMap.isCoveringMap.liftWalkEndpoint
      (origin 2, (0, 0)) (groundWalk (by decide : 3 ≤ 3) (1 : Fin 2)) = (origin 2, (0, 1)) := by
  rw [liftWalkEndpoint_hammingTwoThreeUniversal_eq, walkK3Weight_groundWalk,
    walkK3Weight_groundWalk]
  exact Prod.ext rfl (by decide)

/-- `hammingTwoThreeUniversalGraph` is connected. -/
theorem hammingTwoThreeUniversalGraph_connected : hammingTwoThreeUniversalGraph.Connected := by
  have hstep0 : ∀ i j : ℤ,
      hammingTwoThreeUniversalGraph.Reachable (origin 2, (i, j)) (origin 2, (i + 1, j)) := by
    intro i j
    refine ⟨(universalTwoThreeLiftWalk i j (groundWalk (by decide : 3 ≤ 3) (0 : Fin 2))).copy rfl
      (Prod.ext rfl ?_)⟩
    rw [walkK3Weight_groundWalk, walkK3Weight_groundWalk]
    simp
  have hstep1 : ∀ i j : ℤ,
      hammingTwoThreeUniversalGraph.Reachable (origin 2, (i, j)) (origin 2, (i, j + 1)) := by
    intro i j
    refine ⟨(universalTwoThreeLiftWalk i j (groundWalk (by decide : 3 ≤ 3) (1 : Fin 2))).copy rfl
      (Prod.ext rfl ?_)⟩
    rw [walkK3Weight_groundWalk, walkK3Weight_groundWalk]
    simp
  have haxis0 : ∀ i : ℤ,
      hammingTwoThreeUniversalGraph.Reachable (origin 2, (0, 0)) (origin 2, (i, 0)) := by
    intro i
    induction i using Int.induction_on with
    | zero => exact .refl _
    | succ k ih => exact ih.trans (hstep0 k 0)
    | pred k ih =>
      have hb : hammingTwoThreeUniversalGraph.Reachable
          (origin 2, (-(k : ℤ), 0)) (origin 2, (-(k : ℤ) - 1, 0)) := by
        simpa [sub_add_cancel] using (hstep0 (-(k : ℤ) - 1) 0).symm
      exact ih.trans hb
  have horigin : ∀ i j : ℤ,
      hammingTwoThreeUniversalGraph.Reachable (origin 2, (0, 0)) (origin 2, (i, j)) := by
    intro i j
    induction j using Int.induction_on with
    | zero => exact haxis0 i
    | succ k ih => exact ih.trans (hstep1 i k)
    | pred k ih =>
      have hb : hammingTwoThreeUniversalGraph.Reachable
          (origin 2, (i, -(k : ℤ))) (origin 2, (i, -(k : ℤ) - 1)) := by
        simpa [sub_add_cancel] using (hstep1 i (-(k : ℤ) - 1)).symm
      exact ih.trans hb
  have hreach : ∀ p : (Fin 2 → Fin 3) × (ℤ × ℤ),
      hammingTwoThreeUniversalGraph.Reachable (origin 2, (0, 0)) p := by
    rintro ⟨x, i, j⟩
    obtain ⟨w⟩ := connected_uniformHammingGraph 2 (by decide : 0 < 3) x (origin 2)
    have hxw : hammingTwoThreeUniversalGraph.Reachable (x, (i, j))
        (origin 2, (i + walkK3Weight 0 w, j + walkK3Weight 1 w)) :=
      ⟨universalTwoThreeLiftWalk i j w⟩
    exact (horigin _ _).trans hxw.symm
  exact @Connected.mk _ _ (fun p q ↦ (hreach p).symm.trans (hreach q)) ⟨(origin 2, (0, 0))⟩

/-- A closed walk `w` at `origin 2` in $H(2, 3)$ lifts to a closed walk at `(origin 2, (0, 0))`
in `hammingTwoThreeUniversalGraph` if and only if `w` is $\times$-homotopic to the trivial walk.
-/
theorem hammingTwoThreeUniversal_lift_closed_iff
    (w : (uniformHammingGraph 2 3).Walk (origin 2) (origin 2)) :
    hammingTwoThreeUniversalProj_isHomotopyCoveringMap.isCoveringMap.liftWalkEndpoint
        (origin 2, (0, 0)) w = (origin 2, (0, 0)) ↔
      w.XHomotopic .nil := by
  rw [liftWalkEndpoint_hammingTwoThreeUniversal_eq, zero_add, zero_add, Prod.mk.injEq,
    Prod.mk.injEq, and_iff_right rfl, ← timesFundamentalGroup_mk_eq_mk_iff,
    ← relFundamentalGroup_one, ← (timesFundamentalGroupHammingThreeMulEquiv 2).injective.eq_iff,
    map_one]
  constructor
  · rintro ⟨h0, h1⟩
    funext k
    rw [timesFundamentalGroupHammingThreeMulEquiv_apply, allCoordWindingHom_apply,
      coordWindingHom_two_mk_eq]
    rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [h0, h1]
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [timesFundamentalGroupHammingThreeMulEquiv_apply, allCoordWindingHom_apply,
      coordWindingHom_two_mk_eq, Pi.one_apply, ← ofAdd_zero,
      Multiplicative.ofAdd.injective.eq_iff] at h0 h1
    exact ⟨h0, h1⟩

private theorem subsingleton_timesFundamentalGroup_of_lift_closed {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : G →g H} (hf : f.IsHomotopyCoveringMap) (x₀ : V)
    (hcl : ∀ w : H.Walk (f x₀) (f x₀),
      hf.isCoveringMap.liftWalkEndpoint x₀ w = x₀ → w.XHomotopic .nil) :
    Subsingleton (timesFundamentalGroup G x₀) := by
  have hinj := hf.mapTimesFundamentalGroup_injective x₀
  have htriv : ∀ a : timesFundamentalGroup G x₀, f.mapTimesFundamentalGroup x₀ a = 1 := fun a ↦ by
    obtain ⟨q, rfl⟩ : ∃ q : G.Walk x₀ x₀, RelHomotopyClass.mk q = a :=
      Quotient.inductionOn a fun q ↦ ⟨q, RelHomotopyClass.mk_def q⟩
    rw [Hom.mapTimesFundamentalGroup_mk, relFundamentalGroup_one,
      timesFundamentalGroup_mk_eq_mk_iff]
    exact hcl (q.map f) (hf.isCoveringMap.liftWalkEndpoint_map_self x₀ q)
  exact ⟨fun a b ↦ hinj ((htriv a).trans (htriv b).symm)⟩

/-- The $\times$-homotopy fundamental group of `hammingTwoThreeUniversalGraph` is trivial. -/
theorem subsingleton_timesFundamentalGroup_hammingTwoThreeUniversal :
    Subsingleton (timesFundamentalGroup hammingTwoThreeUniversalGraph (origin 2, (0, 0))) :=
  subsingleton_timesFundamentalGroup_of_lift_closed
    hammingTwoThreeUniversalProj_isHomotopyCoveringMap (origin 2, (0, 0))
    fun w hw ↦ (hammingTwoThreeUniversal_lift_closed_iff w).mp hw

/-- The canonical universal homotopy cover of $H(2, 3)$ is isomorphic as a graph over $H(2, 3)$
to `hammingTwoThreeUniversalGraph`. -/
noncomputable def hammingTwoThreeUniversalIso :
    universalHomotopyCover (uniformHammingGraph 2 3) (origin 2) ≃g
      hammingTwoThreeUniversalGraph :=
  universalHomotopyCoverIsoOfSimplyConnected
    hammingTwoThreeUniversalProj_isHomotopyCoveringMap
    hammingTwoThreeUniversalGraph_connected
    (origin 2) (origin 2, (0, 0)) rfl
    subsingleton_timesFundamentalGroup_hammingTwoThreeUniversal

/-- `hammingTwoThreeUniversalIso` commutes with the covering projections to $H(2, 3)$. -/
theorem hammingTwoThreeUniversalIso_proj
    (u : UniversalHomotopyCoverVert (uniformHammingGraph 2 3) (origin 2)) :
    hammingTwoThreeUniversalProj (hammingTwoThreeUniversalIso u) =
      universalHomotopyCoverProj (uniformHammingGraph 2 3) (origin 2) u :=
  universalHomotopyCoverIsoOfSimplyConnected_proj _ _ _ _ _ _ u

/-- `hammingTwoThreeUniversalIso` sends the universal cover basepoint to `(origin 2, (0, 0))`. -/
@[simp] theorem hammingTwoThreeUniversalIso_base :
    hammingTwoThreeUniversalIso
      (universalHomotopyCoverBase (uniformHammingGraph 2 3) (origin 2)) = (origin 2, (0, 0)) :=
  universalHomotopyCoverIsoOfSimplyConnected_base _ _ _ _ _ _

/-- The explicit universal cover `hammingTwoThreeUniversalGraph` has infinitely many vertices.
-/
theorem infinite_hammingTwoThreeUniversalGraph :
    Infinite ((Fin 2 → Fin 3) × (ℤ × ℤ)) :=
  Infinite.of_injective (fun n : ℤ ↦ (origin 2, (n, 0))) fun _ _ h ↦
    congrArg (fun p ↦ p.2.1) h

end HammingTwoThreeUniversal

/-! ### 4. Finite Torus Covers of $H(2, 3)$ -/

section HammingTwoThreeTorusCovers

private def homotopyCoverQuotientCongr {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {S₁ S₂ : Subgroup (timesFundamentalGroup G v₀)} (hS : S₁ = S₂) :
    homotopyCoverQuotient G v₀ S₁ ≃g homotopyCoverQuotient G v₀ S₂ :=
  hS ▸ Iso.refl

private theorem homotopyCoverQuotientCongr_proj {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {S₁ S₂ : Subgroup (timesFundamentalGroup G v₀)} (hS : S₁ = S₂)
    (q : HomotopyCoverQuotientVert G v₀ S₁) :
    homotopyCoverQuotientProj G v₀ S₂ (homotopyCoverQuotientCongr hS q) =
      homotopyCoverQuotientProj G v₀ S₁ q := by
  subst hS; rfl

private theorem homotopyCoverQuotientCongr_base {V : Type*} {G : SimpleGraph V} {v₀ : V}
    {S₁ S₂ : Subgroup (timesFundamentalGroup G v₀)} (hS : S₁ = S₂) :
    homotopyCoverQuotientCongr hS (homotopyCoverQuotientBase G v₀ S₁) =
      homotopyCoverQuotientBase G v₀ S₂ := by
  subst hS; rfl

/-- The $(\mathbb{Z}/m\mathbb{Z}) \times (\mathbb{Z}/n\mathbb{Z})$-sheeted torus homotopy cover
of `uniformHammingGraph 2 3`. -/
def hammingTwoThreeTorusCover (m n : ℕ) :
    SimpleGraph ((Fin 2 → Fin 3) × (ZMod m × ZMod n)) where
  Adj p q :=
    (uniformHammingGraph 2 3).Adj p.1 q.1 ∧
      q.2.1 = p.2.1 + (k3Step (p.1 0) (q.1 0) : ZMod m) ∧
      q.2.2 = p.2.2 + (k3Step (p.1 1) (q.1 1) : ZMod n)
  symm := ⟨fun p q ⟨hadj, h0, h1⟩ ↦
    ⟨hadj.symm, by rw [h0, k3Step_symm, Int.cast_neg, neg_add_cancel_right],
      by rw [h1, k3Step_symm, Int.cast_neg, neg_add_cancel_right]⟩⟩
  loopless := ⟨fun p ⟨hadj, _⟩ ↦ (uniformHammingGraph 2 3).loopless.irrefl p.1 hadj⟩

/-- Adjacency characterization in `hammingTwoThreeTorusCover m n`. -/
@[simp] theorem hammingTwoThreeTorusCover_adj_iff (m n : ℕ)
    (x y : Fin 2 → Fin 3) (i i' : ZMod m) (j j' : ZMod n) :
    (hammingTwoThreeTorusCover m n).Adj (x, (i, j)) (y, (i', j')) ↔
      (uniformHammingGraph 2 3).Adj x y ∧
        i' = i + (k3Step (x 0) (y 0) : ZMod m) ∧
        j' = j + (k3Step (x 1) (y 1) : ZMod n) := by rfl

/-- The covering projection `hammingTwoThreeTorusCover m n →g uniformHammingGraph 2 3`. -/
@[expose] def hammingTwoThreeTorusProj (m n : ℕ) :
    hammingTwoThreeTorusCover m n →g uniformHammingGraph 2 3 where
  toFun := Prod.fst
  map_rel' {p q} h :=
    ((hammingTwoThreeTorusCover_adj_iff m n p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2).mp h).1

/-- Evaluation of `hammingTwoThreeTorusProj m n`. -/
@[simp] theorem hammingTwoThreeTorusProj_apply (m n : ℕ)
    (p : (Fin 2 → Fin 3) × (ZMod m × ZMod n)) :
    hammingTwoThreeTorusProj m n p = p.1 := by rfl

/-- `hammingTwoThreeTorusProj m n` is a homotopy covering map for all `m, n : ℕ`. -/
theorem hammingTwoThreeTorusProj_isHomotopyCoveringMap (m n : ℕ) :
    (hammingTwoThreeTorusProj m n).IsHomotopyCoveringMap := by
  rw [Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint, Hom.isCoveringMap_iff]
  refine ⟨⟨fun x ↦ ⟨(x, (0, 0)), rfl⟩, fun p u hpu ↦ ?_⟩, fun x y₁ y₂ z₁ z₂ h₁ h₂ h₃ h₄ hfz ↦ ?_⟩
  · refine ⟨(u, (p.2.1 + (k3Step (p.1 0) (u 0) : ZMod m),
        p.2.2 + (k3Step (p.1 1) (u 1) : ZMod n))),
      ⟨(hammingTwoThreeTorusCover_adj_iff m n p.1 u p.2.1 _ p.2.2 _).mpr ⟨hpu, rfl, rfl⟩, rfl⟩,
      ?_⟩
    rintro ⟨y, i', j'⟩ ⟨hadj, hy⟩
    change y = u at hy
    subst hy
    obtain ⟨_, hi, hj⟩ :=
      (hammingTwoThreeTorusCover_adj_iff m n p.1 y p.2.1 i' p.2.2 j').mp hadj
    exact Prod.ext rfl (Prod.ext hi hj)
  · change z₁.1 = z₂.1 at hfz
    obtain ⟨h₁a, h₁0, h₁1⟩ :=
      (hammingTwoThreeTorusCover_adj_iff m n x.1 y₁.1 x.2.1 y₁.2.1 x.2.2 y₁.2.2).mp h₁
    obtain ⟨h₂a, h₂0, h₂1⟩ :=
      (hammingTwoThreeTorusCover_adj_iff m n y₁.1 z₁.1 y₁.2.1 z₁.2.1 y₁.2.2 z₁.2.2).mp h₂
    obtain ⟨h₃a, h₃0, h₃1⟩ :=
      (hammingTwoThreeTorusCover_adj_iff m n x.1 y₂.1 x.2.1 y₂.2.1 x.2.2 y₂.2.2).mp h₃
    obtain ⟨h₄a, h₄0, h₄1⟩ :=
      (hammingTwoThreeTorusCover_adj_iff m n y₂.1 z₂.1 y₂.2.1 z₂.2.1 y₂.2.2 z₂.2.2).mp h₄
    refine Prod.ext hfz (Prod.ext ?_ ?_)
    · have hsum := congrArg (Int.cast : ℤ → ZMod m) (k3Step_twoStep_eq 0 h₁a h₂a h₃a (hfz ▸ h₄a))
      simp only [Int.cast_add] at hsum
      rw [h₂0, h₁0, h₄0, h₃0, ← hfz, add_assoc, add_assoc, hsum]
    · have hsum := congrArg (Int.cast : ℤ → ZMod n) (k3Step_twoStep_eq 1 h₁a h₂a h₃a (hfz ▸ h₄a))
      simp only [Int.cast_add] at hsum
      rw [h₂1, h₁1, h₄1, h₃1, ← hfz, add_assoc, add_assoc, hsum]

private def universalToTorusHom (m n : ℕ) :
    hammingTwoThreeUniversalGraph →g hammingTwoThreeTorusCover m n where
  toFun p := (p.1, ((p.2.1 : ZMod m), (p.2.2 : ZMod n)))
  map_rel' {p q} h := by
    obtain ⟨hadj, h0, h1⟩ :=
      (hammingTwoThreeUniversalGraph_adj_iff p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2).mp h
    exact (hammingTwoThreeTorusCover_adj_iff m n p.1 q.1 _ _ _ _).mpr
      ⟨hadj, by rw [h0, Int.cast_add], by rw [h1, Int.cast_add]⟩

private theorem liftWalkEndpoint_hammingTwoThreeTorus_eq (m n : ℕ)
    {u v : Fin 2 → Fin 3} (w : (uniformHammingGraph 2 3).Walk u v) :
    (hammingTwoThreeTorusProj_isHomotopyCoveringMap m n).isCoveringMap.liftWalkEndpoint
        (u, (0, 0)) w =
      (v, ((walkK3Weight 0 w : ZMod m), (walkK3Weight 1 w : ZMod n))) := by
  let q : (hammingTwoThreeTorusCover m n).Walk (u, (0, 0))
      (v, ((walkK3Weight 0 w : ZMod m), (walkK3Weight 1 w : ZMod n))) :=
    ((universalTwoThreeLiftWalk 0 0 w).map (universalToTorusHom m n)).copy
      (Prod.ext rfl (by simp [universalToTorusHom]))
      (Prod.ext rfl (by simp [universalToTorusHom]))
  have hsupp : q.support.map (hammingTwoThreeTorusProj m n) = w.support := by
    dsimp only [q]
    rw [Walk.support_copy, Walk.support_map, List.map_map]
    have hcomp : hammingTwoThreeTorusProj m n ∘ universalToTorusHom m n =
        hammingTwoThreeUniversalProj := by funext p; rfl
    rw [hcomp, universalTwoThreeLiftWalk_support_map]
  exact (hammingTwoThreeTorusProj_isHomotopyCoveringMap m n).isCoveringMap
    |>.liftWalkEndpoint_eq_of_support_map (u, (0, 0)) hsupp

/-- `hammingTwoThreeTorusCover m n` is connected for all nonzero `m, n`. -/
theorem hammingTwoThreeTorusCover_connected (m n : ℕ) [NeZero m] [NeZero n] :
    (hammingTwoThreeTorusCover m n).Connected := by
  have hsurj : Function.Surjective (universalToTorusHom m n) := by
    rintro ⟨x, i, j⟩
    refine ⟨(x, ((i.val : ℤ), (j.val : ℤ))), Prod.ext rfl (Prod.ext ?_ ?_)⟩
    · change ((i.val : ℤ) : ZMod m) = i
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · change ((j.val : ℤ) : ZMod n) = j
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨(origin 2, (0, 0))⟩
  obtain ⟨p, rfl⟩ := hsurj a
  obtain ⟨q, rfl⟩ := hsurj b
  obtain ⟨w⟩ := hammingTwoThreeUniversalGraph_connected p q
  exact ⟨w.map (universalToTorusHom m n)⟩

/-- The image of $\Pi(\mathrm{hammingTwoThreeTorusCover}\ m\ n, (\mathbf{0}, (0, 0)))$ in
$\Pi(H(2, 3), \mathbf{0})$ equals the subgroup $\langle U_1^m, U_2^n \rangle$. -/
theorem hammingTwoThreeTorus_range_eq (m n : ℕ) :
    ((hammingTwoThreeTorusProj m n).mapTimesFundamentalGroup (origin 2, (0, 0))).range =
      Subgroup.closure
        {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 ^ m,
          groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1 ^ n} := by
  let U₀ := groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0
  let U₁ := groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1
  let S := Subgroup.closure {U₀ ^ m, U₁ ^ n}
  have hmem_range : ∀ g : timesFundamentalGroup (uniformHammingGraph 2 3) (origin 2),
      g ∈ ((hammingTwoThreeTorusProj m n).mapTimesFundamentalGroup (origin 2, (0, 0))).range ↔
        (m : ℤ) ∣ Multiplicative.toAdd (coordWindingHom 2 0 g) ∧
          (n : ℤ) ∣ Multiplicative.toAdd (coordWindingHom 2 1 g) := by
    intro g
    obtain ⟨w, rfl⟩ : ∃ w : (uniformHammingGraph 2 3).Walk (origin 2) (origin 2),
        RelHomotopyClass.mk w = g :=
      Quotient.inductionOn g fun w ↦ ⟨w, RelHomotopyClass.mk_def w⟩
    have h1 := ((hammingTwoThreeTorusProj_isHomotopyCoveringMap m n)
      |>.liftWalkEndpoint_eq_self_iff_mem_range (origin 2, (0, 0)) w).symm
    have h2 : (origin 2 (q := 3), ((walkK3Weight 0 w : ZMod m), (walkK3Weight 1 w : ZMod n))) =
        (origin 2 (q := 3), ((0 : ZMod m), (0 : ZMod n))) ↔
        (m : ℤ) ∣ Multiplicative.toAdd (coordWindingHom 2 0 (RelHomotopyClass.mk w)) ∧
          (n : ℤ) ∣ Multiplicative.toAdd (coordWindingHom 2 1 (RelHomotopyClass.mk w)) := by
      rw [Prod.mk.injEq, Prod.mk.injEq, and_iff_right rfl, coordWindingHom_two_mk_eq,
        coordWindingHom_two_mk_eq, toAdd_ofAdd, toAdd_ofAdd, ZMod.intCast_zmod_eq_zero_iff_dvd,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h1.trans ((congrArg (· = (origin 2 (q := 3), ((0 : ZMod m), (0 : ZMod n))))
      (liftWalkEndpoint_hammingTwoThreeTorus_eq m n w)).to_iff.trans h2)
  have hsub : S ≤
      ((hammingTwoThreeTorusProj m n).mapTimesFundamentalGroup (origin 2, (0, 0))).range := by
    refine (Subgroup.closure_le (K :=
      ((hammingTwoThreeTorusProj m n).mapTimesFundamentalGroup (origin 2, (0, 0))).range)).mpr ?_
    rintro g (rfl | rfl)
    · refine (hmem_range (U₀ ^ m)).mpr ?_
      dsimp only [U₀]
      rw [(coordWindingHom 2 0).map_pow, (coordWindingHom 2 1).map_pow,
        coordWindingHom_groundWalkClass_self 2 0,
        coordWindingHom_groundWalkClass_of_ne 2 (by decide : (0 : Fin 2) ≠ 1),
        one_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, toAdd_ofAdd, toAdd_one]
      exact ⟨dvd_rfl, dvd_zero _⟩
    · refine (hmem_range (U₁ ^ n)).mpr ?_
      dsimp only [U₁]
      rw [(coordWindingHom 2 0).map_pow, (coordWindingHom 2 1).map_pow,
        coordWindingHom_groundWalkClass_of_ne 2 (by decide : (1 : Fin 2) ≠ 0),
        coordWindingHom_groundWalkClass_self 2 1,
        one_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, toAdd_ofAdd, toAdd_one]
      exact ⟨dvd_zero _, dvd_rfl⟩
  refine Subgroup.ext fun (g : timesFundamentalGroup (uniformHammingGraph 2 3) (origin 2)) ↦
    ⟨fun hg ↦ ?_, fun hg ↦ hsub hg⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (hmem_range g).mp hg
  have hg_eq : g = (U₀ ^ m) ^ a * (U₁ ^ n) ^ b := by
    apply (timesFundamentalGroupHammingThreeMulEquiv 2).injective
    funext k
    rw [timesFundamentalGroupHammingThreeMulEquiv_apply,
      timesFundamentalGroupHammingThreeMulEquiv_apply,
      allCoordWindingHom_apply, allCoordWindingHom_apply,
      map_mul, map_zpow, map_zpow, map_pow, map_pow]
    rcases fin2_eq_zero_or_one k with rfl | rfl
    · dsimp only [U₀, U₁]
      rw [coordWindingHom_groundWalkClass_self 2 0,
        coordWindingHom_groundWalkClass_of_ne 2 (by decide : (1 : Fin 2) ≠ 0),
        one_pow, one_zpow, mul_one, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ← ofAdd_zsmul,
        zsmul_eq_mul, Int.cast_id, mul_comm a, ← ha, ofAdd_toAdd]
    · dsimp only [U₀, U₁]
      rw [coordWindingHom_groundWalkClass_of_ne 2 (by decide : (0 : Fin 2) ≠ 1),
        coordWindingHom_groundWalkClass_self 2 1,
        one_pow, one_zpow, one_mul, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ← ofAdd_zsmul,
        zsmul_eq_mul, Int.cast_id, mul_comm b, ← hb, ofAdd_toAdd]
  rw [hg_eq]
  exact S.mul_mem (S.zpow_mem (Subgroup.subset_closure (by simp [U₀])) a)
    (S.zpow_mem (Subgroup.subset_closure (by simp [U₁])) b)

/-- A closed walk `w` at `origin 2` in $H(2, 3)$ lifts to a closed walk at `(origin 2, (0, 0))` in
`hammingTwoThreeTorusCover m n` iff its $\times$-homotopy class belongs to
$\langle U_1^m, U_2^n \rangle$. -/
theorem hammingTwoThreeTorus_lift_closed_iff (m n : ℕ)
    (w : (uniformHammingGraph 2 3).Walk (origin 2) (origin 2)) :
    (hammingTwoThreeTorusProj_isHomotopyCoveringMap m n).isCoveringMap.liftWalkEndpoint
        (origin 2, (0, 0)) w = (origin 2, (0, 0)) ↔
      RelHomotopyClass.mk w ∈ Subgroup.closure
        {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 ^ m,
          groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1 ^ n} :=
  ((hammingTwoThreeTorusProj_isHomotopyCoveringMap m n).liftWalkEndpoint_eq_self_iff_mem_range
    (origin 2, (0, 0)) w).trans
    (by rw [← hammingTwoThreeTorus_range_eq m n]; rfl)

/-- **Classification isomorphism for $H(2, 3)$ torus covers**: the quotient homotopy cover
$U / \langle U_1^m, U_2^n \rangle$ is isomorphic over $H(2, 3)$ to
`hammingTwoThreeTorusCover m n`. -/
noncomputable def hammingTwoThreeTorusIso (m n : ℕ) [NeZero m] [NeZero n] :
    homotopyCoverQuotient (uniformHammingGraph 2 3) (origin 2)
      (Subgroup.closure
        {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 ^ m,
          groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1 ^ n}) ≃g
      hammingTwoThreeTorusCover m n :=
  (homotopyCoverQuotientCongr (hammingTwoThreeTorus_range_eq m n).symm).trans
    (homotopyCoverQuotientIsoOfConnected
      (hammingTwoThreeTorusProj_isHomotopyCoveringMap m n)
      (hammingTwoThreeTorusCover_connected m n)
      (origin 2, (0, 0)))

/-- `hammingTwoThreeTorusIso m n` commutes with the covering projections to $H(2, 3)$. -/
theorem hammingTwoThreeTorusIso_proj (m n : ℕ) [NeZero m] [NeZero n]
    (q : HomotopyCoverQuotientVert (uniformHammingGraph 2 3) (origin 2)
      (Subgroup.closure
        {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 ^ m,
          groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1 ^ n})) :
    hammingTwoThreeTorusProj m n (hammingTwoThreeTorusIso m n q) =
      homotopyCoverQuotientProj (uniformHammingGraph 2 3) (origin 2) _ q :=
  (homotopyCoverQuotientIsoOfConnected_proj
    (hammingTwoThreeTorusProj_isHomotopyCoveringMap m n)
    (hammingTwoThreeTorusCover_connected m n)
    (origin 2, (0, 0))
    (homotopyCoverQuotientCongr (hammingTwoThreeTorus_range_eq m n).symm q)).trans
    (homotopyCoverQuotientCongr_proj (hammingTwoThreeTorus_range_eq m n).symm q)

/-- `hammingTwoThreeTorusIso m n` sends the quotient basepoint to `(origin 2, (0, 0))`. -/
@[simp] theorem hammingTwoThreeTorusIso_base (m n : ℕ) [NeZero m] [NeZero n] :
    hammingTwoThreeTorusIso m n
      (homotopyCoverQuotientBase (uniformHammingGraph 2 3) (origin 2) _) = (origin 2, (0, 0)) :=
  (congrArg
    (homotopyCoverQuotientIsoOfConnected
      (hammingTwoThreeTorusProj_isHomotopyCoveringMap m n)
      (hammingTwoThreeTorusCover_connected m n)
      (origin 2, (0, 0)))
    (homotopyCoverQuotientCongr_base (hammingTwoThreeTorus_range_eq m n).symm)).trans
    (homotopyCoverQuotientIsoOfConnected_base
      (hammingTwoThreeTorusProj_isHomotopyCoveringMap m n)
      (hammingTwoThreeTorusCover_connected m n)
      (origin 2, (0, 0)))

/-- Every fiber of `hammingTwoThreeTorusProj m n` over a vertex `v` of $H(2, 3)$ has cardinality
`m * n`. -/
theorem card_hammingTwoThreeTorusCover_fiber (m n : ℕ) [NeZero m] [NeZero n]
    (v : Fin 2 → Fin 3) :
    Nat.card {p : (Fin 2 → Fin 3) × (ZMod m × ZMod n) // hammingTwoThreeTorusProj m n p = v} =
      m * n := by
  let e : {p : (Fin 2 → Fin 3) × (ZMod m × ZMod n) // hammingTwoThreeTorusProj m n p = v} ≃
      ZMod m × ZMod n :=
    { toFun := fun p ↦ p.1.2
      invFun := fun s ↦ ⟨(v, s), rfl⟩
      left_inv := fun ⟨⟨x, s⟩, hx⟩ ↦ by change x = v at hx; subst hx; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card m, ZMod.card n]

/-- `hammingTwoThreeTorusCover m n` has exact vertex cardinality `9 * (m * n)`. -/
theorem card_hammingTwoThreeTorusCover_vert (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card ((Fin 2 → Fin 3) × (ZMod m × ZMod n)) = 9 * (m * n) := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ZMod.card m, ZMod.card n]
  rfl

/-- Isomorphism between the quotient cover $U / \langle U_1^2, U_2 \rangle$ of $H(2, 3)$ and the
$2 \times 1$ horizontal torus cover `hammingTwoThreeTorusCover 2 1`. -/
noncomputable def example_twoHorizontal_iso :
    homotopyCoverQuotient (uniformHammingGraph 2 3) (origin 2)
      (Subgroup.closure
        {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 ^ 2,
          groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1}) ≃g
      hammingTwoThreeTorusCover 2 1 :=
  (homotopyCoverQuotientCongr (by simp [pow_one])).trans (hammingTwoThreeTorusIso 2 1)

/-- `example_twoHorizontal_iso` commutes with the covering projections to $H(2, 3)$. -/
theorem example_twoHorizontal_iso_proj
    (q : HomotopyCoverQuotientVert (uniformHammingGraph 2 3) (origin 2)
      (Subgroup.closure
        {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 ^ 2,
          groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1})) :
    hammingTwoThreeTorusProj 2 1 (example_twoHorizontal_iso q) =
      homotopyCoverQuotientProj (uniformHammingGraph 2 3) (origin 2) _ q := by
  have hS : Subgroup.closure
      {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 ^ 2,
        groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1} =
      Subgroup.closure
        {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 ^ 2,
          groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1 ^ 1} := by simp [pow_one]
  change hammingTwoThreeTorusProj 2 1
    (hammingTwoThreeTorusIso 2 1 (homotopyCoverQuotientCongr hS q)) = _
  rw [hammingTwoThreeTorusIso_proj]
  exact homotopyCoverQuotientCongr_proj hS q

/-- Fiber cardinality (`2`) and total vertex count (`18`) of `hammingTwoThreeTorusCover 2 1`,
together with closed lifts of $U_1^2$ and $U_2$. -/
theorem example_twoHorizontal_properties (v : Fin 2 → Fin 3) :
    Nat.card {p : (Fin 2 → Fin 3) × (ZMod 2 × ZMod 1) // hammingTwoThreeTorusProj 2 1 p = v} = 2 ∧
      Nat.card ((Fin 2 → Fin 3) × (ZMod 2 × ZMod 1)) = 18 ∧
      (hammingTwoThreeTorusProj_isHomotopyCoveringMap 2 1).isCoveringMap.liftWalkEndpoint
        (origin 2, (0, 0))
        ((groundWalk (by decide : 3 ≤ 3) (0 : Fin 2)).append
          (groundWalk (by decide : 3 ≤ 3) (0 : Fin 2))) = (origin 2, (0, 0)) ∧
      (hammingTwoThreeTorusProj_isHomotopyCoveringMap 2 1).isCoveringMap.liftWalkEndpoint
        (origin 2, (0, 0)) (groundWalk (by decide : 3 ≤ 3) (1 : Fin 2)) = (origin 2, (0, 0)) := by
  refine ⟨card_hammingTwoThreeTorusCover_fiber 2 1 v,
    card_hammingTwoThreeTorusCover_vert 2 1, ?_, ?_⟩
  · rw [hammingTwoThreeTorus_lift_closed_iff, ← relFundamentalGroup_mul_mk, ← groundWalkClass_def,
      ← sq]
    exact Subgroup.subset_closure (by simp)
  · rw [hammingTwoThreeTorus_lift_closed_iff, ← groundWalkClass_def]
    exact Subgroup.subset_closure (by simp)

/-- Isomorphism between the quotient cover $U / \langle U_1, U_2^2 \rangle$ of $H(2, 3)$ and the
$1 \times 2$ vertical torus cover `hammingTwoThreeTorusCover 1 2`. -/
noncomputable def example_twoVertical_iso :
    homotopyCoverQuotient (uniformHammingGraph 2 3) (origin 2)
      (Subgroup.closure
        {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0,
          groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1 ^ 2}) ≃g
      hammingTwoThreeTorusCover 1 2 :=
  (homotopyCoverQuotientCongr (by simp [pow_one])).trans (hammingTwoThreeTorusIso 1 2)

/-- `example_twoVertical_iso` commutes with the covering projections to $H(2, 3)$. -/
theorem example_twoVertical_iso_proj
    (q : HomotopyCoverQuotientVert (uniformHammingGraph 2 3) (origin 2)
      (Subgroup.closure
        {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0,
          groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1 ^ 2})) :
    hammingTwoThreeTorusProj 1 2 (example_twoVertical_iso q) =
      homotopyCoverQuotientProj (uniformHammingGraph 2 3) (origin 2) _ q := by
  have hS : Subgroup.closure
      {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0,
        groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1 ^ 2} =
      Subgroup.closure
        {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 ^ 1,
          groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1 ^ 2} := by simp [pow_one]
  change hammingTwoThreeTorusProj 1 2
    (hammingTwoThreeTorusIso 1 2 (homotopyCoverQuotientCongr hS q)) = _
  rw [hammingTwoThreeTorusIso_proj]
  exact homotopyCoverQuotientCongr_proj hS q

/-- Fiber cardinality (`2`) and total vertex count (`18`) of `hammingTwoThreeTorusCover 1 2`,
together with closed lifts of $U_1$ and $U_2^2$. -/
theorem example_twoVertical_properties (v : Fin 2 → Fin 3) :
    Nat.card {p : (Fin 2 → Fin 3) × (ZMod 1 × ZMod 2) // hammingTwoThreeTorusProj 1 2 p = v} = 2 ∧
      Nat.card ((Fin 2 → Fin 3) × (ZMod 1 × ZMod 2)) = 18 ∧
      (hammingTwoThreeTorusProj_isHomotopyCoveringMap 1 2).isCoveringMap.liftWalkEndpoint
        (origin 2, (0, 0)) (groundWalk (by decide : 3 ≤ 3) (0 : Fin 2)) = (origin 2, (0, 0)) ∧
      (hammingTwoThreeTorusProj_isHomotopyCoveringMap 1 2).isCoveringMap.liftWalkEndpoint
        (origin 2, (0, 0))
        ((groundWalk (by decide : 3 ≤ 3) (1 : Fin 2)).append
          (groundWalk (by decide : 3 ≤ 3) (1 : Fin 2))) = (origin 2, (0, 0)) := by
  refine ⟨card_hammingTwoThreeTorusCover_fiber 1 2 v,
    card_hammingTwoThreeTorusCover_vert 1 2, ?_, ?_⟩
  · rw [hammingTwoThreeTorus_lift_closed_iff, ← groundWalkClass_def]
    exact Subgroup.subset_closure (by simp)
  · rw [hammingTwoThreeTorus_lift_closed_iff, ← relFundamentalGroup_mul_mk, ← groundWalkClass_def,
      ← sq]
    exact Subgroup.subset_closure (by simp)

/-- Isomorphism between the quotient cover $U / \langle U_1^3, U_2^2 \rangle$ of $H(2, 3)$ and
the $3 \times 2$ torus cover `hammingTwoThreeTorusCover 3 2`. -/
noncomputable def example_threeHorizTwoVert_iso :
    homotopyCoverQuotient (uniformHammingGraph 2 3) (origin 2)
      (Subgroup.closure
        {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 ^ 3,
          groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1 ^ 2}) ≃g
      hammingTwoThreeTorusCover 3 2 :=
  hammingTwoThreeTorusIso 3 2

/-- `example_threeHorizTwoVert_iso` commutes with the covering projections to $H(2, 3)$. -/
theorem example_threeHorizTwoVert_iso_proj
    (q : HomotopyCoverQuotientVert (uniformHammingGraph 2 3) (origin 2)
      (Subgroup.closure
        {groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 ^ 3,
          groundWalkClass (d := 2) (by decide : 3 ≤ 3) 1 ^ 2})) :
    hammingTwoThreeTorusProj 3 2 (example_threeHorizTwoVert_iso q) =
      homotopyCoverQuotientProj (uniformHammingGraph 2 3) (origin 2) _ q :=
  hammingTwoThreeTorusIso_proj 3 2 q

/-- Fiber cardinality (`6`) and total vertex count (`54`) of `hammingTwoThreeTorusCover 3 2`,
together with closed lifts of $U_1^3$ and $U_2^2$. -/
theorem example_threeHorizTwoVert_properties (v : Fin 2 → Fin 3) :
    Nat.card {p : (Fin 2 → Fin 3) × (ZMod 3 × ZMod 2) // hammingTwoThreeTorusProj 3 2 p = v} = 6 ∧
      Nat.card ((Fin 2 → Fin 3) × (ZMod 3 × ZMod 2)) = 54 ∧
      (hammingTwoThreeTorusProj_isHomotopyCoveringMap 3 2).isCoveringMap.liftWalkEndpoint
        (origin 2, (0, 0))
        (((groundWalk (by decide : 3 ≤ 3) (0 : Fin 2)).append
            (groundWalk (by decide : 3 ≤ 3) (0 : Fin 2))).append
          (groundWalk (by decide : 3 ≤ 3) (0 : Fin 2))) = (origin 2, (0, 0)) ∧
      (hammingTwoThreeTorusProj_isHomotopyCoveringMap 3 2).isCoveringMap.liftWalkEndpoint
        (origin 2, (0, 0))
        ((groundWalk (by decide : 3 ≤ 3) (1 : Fin 2)).append
          (groundWalk (by decide : 3 ≤ 3) (1 : Fin 2))) = (origin 2, (0, 0)) := by
  refine ⟨card_hammingTwoThreeTorusCover_fiber 3 2 v,
    card_hammingTwoThreeTorusCover_vert 3 2, ?_, ?_⟩
  · rw [hammingTwoThreeTorus_lift_closed_iff, ← relFundamentalGroup_mul_mk,
      ← relFundamentalGroup_mul_mk, ← groundWalkClass_def]
    have hpow : groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 *
        groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 *
        groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 =
        groundWalkClass (d := 2) (by decide : 3 ≤ 3) 0 ^ 3 := by
      rw [pow_three, mul_assoc]
    rw [hpow]
    exact Subgroup.subset_closure (by simp)
  · rw [hammingTwoThreeTorus_lift_closed_iff, ← relFundamentalGroup_mul_mk, ← groundWalkClass_def,
      ← sq]
    exact Subgroup.subset_closure (by simp)

end HammingTwoThreeTorusCovers

/-! ### 5. Finite Universal Homotopy Cover of $H(2, 4)$ -/

section HammingTwoFourUniversal

private theorem zmodTwo_add_one_add_one (a : ZMod 2) : a + 1 + 1 = a := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [add_assoc, h11, add_zero]

/-- The explicit $64$-vertex $4$-sheeted universal homotopy cover of `uniformHammingGraph 2 4`,
toggling the first $\mathbb{Z}/2\mathbb{Z}$ sheet bit on first-coordinate steps and the second
$\mathbb{Z}/2\mathbb{Z}$ sheet bit on second-coordinate steps. -/
def hammingTwoFourUniversalGraph :
    SimpleGraph ((Fin 2 → Fin 4) × (ZMod 2 × ZMod 2)) where
  Adj p q :=
    (uniformHammingGraph 2 4).Adj p.1 q.1 ∧
      if p.1 0 ≠ q.1 0 then q.2.1 = p.2.1 + 1 ∧ q.2.2 = p.2.2
      else q.2.1 = p.2.1 ∧ q.2.2 = p.2.2 + 1
  symm := ⟨fun p q ⟨hadj, hstep⟩ ↦ ⟨hadj.symm, by
    by_cases h0 : p.1 0 ≠ q.1 0
    · rw [ite_eq_left h0] at hstep
      rw [ite_eq_left h0.symm]
      exact ⟨by rw [hstep.1, zmodTwo_add_one_add_one], hstep.2.symm⟩
    · have h0' : ¬ q.1 0 ≠ p.1 0 := fun h ↦ h0 h.symm
      rw [ite_eq_right h0] at hstep
      rw [ite_eq_right h0']
      exact ⟨hstep.1.symm, by rw [hstep.2, zmodTwo_add_one_add_one]⟩⟩⟩
  loopless := ⟨fun p ⟨hadj, _⟩ ↦ (uniformHammingGraph 2 4).loopless.irrefl p.1 hadj⟩

/-- Adjacency characterization in `hammingTwoFourUniversalGraph`. -/
@[simp] theorem hammingTwoFourUniversalGraph_adj_iff
    (x y : Fin 2 → Fin 4) (i j i' j' : ZMod 2) :
    hammingTwoFourUniversalGraph.Adj (x, (i, j)) (y, (i', j')) ↔
      (uniformHammingGraph 2 4).Adj x y ∧
        (if x 0 ≠ y 0 then i' = i + 1 ∧ j' = j else i' = i ∧ j' = j + 1) := by rfl

/-- The covering projection `hammingTwoFourUniversalGraph →g uniformHammingGraph 2 4` (`Prod.fst`).
-/
@[expose] def hammingTwoFourUniversalProj :
    hammingTwoFourUniversalGraph →g uniformHammingGraph 2 4 where
  toFun := Prod.fst
  map_rel' {p q} h :=
    ((hammingTwoFourUniversalGraph_adj_iff p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2).mp h).1

/-- Evaluation of `hammingTwoFourUniversalProj`. -/
@[simp] theorem hammingTwoFourUniversalProj_apply
    (p : (Fin 2 → Fin 4) × (ZMod 2 × ZMod 2)) :
    hammingTwoFourUniversalProj p = p.1 := by rfl

private theorem hammingTwoFour_step_iff {x y : Fin 2 → Fin 4}
    (h : (uniformHammingGraph 2 4).Adj x y) (i j i' j' : ZMod 2) :
    (if x 0 ≠ y 0 then i' = i + 1 ∧ j' = j else i' = i ∧ j' = j + 1) ↔
      i' = i + ((if diffCoord h = 0 then 1 else 0 : ℕ) : ZMod 2) ∧
        j' = j + ((if diffCoord h = 1 then 1 else 0 : ℕ) : ZMod 2) := by
  have hd0 : diffCoord h = 0 ↔ x 0 ≠ y 0 := diffCoord_eq_iff h 0
  by_cases h0 : x 0 ≠ y 0
  · have hd0' : diffCoord h = 0 := hd0.mpr h0
    simp [h0, hd0']
  · have hd0' : diffCoord h ≠ 0 := fun heq ↦ h0 (hd0.mp heq)
    have hd1 : diffCoord h = 1 :=
      (fin2_eq_zero_or_one (diffCoord h)).resolve_left hd0'
    simp [h0, hd1]

/-- The projection `hammingTwoFourUniversalProj` onto $H(2, 4)$ is a homotopy covering map. -/
theorem hammingTwoFourUniversalProj_isHomotopyCoveringMap :
    hammingTwoFourUniversalProj.IsHomotopyCoveringMap := by
  rw [Hom.isHomotopyCoveringMap_iff_isCoveringMap_and_endpoint, Hom.isCoveringMap_iff]
  refine ⟨⟨fun x ↦ ⟨(x, (0, 0)), rfl⟩, fun p u hpu ↦ ?_⟩, fun x y₁ y₂ z₁ z₂ h₁ h₂ h₃ h₄ hfz ↦ ?_⟩
  · refine ⟨(u, (if p.1 0 ≠ u 0 then p.2.1 + 1 else p.2.1,
        if p.1 0 ≠ u 0 then p.2.2 else p.2.2 + 1)),
      ⟨(hammingTwoFourUniversalGraph_adj_iff p.1 u p.2.1 p.2.2 _ _).mpr
        ⟨hpu, by split_ifs <;> simp⟩, rfl⟩, ?_⟩
    rintro ⟨y, i', j'⟩ ⟨hadj, hy⟩
    change y = u at hy
    subst hy
    obtain ⟨_, hstep⟩ :=
      (hammingTwoFourUniversalGraph_adj_iff p.1 y p.2.1 p.2.2 i' j').mp hadj
    split_ifs at hstep ⊢ <;> exact Prod.ext rfl (Prod.ext hstep.1 hstep.2)
  · rcases x with ⟨xv, xi, xj⟩
    rcases y₁ with ⟨y₁v, y₁i, y₁j⟩; rcases y₂ with ⟨y₂v, y₂i, y₂j⟩
    rcases z₁ with ⟨z₁v, z₁i, z₁j⟩; rcases z₂ with ⟨z₂v, z₂i, z₂j⟩
    change z₁v = z₂v at hfz
    subst hfz
    obtain ⟨h₁a, h₁s⟩ :=
      (hammingTwoFourUniversalGraph_adj_iff xv y₁v xi xj y₁i y₁j).mp h₁
    obtain ⟨h₂a, h₂s⟩ :=
      (hammingTwoFourUniversalGraph_adj_iff y₁v z₁v y₁i y₁j z₁i z₁j).mp h₂
    obtain ⟨h₃a, h₃s⟩ :=
      (hammingTwoFourUniversalGraph_adj_iff xv y₂v xi xj y₂i y₂j).mp h₃
    obtain ⟨h₄a, h₄s⟩ :=
      (hammingTwoFourUniversalGraph_adj_iff y₂v z₁v y₂i y₂j z₂i z₂j).mp h₄
    have hw : (Walk.cons h₁a (Walk.cons h₂a .nil)).XHomotopic
        (Walk.cons h₃a (Walk.cons h₄a .nil)) := by
      by_cases hy : y₁v = y₂v
      · subst hy; exact .refl _
      · exact .spider ((Walk.spiderStep_def _ _).mpr
          ⟨xv, y₁v, y₂v, z₁v, .nil, h₁a, h₂a, h₃a, h₄a, .nil, hy, rfl, rfl⟩)
    have hc0 : (coordStepCount 0 (Walk.cons h₁a (Walk.cons h₂a .nil)) : ZMod 2) =
        (coordStepCount 0 (Walk.cons h₃a (Walk.cons h₄a .nil)) : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr
        (Walk.XHomotopic.coordStepCount_mod_two_eq hw 0)
    have hc1 : (coordStepCount 1 (Walk.cons h₁a (Walk.cons h₂a .nil)) : ZMod 2) =
        (coordStepCount 1 (Walk.cons h₃a (Walk.cons h₄a .nil)) : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr
        (Walk.XHomotopic.coordStepCount_mod_two_eq hw 1)
    simp only [coordStepCount_cons, coordStepCount_nil, add_zero, Nat.cast_add] at hc0 hc1
    have hs1 := (hammingTwoFour_step_iff h₁a xi xj y₁i y₁j).mp h₁s
    have hs2 := (hammingTwoFour_step_iff h₂a y₁i y₁j z₁i z₁j).mp h₂s
    have hs3 := (hammingTwoFour_step_iff h₃a xi xj y₂i y₂j).mp h₃s
    have hs4 := (hammingTwoFour_step_iff h₄a y₂i y₂j z₂i z₂j).mp h₄s
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · rw [hs2.1, hs1.1, hs4.1, hs3.1, add_assoc, add_assoc, hc0]
    · rw [hs2.2, hs1.2, hs4.2, hs3.2, add_assoc, add_assoc, hc1]

private noncomputable def universalTwoFourLiftWalk :
    ∀ {u v : Fin 2 → Fin 4} (i j : ZMod 2) (w : (uniformHammingGraph 2 4).Walk u v),
      hammingTwoFourUniversalGraph.Walk (u, (i, j))
        (v, (i + (coordStepCount 0 w : ZMod 2), j + (coordStepCount 1 w : ZMod 2)))
  | _, _, _, _, .nil =>
    Walk.nil.copy rfl (Prod.ext rfl (by simp))
  | u, _, i, j, .cons (v := y) h p =>
    let d0 : ZMod 2 := ((if diffCoord h = 0 then 1 else 0 : ℕ) : ZMod 2)
    let d1 : ZMod 2 := ((if diffCoord h = 1 then 1 else 0 : ℕ) : ZMod 2)
    have hstep : hammingTwoFourUniversalGraph.Adj (u, (i, j)) (y, (i + d0, j + d1)) :=
      (hammingTwoFourUniversalGraph_adj_iff u y i j (i + d0) (j + d1)).mpr
        ⟨h, (hammingTwoFour_step_iff h i j (i + d0) (j + d1)).mpr ⟨rfl, rfl⟩⟩
    (Walk.cons hstep (universalTwoFourLiftWalk (i + d0) (j + d1) p)).copy rfl
      (Prod.ext rfl (by simp [d0, d1, coordStepCount_cons, Nat.cast_add, add_assoc]))

private theorem universalTwoFourLiftWalk_support_map :
    ∀ {u v : Fin 2 → Fin 4} (i j : ZMod 2) (w : (uniformHammingGraph 2 4).Walk u v),
      (universalTwoFourLiftWalk i j w).support.map hammingTwoFourUniversalProj = w.support
  | _, _, _, _, .nil => by simp [universalTwoFourLiftWalk, Walk.support_copy]
  | _, _, i, j, .cons _ p => by
    dsimp only [universalTwoFourLiftWalk]
    rw [Walk.support_copy, Walk.support_cons, Walk.support_cons, List.map_cons,
      hammingTwoFourUniversalProj_apply, universalTwoFourLiftWalk_support_map _ _ p]

private theorem liftWalkEndpoint_hammingTwoFourUniversal_eq {u v : Fin 2 → Fin 4} (i j : ZMod 2)
    (w : (uniformHammingGraph 2 4).Walk u v) :
    hammingTwoFourUniversalProj_isHomotopyCoveringMap.isCoveringMap.liftWalkEndpoint
        (u, (i, j)) w =
      (v, (i + (coordStepCount 0 w : ZMod 2), j + (coordStepCount 1 w : ZMod 2))) :=
  hammingTwoFourUniversalProj_isHomotopyCoveringMap.isCoveringMap
    |>.liftWalkEndpoint_eq_of_support_map (u, (i, j)) (universalTwoFourLiftWalk_support_map i j w)

/-- Lifting the first-coordinate ground walk $U_1$ from `(origin 2, (0, 0))` in
`hammingTwoFourUniversalGraph` ends at `(origin 2, (1, 0))`. -/
theorem hammingTwoFourUniversal_lift_groundWalk0 :
    hammingTwoFourUniversalProj_isHomotopyCoveringMap.isCoveringMap.liftWalkEndpoint
      (origin 2, (0, 0)) (groundWalk (by decide : 3 ≤ 4) (0 : Fin 2)) = (origin 2, (1, 0)) := by
  rw [liftWalkEndpoint_hammingTwoFourUniversal_eq,
    coordStepCount_groundWalk_self (by decide : 3 ≤ 4) 0,
    coordStepCount_groundWalk_of_ne (by decide : 3 ≤ 4) (by decide : (1 : Fin 2) ≠ 0)]
  exact Prod.ext rfl (by decide)

/-- Lifting the second-coordinate ground walk $U_2$ from `(origin 2, (0, 0))` in
`hammingTwoFourUniversalGraph` ends at `(origin 2, (0, 1))`. -/
theorem hammingTwoFourUniversal_lift_groundWalk1 :
    hammingTwoFourUniversalProj_isHomotopyCoveringMap.isCoveringMap.liftWalkEndpoint
      (origin 2, (0, 0)) (groundWalk (by decide : 3 ≤ 4) (1 : Fin 2)) = (origin 2, (0, 1)) := by
  rw [liftWalkEndpoint_hammingTwoFourUniversal_eq,
    coordStepCount_groundWalk_of_ne (by decide : 3 ≤ 4) (by decide : (0 : Fin 2) ≠ 1),
    coordStepCount_groundWalk_self (by decide : 3 ≤ 4) 1]
  exact Prod.ext rfl (by decide)

/-- Lifting $U_1 * U_1$ from `(origin 2, (0, 0))` in `hammingTwoFourUniversalGraph` ends at
`(origin 2, (0, 0))`. -/
theorem hammingTwoFourUniversal_lift_groundWalk0_sq :
    hammingTwoFourUniversalProj_isHomotopyCoveringMap.isCoveringMap.liftWalkEndpoint
      (origin 2, (0, 0))
      ((groundWalk (by decide : 3 ≤ 4) (0 : Fin 2)).append
        (groundWalk (by decide : 3 ≤ 4) (0 : Fin 2))) = (origin 2, (0, 0)) := by
  rw [liftWalkEndpoint_hammingTwoFourUniversal_eq, coordStepCount_append, coordStepCount_append,
    coordStepCount_groundWalk_self (by decide : 3 ≤ 4) 0,
    coordStepCount_groundWalk_of_ne (by decide : 3 ≤ 4) (by decide : (1 : Fin 2) ≠ 0)]
  exact Prod.ext rfl (by decide)

/-- Lifting $U_2 * U_2$ from `(origin 2, (0, 0))` in `hammingTwoFourUniversalGraph` ends at
`(origin 2, (0, 0))`. -/
theorem hammingTwoFourUniversal_lift_groundWalk1_sq :
    hammingTwoFourUniversalProj_isHomotopyCoveringMap.isCoveringMap.liftWalkEndpoint
      (origin 2, (0, 0))
      ((groundWalk (by decide : 3 ≤ 4) (1 : Fin 2)).append
        (groundWalk (by decide : 3 ≤ 4) (1 : Fin 2))) = (origin 2, (0, 0)) := by
  rw [liftWalkEndpoint_hammingTwoFourUniversal_eq, coordStepCount_append, coordStepCount_append,
    coordStepCount_groundWalk_of_ne (by decide : 3 ≤ 4) (by decide : (0 : Fin 2) ≠ 1),
    coordStepCount_groundWalk_self (by decide : 3 ≤ 4) 1]
  exact Prod.ext rfl (by decide)

/-- `hammingTwoFourUniversalGraph` is connected. -/
theorem hammingTwoFourUniversalGraph_connected : hammingTwoFourUniversalGraph.Connected := by
  have hstep0 : ∀ i j : ZMod 2,
      hammingTwoFourUniversalGraph.Reachable (origin 2, (i, j)) (origin 2, (i + 1, j)) := by
    intro i j
    refine ⟨(universalTwoFourLiftWalk i j (groundWalk (by decide : 3 ≤ 4) (0 : Fin 2))).copy rfl
      (Prod.ext rfl ?_)⟩
    rw [coordStepCount_groundWalk_self (by decide : 3 ≤ 4) 0,
      coordStepCount_groundWalk_of_ne (by decide : 3 ≤ 4) (by decide : (1 : Fin 2) ≠ 0)]
    have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
    rw [h3, Nat.cast_zero, add_zero]
  have hstep1 : ∀ i j : ZMod 2,
      hammingTwoFourUniversalGraph.Reachable (origin 2, (i, j)) (origin 2, (i, j + 1)) := by
    intro i j
    refine ⟨(universalTwoFourLiftWalk i j (groundWalk (by decide : 3 ≤ 4) (1 : Fin 2))).copy rfl
      (Prod.ext rfl ?_)⟩
    rw [coordStepCount_groundWalk_of_ne (by decide : 3 ≤ 4) (by decide : (0 : Fin 2) ≠ 1),
      coordStepCount_groundWalk_self (by decide : 3 ≤ 4) 1]
    have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
    rw [Nat.cast_zero, add_zero, h3]
  have horigin : ∀ i j : ZMod 2,
      hammingTwoFourUniversalGraph.Reachable (origin 2, (0, 0)) (origin 2, (i, j)) := by
    intro i j
    rcases zmodTwo_eq_zero_or_one i with rfl | rfl <;>
      rcases zmodTwo_eq_zero_or_one j with rfl | rfl
    · exact .refl _
    · simpa using hstep1 0 0
    · simpa using hstep0 0 0
    · simpa using (hstep0 0 0).trans (hstep1 (0 + 1) 0)
  have hreach : ∀ p : (Fin 2 → Fin 4) × (ZMod 2 × ZMod 2),
      hammingTwoFourUniversalGraph.Reachable (origin 2, (0, 0)) p := by
    rintro ⟨x, i, j⟩
    obtain ⟨w⟩ := connected_uniformHammingGraph 2 (by decide : 0 < 4) x (origin 2)
    have hxw : hammingTwoFourUniversalGraph.Reachable (x, (i, j))
        (origin 2, (i + (coordStepCount 0 w : ZMod 2), j + (coordStepCount 1 w : ZMod 2))) :=
      ⟨universalTwoFourLiftWalk i j w⟩
    exact (horigin _ _).trans hxw.symm
  exact @Connected.mk _ _ (fun p q ↦ (hreach p).symm.trans (hreach q)) ⟨(origin 2, (0, 0))⟩

/-- A closed walk `w` at `origin 2` in $H(2, 4)$ lifts to a closed walk at `(origin 2, (0, 0))` in
`hammingTwoFourUniversalGraph` if and only if `w` is $\times$-homotopic to `.nil`. -/
theorem hammingTwoFourUniversal_lift_closed_iff
    (w : (uniformHammingGraph 2 4).Walk (origin 2) (origin 2)) :
    hammingTwoFourUniversalProj_isHomotopyCoveringMap.isCoveringMap.liftWalkEndpoint
        (origin 2, (0, 0)) w = (origin 2, (0, 0)) ↔
      w.XHomotopic .nil := by
  rw [liftWalkEndpoint_hammingTwoFourUniversal_eq, zero_add, zero_add, Prod.mk.injEq,
    Prod.mk.injEq, and_iff_right rfl, ← timesFundamentalGroup_mk_eq_mk_iff,
    ← relFundamentalGroup_one,
    ← (timesFundamentalGroupHammingGeFourMulEquiv 2 4 (by decide)).injective.eq_iff, map_one]
  constructor
  · rintro ⟨h0, h1⟩
    funext k
    rw [timesFundamentalGroupHammingGeFourMulEquiv_apply, allCoordParityHom_mk]
    rcases fin2_eq_zero_or_one k with rfl | rfl <;> simp [h0, h1]
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [timesFundamentalGroupHammingGeFourMulEquiv_apply, allCoordParityHom_mk,
      Pi.one_apply, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff] at h0 h1
    exact ⟨h0, h1⟩

/-- The $\times$-homotopy fundamental group of `hammingTwoFourUniversalGraph` is trivial. -/
theorem subsingleton_timesFundamentalGroup_hammingTwoFourUniversal :
    Subsingleton (timesFundamentalGroup hammingTwoFourUniversalGraph (origin 2, (0, 0))) :=
  subsingleton_timesFundamentalGroup_of_lift_closed
    hammingTwoFourUniversalProj_isHomotopyCoveringMap (origin 2, (0, 0))
    fun w hw ↦ (hammingTwoFourUniversal_lift_closed_iff w).mp hw

/-- The canonical universal homotopy cover of $H(2, 4)$ is isomorphic over $H(2, 4)$ to
`hammingTwoFourUniversalGraph`. -/
noncomputable def hammingTwoFourUniversalIso :
    universalHomotopyCover (uniformHammingGraph 2 4) (origin 2) ≃g
      hammingTwoFourUniversalGraph :=
  universalHomotopyCoverIsoOfSimplyConnected
    hammingTwoFourUniversalProj_isHomotopyCoveringMap
    hammingTwoFourUniversalGraph_connected
    (origin 2) (origin 2, (0, 0)) rfl
    subsingleton_timesFundamentalGroup_hammingTwoFourUniversal

/-- `hammingTwoFourUniversalIso` commutes with the covering projections to $H(2, 4)$. -/
theorem hammingTwoFourUniversalIso_proj
    (u : UniversalHomotopyCoverVert (uniformHammingGraph 2 4) (origin 2)) :
    hammingTwoFourUniversalProj (hammingTwoFourUniversalIso u) =
      universalHomotopyCoverProj (uniformHammingGraph 2 4) (origin 2) u :=
  universalHomotopyCoverIsoOfSimplyConnected_proj _ _ _ _ _ _ u

/-- `hammingTwoFourUniversalIso` sends the universal cover basepoint to `(origin 2, (0, 0))`. -/
@[simp] theorem hammingTwoFourUniversalIso_base :
    hammingTwoFourUniversalIso
      (universalHomotopyCoverBase (uniformHammingGraph 2 4) (origin 2)) = (origin 2, (0, 0)) :=
  universalHomotopyCoverIsoOfSimplyConnected_base _ _ _ _ _ _

/-- The fundamental group $\Pi(H(2, 4), \mathbf{0})$ has cardinality `4`. -/
theorem card_timesFundamentalGroup_hammingTwoFour :
    Nat.card (timesFundamentalGroup (uniformHammingGraph 2 4) (origin 2)) = 4 := by
  let e := (timesFundamentalGroupHammingGeFourMulEquiv 2 4 (by decide)).toEquiv.trans
    (Equiv.piCongrRight fun _ ↦ Multiplicative.toAdd)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
  rfl

/-- The universal homotopy cover of $H(2, 4)$ has exact vertex cardinality `64`. -/
theorem card_hammingTwoFourUniversal :
    Nat.card (UniversalHomotopyCoverVert (uniformHammingGraph 2 4) (origin 2)) = 64 := by
  rw [card_universalHomotopyCover_hammingGeFour 2 4 (by decide)]
  rfl

end HammingTwoFourUniversal

end Papers.arxiv_2308_02938
