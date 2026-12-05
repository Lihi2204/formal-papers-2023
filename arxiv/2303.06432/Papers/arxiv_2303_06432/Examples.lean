module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devsi Bantva, P L Vihol, "Some techniques
   to find large lower bound trees for the radio number", arXiv:2303.06432,
   https://arxiv.org/abs/2303.06432. Original paper copyright (c) 2023 Devsi Bantva, P L Vihol,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06432.ExamplesBase
public import Papers.arxiv_2303_06432.StarTreeTheorem
public import Papers.arxiv_2303_06432.DoubleStarTheorem
import Mathlib.Tactic.Ring

/-!
# Worked Examples (`T`, `T_{S₃}`, `T_{D₂}` from `arXiv:2303.06432`, Section 3)

Continuation of `Papers.arxiv_2303_06432.ExamplesBase` verifying the asymmetric base tree
`T` and its star and double-star attachments `T_{S₃}` and `T_{D₂}` from Section 3 Example and
`Fig1.pdf` of Bantva and Vihol, *Some techniques to find large lower bound trees for the radio
number* (`arXiv:2303.06432`):

4. **`T` (`fig1T`)**: asymmetric multi-wedge of `P₃`, `P₃`, `P₂` (`diam = 4`, `W = {none}`,
   `totalCentroidDist = 7`, `rn = 12`, labels `0; 5, 10; 8, 3; 12`).
5. **`T_{S₃}` (`fig1TS3`)**: `starTree 3 fig1T none` via Algorithm 2 (`diam = 6`, `rn = 49`).
6. **`T_{D₂}` (`fig1TD2`)**: `doubleStarTree 2 fig1T none` via Algorithm 3
   (`diam = 7`, `rn = 71`).

## Source correspondence

- `NCETDM_Paper_DM-275.tex`, Section 3 Example and `Fig1.pdf`.
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06432

open SimpleGraph

/-! ### 5. `T` (`fig1T`) -/

section Fig1T

/-- Branch vertex types for `fig1T`: `Fin 3`, `Fin 3`, `Fin 2`. -/
@[expose] def Fig1TV : Fin 3 → Type
  | ⟨0, _⟩ => Fin 3
  | ⟨1, _⟩ => Fin 3
  | ⟨2, _⟩ => Fin 2

/-- `Fintype` instance for `Fig1TV`. -/
instance instFintypeFig1TV (i : Fin 3) : Fintype (Fig1TV i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin 2))

/-- `DecidableEq` instance for `Fig1TV`. -/
instance instDecidableEqFig1TV (i : Fin 3) : DecidableEq (Fig1TV i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq (Fin 2))

/-- Branch graphs for `fig1T`: `P₃`, `P₃`, and `P₂`. -/
@[expose] def fig1TGraph : ∀ i : Fin 3, SimpleGraph (Fig1TV i)
  | ⟨0, _⟩ => pathGraph 3
  | ⟨1, _⟩ => pathGraph 3
  | ⟨2, _⟩ => pathGraph 2

/-- Root vertices for `fig1T`: vertex `0` in each path branch. -/
@[expose] def fig1TRoot : ∀ i : Fin 3, Fig1TV i
  | ⟨0, _⟩ => (0 : Fin 3)
  | ⟨1, _⟩ => (0 : Fin 3)
  | ⟨2, _⟩ => (0 : Fin 2)

/-- Vertex type of the asymmetric 6-vertex tree `T` from `Fig1.pdf`. -/
abbrev Fig1TVert : Type := PointedWedgeVertex fig1TRoot

/-- The asymmetric 6-vertex tree `T` from `Fig1.pdf`. -/
abbrev fig1T : SimpleGraph Fig1TVert := multiWedge fig1TGraph fig1TRoot

private def fig1TVVal : ∀ {i : Fin 3}, Fig1TV i → ℕ
  | ⟨0, _⟩, x => x.1
  | ⟨1, _⟩, x => x.1
  | ⟨2, _⟩, x => x.1

private theorem fig1TVVal_le : ∀ {i : Fin 3} (x : Fig1TV i), fig1TVVal x ≤ 2
  | ⟨0, _⟩, x => by have := x.isLt; simp [fig1TVVal]; omega
  | ⟨1, _⟩, x => by have := x.isLt; simp [fig1TVVal]; omega
  | ⟨2, _⟩, x => by have := x.isLt; simp [fig1TVVal]; omega

private theorem fig1TGraph_dist_eq (i : Fin 3) (u v : Fig1TV i) :
    (fig1TGraph i).dist u v = Int.natAbs ((fig1TVVal u : ℤ) - (fig1TVVal v : ℤ)) := by
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> first | exact pathGraph_dist_eq _ u v | omega

private theorem fig1TGraph_dist_root (i : Fin 3) (u : Fig1TV i) :
    (fig1TGraph i).dist u (fig1TRoot i) = fig1TVVal u := by
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · rw [fig1TGraph_dist_eq]; simp [fig1TRoot, fig1TVVal]
  · rw [fig1TGraph_dist_eq]; simp [fig1TRoot, fig1TVVal]
  · rw [fig1TGraph_dist_eq]; simp [fig1TRoot, fig1TVVal]
  · omega

/-- Vertex count of `fig1T` is `6`. -/
theorem fig1T_card : Fintype.card Fig1TVert = 6 := by
  rw [card_pointedWedgeVertex, Fin.sum_univ_three]; rfl

/-- `fig1T` is a tree. -/
theorem fig1T_isTree : fig1T.IsTree :=
  SimpleGraph.multiWedge_isTree_iff.mpr fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | _ | _ <;> first | exact isTree_pathGraph.mpr (by decide) | omega

private theorem fig1T_dist_none_some
    (p : Σ i : Fin 3, {v : Fig1TV i // v ≠ fig1TRoot i}) :
    fig1T.dist none (some p) = fig1TVVal p.2.val := by
  rcases p with ⟨i, u⟩
  have hc : (fig1TGraph i).Connected := by
    rcases i with ⟨_ | _ | _ | _, hi⟩ <;>
      first | exact connected_pathGraph.mpr (by decide) | omega
  rw [SimpleGraph.dist_comm, ← multiWedgeVertexMap_of_ne _ i u.2,
    multiWedge_dist_map_root (T := fig1TGraph) hc, fig1TGraph_dist_root]

private theorem fig1T_dist_some_none
    (p : Σ i : Fin 3, {v : Fig1TV i // v ≠ fig1TRoot i}) :
    fig1T.dist (some p) none = fig1TVVal p.2.val := by
  rw [SimpleGraph.dist_comm]; exact fig1T_dist_none_some p

private theorem fig1T_dist_some_some
    (p q : Σ i : Fin 3, {v : Fig1TV i // v ≠ fig1TRoot i}) :
    fig1T.dist (some p) (some q) =
      if p.1 = q.1 then Int.natAbs ((fig1TVVal p.2.val : ℤ) - (fig1TVVal q.2.val : ℤ))
      else fig1TVVal p.2.val + fig1TVVal q.2.val := by
  have hc : ∀ i : Fin 3, (fig1TGraph i).Connected := fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | _ | _ <;> first | exact connected_pathGraph.mpr (by decide) | omega
  rw [← multiWedgeVertexMap_of_ne _ p.1 p.2.2, ← multiWedgeVertexMap_of_ne _ q.1 q.2.2]
  by_cases hpq : p.1 = q.1
  · rcases p with ⟨i, u⟩; rcases q with ⟨j, v⟩; dsimp only at hpq; subst hpq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      multiWedge_dist_map_same (T := fig1TGraph) (hc i), fig1TGraph_dist_eq]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
      multiWedge_dist_map_diff (T := fig1TGraph) (hc p.1) (hc q.1) hpq,
      fig1TGraph_dist_root, fig1TGraph_dist_root]

private def fig1TDist : Fig1TVert → Fig1TVert → ℕ
  | none, none => 0
  | none, some q => fig1TVVal q.2.val
  | some p, none => fig1TVVal p.2.val
  | some p, some q =>
    if p.1 = q.1 then Int.natAbs ((fig1TVVal p.2.val : ℤ) - (fig1TVVal q.2.val : ℤ))
    else fig1TVVal p.2.val + fig1TVVal q.2.val

private theorem fig1T_dist_eq (x y : Fig1TVert) : fig1T.dist x y = fig1TDist x y := by
  rcases x with _ | p <;> rcases y with _ | q
  · simp [fig1TDist]
  · rw [fig1T_dist_none_some]; rfl
  · rw [fig1T_dist_some_none]; rfl
  · rw [fig1T_dist_some_some]; rfl

/-- Diameter of `fig1T` is `4`. -/
theorem fig1T_diam : fig1T.diam = 4 := by
  have hed := SimpleGraph.connected_iff_ediam_ne_top.mp fig1T_isTree.connected
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := fig1T.exists_dist_eq_diam
    rw [← huv, fig1T_dist_eq]
    rcases u with _ | p <;> rcases v with _ | q <;> dsimp [fig1TDist]
    · omega
    · have := fig1TVVal_le q.2.val; omega
    · have := fig1TVVal_le p.2.val; omega
    · have := fig1TVVal_le p.2.val; have := fig1TVVal_le q.2.val; split_ifs <;> omega
  · let u : Fig1TVert := some ⟨0, ⟨(2 : Fin 3), (by decide : (2 : Fin 3) ≠ 0)⟩⟩
    let v : Fig1TVert := some ⟨1, ⟨(2 : Fin 3), (by decide : (2 : Fin 3) ≠ 0)⟩⟩
    have hle := fig1T.dist_le_diam hed (u := u) (v := v)
    rw [fig1T_dist_eq] at hle; exact hle

private def fig1OrderTFin : Fin 6 ≃ Fig1TVert where
  toFun i := match i.1 with
    | 0 => none
    | 1 => some ⟨1, ⟨(2 : Fin 3), (by decide : (2 : Fin 3) ≠ 0)⟩⟩
    | 2 => some ⟨0, ⟨(1 : Fin 3), (by decide : (1 : Fin 3) ≠ 0)⟩⟩
    | 3 => some ⟨1, ⟨(1 : Fin 3), (by decide : (1 : Fin 3) ≠ 0)⟩⟩
    | 4 => some ⟨0, ⟨(2 : Fin 3), (by decide : (2 : Fin 3) ≠ 0)⟩⟩
    | _ => some ⟨2, ⟨(1 : Fin 2), (by decide : (1 : Fin 2) ≠ 0)⟩⟩
  invFun
    | none => 0
    | some ⟨⟨0, _⟩, ⟨⟨1, _⟩, _⟩⟩ => 2
    | some ⟨⟨0, _⟩, ⟨⟨2, _⟩, _⟩⟩ => 4
    | some ⟨⟨1, _⟩, ⟨⟨1, _⟩, _⟩⟩ => 3
    | some ⟨⟨1, _⟩, ⟨⟨2, _⟩, _⟩⟩ => 1
    | some ⟨⟨2, _⟩, ⟨⟨1, _⟩, _⟩⟩ => 5
    | _ => 0
  left_inv i := by rcases i with ⟨_ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
  right_inv x := by
    rcases x with _ | ⟨⟨_ | _ | _ | _, hi⟩, ⟨v, hne⟩⟩
    · rfl
    · rcases v with ⟨_ | _ | _ | _, hv⟩ <;>
        first | rfl | exact absurd (Fin.ext rfl) hne | omega
    · rcases v with ⟨_ | _ | _ | _, hv⟩ <;>
        first | rfl | exact absurd (Fin.ext rfl) hne | omega
    · rcases v with ⟨_ | _ | _, hv⟩ <;>
        first | rfl | exact absurd (Fin.ext rfl) hne | omega
    · omega

/-- Lower-bound vertex ordering of `fig1T` realizing `(0, 3, 5, 8, 10, 12)`. -/
noncomputable def fig1OrderT : Fin (Fintype.card Fig1TVert) ≃ Fig1TVert :=
  (finCongr fig1T_card).trans fig1OrderTFin

private theorem fig1OrderT_zero :
    fig1OrderT ⟨0, Fintype.card_pos_iff.mpr ⟨(none : Fig1TVert)⟩⟩ = none := rfl

private theorem fig1T_distWeight_lt (x : Fig1TVert) (hx : x ≠ none) :
    fig1T.distWeight none < fig1T.distWeight x := by
  have hwt : ∀ y : Fig1TVert, fig1T.distWeight y =
      ∑ k : Fin 6, fig1TDist y (fig1OrderTFin k) := fun y ↦ by
    rw [SimpleGraph.distWeight_def, ← Equiv.sum_comp fig1OrderTFin]; simp_rw [fig1T_dist_eq]
  rw [hwt none, hwt x]
  let i := fig1OrderTFin.symm x
  have hi0 : i ≠ 0 := fun h ↦ hx (by
    calc x = fig1OrderTFin i := (fig1OrderTFin.apply_symm_apply x).symm
      _ = fig1OrderTFin 0 := congrArg fig1OrderTFin h
      _ = none := rfl)
  rw [show x = fig1OrderTFin i from (fig1OrderTFin.apply_symm_apply x).symm]
  have hdec : ∀ j : Fin 6, j ≠ 0 →
      (∑ k : Fin 6, fig1TDist none (fig1OrderTFin k)) <
        ∑ k : Fin 6, fig1TDist (fig1OrderTFin j) (fig1OrderTFin k) := by decide
  exact hdec i hi0

/-- Unique weight center of `fig1T` is `{none}`. -/
theorem fig1T_weightCenterSet : fig1T.weightCenterSet = {none} :=
  weightCenterSet_eq_singleton_none fig1T_distWeight_lt

/-- Total centroid distance of `fig1T` is `7`. -/
theorem fig1T_totalCentroidDist : fig1T.totalCentroidDist = 7 := by
  rw [totalCentroidDist_eq_of_singleton_none fig1T_weightCenterSet,
    SimpleGraph.distWeight_def, ← Equiv.sum_comp fig1OrderTFin]
  simp_rw [fig1T_dist_eq]
  decide

private theorem fig1T_centroidDist_eq (x : Fig1TVert) :
    fig1T.centroidDist x = match x with | none => 0 | some p => fig1TVVal p.2.val := by
  rw [centroidDist_eq_dist_of_weightCenterSet_eq_singleton fig1T_weightCenterSet, fig1T_dist_eq]
  cases x <;> rfl

private def fig1TLevelSeq : ℕ → ℕ
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 0

private def fig1TLevelPref : ℕ → ℕ
  | 0 => 0
  | n + 1 => fig1TLevelPref n + (fig1TLevelSeq n + fig1TLevelSeq (n + 1))

private def fig1TValSeq : ℕ → ℕ
  | 0 => 0
  | t + 1 => fig1TValSeq t + 5 - (fig1TLevelSeq t + fig1TLevelSeq (t + 1))

private theorem fig1T_centroidDist_order_fin (t : ℕ) (ht : t < 6) :
    fig1T.centroidDist (fig1OrderTFin ⟨t, ht⟩) = fig1TLevelSeq t := by
  rw [fig1T_centroidDist_eq]
  rcases t with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega

/-- `fig1OrderT` satisfies `IsLowerBoundOrder` for `fig1T`. -/
theorem fig1OrderT_isLowerBoundOrder : IsLowerBoundOrder fig1T fig1OrderT := by
  refine isLowerBoundOrder_of_singleton_none fig1T_card (by decide) fig1T_weightCenterSet
    fig1OrderTFin rfl
    (by
      change fig1T.Adj none (some ⟨2, ⟨(1 : Fin 2), (by decide : (1 : Fin 2) ≠ 0)⟩⟩)
      rw [SimpleGraph.multiWedge_adj_none_some]
      change (pathGraph 2).Adj 0 1
      rw [pathGraph_adj]; exact Or.inl rfl)
    fig1TLevelSeq fig1TLevelPref fig1T_centroidDist_order_fin rfl (fun _ ↦ rfl)
    (fun a b hab ↦ ?_)
  rw [fig1T_diam, fig1T_dist_eq]
  have hdec : ∀ a b : Fin 6, a < b →
      (fig1TLevelPref b.1 - fig1TLevelPref a.1) + (4 + 1) ≤
        fig1TDist (fig1OrderTFin a) (fig1OrderTFin b) + (b.1 - a.1) * (4 + 1) := by decide
  exact hdec a b hab

/-- `fig1T` is a lower-bound tree (`T ∈ 𝒯_{lb}`). -/
theorem fig1T_isLowerBoundTree : IsLowerBoundTree fig1T :=
  (isLowerBoundTree_def _).mpr
    ⟨fig1T_isTree,
      (IsTree.isRadioLabeling_of_lowerBoundOrder fig1T_isTree fig1OrderT_isLowerBoundOrder).2.2⟩

/-- Radio number of `fig1T` is `12`. -/
theorem fig1T_radioNumber : fig1T.radioNumber fig1T.diam = 12 := by
  rw [((isLowerBoundTree_def _).mp fig1T_isLowerBoundTree).2, treeRadioLowerBound_def,
    fig1T_card, fig1T_diam,
    centerParity_eq_one_of_weightCenterSet_eq_singleton fig1T_weightCenterSet,
    fig1T_totalCentroidDist]

/-- Optimal radio labeling of `fig1T` shown in `Fig1.pdf`:
center `0`, branch `0`: `5, 10`, branch `1`: `8, 3`, branch `2`: `12`. -/
def fig1LabelT : Fig1TVert → ℕ
  | none => 0
  | some ⟨⟨0, _⟩, ⟨⟨1, _⟩, _⟩⟩ => 5
  | some ⟨⟨0, _⟩, ⟨⟨2, _⟩, _⟩⟩ => 10
  | some ⟨⟨1, _⟩, ⟨⟨1, _⟩, _⟩⟩ => 8
  | some ⟨⟨1, _⟩, ⟨⟨2, _⟩, _⟩⟩ => 3
  | some ⟨⟨2, _⟩, ⟨⟨1, _⟩, _⟩⟩ => 12
  | _ => 0

/-- `fig1LabelT` coincides with `labelingOfOrder fig1T fig1OrderT`. -/
theorem fig1LabelT_eq_labelingOfOrder (x : Fig1TVert) :
    fig1LabelT x = labelingOfOrder fig1T fig1OrderT x := by
  rw [labelingOfOrder_eq_rec (U := fig1OrderT) fig1T_card 5
    (by rw [fig1T_diam, centerParity_eq_one_of_weightCenterSet_eq_singleton
      fig1T_weightCenterSet])
    fig1TLevelSeq (fun t ht ↦ fig1T_centroidDist_order_fin t (by rw [← fig1T_card]; exact ht))
    fig1TValSeq rfl (fun _ ↦ rfl) x]
  have heq : ∀ i : Fin 6, fig1LabelT (fig1OrderTFin i) = fig1TValSeq i.1 := by decide
  conv_lhs =>
    rw [show x = fig1OrderT (fig1OrderT.symm x) from (fig1OrderT.apply_symm_apply x).symm]
  exact heq (finCongr fig1T_card (fig1OrderT.symm x))

/-- `fig1LabelT` is an optimal radio labeling of `fig1T`. -/
theorem fig1LabelT_optimal : IsOptimalRadioLabeling fig1T fig1LabelT :=
  isOptimalRadioLabeling_of_eq_labelingOfOrder fig1T_isTree
    fig1OrderT_isLowerBoundOrder fig1LabelT_eq_labelingOfOrder

end Fig1T

/-! ### 6. `T_{S₃}` (`fig1TS3`) -/

section Fig1TS3

/-- The star-attachment tree `T_{S₃} = starTree 3 fig1T none` from `Fig1.pdf`. -/
abbrev fig1TS3 :
    SimpleGraph (LeafAttachVert (starGraph (none : Option (Fin 3))) (none : Fig1TVert)) :=
  starTree 3 fig1T none

/-- `fig1TS3` is a lower-bound tree (`T_{S₃} ∈ 𝒯_{lb}`). -/
theorem fig1TS3_isLowerBoundTree : IsLowerBoundTree fig1TS3 :=
  starTree_isLowerBoundTree (k := 3) (by omega) fig1T_isLowerBoundTree fig1T_weightCenterSet

/-- `fig1TS3` is a tree. -/
theorem fig1TS3_isTree : fig1TS3.IsTree :=
  ((isLowerBoundTree_def _).mp fig1TS3_isLowerBoundTree).1

/-- Unique weight center of `fig1TS3` is `{.inl none}`. -/
theorem fig1TS3_weightCenterSet : fig1TS3.weightCenterSet = {.inl none} :=
  weightCenterSet_starTree (k := 3) (by omega) fig1T_isTree none

private theorem fig1T_dist_root_le (x : Fig1TVert) : fig1T.dist x none ≤ 2 := by
  rw [fig1T_dist_eq]; cases x with
  | none => simp [fig1TDist]
  | some p => exact fig1TVVal_le p.2.val

/-- Diameter of `fig1TS3` is `6`. -/
theorem fig1TS3_diam : fig1TS3.diam = 6 := by
  have : Nonempty (LeafAttachVert (starGraph (none : Option (Fin 3))) (none : Fig1TVert)) :=
    ⟨.inl none⟩
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := fig1TS3.exists_dist_eq_diam
    rw [← huv]
    have hstar : ∀ a b : Option (Fin 3), (starGraph (none : Option (Fin 3))).dist a b ≤ 2 := by
      intro a b; rw [show starGraph (none : Option (Fin 3)) = fig1T1 from rfl]
      rcases a with _ | s₁ <;> rcases b with _ | s₂
      · simp
      · rw [dist_eq_one_iff_adj.mpr (starGraph_center_adj (by simp))]; omega
      · rw [dist_eq_one_iff_adj.mpr (starGraph_center_adj' (by simp))]; omega
      · by_cases hs : s₁ = s₂
        · subst hs; simp
        · rw [starGraph_dist_some_ne hs]
    have hembed : ∀ (l₁ l₂ : (starGraph (none : Option (Fin 3))).leafSet) (x y : Fig1TVert),
        fig1TS3.dist (leafAttachEmbed l₁ x) (leafAttachEmbed l₂ y) ≤ 6 := by
      intro l₁ l₂ x y
      by_cases hl : l₁ = l₂
      · subst hl; rw [leafAttach_dist_same (connected_starGraph none) fig1T_isTree.connected]
        have := fig1T.dist_le_diam
          (SimpleGraph.connected_iff_ediam_ne_top.mp fig1T_isTree.connected) (u := x) (v := y)
        rw [fig1T_diam] at this; omega
      · rw [leafAttach_dist_diff (connected_starGraph none) fig1T_isTree.connected hl]
        have := hstar l₁.1 l₂.1; have := fig1T_dist_root_le x; have := fig1T_dist_root_le y
        omega
    have hbase : ∀ (a : Option (Fin 3)) (l : (starGraph (none : Option (Fin 3))).leafSet)
        (y : Fig1TVert), fig1TS3.dist (.inl a) (leafAttachEmbed l y) ≤ 4 := fun a l y ↦ by
      rw [leafAttach_dist_base_copy (connected_starGraph none) fig1T_isTree.connected]
      have := hstar a l.1; have := fig1T_dist_root_le y; omega
    rcases u with x₁ | ⟨l₁, x₁⟩ <;> rcases v with x₂ | ⟨l₂, x₂⟩
    · rw [leafAttach_dist_base (connected_starGraph none) fig1T_isTree.connected]
      exact (hstar x₁ x₂).trans (by omega)
    · rw [← leafAttachEmbed_of_ne l₂ x₂.2]; exact (hbase x₁ l₂ x₂.1).trans (by omega)
    · rw [SimpleGraph.dist_comm, ← leafAttachEmbed_of_ne l₁ x₁.2]
      exact (hbase x₂ l₁ x₁.1).trans (by omega)
    · rw [← leafAttachEmbed_of_ne l₁ x₁.2, ← leafAttachEmbed_of_ne l₂ x₂.2]
      exact hembed l₁ l₂ x₁.1 x₂.1
  · have := diam_add_two_le_starTree (k := 3) (by omega) fig1T_isTree (none : Fig1TVert)
    rw [fig1T_diam] at this; exact this

/-- Radio number of `fig1TS3` is `49`. -/
theorem fig1TS3_radioNumber : fig1TS3.radioNumber fig1TS3.diam = 49 := by
  rw [radioNumber_starTree (k := 3) (by omega) fig1T_isLowerBoundTree fig1T_weightCenterSet,
    fig1T_radioNumber, fig1T_card, fig1TS3_diam, fig1T_diam]

/-- Algorithm 2 lower-bound vertex ordering of `fig1TS3`. -/
noncomputable def fig1OrderTS3 :
    Fin (Fintype.card (LeafAttachVert (starGraph (none : Option (Fin 3))) (none : Fig1TVert))) ≃
      LeafAttachVert (starGraph (none : Option (Fin 3))) (none : Fig1TVert) :=
  starTreeOrder (k := 3) (by omega) (none : Fig1TVert) fig1OrderT fig1OrderT_zero

/-- `fig1OrderTS3` satisfies `IsLowerBoundOrder` for `fig1TS3`. -/
theorem fig1OrderTS3_isLowerBoundOrder : IsLowerBoundOrder fig1TS3 fig1OrderTS3 :=
  starTreeOrder_isLowerBoundOrder (k := 3) (by omega) fig1T_isTree
    fig1T_weightCenterSet fig1OrderT_isLowerBoundOrder

/-- Optimal radio labeling of `fig1TS3` shown in `Fig1.pdf`. -/
def fig1LabelTS3 :
    LeafAttachVert (starGraph (none : Option (Fin 3))) (none : Fig1TVert) → ℕ
  | .inl none => 0
  | .inl (some s) => 39 + 5 * s.1
  | .inr (⟨some s, _⟩, ⟨some ⟨⟨0, _⟩, ⟨⟨1, _⟩, _⟩⟩, _⟩) => 8 + 3 * s.1
  | .inr (⟨some s, _⟩, ⟨some ⟨⟨0, _⟩, ⟨⟨2, _⟩, _⟩⟩, _⟩) => 25 + s.1
  | .inr (⟨some s, _⟩, ⟨some ⟨⟨1, _⟩, ⟨⟨1, _⟩, _⟩⟩, _⟩) => 17 + 3 * s.1
  | .inr (⟨some s, _⟩, ⟨some ⟨⟨1, _⟩, ⟨⟨2, _⟩, _⟩⟩, _⟩) => 4 + s.1
  | .inr (⟨some s, _⟩, ⟨some ⟨⟨2, _⟩, ⟨⟨1, _⟩, _⟩⟩, _⟩) => 29 + 3 * s.1
  | _ => 0

private theorem fig1TS3_card :
    Fintype.card (LeafAttachVert (starGraph (none : Option (Fin 3))) (none : Fig1TVert)) =
      19 := by
  rw [card_starTree (k := 3) (by omega), fig1T_card]

private def fig1TS3LevelSeq : ℕ → ℕ
  | 0 => 0
  | t + 1 => fig1TLevelSeq ((t / 3 + 1) % 6) + 1

private def fig1TS3ValSeq : ℕ → ℕ
  | 0 => 0
  | t + 1 => fig1TS3ValSeq t + 7 - (fig1TS3LevelSeq t + fig1TS3LevelSeq (t + 1))

private def fig1TS3Base : Fin 6 → ℕ
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 8 | ⟨2, _⟩ => 17 | ⟨3, _⟩ => 25 | ⟨4, _⟩ => 29 | ⟨5, _⟩ => 39

private def fig1TS3Slope : Fin 6 → ℕ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 5

private theorem fig1TS3_step_spec (p : ℕ) (hp : p < 6) (s : Fin 3)
    (ht : p * 3 + s.1 + 1 <
      Fintype.card (LeafAttachVert (starGraph (none : Option (Fin 3))) (none : Fig1TVert))) :
    fig1TS3.centroidDist (fig1OrderTS3 ⟨p * 3 + s.1 + 1, ht⟩) =
        fig1TS3LevelSeq (p * 3 + s.1 + 1) ∧
      fig1LabelTS3 (fig1OrderTS3 ⟨p * 3 + s.1 + 1, ht⟩) =
        fig1TS3ValSeq (p * 3 + s.1 + 1) := by
  have hpV : p < Fintype.card Fig1TVert := by rw [fig1T_card]; exact hp
  have hstep := starTreeOrder_apply_step (k := 3) (by omega) (none : Fig1TVert) fig1OrderT
    fig1OrderT_zero ⟨p, hpV⟩ s ht
  have hidx_eq : (⟨p * 3 + s.1 + 1, ht⟩ : Fin _) =
      ⟨(⟨p, hpV⟩ : Fin (Fintype.card Fig1TVert)).1 * 3 + s.1 + 1, ht⟩ := rfl
  rw [fig1OrderTS3, hidx_eq, hstep, centroidDist_starTree_embed (k := 3) (by omega)
    fig1T_isTree fig1T_weightCenterSet]
  have hval_dec : ∀ q : Fin 6, ∀ r : Fin 3,
      fig1TS3ValSeq (q.1 * 3 + r.1 + 1) = fig1TS3Base q + fig1TS3Slope q * r.1 := by decide
  have hlev_dec : ∀ q : Fin 6, ∀ r : Fin 3,
      fig1TLevelSeq ((q.1 + 1) % 6) + 1 = fig1TS3LevelSeq (q.1 * 3 + r.1 + 1) := by decide
  have hL := hlev_dec ⟨p, hp⟩ s
  have hV := hval_dec ⟨p, hp⟩ s
  dsimp only at hL hV
  rcases p with _ | _ | _ | _ | _ | _ | _
  · rw [dite_eq_left (by dsimp; rw [fig1T_card]; omega)]
    change fig1T.centroidDist (fig1OrderTFin 1) + 1 = _ ∧
      fig1LabelTS3 (leafAttachEmbed ⟨some s, starGraph_isLeaf_some 3 s⟩ (fig1OrderTFin 1)) = _
    rw [fig1T_centroidDist_eq, leafAttachEmbed_of_ne _ (by simp [fig1OrderTFin])]
    refine ⟨by rw [← hL]; rfl, ?_⟩
    change 4 + s.1 = _; rw [hV]; dsimp [fig1TS3Base, fig1TS3Slope]; omega
  · rw [dite_eq_left (by dsimp; rw [fig1T_card]; omega)]
    change fig1T.centroidDist (fig1OrderTFin 2) + 1 = _ ∧
      fig1LabelTS3 (leafAttachEmbed ⟨some s, starGraph_isLeaf_some 3 s⟩ (fig1OrderTFin 2)) = _
    rw [fig1T_centroidDist_eq, leafAttachEmbed_of_ne _ (by simp [fig1OrderTFin])]
    refine ⟨by rw [← hL]; rfl, ?_⟩
    change 8 + 3 * s.1 = _; rw [hV]; dsimp [fig1TS3Base, fig1TS3Slope]
  · rw [dite_eq_left (by dsimp; rw [fig1T_card]; omega)]
    change fig1T.centroidDist (fig1OrderTFin 3) + 1 = _ ∧
      fig1LabelTS3 (leafAttachEmbed ⟨some s, starGraph_isLeaf_some 3 s⟩ (fig1OrderTFin 3)) = _
    rw [fig1T_centroidDist_eq, leafAttachEmbed_of_ne _ (by simp [fig1OrderTFin])]
    refine ⟨by rw [← hL]; rfl, ?_⟩
    change 17 + 3 * s.1 = _; rw [hV]; dsimp [fig1TS3Base, fig1TS3Slope]
  · rw [dite_eq_left (by dsimp; rw [fig1T_card]; omega)]
    change fig1T.centroidDist (fig1OrderTFin 4) + 1 = _ ∧
      fig1LabelTS3 (leafAttachEmbed ⟨some s, starGraph_isLeaf_some 3 s⟩ (fig1OrderTFin 4)) = _
    rw [fig1T_centroidDist_eq, leafAttachEmbed_of_ne _ (by simp [fig1OrderTFin])]
    refine ⟨by rw [← hL]; rfl, ?_⟩
    change 25 + s.1 = _; rw [hV]; dsimp [fig1TS3Base, fig1TS3Slope]; omega
  · rw [dite_eq_left (by dsimp; rw [fig1T_card]; omega)]
    change fig1T.centroidDist (fig1OrderTFin 5) + 1 = _ ∧
      fig1LabelTS3 (leafAttachEmbed ⟨some s, starGraph_isLeaf_some 3 s⟩ (fig1OrderTFin 5)) = _
    rw [fig1T_centroidDist_eq, leafAttachEmbed_of_ne _ (by simp [fig1OrderTFin])]
    refine ⟨by rw [← hL]; rfl, ?_⟩
    change 29 + 3 * s.1 = _; rw [hV]; dsimp [fig1TS3Base, fig1TS3Slope]
  · rw [dite_eq_right (by dsimp; rw [fig1T_card]; omega), leafAttachEmbed_root,
      fig1T_centroidDist_eq]
    exact ⟨by simpa [fig1TLevelSeq] using hL,
      by dsimp [fig1LabelTS3]; rw [hV]; dsimp [fig1TS3Base, fig1TS3Slope]⟩
  · omega

private theorem fig1TS3_order_spec (t : ℕ)
    (ht : t < Fintype.card (LeafAttachVert (starGraph (none : Option (Fin 3)))
      (none : Fig1TVert))) :
    fig1TS3.centroidDist (fig1OrderTS3 ⟨t, ht⟩) = fig1TS3LevelSeq t ∧
      fig1LabelTS3 (fig1OrderTS3 ⟨t, ht⟩) = fig1TS3ValSeq t := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [fig1OrderTS3, starTreeOrder_zero,
      centroidDist_starTree_root (k := 3) (by omega) fig1T_isTree]
    exact ⟨rfl, rfl⟩
  · have ht19 : t < 19 := by rw [← fig1TS3_card]; exact ht
    let p : ℕ := (t - 1) / 3
    let s : Fin 3 := ⟨(t - 1) % 3, by omega⟩
    have hp : p < 6 := by dsimp [p]; omega
    have hts : t = p * 3 + s.1 + 1 := by dsimp [p, s]; omega
    have ht' : p * 3 + s.1 + 1 < Fintype.card
        (LeafAttachVert (starGraph (none : Option (Fin 3))) (none : Fig1TVert)) := by
      rw [← hts]; exact ht
    have hfin : (⟨t, ht⟩ : Fin _) = ⟨p * 3 + s.1 + 1, ht'⟩ := Fin.ext hts
    obtain ⟨h1, h2⟩ := fig1TS3_step_spec p hp s ht'
    rw [hfin]
    exact ⟨h1.trans (congrArg fig1TS3LevelSeq hts.symm),
      h2.trans (congrArg fig1TS3ValSeq hts.symm)⟩

/-- `fig1LabelTS3` coincides with `labelingOfOrder fig1TS3 fig1OrderTS3`. -/
theorem fig1LabelTS3_eq_labelingOfOrder
    (x : LeafAttachVert (starGraph (none : Option (Fin 3))) (none : Fig1TVert)) :
    fig1LabelTS3 x = labelingOfOrder fig1TS3 fig1OrderTS3 x := by
  rw [labelingOfOrder_eq_rec (U := fig1OrderTS3) fig1TS3_card 7
    (by rw [fig1TS3_diam, centerParity_starTree (k := 3) (by omega) fig1T_isTree])
    fig1TS3LevelSeq (fun t ht ↦ (fig1TS3_order_spec t ht).1) fig1TS3ValSeq rfl (fun _ ↦ rfl) x]
  conv_lhs =>
    rw [show x = fig1OrderTS3 ⟨(fig1OrderTS3.symm x).1, (fig1OrderTS3.symm x).isLt⟩ from
      (fig1OrderTS3.apply_symm_apply x).symm]
  exact (fig1TS3_order_spec (fig1OrderTS3.symm x).1 (fig1OrderTS3.symm x).isLt).2

/-- `fig1LabelTS3` is an optimal radio labeling of `fig1TS3`. -/
theorem fig1LabelTS3_optimal : IsOptimalRadioLabeling fig1TS3 fig1LabelTS3 :=
  isOptimalRadioLabeling_of_eq_labelingOfOrder fig1TS3_isTree
    fig1OrderTS3_isLowerBoundOrder fig1LabelTS3_eq_labelingOfOrder

end Fig1TS3

/-! ### 7. `T_{D₂}` (`fig1TD2`) -/

section Fig1TD2

/-- The double-star attachment tree `T_{D₂} = doubleStarTree 2 fig1T none` from `Fig1.pdf`. -/
abbrev fig1TD2 : SimpleGraph (LeafAttachVert (doubleStar 2 2) (none : Fig1TVert)) :=
  doubleStarTree 2 fig1T none

/-- `fig1TD2` is a lower-bound tree (`T_{D₂} ∈ 𝒯_{lb}`). -/
theorem fig1TD2_isLowerBoundTree : IsLowerBoundTree fig1TD2 :=
  doubleStarTree_isLowerBoundTree (k := 2) (by omega) fig1T_isLowerBoundTree fig1T_weightCenterSet

/-- `fig1TD2` is a tree. -/
theorem fig1TD2_isTree : fig1TD2.IsTree :=
  ((isLowerBoundTree_def _).mp fig1TD2_isLowerBoundTree).1

/-- Weight center set of `fig1TD2` is `{.inl (.inl none), .inl (.inr none)}`. -/
theorem fig1TD2_weightCenterSet :
    fig1TD2.weightCenterSet = {.inl (.inl none), .inl (.inr none)} :=
  weightCenterSet_doubleStarTree (k := 2) (by omega) fig1T_isTree none

/-- Diameter of `fig1TD2` is `7`. -/
theorem fig1TD2_diam : fig1TD2.diam = 7 := by
  have : Nonempty (LeafAttachVert (doubleStar 2 2) (none : Fig1TVert)) := ⟨.inl (.inl none)⟩
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := fig1TD2.exists_dist_eq_diam
    rw [← huv]
    have hds_le : ∀ a b : Option (Fin 2) ⊕ Option (Fin 2), (doubleStar 2 2).dist a b ≤ 3 :=
      fun a b ↦ by
        have := (doubleStar 2 2).dist_le_diam
          (SimpleGraph.connected_iff_ediam_ne_top.mp (isTree_doubleStar 2 2).connected)
          (u := a) (v := b)
        rwa [diam_doubleStar (k := 2) (by omega)] at this
    have hembed : ∀ (l₁ l₂ : (doubleStar 2 2).leafSet) (x y : Fig1TVert),
        fig1TD2.dist (leafAttachEmbed l₁ x) (leafAttachEmbed l₂ y) ≤ 7 := by
      intro l₁ l₂ x y
      by_cases hl : l₁ = l₂
      · subst hl
        rw [leafAttach_dist_same (isTree_doubleStar 2 2).connected fig1T_isTree.connected]
        have := fig1T.dist_le_diam
          (SimpleGraph.connected_iff_ediam_ne_top.mp fig1T_isTree.connected) (u := x) (v := y)
        rw [fig1T_diam] at this; omega
      · rw [leafAttach_dist_diff (isTree_doubleStar 2 2).connected fig1T_isTree.connected hl]
        have := hds_le l₁.1 l₂.1; have := fig1T_dist_root_le x; have := fig1T_dist_root_le y
        omega
    have hbase : ∀ (a : Option (Fin 2) ⊕ Option (Fin 2)) (l : (doubleStar 2 2).leafSet)
        (y : Fig1TVert), fig1TD2.dist (.inl a) (leafAttachEmbed l y) ≤ 5 := fun a l y ↦ by
      rw [leafAttach_dist_base_copy (isTree_doubleStar 2 2).connected fig1T_isTree.connected]
      have := hds_le a l.1; have := fig1T_dist_root_le y; omega
    rcases u with x₁ | ⟨l₁, x₁⟩ <;> rcases v with x₂ | ⟨l₂, x₂⟩
    · rw [leafAttach_dist_base (isTree_doubleStar 2 2).connected fig1T_isTree.connected]
      exact (hds_le x₁ x₂).trans (by omega)
    · rw [← leafAttachEmbed_of_ne l₂ x₂.2]; exact (hbase x₁ l₂ x₂.1).trans (by omega)
    · rw [SimpleGraph.dist_comm, ← leafAttachEmbed_of_ne l₁ x₁.2]
      exact (hbase x₂ l₁ x₁.1).trans (by omega)
    · rw [← leafAttachEmbed_of_ne l₁ x₁.2, ← leafAttachEmbed_of_ne l₂ x₂.2]
      exact hembed l₁ l₂ x₁.1 x₂.1
  · have := diam_add_three_le_doubleStarTree (k := 2) (by omega) fig1T_isTree (none : Fig1TVert)
    rw [fig1T_diam] at this; exact this

/-- Radio number of `fig1TD2` is `71`. -/
theorem fig1TD2_radioNumber : fig1TD2.radioNumber fig1TD2.diam = 71 := by
  rw [radioNumber_doubleStarTree (k := 2) (by omega) fig1T_isLowerBoundTree fig1T_weightCenterSet,
    fig1T_radioNumber, fig1T_card, fig1TD2_diam, fig1T_diam]

/-- Algorithm 3 lower-bound vertex ordering of `fig1TD2`. -/
noncomputable def fig1OrderTD2 :
    Fin (Fintype.card (LeafAttachVert (doubleStar 2 2) (none : Fig1TVert))) ≃
      LeafAttachVert (doubleStar 2 2) (none : Fig1TVert) :=
  doubleStarTreeOrder (k := 2) (by omega) (none : Fig1TVert) fig1OrderT fig1OrderT_zero

/-- `fig1OrderTD2` satisfies `IsLowerBoundOrder` for `fig1TD2`. -/
theorem fig1OrderTD2_isLowerBoundOrder : IsLowerBoundOrder fig1TD2 fig1OrderTD2 :=
  doubleStarTreeOrder_isLowerBoundOrder (k := 2) (by omega) fig1T_isTree
    fig1T_weightCenterSet fig1OrderT_isLowerBoundOrder

private def fig1TD2LeafIdx : Option (Fin 2) ⊕ Option (Fin 2) → ℕ
  | .inr (some j) => 2 * j.1
  | .inl (some j) => 2 * j.1 + 1
  | _ => 0

/-- Optimal radio labeling of `fig1TD2` shown in `Fig1.pdf`. -/
def fig1LabelTD2 : LeafAttachVert (doubleStar 2 2) (none : Fig1TVert) → ℕ
  | .inl (.inl none) => 0
  | .inl (.inr none) => 71
  | .inl x => 50 + 5 * fig1TD2LeafIdx x
  | .inr (l, ⟨some ⟨⟨0, _⟩, ⟨⟨1, _⟩, _⟩⟩, _⟩) => 9 + 3 * fig1TD2LeafIdx l.1
  | .inr (l, ⟨some ⟨⟨0, _⟩, ⟨⟨2, _⟩, _⟩⟩, _⟩) => 32 + fig1TD2LeafIdx l.1
  | .inr (l, ⟨some ⟨⟨1, _⟩, ⟨⟨1, _⟩, _⟩⟩, _⟩) => 21 + 3 * fig1TD2LeafIdx l.1
  | .inr (l, ⟨some ⟨⟨1, _⟩, ⟨⟨2, _⟩, _⟩⟩, _⟩) => 4 + fig1TD2LeafIdx l.1
  | .inr (l, ⟨some ⟨⟨2, _⟩, ⟨⟨1, _⟩, _⟩⟩, _⟩) => 37 + 3 * fig1TD2LeafIdx l.1
  | _ => 0

private theorem fig1TD2_card :
    Fintype.card (LeafAttachVert (doubleStar 2 2) (none : Fig1TVert)) = 26 := by
  rw [card_doubleStarTree (k := 2) (by omega), fig1T_card]

private def fig1TD2LevelSeq : ℕ → ℕ
  | 0 => 0
  | 25 => 0
  | t + 1 => fig1TLevelSeq ((t / 4 + 1) % 6) + 1

private def fig1TD2ValSeq : ℕ → ℕ
  | 0 => 0
  | t + 1 => fig1TD2ValSeq t + 7 - (fig1TD2LevelSeq t + fig1TD2LevelSeq (t + 1))

private def fig1TD2Base : Fin 6 → ℕ
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 9 | ⟨2, _⟩ => 21 | ⟨3, _⟩ => 32 | ⟨4, _⟩ => 37 | ⟨5, _⟩ => 50

private def fig1TD2Slope : Fin 6 → ℕ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 5

private theorem fig1TD2LeafIdx_doubleStarLeaf (s : Fin 4) :
    fig1TD2LeafIdx (doubleStarLeaf s).1 = s.1 := by
  by_cases hs : s.1 % 2 = 0
  · rw [doubleStarLeaf_val_even hs]; dsimp [fig1TD2LeafIdx]; omega
  · rw [doubleStarLeaf_val_odd (by omega)]; dsimp [fig1TD2LeafIdx]; omega

private theorem fig1TD2_step_spec (p : ℕ) (hp : p < 6) (s : Fin 4)
    (ht : p * 4 + s.1 + 1 < Fintype.card (LeafAttachVert (doubleStar 2 2) (none : Fig1TVert))) :
    fig1TD2.centroidDist (fig1OrderTD2 ⟨p * 4 + s.1 + 1, ht⟩) =
        fig1TD2LevelSeq (p * 4 + s.1 + 1) ∧
      fig1LabelTD2 (fig1OrderTD2 ⟨p * 4 + s.1 + 1, ht⟩) =
        fig1TD2ValSeq (p * 4 + s.1 + 1) := by
  have hpV : p < Fintype.card Fig1TVert := by rw [fig1T_card]; exact hp
  have hstep := doubleStarTreeOrder_apply_step (k := 2) (by omega) (none : Fig1TVert) fig1OrderT
    fig1OrderT_zero ⟨p, hpV⟩ s ht
  have hidx_eq : (⟨p * 4 + s.1 + 1, ht⟩ : Fin _) =
      ⟨(⟨p, hpV⟩ : Fin (Fintype.card Fig1TVert)).1 * (2 * 2) + s.1 + 1, ht⟩ := rfl
  rw [fig1OrderTD2, hidx_eq, hstep, centroidDist_doubleStarTree_embed (k := 2) (by omega)
    fig1T_isTree fig1T_weightCenterSet]
  have hval_dec : ∀ q : Fin 6, ∀ r : Fin 4,
      fig1TD2ValSeq (q.1 * 4 + r.1 + 1) = fig1TD2Base q + fig1TD2Slope q * r.1 := by decide
  have hlev_dec : ∀ q : Fin 6, ∀ r : Fin 4,
      fig1TLevelSeq ((q.1 + 1) % 6) + 1 = fig1TD2LevelSeq (q.1 * 4 + r.1 + 1) := by decide
  have hleaf := fig1TD2LeafIdx_doubleStarLeaf s
  have hlbl_inl : fig1LabelTD2 (.inl (doubleStarLeaf s).1) = 50 + 5 * s.1 := by
    by_cases hs0 : s.1 % 2 = 0
    · rw [doubleStarLeaf_val_even hs0]; dsimp [fig1LabelTD2, fig1TD2LeafIdx]; omega
    · rw [doubleStarLeaf_val_odd (by omega)]; dsimp [fig1LabelTD2, fig1TD2LeafIdx]; omega
  have hL := hlev_dec ⟨p, hp⟩ s
  have hV := hval_dec ⟨p, hp⟩ s
  dsimp only at hL hV
  rcases p with _ | _ | _ | _ | _ | _ | _
  · rw [dite_eq_left (by dsimp; rw [fig1T_card]; omega)]
    change fig1T.centroidDist (fig1OrderTFin 1) + 1 = _ ∧
      fig1LabelTD2 (leafAttachEmbed (doubleStarLeaf s) (fig1OrderTFin 1)) = _
    rw [fig1T_centroidDist_eq, leafAttachEmbed_of_ne _ (by simp [fig1OrderTFin])]
    refine ⟨by rw [← hL]; rfl, ?_⟩
    change 4 + fig1TD2LeafIdx (doubleStarLeaf s).1 = _
    rw [hleaf, hV]; dsimp [fig1TD2Base, fig1TD2Slope]; omega
  · rw [dite_eq_left (by dsimp; rw [fig1T_card]; omega)]
    change fig1T.centroidDist (fig1OrderTFin 2) + 1 = _ ∧
      fig1LabelTD2 (leafAttachEmbed (doubleStarLeaf s) (fig1OrderTFin 2)) = _
    rw [fig1T_centroidDist_eq, leafAttachEmbed_of_ne _ (by simp [fig1OrderTFin])]
    refine ⟨by rw [← hL]; rfl, ?_⟩
    change 9 + 3 * fig1TD2LeafIdx (doubleStarLeaf s).1 = _
    rw [hleaf, hV]; dsimp [fig1TD2Base, fig1TD2Slope]
  · rw [dite_eq_left (by dsimp; rw [fig1T_card]; omega)]
    change fig1T.centroidDist (fig1OrderTFin 3) + 1 = _ ∧
      fig1LabelTD2 (leafAttachEmbed (doubleStarLeaf s) (fig1OrderTFin 3)) = _
    rw [fig1T_centroidDist_eq, leafAttachEmbed_of_ne _ (by simp [fig1OrderTFin])]
    refine ⟨by rw [← hL]; rfl, ?_⟩
    change 21 + 3 * fig1TD2LeafIdx (doubleStarLeaf s).1 = _
    rw [hleaf, hV]; dsimp [fig1TD2Base, fig1TD2Slope]
  · rw [dite_eq_left (by dsimp; rw [fig1T_card]; omega)]
    change fig1T.centroidDist (fig1OrderTFin 4) + 1 = _ ∧
      fig1LabelTD2 (leafAttachEmbed (doubleStarLeaf s) (fig1OrderTFin 4)) = _
    rw [fig1T_centroidDist_eq, leafAttachEmbed_of_ne _ (by simp [fig1OrderTFin])]
    refine ⟨by rw [← hL]; rfl, ?_⟩
    change 32 + fig1TD2LeafIdx (doubleStarLeaf s).1 = _
    rw [hleaf, hV]; dsimp [fig1TD2Base, fig1TD2Slope]; omega
  · rw [dite_eq_left (by dsimp; rw [fig1T_card]; omega)]
    change fig1T.centroidDist (fig1OrderTFin 5) + 1 = _ ∧
      fig1LabelTD2 (leafAttachEmbed (doubleStarLeaf s) (fig1OrderTFin 5)) = _
    rw [fig1T_centroidDist_eq, leafAttachEmbed_of_ne _ (by simp [fig1OrderTFin])]
    refine ⟨by rw [← hL]; rfl, ?_⟩
    change 37 + 3 * fig1TD2LeafIdx (doubleStarLeaf s).1 = _
    rw [hleaf, hV]; dsimp [fig1TD2Base, fig1TD2Slope]
  · rw [dite_eq_right (by dsimp; rw [fig1T_card]; omega), leafAttachEmbed_root,
      fig1T_centroidDist_eq]
    exact ⟨by simpa [fig1TLevelSeq] using hL,
      by rw [hlbl_inl, hV]; dsimp [fig1TD2Base, fig1TD2Slope]⟩
  · omega

private theorem fig1TD2_order_spec (t : ℕ)
    (ht : t < Fintype.card (LeafAttachVert (doubleStar 2 2) (none : Fig1TVert))) :
    fig1TD2.centroidDist (fig1OrderTD2 ⟨t, ht⟩) = fig1TD2LevelSeq t ∧
      fig1LabelTD2 (fig1OrderTD2 ⟨t, ht⟩) = fig1TD2ValSeq t := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [fig1OrderTD2, doubleStarTreeOrder_zero,
      centroidDist_doubleStarTree_root_left (k := 2) (by omega) fig1T_isTree]
    exact ⟨rfl, rfl⟩
  · by_cases ht25 : t = 25
    · subst ht25
      have hlast : (⟨25, ht⟩ : Fin _) =
          ⟨2 * 2 * Fintype.card Fig1TVert + 1, by rw [fig1T_card]; exact ht⟩ :=
        Fin.ext (by dsimp; rw [fig1T_card])
      rw [hlast, fig1OrderTD2, doubleStarTreeOrder_last,
        centroidDist_doubleStarTree_root_right (k := 2) (by omega) fig1T_isTree]
      exact ⟨rfl, rfl⟩
    · have ht26 : t < 26 := by rw [← fig1TD2_card]; exact ht
      let p : ℕ := (t - 1) / 4
      let s : Fin 4 := ⟨(t - 1) % 4, by omega⟩
      have hp : p < 6 := by dsimp [p]; omega
      have hts : t = p * 4 + s.1 + 1 := by dsimp [p, s]; omega
      have ht' : p * 4 + s.1 + 1 <
          Fintype.card (LeafAttachVert (doubleStar 2 2) (none : Fig1TVert)) := by
        rw [← hts]; exact ht
      have hfin : (⟨t, ht⟩ : Fin _) = ⟨p * 4 + s.1 + 1, ht'⟩ := Fin.ext hts
      obtain ⟨h1, h2⟩ := fig1TD2_step_spec p hp s ht'
      rw [hfin]
      exact ⟨h1.trans (congrArg fig1TD2LevelSeq hts.symm),
        h2.trans (congrArg fig1TD2ValSeq hts.symm)⟩

/-- `fig1LabelTD2` coincides with `labelingOfOrder fig1TD2 fig1OrderTD2`. -/
theorem fig1LabelTD2_eq_labelingOfOrder
    (x : LeafAttachVert (doubleStar 2 2) (none : Fig1TVert)) :
    fig1LabelTD2 x = labelingOfOrder fig1TD2 fig1OrderTD2 x := by
  rw [labelingOfOrder_eq_rec (U := fig1OrderTD2) fig1TD2_card 7
    (by rw [fig1TD2_diam, centerParity_doubleStarTree (k := 2) (by omega) fig1T_isTree, add_zero])
    fig1TD2LevelSeq (fun t ht ↦ (fig1TD2_order_spec t ht).1) fig1TD2ValSeq rfl (fun _ ↦ rfl) x]
  conv_lhs =>
    rw [show x = fig1OrderTD2 ⟨(fig1OrderTD2.symm x).1, (fig1OrderTD2.symm x).isLt⟩ from
      (fig1OrderTD2.apply_symm_apply x).symm]
  exact (fig1TD2_order_spec (fig1OrderTD2.symm x).1 (fig1OrderTD2.symm x).isLt).2

/-- `fig1LabelTD2` is an optimal radio labeling of `fig1TD2`. -/
theorem fig1LabelTD2_optimal : IsOptimalRadioLabeling fig1TD2 fig1LabelTD2 :=
  isOptimalRadioLabeling_of_eq_labelingOfOrder fig1TD2_isTree
    fig1OrderTD2_isLowerBoundOrder fig1LabelTD2_eq_labelingOfOrder

end Fig1TD2

end Papers.arxiv_2303_06432
