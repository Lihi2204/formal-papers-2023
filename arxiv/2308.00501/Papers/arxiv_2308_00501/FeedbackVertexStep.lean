module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.DegeneracyStep
public import Papers.arxiv_2308_00501.FeedbackVertexCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 Step Engine for Algorithm 1 (`FeedbackVertexStep`)

This module implements the computable branching oracle `fvnFollow` and the fixed-cadence
single-step state machine `fvnStep` for Algorithm 1 (Section 4 of arXiv:2308.00501) in the large-`j`
regime `j > |D| + 1`, where `D` is a feedback vertex set of `G`.

## Main definitions

* `Papers.«arxiv-2308.00501».fvnBranchSetRList`: computable list counterpart of `fvnBranchSetR`.
* `Papers.«arxiv-2308.00501».fvnFollow`: pure oracle evaluating one `(maskD, maskR)` guess.
* `Papers.«arxiv-2308.00501».FVNState` / `Papers.«arxiv-2308.00501».fvnStep`: fixed-cadence
  step function scanning `G₁ = G - D'`, `G₂ = G₁ - R'`, and running `vcStep` on
  `restrictToVC G₂ (D₁ ++ Q₂)`.

## Main results

* `Papers.«arxiv-2308.00501».fvnFollow_spec`: soundness and completeness of `fvnFollow` using
  Observation 10, Lemma 11 (`lem_large_r`), and Lemma 12 (`lem_large_q`).
* `Papers.«arxiv-2308.00501».fvnStep_branches_iter` / `fvnStep_branch_mid_inv`: exact state
  tracking and polynomial size invariant for `fvnStep`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Computable `fvnBranchSetRList` -/

/-- Computable list counterpart of `fvnBranchSetR`: vertices `v ∈ G.distinctVertices \ D` whose
closed neighborhood in `G - D` contains at least `3` vertices of `S`. -/
def fvnBranchSetRList (G : Graph) (D S : List ℕ) : List ℕ :=
  G.distinctVertices.filter (fun v =>
    !D.any (· == v) &&
    decide (3 ≤ (G.distinctVertices.filter (fun u =>
      !D.any (· == u) && (u == v || G.adjBool v u) && S.any (· == u))).length))

/-- `fvnBranchSetRList G D S` is duplicate-free, contained in `G.vertices`, and disjoint from
`D`. -/
theorem fvnBranchSetRList_basic (G : Graph) (D S : List ℕ) :
    (fvnBranchSetRList G D S).Nodup ∧
    (∀ v ∈ fvnBranchSetRList G D S, v ∈ G.vertices ∧ v ∉ D) := by
  refine ⟨(Graph.nodup_distinctVertices G).filter _, fun v hv => ?_⟩
  obtain ⟨hv1, hv2⟩ := List.mem_filter.mp hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hv2
  exact ⟨Graph.mem_distinctVertices.mp hv1, fun hD => hv2.1 v hD rfl⟩

/-- `fvnBranchSetRList` matches `fvnBranchSetR` on `G.induced` when `S` equals the smaller-side
union of `G.induced`. -/
private theorem fvnBranchSetRList_card_eq {G : Graph} {D S : List ℕ} {i j : ℕ}
    (hS : ∀ v : { u // u ∈ G.vertices }, v.1 ∈ S ↔ v ∈ smallerSideUnion G.induced i j) :
    let Df : Finset { u // u ∈ G.vertices } := Finset.univ.filter (fun v => v.1 ∈ D)
    ∀ (v : { u // u ∈ G.vertices }) (hvNotD : v ∉ Df),
      v.1 ∈ fvnBranchSetRList G D S ↔ ⟨v, hvNotD⟩ ∈ fvnBranchSetR G.induced Df i j := by
  classical
  intro Df v hvNotD
  have hvNotDL : v.1 ∉ D := fun h => hvNotD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hnotAny : (!D.any (· == v.1)) = true := by
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    intro x hx hxv; exact hvNotDL (hxv ▸ hx)
  rw [mem_fvnBranchSetR_iff]
  simp only [fvnBranchSetRList, List.mem_filter, Graph.mem_distinctVertices, v.2, true_and,
    hnotAny, Bool.true_and, decide_eq_true_eq]
  set L := G.distinctVertices.filter (fun u =>
    !D.any (· == u) && (u == v.1 || G.adjBool v.1 u) && S.any (· == u))
  set Fset : Finset { w : { u // u ∈ G.vertices } // w ∉ Df } :=
    Finset.univ.filter (fun u =>
      (u = ⟨v, hvNotD⟩ ∨ G.induced.Adj v u.1) ∧ u.1 ∈ smallerSideUnion G.induced i j)
  have himg : Fset.image (fun u => u.1.1) = L.toFinset := by
    ext u
    simp only [Fset, L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices, Bool.and_eq_true,
      Bool.not_eq_true', List.any_eq_false, List.any_eq_true, Bool.or_eq_true, beq_iff_eq,
      Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨⟨⟨u', hu'G⟩, hu'NotD⟩, ⟨hor, hss⟩, rfl⟩
      refine ⟨hu'G, ⟨fun x hx hxu => hu'NotD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu ▸ hx⟩),
        ?_⟩, ⟨u', (hS ⟨u', hu'G⟩).mpr hss, rfl⟩⟩
      rcases hor with heq | hadj
      · exact Or.inl (congrArg (fun z : { w : { x // x ∈ G.vertices } // w ∉ Df } => z.1.1) heq)
      · exact Or.inr hadj
    · rintro ⟨huG, ⟨hnotD, hor⟩, ⟨s, hsS, hsu⟩⟩
      subst hsu
      have huNotDf : (⟨s, huG⟩ : { w // w ∈ G.vertices }) ∉ Df := fun h =>
        hnotD s (Finset.mem_filter.mp h).2 rfl
      refine ⟨⟨⟨s, huG⟩, huNotDf⟩, ⟨?_, (hS ⟨s, huG⟩).mp hsS⟩, rfl⟩
      rcases hor with hEq | hadj
      · exact Or.inl (Subtype.ext (Subtype.ext hEq))
      · exact Or.inr hadj
  have hinj : Function.Injective (fun u : { w : { x // x ∈ G.vertices } // w ∉ Df } => u.1.1) :=
    fun a b h => Subtype.ext (Subtype.ext h)
  have hcard : Fset.card = L.length := by
    rw [← Finset.card_image_of_injective _ hinj, himg,
      List.toFinset_card_of_nodup ((Graph.nodup_distinctVertices G).filter _)]
  rw [hcard]

/-- `fvnBranchSetRList` cardinality equals `(fvnBranchSetR G.induced Df i j).card`. -/
private theorem length_fvnBranchSetRList_eq {G : Graph} {D S : List ℕ} {i j : ℕ}
    (hS : ∀ v : { u // u ∈ G.vertices }, v.1 ∈ S ↔ v ∈ smallerSideUnion G.induced i j) :
    let Df : Finset { u // u ∈ G.vertices } := Finset.univ.filter (fun v => v.1 ∈ D)
    (fvnBranchSetRList G D S).length = (fvnBranchSetR G.induced Df i j).card := by
  classical
  intro Df
  have hiff := fvnBranchSetRList_card_eq (G := G) (D := D) (S := S) (i := i) (j := j) hS
  have himg : (fvnBranchSetR G.induced Df i j).image (fun u => u.1.1) =
      (fvnBranchSetRList G D S).toFinset := by
    ext u
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨⟨v, hvNotD⟩, hvR, rfl⟩
      exact (hiff v hvNotD).mpr hvR
    · intro huR
      obtain ⟨huG, huNotD⟩ := (fvnBranchSetRList_basic G D S).2 u huR
      have huNotDf : (⟨u, huG⟩ : { w // w ∈ G.vertices }) ∉ Df := fun h =>
        huNotD (Finset.mem_filter.mp h).2
      exact ⟨⟨⟨u, huG⟩, huNotDf⟩, (hiff ⟨u, huG⟩ huNotDf).mp huR, rfl⟩
  have hinj : Function.Injective (fun u : { w : { x // x ∈ G.vertices } // w ∉ Df } => u.1.1) :=
    fun a b h => Subtype.ext (Subtype.ext h)
  rw [← Finset.card_image_of_injective _ hinj, himg,
    List.toFinset_card_of_nodup (fvnBranchSetRList_basic G D S).1]

/-! ### Pure oracle `fvnFollow` and its correctness (`fvnFollow_spec`) -/

/-- Pure oracle evaluating one `(maskD, maskR)` choice encoded in `pairIdx = maskD * pow3k + maskR`
for Algorithm 1. -/
def fvnFollow (G : Graph) (D : List ℕ) (i j k pow3k pairIdx : ℕ) : Bool :=
  let maskD := pairIdx / pow3k
  let maskR := pairIdx % pow3k
  let D' := subsetByMask D maskD
  if D'.length ≤ k then
    let G₁ := deleteVerts G D'
    let D₁ := D.filter (fun v => !D'.any (· == v))
    let k₁ := k - D'.length
    let S₁ := smallerSideUnionList G₁ i j
    let R := fvnBranchSetRList G₁ D₁ S₁
    let R' := subsetByMask R maskR
    if R.length ≤ 3 * k₁ && R'.length ≤ k₁ then
      let G₂ := deleteVerts G₁ R'
      let k₂ := k₁ - R'.length
      let S₂ := smallerSideUnionList G₂ i j
      let Q₂ := G₂.distinctVertices.filter (fun v => !D₁.any (· == v) && S₂.any (· == v))
      if Q₂.length ≤ 2 * k₂ then
        let X := D₁ ++ Q₂
        vcSolve (restrictToVC G₂ X) X i j k₂
      else false
    else false
  else false

/-- Helper: deleting vertices shrinks `smallerSideUnion`. -/
private theorem smallerSideUnion_deleteVerts_sub {G : Graph} {R' : List ℕ} {i j : ℕ}
    {v : { u // u ∈ (deleteVerts G R').vertices }}
    (hv : v ∈ smallerSideUnion (deleteVerts G R').induced i j) :
    (⟨v.1, (mem_deleteVerts_vertices.mp v.2).1⟩ : { u // u ∈ G.vertices }) ∈
      smallerSideUnion G.induced i j := by
  classical
  obtain ⟨S, T, hST, hvS⟩ := mem_smallerSideUnion_iff.mp hv
  obtain ⟨hdisj, hSc, hTc, hadj⟩ := isBiclique_iff.mp hST
  let emb : { u // u ∈ (deleteVerts G R').vertices } → { u // u ∈ G.vertices } :=
    fun u => ⟨u.1, (mem_deleteVerts_vertices.mp u.2).1⟩
  have hinj : Function.Injective emb := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : { u // u ∈ G.vertices } → ℕ) h)
  rw [mem_smallerSideUnion_iff]
  refine ⟨S.image emb, T.image emb, isBiclique_iff.mpr ⟨?_, ?_, ?_, ?_⟩,
    Finset.mem_image.mpr ⟨v, hvS, rfl⟩⟩
  · rw [Finset.disjoint_left]
    intro x hxS hxT
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨b, hbT, hba⟩ := Finset.mem_image.mp hxT
    exact Finset.disjoint_left.mp hdisj haS ((hinj hba).symm ▸ hbT)
  · rw [Finset.card_image_of_injective _ hinj, hSc]
  · rw [Finset.card_image_of_injective _ hinj, hTc]
  · intro x hxS y hyT
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨b, hbT, rfl⟩ := Finset.mem_image.mp hyT
    exact (deleteVerts_induced_adj_iff G R' a b).mp (hadj a haS b hbT)

/-- **Soundness and completeness of `fvnFollow`**: given a duplicate-free FVS `D` of `G` with
`D.length + 1 < j`, `(G, i, j, k)` has a BFVD solution iff `fvnFollow` returns `true` for some
`pairIdx < 2 ^ D.length * 2 ^ (3 * k)`. -/
theorem fvnFollow_spec {G : Graph} {D : List ℕ} {i j k : ℕ}
    (hi : 1 ≤ i) (hj : i ≤ j)
    (hDnd : D.Nodup) (hDmem : ∀ v ∈ D, v ∈ G.vertices)
    (hDacyc : (deleteVerts G D).induced.IsAcyclic)
    (hDj : D.length + 1 < j) :
    (∃ pairIdx < 2 ^ D.length * 2 ^ (3 * k), fvnFollow G D i j k (2 ^ (3 * k)) pairIdx = true) ↔
    HasBFVDSolution G.induced i j k := by
  classical
  constructor
  · rintro ⟨pairIdx, _, hok⟩
    unfold fvnFollow at hok
    dsimp only at hok
    split_ifs at hok with hD'le hRcond hQcond
    set maskD := pairIdx / 2 ^ (3 * k)
    set maskR := pairIdx % 2 ^ (3 * k)
    set D' := subsetByMask D maskD
    set G₁ := deleteVerts G D'
    set D₁ := D.filter (fun v => !D'.any (· == v))
    set k₁ := k - D'.length
    set S₁ := smallerSideUnionList G₁ i j
    set R := fvnBranchSetRList G₁ D₁ S₁
    set R' := subsetByMask R maskR
    set G₂ := deleteVerts G₁ R'
    set k₂ := k₁ - R'.length
    set S₂ := smallerSideUnionList G₂ i j
    set Q₂ := G₂.distinctVertices.filter (fun v => !D₁.any (· == v) && S₂.any (· == v))
    set X := D₁ ++ Q₂
    have hR'le : R'.length ≤ k₁ := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hRcond; exact hRcond.2
    have hD'sub : List.Sublist D' D := subsetByMask_sublist D maskD
    have hR'sub : List.Sublist R' R := subsetByMask_sublist R maskR
    have hD₁_nd : D₁.Nodup := hDnd.filter _
    have hD₁_G₂ : ∀ v ∈ D₁, v ∈ G₂.vertices := by
      intro v hv
      obtain ⟨hvD, hvNotD'⟩ := List.mem_filter.mp hv
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hvNotD'
      refine mem_deleteVerts_vertices.mpr ⟨mem_deleteVerts_vertices.mpr ⟨hDmem v hvD,
        fun h => hvNotD' v h rfl⟩, fun hvR' => ?_⟩
      exact (fvnBranchSetRList_basic G₁ D₁ S₁).2 v (hR'sub.subset hvR') |>.2 hv
    have hQ₂_nd : Q₂.Nodup := (Graph.nodup_distinctVertices G₂).filter _
    have hQ₂_G₂ : ∀ v ∈ Q₂, v ∈ G₂.vertices := fun v hv =>
      Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1
    have hdisj_DQ : ∀ a ∈ D₁, ∀ b ∈ Q₂, a ≠ b := by
      intro a ha b hb heq
      subst heq
      have hnot := (List.mem_filter.mp hb).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hnot
      exact hnot.1 a ha rfl
    have hXnd : X.Nodup := List.nodup_append.mpr ⟨hD₁_nd, hQ₂_nd, hdisj_DQ⟩
    have hXmem : ∀ v ∈ X, v ∈ G₂.vertices := by
      intro v hv
      rcases List.mem_append.mp hv with h | h
      · exact hD₁_G₂ v h
      · exact hQ₂_G₂ v h
    have hXcover : ∀ v ∈ smallerSideUnion G₂.induced i j, v.1 ∈ X := by
      intro v hv
      have hvS₂ : v.1 ∈ S₂ :=
        ((smallerSideUnionList_spec (G := G₂) hi (hi.trans hj)).2.2 v).mp hv
      by_cases hvD₁ : v.1 ∈ D₁
      · exact List.mem_append_left Q₂ hvD₁
      · refine List.mem_append_right D₁ (List.mem_filter.mpr
          ⟨Graph.mem_distinctVertices.mpr v.2, ?_⟩)
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.any_eq_true,
          beq_iff_eq]
        exact ⟨fun x hx hxv => hvD₁ (hxv ▸ hx), ⟨v.1, hvS₂, rfl⟩⟩
    have hsol_vc : HasBFVDSolution (restrictToVC G₂ X).induced i j k₂ :=
      (vcSolve_eq_true_iff hXnd
        (fun v hv => mem_restrictToVC_vertices.mpr (hXmem v hv))
        (isVertexCover_restrictToVC G₂ X) hi hj).mp hok
    have hsol_G₂ : HasBFVDSolution G₂.induced i j k₂ :=
      (hasBFVDSolution_restrictToVC_iff hXcover).mp hsol_vc
    obtain ⟨W, hWnd, hWmem, hWlen, hWfree⟩ :=
      (hasBFVDSolution_induced_iff_exists_list G₂ i j k₂).mp hsol_G₂
    -- `D' ++ R' ++ W` is a valid BFVD solution of `G` of size `≤ k`
    have hD'nd : D'.Nodup := hDnd.sublist hD'sub
    have hR'nd : R'.Nodup := (fvnBranchSetRList_basic G₁ D₁ S₁).1.sublist hR'sub
    have hdisj_DR : ∀ a ∈ D', ∀ b ∈ R', a ≠ b := fun a ha b hb heq =>
      (mem_deleteVerts_vertices.mp ((fvnBranchSetRList_basic G₁ D₁ S₁).2 b (hR'sub.subset hb)).1).2
        (heq ▸ ha)
    have hdisj_DW : ∀ a ∈ D' ++ R', ∀ b ∈ W, a ≠ b := by
      intro a ha b hb heq
      subst heq
      have h1 := mem_deleteVerts_vertices.mp (hWmem a hb)
      have h2 := mem_deleteVerts_vertices.mp h1.1
      rcases List.mem_append.mp ha with hD' | hR'
      · exact h2.2 hD'
      · exact h1.2 hR'
    rw [hasBFVDSolution_induced_iff_exists_list]
    refine ⟨(D' ++ R') ++ W,
      List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hD'nd, hR'nd, hdisj_DR⟩, hWnd, hdisj_DW⟩,
      ?_, by simp; omega, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with h1 | hW
      · rcases List.mem_append.mp h1 with hD' | hR'
        · exact hDmem v (hD'sub.subset hD')
        · exact (mem_deleteVerts_vertices.mp
            ((fvnBranchSetRList_basic G₁ D₁ S₁).2 v (hR'sub.subset hR')).1).1
      · exact (mem_deleteVerts_vertices.mp (mem_deleteVerts_vertices.mp (hWmem v hW)).1).1
    · have hiso : (deleteVerts G ((D' ++ R') ++ W)).induced ≃g (deleteVerts G₂ W).induced :=
        { toFun := fun v => ⟨v.1, by
            obtain ⟨hvG, hvNot⟩ := mem_deleteVerts_vertices.mp v.2
            exact mem_deleteVerts_vertices.mpr ⟨mem_deleteVerts_vertices.mpr
              ⟨mem_deleteVerts_vertices.mpr ⟨hvG, fun h => hvNot (List.mem_append_left W
                (List.mem_append_left R' h))⟩,
               fun h => hvNot (List.mem_append_left W (List.mem_append_right D' h))⟩,
              fun h => hvNot (List.mem_append_right (D' ++ R') h)⟩⟩
          invFun := fun v => ⟨v.1, by
            obtain ⟨h1, hvW⟩ := mem_deleteVerts_vertices.mp v.2
            obtain ⟨h2, hvR'⟩ := mem_deleteVerts_vertices.mp h1
            obtain ⟨hvG, hvD'⟩ := mem_deleteVerts_vertices.mp h2
            refine mem_deleteVerts_vertices.mpr ⟨hvG, fun h => ?_⟩
            rcases List.mem_append.mp h with hDR | hW
            · rcases List.mem_append.mp hDR with hD' | hR'
              · exact hvD' hD'
              · exact hvR' hR'
            · exact hvW hW⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by intro a b; simp only [G₂, G₁, deleteVerts_induced_adj_iff]; rfl }
      exact (isBicliqueFree_iso_iff hiso).mpr hWfree
  · -- Completeness: given a BFVD solution `V'` of `G`, pick `D' = V' ∩ D` and `R' = V' ∩ R`
    intro hsol
    obtain ⟨V', hV'nd, hV'mem, hV'len, hV'free⟩ :=
      (hasBFVDSolution_induced_iff_exists_list G i j k).mp hsol
    obtain ⟨maskD, hmaskD_lt, hmaskD_iff⟩ :=
      exists_mask_subsetByMask hDnd (fun v => v ∈ V')
    set D' := subsetByMask D maskD
    set G₁ := deleteVerts G D'
    set D₁ := D.filter (fun v => !D'.any (· == v))
    set k₁ := k - D'.length
    set S₁ := smallerSideUnionList G₁ i j
    set R := fvnBranchSetRList G₁ D₁ S₁
    have hD'_in_V' : ∀ v ∈ D', v ∈ V' := fun v hv => (hmaskD_iff v).mp hv |>.2
    have hD'nd : D'.Nodup := hDnd.sublist (subsetByMask_sublist D maskD)
    have hD'le_V' : D'.length ≤ V'.length := by
      have hsub : D'.toFinset ⊆ V'.toFinset := fun v hv =>
        List.mem_toFinset.mpr (hD'_in_V' v (List.mem_toFinset.mp hv))
      have hc := Finset.card_le_card hsub
      rwa [List.toFinset_card_of_nodup hD'nd, List.toFinset_card_of_nodup hV'nd] at hc
    have hD'le_k : D'.length ≤ k := hD'le_V'.trans hV'len
    -- `V'₁ = V' \ D'` is a BFVD solution of `(G₁, i, j, k₁)` disjoint from `D₁`
    let V'₁f : Finset { u // u ∈ G₁.vertices } := Finset.univ.filter (fun v => v.1 ∈ V')
    let D₁f : Finset { u // u ∈ G₁.vertices } := Finset.univ.filter (fun v => v.1 ∈ D₁)
    have hD₁f_card : D₁f.card ≤ D.length := by
      have hsub : D₁f.image Subtype.val ⊆ D.toFinset := fun v hv => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact List.mem_toFinset.mpr (List.mem_filter.mp (Finset.mem_filter.mp hx).2).1
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ Subtype.val_injective,
        List.toFinset_card_of_nodup hDnd] at hc
    have hD₁f_fvs : G₁.induced.IsFeedbackVertexSet (D₁f : Set { u // u ∈ G₁.vertices }) := by
      rw [isFeedbackVertexSet_iff]
      let emb : G₁.induced.induce (D₁f : Set { u // u ∈ G₁.vertices })ᶜ ↪g
          (deleteVerts G D).induced :=
        { toFun := fun v => ⟨v.1.1, by
            obtain ⟨hvG, hvNotD'⟩ := mem_deleteVerts_vertices.mp v.1.2
            refine mem_deleteVerts_vertices.mpr ⟨hvG, fun hvD => v.2 ?_⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_filter.mpr ⟨hvD, ?_⟩⟩
            simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
            intro x hx hxv; exact hvNotD' (hxv ▸ hx)⟩
          inj' := fun a b h => Subtype.ext (Subtype.ext
            (congrArg (Subtype.val : { u // u ∈ (deleteVerts G D).vertices } → ℕ) h))
          map_rel_iff' := by
            intro a b
            change (deleteVerts G D).induced.Adj ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ ↔ G₁.induced.Adj a.1 b.1
            simp only [G₁, deleteVerts_induced_adj_iff] }
      intro v p hp
      exact hDacyc (p.map emb.toHom) (hp.map emb.injective)
    have hV'₁_disj : Disjoint V'₁f D₁f := by
      rw [Finset.disjoint_left]
      intro v hvV hvD
      have hvV' : v.1 ∈ V' := (Finset.mem_filter.mp hvV).2
      have hvD₁ : v.1 ∈ D₁ := (Finset.mem_filter.mp hvD).2
      obtain ⟨hvD, hvNotD'⟩ := List.mem_filter.mp hvD₁
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hvNotD'
      have hvD' : v.1 ∈ D' := (hmaskD_iff v.1).mpr ⟨hvD, hvV'⟩
      exact hvNotD' v.1 hvD' rfl
    have hV'₁_card : V'₁f.card ≤ k₁ := by
      have himg : V'₁f.image Subtype.val ⊆ V'.toFinset \ D'.toFinset := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2,
          fun h => (mem_deleteVerts_vertices.mp x.2).2 (List.mem_toFinset.mp h)⟩
      have hsubD' : D'.toFinset ⊆ V'.toFinset := fun v hv =>
        List.mem_toFinset.mpr (hD'_in_V' v (List.mem_toFinset.mp hv))
      have hc := Finset.card_le_card himg
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_sdiff_of_subset hsubD',
        List.toFinset_card_of_nodup hV'nd, List.toFinset_card_of_nodup hD'nd] at hc
      omega
    have hV'₁_sol : IsBFVDSolution G₁.induced i j k₁ V'₁f := by
      rw [isBFVDSolution_iff]
      refine ⟨hV'₁_card, ?_⟩
      have hiso : G₁.induced.induce (V'₁f : Set _)ᶜ ≃g (deleteVerts G V').induced :=
        { toFun := fun v => ⟨v.1.1, mem_deleteVerts_vertices.mpr
            ⟨(mem_deleteVerts_vertices.mp v.1.2).1, fun h =>
              v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
          invFun := fun v => ⟨⟨v.1, mem_deleteVerts_vertices.mpr
            ⟨(mem_deleteVerts_vertices.mp v.2).1, fun h =>
              (mem_deleteVerts_vertices.mp v.2).2 (hD'_in_V' v.1 h)⟩⟩,
            fun h => (mem_deleteVerts_vertices.mp v.2).2 (Finset.mem_filter.mp h).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by
            intro a b
            change (deleteVerts G V').induced.Adj ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ ↔ G₁.induced.Adj a.1 b.1
            simp only [G₁, deleteVerts_induced_adj_iff] }
      exact (isBicliqueFree_iso_iff hiso).mpr hV'free
    -- By Lemma 11 (`lem_large_r`), `R.length ≤ 3 * k₁`!
    have hR_le : R.length ≤ 3 * k₁ := by
      by_contra hgt
      have hcard_eq : R.length = (fvnBranchSetR G₁.induced D₁f i j).card :=
        length_fvnBranchSetRList_eq (G := G₁) (D := D₁) (S := S₁)
          (fun v => ((smallerSideUnionList_spec (G := G₁) hi (hi.trans hj)).2.2 v).symm)
      exact lem_large_r G₁.induced hD₁f_fvs (by omega) (by omega) hV'₁_disj hV'₁_sol
    -- Now pick `maskR < 2 ^ R.length ≤ 2 ^ (3 * k)` realizing `R' = R ∩ V'`
    obtain ⟨maskR, hmaskR_lt, hmaskR_iff⟩ :=
      exists_mask_subsetByMask (fvnBranchSetRList_basic G₁ D₁ S₁).1 (fun v => v ∈ V')
    set R' := subsetByMask R maskR
    set G₂ := deleteVerts G₁ R'
    set k₂ := k₁ - R'.length
    set S₂ := smallerSideUnionList G₂ i j
    set Q₂ := G₂.distinctVertices.filter (fun v => !D₁.any (· == v) && S₂.any (· == v))
    have hR'_in_V' : ∀ v ∈ R', v ∈ V' := fun v hv => (hmaskR_iff v).mp hv |>.2
    have hR'nd : R'.Nodup :=
      (fvnBranchSetRList_basic G₁ D₁ S₁).1.sublist (subsetByMask_sublist R maskR)
    have hR'_le_k₁ : R'.length ≤ k₁ := by
      have hsub : R'.toFinset ⊆ V'₁f.image Subtype.val := by
        intro v hv
        have hvR : v ∈ R := (subsetByMask_sublist R maskR).subset (List.mem_toFinset.mp hv)
        have hvG₁ : v ∈ G₁.vertices := (fvnBranchSetRList_basic G₁ D₁ S₁).2 v hvR |>.1
        exact Finset.mem_image.mpr ⟨⟨v, hvG₁⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR'_in_V' v (List.mem_toFinset.mp hv)⟩, rfl⟩
      have hc := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hR'nd,
        Finset.card_image_of_injective _ Subtype.val_injective] at hc
      exact hc.trans hV'₁_card
    -- `V'₂ = V' ∩ V(G₂)` is a BFVD solution of `(G₂, i, j, k₂)` disjoint from `D₁` and `R(G₂)`
    let V'₂f : Finset { u // u ∈ G₂.vertices } := Finset.univ.filter (fun v => v.1 ∈ V')
    let D₁f₂ : Finset { u // u ∈ G₂.vertices } := Finset.univ.filter (fun v => v.1 ∈ D₁)
    have hD₁f₂_card : D₁f₂.card ≤ D.length := by
      have hsub : D₁f₂.image Subtype.val ⊆ D.toFinset := fun v hv => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact List.mem_toFinset.mpr (List.mem_filter.mp (Finset.mem_filter.mp hx).2).1
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ Subtype.val_injective,
        List.toFinset_card_of_nodup hDnd] at hc
    have hD₁f₂_fvs : G₂.induced.IsFeedbackVertexSet (D₁f₂ : Set { u // u ∈ G₂.vertices }) := by
      rw [isFeedbackVertexSet_iff]
      let emb : G₂.induced.induce (D₁f₂ : Set { u // u ∈ G₂.vertices })ᶜ ↪g
          (deleteVerts G D).induced :=
        { toFun := fun v => ⟨v.1.1, by
            obtain ⟨hvG₁, _⟩ := mem_deleteVerts_vertices.mp v.1.2
            obtain ⟨hvG, hvNotD'⟩ := mem_deleteVerts_vertices.mp hvG₁
            refine mem_deleteVerts_vertices.mpr ⟨hvG, fun hvD => v.2 ?_⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_filter.mpr ⟨hvD, ?_⟩⟩
            simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
            intro x hx hxv; exact hvNotD' (hxv ▸ hx)⟩
          inj' := fun a b h => Subtype.ext (Subtype.ext
            (congrArg (Subtype.val : { u // u ∈ (deleteVerts G D).vertices } → ℕ) h))
          map_rel_iff' := by
            intro a b
            change (deleteVerts G D).induced.Adj ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ ↔ G₂.induced.Adj a.1 b.1
            simp only [G₂, G₁, deleteVerts_induced_adj_iff] }
      intro v p hp
      exact hDacyc (p.map emb.toHom) (hp.map emb.injective)
    have hV'₂_disjD : Disjoint V'₂f D₁f₂ := by
      rw [Finset.disjoint_left]
      intro v hvV hvD
      have hvV' : v.1 ∈ V' := (Finset.mem_filter.mp hvV).2
      have hvD₁ : v.1 ∈ D₁ := (Finset.mem_filter.mp hvD).2
      have hvG₁ : v.1 ∈ G₁.vertices := (mem_deleteVerts_vertices.mp v.2).1
      let v₁ : { u // u ∈ G₁.vertices } := ⟨v.1, hvG₁⟩
      exact Finset.disjoint_left.mp hV'₁_disj
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, hvV'⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, hvD₁⟩)
    have hV'₂_disjR : ∀ v ∈ fvnBranchSetR G₂.induced D₁f₂ i j, v.1 ∉ V'₂f := by
      intro v hvR₂ hvV'₂
      have hvV' : v.1.1 ∈ V' := (Finset.mem_filter.mp hvV'₂).2
      have hvG₁ : v.1.1 ∈ G₁.vertices := (mem_deleteVerts_vertices.mp v.1.2).1
      have hvNotD₁ : (⟨v.1.1, hvG₁⟩ : { u // u ∈ G₁.vertices }) ∉ D₁f := fun h =>
        v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
      -- Show `⟨⟨v.1.1, hvG₁⟩, hvNotD₁⟩ ∈ fvnBranchSetR G₁.induced D₁f i j`, hence `v.1.1 ∈ R'`
      have hvR₁ : (⟨⟨v.1.1, hvG₁⟩, hvNotD₁⟩ : { w : { u // u ∈ G₁.vertices } // w ∉ D₁f }) ∈
          fvnBranchSetR G₁.induced D₁f i j := by
        rw [mem_fvnBranchSetR_iff] at hvR₂ ⊢
        let lift : { w : { u // u ∈ G₂.vertices } // w ∉ D₁f₂ } →
            { w : { u // u ∈ G₁.vertices } // w ∉ D₁f } :=
          fun u => ⟨⟨u.1.1, (mem_deleteVerts_vertices.mp u.1.2).1⟩, fun h =>
            u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)⟩
        have hinj : Function.Injective lift := fun a b h =>
          Subtype.ext (Subtype.ext
            (congrArg (fun z : { w : { u // u ∈ G₁.vertices } // w ∉ D₁f } => z.1.1) h))
        have hsub : (Finset.univ.filter (fun u : { w : { u // u ∈ G₂.vertices } // w ∉ D₁f₂ } =>
            (u = v ∨ G₂.induced.Adj v.1 u.1) ∧ u.1 ∈ smallerSideUnion G₂.induced i j)).image lift ⊆
            Finset.univ.filter (fun u : { w : { u // u ∈ G₁.vertices } // w ∉ D₁f } =>
              (u = ⟨⟨v.1.1, hvG₁⟩, hvNotD₁⟩ ∨ G₁.induced.Adj ⟨v.1.1, hvG₁⟩ u.1) ∧
              u.1 ∈ smallerSideUnion G₁.induced i j) := by
          intro y hy
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨hor, hss⟩ := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨?_, smallerSideUnion_deleteVerts_sub hss⟩⟩
          rcases hor with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr ((deleteVerts_induced_adj_iff G₁ R' v.1 u.1).mp hadj)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj] at hc
        exact hvR₂.trans hc
      have hvR_list : v.1.1 ∈ R :=
        (fvnBranchSetRList_card_eq (G := G₁) (D := D₁) (S := S₁)
          (fun w => ((smallerSideUnionList_spec (G := G₁) hi (hi.trans hj)).2.2 w).symm)
          ⟨v.1.1, hvG₁⟩ hvNotD₁).mpr hvR₁
      have hvR' : v.1.1 ∈ R' := (hmaskR_iff v.1.1).mpr ⟨hvR_list, hvV'⟩
      exact (mem_deleteVerts_vertices.mp v.1.2).2 hvR'
    have hV'₂_card : V'₂f.card ≤ k₂ := by
      have himg : V'₂f.image Subtype.val ⊆ (V'₁f.image Subtype.val) \ R'.toFinset := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        have hxG₁ : x.1 ∈ G₁.vertices := (mem_deleteVerts_vertices.mp x.2).1
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨⟨x.1, hxG₁⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩,
          fun h => (mem_deleteVerts_vertices.mp x.2).2 (List.mem_toFinset.mp h)⟩
      have hsubR' : R'.toFinset ⊆ V'₁f.image Subtype.val := by
        intro v hv
        have hvR : v ∈ R := (subsetByMask_sublist R maskR).subset (List.mem_toFinset.mp hv)
        have hvG₁ : v ∈ G₁.vertices := (fvnBranchSetRList_basic G₁ D₁ S₁).2 v hvR |>.1
        exact Finset.mem_image.mpr ⟨⟨v, hvG₁⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR'_in_V' v (List.mem_toFinset.mp hv)⟩, rfl⟩
      have hc := Finset.card_le_card himg
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_sdiff_of_subset hsubR',
        Finset.card_image_of_injective _ Subtype.val_injective,
        List.toFinset_card_of_nodup hR'nd] at hc
      omega
    have hV'₂_sol : IsBFVDSolution G₂.induced i j k₂ V'₂f := by
      rw [isBFVDSolution_iff]
      refine ⟨hV'₂_card, ?_⟩
      have hiso : G₂.induced.induce (V'₂f : Set _)ᶜ ≃g (deleteVerts G V').induced :=
        { toFun := fun v => ⟨v.1.1, mem_deleteVerts_vertices.mpr
            ⟨(mem_deleteVerts_vertices.mp (mem_deleteVerts_vertices.mp v.1.2).1).1, fun h =>
              v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
          invFun := fun v => ⟨⟨v.1, mem_deleteVerts_vertices.mpr
            ⟨mem_deleteVerts_vertices.mpr
              ⟨(mem_deleteVerts_vertices.mp v.2).1, fun h =>
                (mem_deleteVerts_vertices.mp v.2).2 (hD'_in_V' v.1 h)⟩,
             fun h => (mem_deleteVerts_vertices.mp v.2).2 (hR'_in_V' v.1 h)⟩⟩,
            fun h => (mem_deleteVerts_vertices.mp v.2).2 (Finset.mem_filter.mp h).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by
            intro a b
            change (deleteVerts G V').induced.Adj ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ ↔ G₂.induced.Adj a.1 b.1
            simp only [G₂, G₁, deleteVerts_induced_adj_iff] }
      exact (isBicliqueFree_iso_iff hiso).mpr hV'free
    -- By Lemma 12 (`lem_large_q`), `Q₂.length ≤ 2 * k₂`!
    have hQ₂_le : Q₂.length ≤ 2 * k₂ := by
      by_contra hgt
      have hcard_eq : Q₂.length = (fvnSmallerSideF G₂.induced D₁f₂ i j).card := by
        have himg : (fvnSmallerSideF G₂.induced D₁f₂ i j).image (fun u => u.1.1) = Q₂.toFinset := by
          ext u
          simp only [Q₂, Finset.mem_image, mem_fvnSmallerSideF_iff, List.mem_toFinset,
            List.mem_filter, Graph.mem_distinctVertices, Bool.and_eq_true, Bool.not_eq_true',
            List.any_eq_false, List.any_eq_true, beq_iff_eq]
          constructor
          · rintro ⟨⟨⟨u', hu'G₂⟩, hu'NotD⟩, hss, rfl⟩
            refine ⟨hu'G₂, fun x hx hxu => hu'NotD (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hxu ▸ hx⟩),
              ⟨u', ((smallerSideUnionList_spec (G := G₂) hi (hi.trans hj)).2.2 ⟨u', hu'G₂⟩).mp hss,
                rfl⟩⟩
          · rintro ⟨huG₂, hnotD, ⟨s, hsS, hsu⟩⟩
            subst hsu
            have huNotDf : (⟨s, huG₂⟩ : { w // w ∈ G₂.vertices }) ∉ D₁f₂ := fun h =>
              hnotD s (Finset.mem_filter.mp h).2 rfl
            exact ⟨⟨⟨s, huG₂⟩, huNotDf⟩,
              ((smallerSideUnionList_spec (G := G₂) hi (hi.trans hj)).2.2 ⟨s, huG₂⟩).mpr hsS, rfl⟩
        have hinj : Function.Injective (fun u : { w : { x // x ∈ G₂.vertices } // w ∉ D₁f₂ } =>
            u.1.1) := fun a b h => Subtype.ext (Subtype.ext h)
        rw [← Finset.card_image_of_injective _ hinj, himg,
          List.toFinset_card_of_nodup ((Graph.nodup_distinctVertices G₂).filter _)]
      exact lem_large_q G₂.induced hD₁f₂_fvs (by omega) (by omega) hV'₂_disjD hV'₂_disjR hV'₂_sol
    -- Now `vcSolve` succeeds on `restrictToVC G₂ (D₁ ++ Q₂)`!
    set X := D₁ ++ Q₂
    have hD₁_nd : D₁.Nodup := hDnd.filter _
    have hD₁_G₂ : ∀ v ∈ D₁, v ∈ G₂.vertices := by
      intro v hv
      obtain ⟨hvD, hvNotD'⟩ := List.mem_filter.mp hv
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hvNotD'
      refine mem_deleteVerts_vertices.mpr ⟨mem_deleteVerts_vertices.mpr ⟨hDmem v hvD,
        fun h => hvNotD' v h rfl⟩, fun hvR' => ?_⟩
      exact ((fvnBranchSetRList_basic G₁ D₁ S₁).2 v
        ((subsetByMask_sublist R maskR).subset hvR')).2 hv
    have hQ₂_nd : Q₂.Nodup := (Graph.nodup_distinctVertices G₂).filter _
    have hQ₂_G₂ : ∀ v ∈ Q₂, v ∈ G₂.vertices := fun v hv =>
      Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1
    have hdisj_DQ : ∀ a ∈ D₁, ∀ b ∈ Q₂, a ≠ b := by
      intro a ha b hb heq
      subst heq
      have hnot := (List.mem_filter.mp hb).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hnot
      exact hnot.1 a ha rfl
    have hXnd : X.Nodup := List.nodup_append.mpr ⟨hD₁_nd, hQ₂_nd, hdisj_DQ⟩
    have hXmem : ∀ v ∈ X, v ∈ G₂.vertices := fun v hv =>
      (List.mem_append.mp hv).elim (hD₁_G₂ v) (hQ₂_G₂ v)
    have hXcover : ∀ v ∈ smallerSideUnion G₂.induced i j, v.1 ∈ X := by
      intro v hv
      have hvS₂ : v.1 ∈ S₂ :=
        ((smallerSideUnionList_spec (G := G₂) hi (hi.trans hj)).2.2 v).mp hv
      by_cases hvD₁ : v.1 ∈ D₁
      · exact List.mem_append_left Q₂ hvD₁
      · refine List.mem_append_right D₁ (List.mem_filter.mpr
          ⟨Graph.mem_distinctVertices.mpr v.2, ?_⟩)
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.any_eq_true,
          beq_iff_eq]
        exact ⟨fun x hx hxv => hvD₁ (hxv ▸ hx), ⟨v.1, hvS₂, rfl⟩⟩
    have hvc_ok : vcSolve (restrictToVC G₂ X) X i j k₂ = true := by
      rw [vcSolve_eq_true_iff hXnd
        (fun v hv => mem_restrictToVC_vertices.mpr (hXmem v hv))
        (isVertexCover_restrictToVC G₂ X) hi hj]
      exact (hasBFVDSolution_restrictToVC_iff hXcover).mpr
        (hasBFVDSolution_iff.mpr ⟨V'₂f, hV'₂_sol⟩)
    -- Combine `maskD` and `maskR` into `pairIdx = maskD * 2 ^ (3 * k) + maskR`
    change maskR < 2 ^ R.length at hmaskR_lt
    have hmaskR_lt3k : maskR < 2 ^ (3 * k) :=
      hmaskR_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    refine ⟨maskD * 2 ^ (3 * k) + maskR, ?_, ?_⟩
    · calc maskD * 2 ^ (3 * k) + maskR
          < maskD * 2 ^ (3 * k) + 2 ^ (3 * k) := Nat.add_lt_add_left hmaskR_lt3k _
        _ = (maskD + 1) * 2 ^ (3 * k) := (Nat.succ_mul ..).symm
        _ ≤ 2 ^ D.length * 2 ^ (3 * k) := Nat.mul_le_mul_right _ hmaskD_lt
    · have hdiv : (maskD * 2 ^ (3 * k) + maskR) / 2 ^ (3 * k) = maskD := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hmaskR_lt3k,
          Nat.add_zero]
      have hmod : (maskD * 2 ^ (3 * k) + maskR) % 2 ^ (3 * k) = maskR := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmaskR_lt3k]
      unfold fvnFollow
      simp only [hdiv, hmod, D', hD'le_k, ↓reduceIte, G₁, D₁, k₁, S₁, R, R', hR_le, hR'_le_k₁,
        decide_true, Bool.and_self, G₂, k₂, S₂, Q₂, hQ₂_le, X, hvc_ok]

/-! ### Fixed-cadence polynomial-time step engine `fvnStep` -/

/-- Dynamic state of Algorithm 1:
`((pairIdx, phase, tick), (sc, (R', active)), (vcX, vcSt, ans))`, where:
* `phase = 0`: scan `G₁ = G - D'` to build `S₁` and `R'`;
* `phase = 1`: scan `G₂ = G₁ - R'` to build `S₂`, `Q₂`, and `X = D₁ ++ Q₂`;
* `phase = 2`: run `vcStep` on `(restrictToVC G₂ X, X, i, j, k₂)` and fold into `ans`. -/
abbrev FVNState :=
  (ℕ × ℕ × ℕ) ×
  ((ℕ × ℕ × List ℕ) × (List ℕ × Bool)) ×
  (List ℕ × (List ℕ × ℕ × Bool × Bool) × Bool)

/-- Fixed-cadence single step for Algorithm 1. One `(maskD, maskR)` branch takes exactly
`(scanLim + 1) + (scanLim + 1) + (vcLim + 1)` steps. -/
def fvnStep (G : Graph) (D : List ℕ) (i j k pow3k scanLim vcLim : ℕ)
    (st : FVNState) : FVNState :=
  let pairIdx := st.1.1
  let phase := st.1.2.1
  let tick := st.1.2.2
  let sc := st.2.1.1
  let R' := st.2.1.2.1
  let active := st.2.1.2.2
  let vcX := st.2.2.1
  let vcSt := st.2.2.2.1
  let ans := st.2.2.2.2
  let maskD := pairIdx / pow3k
  let maskR := pairIdx % pow3k
  let D' := subsetByMask D maskD
  let G₁ := deleteVerts G D'
  let D₁ := D.filter (fun v => !D'.any (· == v))
  if phase == 0 then
    if tick < scanLim then
      let sc' := if D'.length ≤ k then
        let ord₁ := degenOrder G₁
        paddedScanStep G₁ ord₁ (degenBound G₁ ord₁) (smallerSideUnionStep i j) sc
      else sc
      ((pairIdx, 0, tick + 1), (sc', (R', active)), (vcX, vcSt, ans))
    else
      if D'.length ≤ k then
        let k₁ := k - D'.length
        let R := fvnBranchSetRList G₁ D₁ sc.2.2
        let R'new := subsetByMask R maskR
        if R.length ≤ 3 * k₁ && R'new.length ≤ k₁ then
          ((pairIdx, 1, 0), ((0, 0, []), (R'new, true)), (vcX, vcSt, ans))
        else
          ((pairIdx, 1, 0), ((0, 0, []), ([], false)), (vcX, vcSt, ans))
      else
        ((pairIdx, 1, 0), ((0, 0, []), ([], false)), (vcX, vcSt, ans))
  else if phase == 1 then
    if tick < scanLim then
      let sc' := if active then
        let G₂ := deleteVerts G₁ R'
        let ord₂ := degenOrder G₂
        paddedScanStep G₂ ord₂ (degenBound G₂ ord₂) (smallerSideUnionStep i j) sc
      else sc
      ((pairIdx, 1, tick + 1), (sc', (R', active)), (vcX, vcSt, ans))
    else
      if active then
        let G₂ := deleteVerts G₁ R'
        let k₂ := k - D'.length - R'.length
        let Q₂ := G₂.distinctVertices.filter (fun v => !D₁.any (· == v) && sc.2.2.any (· == v))
        if Q₂.length ≤ 2 * k₂ then
          let X := D₁ ++ Q₂
          if X.length ≤ k₂ then
            ((pairIdx, 2, 0), ((0, 0, []), (R', active)), ([], ([], 0, true, false), true))
          else
            ((pairIdx, 2, 0), ((0, 0, []), (R', active)),
              (X, (List.replicate k₂ 0, 0, true, false), ans))
        else
          ((pairIdx, 2, 0), ((0, 0, []), (R', active)), ([], ([], 0, true, false), ans))
      else
        ((pairIdx, 2, 0), ((0, 0, []), (R', active)), ([], ([], 0, true, false), ans))
  else
    if tick < vcLim then
      let G₂ := deleteVerts G₁ R'
      let k₂ := k - D'.length - R'.length
      let vcSt' := if k₂ < vcX.length then
        vcStep (restrictToVC G₂ vcX) vcX i j (1 + vcX.length + 2 ^ vcX.length) (2 ^ vcX.length) vcSt
      else vcSt
      ((pairIdx, 2, tick + 1), (sc, (R', active)), (vcX, vcSt', ans))
    else
      ((pairIdx + 1, 0, 0), ((0, 0, []), ([], false)),
        ([], ([], 0, true, false), ans || vcSt.2.2.2))

/-! ### Exact iteration lemmas for `fvnStep` -/

private theorem fvnStep_phase0_iter (G : Graph) (D : List ℕ) (i j k pow3k scanLim vcLim : ℕ)
    (pairIdx : ℕ) (ans : Bool) :
    ∀ t ≤ scanLim,
      let D' := subsetByMask D (pairIdx / pow3k)
      let G₁ := deleteVerts G D'
      let ord₁ := degenOrder G₁
      (fvnStep G D i j k pow3k scanLim vcLim)^[t]
        ((pairIdx, 0, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) =
      ((pairIdx, 0, t),
        ((if D'.length ≤ k then
            (paddedScanStep G₁ ord₁ (degenBound G₁ ord₁) (smallerSideUnionStep i j))^[t] (0, 0, [])
          else (0, 0, [])), ([], false)),
        ([], ([], 0, true, false), ans)) := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    unfold fvnStep
    dsimp only
    have hlt : t < scanLim := by omega
    simp only [beq_self_eq_true, ↓reduceIte, hlt]
    split_ifs <;> simp [Function.iterate_succ_apply']

private theorem fvnStep_phase1_iter (G : Graph) (D : List ℕ) (i j k pow3k scanLim vcLim : ℕ)
    (pairIdx : ℕ) (R' : List ℕ) (active : Bool) (ans : Bool) :
    ∀ t ≤ scanLim,
      let D' := subsetByMask D (pairIdx / pow3k)
      let G₂ := deleteVerts (deleteVerts G D') R'
      let ord₂ := degenOrder G₂
      (fvnStep G D i j k pow3k scanLim vcLim)^[t]
        ((pairIdx, 1, 0), ((0, 0, []), (R', active)), ([], ([], 0, true, false), ans)) =
      ((pairIdx, 1, t),
        ((if active then
            (paddedScanStep G₂ ord₂ (degenBound G₂ ord₂) (smallerSideUnionStep i j))^[t] (0, 0, [])
          else (0, 0, [])), (R', active)),
        ([], ([], 0, true, false), ans)) := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    unfold fvnStep
    dsimp only
    have hlt : t < scanLim := by omega
    simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hlt]
    split_ifs <;> simp [Function.iterate_succ_apply']

private theorem fvnStep_phase2_iter (G : Graph) (D : List ℕ) (i j k pow3k scanLim vcLim : ℕ)
    (pairIdx : ℕ) (R' : List ℕ) (active : Bool) (vcX : List ℕ)
    (vcInit : List ℕ × ℕ × Bool × Bool) (ans : Bool) :
    ∀ t ≤ vcLim,
      let D' := subsetByMask D (pairIdx / pow3k)
      let G₂ := deleteVerts (deleteVerts G D') R'
      let k₂ := k - D'.length - R'.length
      (fvnStep G D i j k pow3k scanLim vcLim)^[t]
        ((pairIdx, 2, 0), ((0, 0, []), (R', active)), (vcX, vcInit, ans)) =
      ((pairIdx, 2, t), ((0, 0, []), (R', active)),
        (vcX,
          (if k₂ < vcX.length then
            (vcStep (restrictToVC G₂ vcX) vcX i j
              (1 + vcX.length + 2 ^ vcX.length) (2 ^ vcX.length))^[t] vcInit
          else vcInit),
          ans)) := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    unfold fvnStep
    dsimp only
    have hlt : t < vcLim := by omega
    have h20 : (2 == 0) = false := rfl
    have h21 : (2 == 1) = false := rfl
    simp only [h20, h21, Bool.false_eq_true, ↓reduceIte, hlt]
    split_ifs <;> simp [Function.iterate_succ_apply']

/-- Exact state after phase 0 (`scanLim + 1` ticks) of `fvnStep`. -/
private theorem fvnStep_phase0_done (G : Graph) (D : List ℕ) (i j k pow3k scanLim vcLim : ℕ)
    (hscan_all : ∀ H : Graph, (∀ v ∈ H.vertices, v ∈ G.vertices) → H.edges = G.edges →
      H.distinctVertices.length * 2 ^ degenBound H (degenOrder H) ≤ scanLim)
    (pairIdx : ℕ) (ans : Bool)
    {D' : List ℕ} (hD' : D' = subsetByMask D (pairIdx / pow3k))
    {G₁ : Graph} (hG₁ : G₁ = deleteVerts G D')
    {D₁ : List ℕ} (hD₁ : D₁ = D.filter (fun v => !D'.any (· == v)))
    {k₁ : ℕ} (hk₁ : k₁ = k - D'.length)
    {R : List ℕ} (hR : R = fvnBranchSetRList G₁ D₁ (smallerSideUnionList G₁ i j))
    {R' : List ℕ} (hR' : R' = subsetByMask R (pairIdx % pow3k)) :
    (fvnStep G D i j k pow3k scanLim vcLim)^[scanLim + 1]
      ((pairIdx, 0, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) =
      if D'.length ≤ k then
        if R.length ≤ 3 * k₁ && R'.length ≤ k₁ then
          ((pairIdx, 1, 0), ((0, 0, []), (R', true)), ([], ([], 0, true, false), ans))
        else
          ((pairIdx, 1, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans))
      else
        ((pairIdx, 1, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) := by
  subst hD' hG₁ hD₁ hk₁ hR hR'
  set D' := subsetByMask D (pairIdx / pow3k)
  set G₁ := deleteVerts G D'
  have hscanG₁ : (degenOrder G₁).length * 2 ^ degenBound G₁ (degenOrder G₁) ≤ scanLim := by
    rw [length_degenOrder]
    exact hscan_all G₁ (fun v hv => (mem_deleteVerts_vertices.mp hv).1) (deleteVerts_edges G D')
  have hS₁_eq : ((paddedScanStep G₁ (degenOrder G₁) (degenBound G₁ (degenOrder G₁))
      (smallerSideUnionStep i j))^[scanLim] (0, 0, [])).2.2 = smallerSideUnionList G₁ i j := by
    rw [paddedScanStep_eq_scanBicliques _ _ _ hscanG₁, ← smallerSideUnionList_eq_scanBicliques]
  rw [Function.iterate_succ_apply',
    fvnStep_phase0_iter G D i j k pow3k scanLim vcLim pairIdx ans scanLim le_rfl]
  unfold fvnStep
  dsimp only
  simp only [beq_self_eq_true, ↓reduceIte, lt_irrefl]
  by_cases hD'le : D'.length ≤ k
  · dsimp only [D', G₁] at hD'le hS₁_eq ⊢
    simp only [hD'le, ↓reduceIte, hS₁_eq]
  · dsimp only [D'] at hD'le ⊢
    simp only [hD'le, ↓reduceIte]

/-- Exact state after phase 1 (`scanLim + 1` ticks) of `fvnStep` when `active = true`. -/
private theorem fvnStep_phase1_done (G : Graph) (D : List ℕ) (i j k pow3k scanLim vcLim : ℕ)
    (hscan_all : ∀ H : Graph, (∀ v ∈ H.vertices, v ∈ G.vertices) → H.edges = G.edges →
      H.distinctVertices.length * 2 ^ degenBound H (degenOrder H) ≤ scanLim)
    (pairIdx : ℕ) (R' : List ℕ) (ans : Bool)
    {D' : List ℕ} (hD' : D' = subsetByMask D (pairIdx / pow3k))
    {G₁ : Graph} (hG₁ : G₁ = deleteVerts G D')
    {D₁ : List ℕ} (hD₁ : D₁ = D.filter (fun v => !D'.any (· == v)))
    {G₂ : Graph} (hG₂ : G₂ = deleteVerts G₁ R')
    {k₂ : ℕ} (hk₂ : k₂ = (k - D'.length) - R'.length)
    {Q₂ : List ℕ} (hQ₂ : Q₂ = G₂.distinctVertices.filter (fun v =>
      !D₁.any (· == v) && (smallerSideUnionList G₂ i j).any (· == v)))
    {X : List ℕ} (hX : X = D₁ ++ Q₂) :
    (fvnStep G D i j k pow3k scanLim vcLim)^[scanLim + 1]
      ((pairIdx, 1, 0), ((0, 0, []), (R', true)), ([], ([], 0, true, false), ans)) =
      if Q₂.length ≤ 2 * k₂ then
        if X.length ≤ k₂ then
          ((pairIdx, 2, 0), ((0, 0, []), (R', true)), ([], ([], 0, true, false), true))
        else
          ((pairIdx, 2, 0), ((0, 0, []), (R', true)),
            (X, (List.replicate k₂ 0, 0, true, false), ans))
      else
        ((pairIdx, 2, 0), ((0, 0, []), (R', true)), ([], ([], 0, true, false), ans)) := by
  subst hD' hG₁ hD₁ hG₂ hk₂ hQ₂ hX
  set D' := subsetByMask D (pairIdx / pow3k)
  set G₁ := deleteVerts G D'
  set G₂ := deleteVerts G₁ R'
  have hscanG₂ : (degenOrder G₂).length * 2 ^ degenBound G₂ (degenOrder G₂) ≤ scanLim := by
    rw [length_degenOrder]
    exact hscan_all G₂
      (fun v hv => (mem_deleteVerts_vertices.mp (mem_deleteVerts_vertices.mp hv).1).1)
      (by rw [deleteVerts_edges, deleteVerts_edges])
  have hS₂_eq : ((paddedScanStep G₂ (degenOrder G₂) (degenBound G₂ (degenOrder G₂))
      (smallerSideUnionStep i j))^[scanLim] (0, 0, [])).2.2 = smallerSideUnionList G₂ i j := by
    rw [paddedScanStep_eq_scanBicliques _ _ _ hscanG₂, ← smallerSideUnionList_eq_scanBicliques]
  rw [Function.iterate_succ_apply',
    fvnStep_phase1_iter G D i j k pow3k scanLim vcLim pairIdx R' true ans scanLim le_rfl]
  unfold fvnStep
  simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, lt_irrefl, D', G₁, G₂, hS₂_eq]

/-- Exact state after one full branch `(scanLim + 1) + (scanLim + 1) + (vcLim + 1)` ticks. -/
theorem fvnStep_one_branch (G : Graph) (D : List ℕ) (i j k pow3k scanLim vcLim : ℕ)
    (hscan_all : ∀ H : Graph, (∀ v ∈ H.vertices, v ∈ G.vertices) → H.edges = G.edges →
      H.distinctVertices.length * 2 ^ degenBound H (degenOrder H) ≤ scanLim)
    (hvc_all : ∀ m ≤ D.length + 2 * k, ∀ krem ≤ k,
      (1 + m + 2 ^ m) ^ krem * 2 ^ m ≤ vcLim)
    (pairIdx : ℕ) (ans : Bool) :
    (fvnStep G D i j k pow3k scanLim vcLim)^[(scanLim + 1) + (scanLim + 1) + (vcLim + 1)]
      ((pairIdx, 0, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) =
    ((pairIdx + 1, 0, 0), ((0, 0, []), ([], false)),
      ([], ([], 0, true, false), ans || fvnFollow G D i j k pow3k pairIdx)) := by
  set f := fvnStep G D i j k pow3k scanLim vcLim
  have hsplit : (scanLim + 1) + (scanLim + 1) + (vcLim + 1) =
      (vcLim + 1) + ((scanLim + 1) + (scanLim + 1)) := by omega
  rw [hsplit, Function.iterate_add_apply (f := f) (m := vcLim + 1),
    Function.iterate_add_apply (f := f) (m := scanLim + 1) (n := scanLim + 1)]
  set D' := subsetByMask D (pairIdx / pow3k)
  set G₁ := deleteVerts G D'
  set D₁ := D.filter (fun v => !D'.any (· == v))
  set k₁ := k - D'.length
  set S₁ := smallerSideUnionList G₁ i j
  set R := fvnBranchSetRList G₁ D₁ S₁
  set R' := subsetByMask R (pairIdx % pow3k)
  rw [fvnStep_phase0_done G D i j k pow3k scanLim vcLim hscan_all pairIdx ans
    (D' := D') rfl (G₁ := G₁) rfl (D₁ := D₁) rfl (k₁ := k₁) rfl (R := R) rfl (R' := R') rfl]
  have h20 : (2 == 0) = false := rfl
  have h21 : (2 == 1) = false := rfl
  by_cases hD'le : D'.length ≤ k
  · simp only [hD'le, ↓reduceIte]
    by_cases hRok : (R.length ≤ 3 * k₁ && R'.length ≤ k₁) = true
    · simp only [hRok, ↓reduceIte]
      set G₂ := deleteVerts G₁ R'
      set k₂ := k₁ - R'.length
      set Q₂ := G₂.distinctVertices.filter (fun v =>
        !D₁.any (· == v) && (smallerSideUnionList G₂ i j).any (· == v))
      set X := D₁ ++ Q₂
      rw [fvnStep_phase1_done G D i j k pow3k scanLim vcLim hscan_all pairIdx R' ans
        (D' := D') rfl (G₁ := G₁) rfl (D₁ := D₁) rfl (G₂ := G₂) rfl (k₂ := k₂) rfl
        (Q₂ := Q₂) rfl (X := X) rfl]
      by_cases hQok : Q₂.length ≤ 2 * k₂
      · simp only [hQok, ↓reduceIte]
        by_cases hXle : X.length ≤ k₂
        · simp only [hXle, ↓reduceIte]
          rw [Function.iterate_succ_apply',
            fvnStep_phase2_iter G D i j k pow3k scanLim vcLim pairIdx R' true [] _ true
              vcLim le_rfl]
          unfold f fvnStep fvnFollow
          simp only [h20, h21, Bool.false_eq_true, ↓reduceIte, lt_irrefl, List.length_nil,
            Nat.not_lt_zero, Bool.true_or, D', hD'le, G₁, D₁, k₁, S₁, R, R', hRok, G₂, k₂,
            Q₂, hQok, X, vcSolve_of_le _ _ _ _ _ hXle, Bool.or_true]
        · have hklt : k₂ < X.length := Nat.lt_of_not_ge hXle
          simp only [hXle, ↓reduceIte]
          rw [Function.iterate_succ_apply',
            fvnStep_phase2_iter G D i j k pow3k scanLim vcLim pairIdx R' true X _ ans vcLim le_rfl]
          have hXlen : X.length ≤ D.length + 2 * k := by
            have hD₁le : D₁.length ≤ D.length := List.length_filter_le ..
            have : X.length = D₁.length + Q₂.length := List.length_append
            omega
          have hvc_eq := vcStep_ge_eq_vcSolve (G := restrictToVC G₂ X) (X := X) (i := i) (j := j)
            (k := k₂) (t := vcLim) hklt (hvc_all X.length hXlen k₂ (by omega))
          unfold f fvnStep fvnFollow
          simp only [h20, h21, Bool.false_eq_true, ↓reduceIte, lt_irrefl, D', G₁, D₁, k₁, S₁, R,
            R', G₂, k₂, Q₂, X, hklt, hD'le, hRok, hQok]
          rw [hvc_eq]
      · simp only [hQok, ↓reduceIte]
        rw [Function.iterate_succ_apply',
          fvnStep_phase2_iter G D i j k pow3k scanLim vcLim pairIdx R' true [] _ ans vcLim le_rfl]
        unfold f fvnStep fvnFollow
        simp only [h20, h21, Bool.false_eq_true, ↓reduceIte, lt_irrefl, List.length_nil,
          Nat.not_lt_zero, Bool.or_false, D', hD'le, G₁, D₁, k₁, S₁, R, R', hRok, G₂, k₂,
          Q₂, hQok]
    · have hRf := Bool.eq_false_iff.mpr hRok
      simp only [hRf, Bool.false_eq_true, ↓reduceIte]
      have hp1 : f^[scanLim + 1]
          ((pairIdx, 1, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) =
          ((pairIdx, 2, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) := by
        rw [Function.iterate_succ_apply',
          fvnStep_phase1_iter G D i j k pow3k scanLim vcLim pairIdx [] false ans scanLim le_rfl]
        unfold f fvnStep
        simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, lt_irrefl, Bool.false_eq_true]
      rw [hp1, Function.iterate_succ_apply',
        fvnStep_phase2_iter G D i j k pow3k scanLim vcLim pairIdx [] false [] _ ans vcLim le_rfl]
      unfold f fvnStep fvnFollow
      simp only [h20, h21, Bool.false_eq_true, ↓reduceIte, lt_irrefl, List.length_nil,
        Nat.not_lt_zero, Bool.or_false, D', hD'le, G₁, D₁, k₁, S₁, R, R', hRf]
  · simp only [hD'le, ↓reduceIte]
    have hp1 : f^[scanLim + 1]
        ((pairIdx, 1, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) =
        ((pairIdx, 2, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) := by
      rw [Function.iterate_succ_apply',
        fvnStep_phase1_iter G D i j k pow3k scanLim vcLim pairIdx [] false ans scanLim le_rfl]
      unfold f fvnStep
      simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, lt_irrefl, Bool.false_eq_true]
    rw [hp1, Function.iterate_succ_apply',
      fvnStep_phase2_iter G D i j k pow3k scanLim vcLim pairIdx [] false [] _ ans vcLim le_rfl]
    unfold f fvnStep fvnFollow
    simp only [h20, h21, Bool.false_eq_true, ↓reduceIte, lt_irrefl, List.length_nil,
      Nat.not_lt_zero, Bool.or_false, D', hD'le]

/-- Exact state after `q` full branches of `fvnStep`. -/
theorem fvnStep_branches_iter (G : Graph) (D : List ℕ) (i j k pow3k scanLim vcLim : ℕ)
    (hscan_all : ∀ H : Graph, (∀ v ∈ H.vertices, v ∈ G.vertices) → H.edges = G.edges →
      H.distinctVertices.length * 2 ^ degenBound H (degenOrder H) ≤ scanLim)
    (hvc_all : ∀ m ≤ D.length + 2 * k, ∀ krem ≤ k,
      (1 + m + 2 ^ m) ^ krem * 2 ^ m ≤ vcLim)
    (q : ℕ) :
    ∃ ans : Bool,
      (fvnStep G D i j k pow3k scanLim vcLim)^[q * ((scanLim + 1) + (scanLim + 1) + (vcLim + 1))]
        ((0, 0, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), false)) =
        ((q, 0, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) ∧
      (ans = true ↔ ∃ q' < q, fvnFollow G D i j k pow3k q' = true) := by
  induction q with
  | zero =>
    refine ⟨false, by simp, by simp⟩
  | succ q ih =>
    obtain ⟨ans, hst, hans⟩ := ih
    refine ⟨ans || fvnFollow G D i j k pow3k q, ?_, ?_⟩
    · rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, hst]
      exact fvnStep_one_branch G D i j k pow3k scanLim vcLim hscan_all hvc_all q ans
    · simp only [Bool.or_eq_true, hans]
      constructor
      · rintro (⟨q', hlt, hok⟩ | hok)
        · exact ⟨q', Nat.lt_succ_of_lt hlt, hok⟩
        · exact ⟨q, Nat.lt_succ_self q, hok⟩
      · rintro ⟨q', hlt, hok⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
        · exact Or.inl ⟨q', h, hok⟩
        · exact Or.inr hok

/-- Mid-branch structural invariant for `fvnStep` (for polynomial state-size bounds). -/
theorem fvnStep_branch_mid_inv (G : Graph) (D : List ℕ) (i j k pow3k scanLim vcLim : ℕ)
    (hDnd : D.Nodup) (hDmem : ∀ v ∈ D, v ∈ G.vertices)
    (hscan_all : ∀ H : Graph, (∀ v ∈ H.vertices, v ∈ G.vertices) → H.edges = G.edges →
      H.distinctVertices.length * 2 ^ degenBound H (degenOrder H) ≤ scanLim)
    (pairIdx : ℕ) (ans : Bool) {rem : ℕ}
    (hrem : rem < (scanLim + 1) + (scanLim + 1) + (vcLim + 1)) :
    let st := (fvnStep G D i j k pow3k scanLim vcLim)^[rem]
      ((pairIdx, 0, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans))
    let Xmax := D.length + 2 * k
    st.1.1 = pairIdx ∧ st.1.2.1 ≤ 2 ∧ st.1.2.2 ≤ max scanLim vcLim ∧
    st.2.1.1.1 ≤ G.distinctVertices.length ∧
    st.2.1.1.2.1 < 2 ^ degenBound G (degenOrder G) ∧
    st.2.1.1.2.2.Nodup ∧ (∀ v ∈ st.2.1.1.2.2, v ∈ G.vertices) ∧
    st.2.1.2.1.Nodup ∧ (∀ v ∈ st.2.1.2.1, v ∈ G.vertices) ∧
    st.2.2.1.Nodup ∧ (∀ v ∈ st.2.2.1, v ∈ G.vertices) ∧ st.2.2.1.length ≤ Xmax ∧
    st.2.2.2.1.1.length ≤ k ∧
    (∀ c ∈ st.2.2.2.1.1, c < 1 + Xmax + 2 ^ Xmax) ∧
    st.2.2.2.1.2.1 < 2 ^ Xmax := by
  set D' := subsetByMask D (pairIdx / pow3k)
  set G₁ := deleteVerts G D'
  set D₁ := D.filter (fun v => !D'.any (· == v))
  set k₁ := k - D'.length
  set R := fvnBranchSetRList G₁ D₁ (smallerSideUnionList G₁ i j)
  set R' := subsetByMask R (pairIdx % pow3k)
  by_cases h0 : rem ≤ scanLim
  · rw [fvnStep_phase0_iter G D i j k pow3k scanLim vcLim pairIdx ans rem h0]
    dsimp only
    by_cases hD'le : D'.length ≤ k
    · have hD'le' : (subsetByMask D (pairIdx / pow3k)).length ≤ k := hD'le
      simp only [hD'le', ↓reduceIte]
      have hpos := paddedScanStep_pos_le G₁ (degenOrder G₁) (degenBound G₁ (degenOrder G₁))
        (smallerSideUnionStep i j) [] rem
      have hacc := paddedScanStep_smallerSideUnion_inv G₁ i j rem
      have hord_le : (degenOrder G₁).length ≤ G.distinctVertices.length := by
        rw [length_degenOrder]; exact length_distinctVertices_deleteVerts_le G D'
      have hdeg_le : degenBound G₁ (degenOrder G₁) ≤ degenBound G (degenOrder G) := by
        rw [degenBound_eq_graphDegeneracy, degenBound_eq_graphDegeneracy]
        exact graphDegeneracy_deleteVerts_le G D'
      have hpow_le : 2 ^ degenBound G₁ (degenOrder G₁) ≤ 2 ^ degenBound G (degenOrder G) :=
        Nat.pow_le_pow_right (by omega) hdeg_le
      exact ⟨trivial, by omega, h0.trans (le_max_left _ _), hpos.1.trans hord_le,
        hpos.2.trans_le hpow_le, hacc.1,
        (fun v hv => (mem_deleteVerts_vertices.mp (hacc.2 v hv)).1),
        List.nodup_nil, (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h),
        Nat.zero_le _, Nat.zero_le _, (fun _ h => by cases h), Nat.two_pow_pos _⟩
    · have hD'le' : ¬ (subsetByMask D (pairIdx / pow3k)).length ≤ k := hD'le
      simp only [hD'le', ↓reduceIte]
      exact ⟨trivial, by omega, h0.trans (le_max_left _ _), Nat.zero_le _, Nat.two_pow_pos _,
        List.nodup_nil, (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h),
        List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _,
        (fun _ h => by cases h), Nat.two_pow_pos _⟩
  · -- After phase 0 (`rem ≥ scanLim + 1`)
    have hp0 := fvnStep_phase0_done G D i j k pow3k scanLim vcLim hscan_all pairIdx ans
      (D' := D') rfl (G₁ := G₁) rfl (D₁ := D₁) rfl (k₁ := k₁) rfl (R := R) rfl (R' := R') rfl
    have hR'nd : R'.Nodup :=
      (fvnBranchSetRList_basic G₁ D₁ _).1.sublist (subsetByMask_sublist R (pairIdx % pow3k))
    have hR'mem : ∀ v ∈ R', v ∈ G.vertices := fun v hv =>
      (mem_deleteVerts_vertices.mp
        ((fvnBranchSetRList_basic G₁ D₁ _).2 v ((subsetByMask_sublist R _).subset hv)).1).1
    by_cases h1 : rem ≤ (scanLim + 1) + scanLim
    · set tk1 := rem - (scanLim + 1)
      have htk1_le : tk1 ≤ scanLim := by omega
      have hrem1 : rem = tk1 + (scanLim + 1) := by dsimp only [tk1]; omega
      dsimp only
      rw [hrem1, Function.iterate_add_apply, hp0]
      by_cases hD'le : D'.length ≤ k
      · simp only [hD'le, ↓reduceIte]
        by_cases hRok : (R.length ≤ 3 * k₁ && R'.length ≤ k₁) = true
        · simp only [hRok, ↓reduceIte]
          rw [fvnStep_phase1_iter G D i j k pow3k scanLim vcLim pairIdx R' true ans tk1 htk1_le]
          dsimp only
          simp only [↓reduceIte]
          set G₂ := deleteVerts G₁ R'
          have hpos := paddedScanStep_pos_le G₂ (degenOrder G₂) (degenBound G₂ (degenOrder G₂))
            (smallerSideUnionStep i j) [] tk1
          have hacc := paddedScanStep_smallerSideUnion_inv G₂ i j tk1
          have hord_le : (degenOrder G₂).length ≤ G.distinctVertices.length := by
            rw [length_degenOrder]
            exact (length_distinctVertices_deleteVerts_le G₁ R').trans
              (length_distinctVertices_deleteVerts_le G D')
          have hdeg_le : degenBound G₂ (degenOrder G₂) ≤ degenBound G (degenOrder G) := by
            rw [degenBound_eq_graphDegeneracy, degenBound_eq_graphDegeneracy]
            exact (graphDegeneracy_deleteVerts_le G₁ R').trans (graphDegeneracy_deleteVerts_le G D')
          have hpow_le : 2 ^ degenBound G₂ (degenOrder G₂) ≤ 2 ^ degenBound G (degenOrder G) :=
            Nat.pow_le_pow_right (by omega) hdeg_le
          exact ⟨trivial, by omega, htk1_le.trans (le_max_left _ _), hpos.1.trans hord_le,
            hpos.2.trans_le hpow_le, hacc.1,
            (fun v hv => (mem_deleteVerts_vertices.mp
              (mem_deleteVerts_vertices.mp (hacc.2 v hv)).1).1),
            hR'nd, hR'mem, List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _,
            (fun _ h => by cases h), Nat.two_pow_pos _⟩
        · have hRf := Bool.eq_false_iff.mpr hRok
          simp only [hRf, Bool.false_eq_true, ↓reduceIte]
          rw [fvnStep_phase1_iter G D i j k pow3k scanLim vcLim pairIdx [] false ans tk1 htk1_le]
          dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, by omega, htk1_le.trans (le_max_left _ _), Nat.zero_le _,
            Nat.two_pow_pos _, List.nodup_nil, (fun _ h => by cases h), List.nodup_nil,
            (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _,
            Nat.zero_le _, (fun _ h => by cases h), Nat.two_pow_pos _⟩
      · simp only [hD'le, ↓reduceIte]
        rw [fvnStep_phase1_iter G D i j k pow3k scanLim vcLim pairIdx [] false ans tk1 htk1_le]
        dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, by omega, htk1_le.trans (le_max_left _ _), Nat.zero_le _, Nat.two_pow_pos _,
          List.nodup_nil, (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h),
          List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _,
          (fun _ h => by cases h), Nat.two_pow_pos _⟩
    · -- Phase 2 (`rem ≥ 2 * (scanLim + 1)`)
      set tk2 := rem - ((scanLim + 1) + (scanLim + 1))
      have htk2_le : tk2 ≤ vcLim := by omega
      have hrem2 : rem = tk2 + ((scanLim + 1) + (scanLim + 1)) := by dsimp only [tk2]; omega
      dsimp only
      rw [hrem2, Function.iterate_add_apply (f := fvnStep G D i j k pow3k scanLim vcLim) (m := tk2),
        Function.iterate_add_apply (f := fvnStep G D i j k pow3k scanLim vcLim)
          (m := scanLim + 1) (n := scanLim + 1), hp0]
      by_cases hD'le : D'.length ≤ k
      · simp only [hD'le, ↓reduceIte]
        by_cases hRok : (R.length ≤ 3 * k₁ && R'.length ≤ k₁) = true
        · simp only [hRok, ↓reduceIte]
          set G₂ := deleteVerts G₁ R'
          set k₂ := k₁ - R'.length
          set Q₂ := G₂.distinctVertices.filter (fun v =>
            !D₁.any (· == v) && (smallerSideUnionList G₂ i j).any (· == v))
          set X := D₁ ++ Q₂
          rw [fvnStep_phase1_done G D i j k pow3k scanLim vcLim hscan_all pairIdx R' ans
            (D' := D') rfl (G₁ := G₁) rfl (D₁ := D₁) rfl (G₂ := G₂) rfl (k₂ := k₂) rfl
            (Q₂ := Q₂) rfl (X := X) rfl]
          by_cases hQok : Q₂.length ≤ 2 * k₂
          · simp only [hQok, ↓reduceIte]
            by_cases hXle : X.length ≤ k₂
            · simp only [hXle, ↓reduceIte]
              rw [fvnStep_phase2_iter G D i j k pow3k scanLim vcLim pairIdx R' true [] _ true
                tk2 htk2_le]
              dsimp only; simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
              exact ⟨trivial, le_rfl, htk2_le.trans (le_max_right _ _), Nat.zero_le _,
                Nat.two_pow_pos _, List.nodup_nil, (fun _ h => by cases h), hR'nd, hR'mem,
                List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _,
                (fun _ h => by cases h), Nat.two_pow_pos _⟩
            · have hklt : k₂ < X.length := Nat.lt_of_not_ge hXle
              simp only [hXle, ↓reduceIte]
              rw [fvnStep_phase2_iter G D i j k pow3k scanLim vcLim pairIdx R' true X _ ans
                tk2 htk2_le]
              dsimp only; simp only [D', k₁, k₂, hklt, ↓reduceIte]
              have hD₁_nd : D₁.Nodup := hDnd.filter _
              have hQ₂_nd : Q₂.Nodup := (Graph.nodup_distinctVertices G₂).filter _
              have hdisj_DQ : ∀ a ∈ D₁, ∀ b ∈ Q₂, a ≠ b := by
                intro a ha b hb heq; subst heq
                have hnot := (List.mem_filter.mp hb).2
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
                  beq_iff_eq] at hnot
                exact hnot.1 a ha rfl
              have hXnd : X.Nodup := List.nodup_append.mpr ⟨hD₁_nd, hQ₂_nd, hdisj_DQ⟩
              have hXmem : ∀ v ∈ X, v ∈ G.vertices := by
                intro v hv
                rcases List.mem_append.mp hv with h | h
                · exact hDmem v (List.mem_filter.mp h).1
                · exact (mem_deleteVerts_vertices.mp (mem_deleteVerts_vertices.mp
                    (Graph.mem_distinctVertices.mp (List.mem_filter.mp h).1)).1).1
              have hXlen : X.length ≤ D.length + 2 * k := by
                have hD₁le : D₁.length ≤ D.length := List.length_filter_le ..
                have : X.length = D₁.length + Q₂.length := List.length_append
                omega
              have hsp := vcStep_spec (restrictToVC G₂ X) X i j
                (1 + X.length + 2 ^ X.length) (2 ^ X.length) k₂ (Nat.two_pow_pos _) tk2
              have hvc_len : ((vcStep (restrictToVC G₂ X) X i j
                  (1 + X.length + 2 ^ X.length) (2 ^ X.length))^[tk2]
                  (List.replicate k₂ 0, 0, true, false)).1.length = k₂ := by
                rw [hsp.1]; simpa using length_iterate_nextOdometer _ _ (List.replicate k₂ 0)
              have hvc_lt : ∀ c ∈ ((vcStep (restrictToVC G₂ X) X i j
                  (1 + X.length + 2 ^ X.length) (2 ^ X.length))^[tk2]
                  (List.replicate k₂ 0, 0, true, false)).1,
                  c < 1 + (D.length + 2 * k) + 2 ^ (D.length + 2 * k) := by
                rw [hsp.1]; intro c hc
                have h1 := iterate_nextOdometer_lt (by omega : 1 ≤ 1 + X.length + 2 ^ X.length) _
                  (fun d hd => by rw [(List.mem_replicate.mp hd).2]; omega) c hc
                have hpow : 2 ^ X.length ≤ 2 ^ (D.length + 2 * k) :=
                  Nat.pow_le_pow_right (by omega) hXlen
                omega
              have hvc_mask : ((vcStep (restrictToVC G₂ X) X i j
                  (1 + X.length + 2 ^ X.length) (2 ^ X.length))^[tk2]
                  (List.replicate k₂ 0, 0, true, false)).2.1 < 2 ^ (D.length + 2 * k) := by
                rw [hsp.2.1]
                exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
                  (Nat.pow_le_pow_right (by omega) hXlen)
              refine ⟨trivial, le_rfl, htk2_le.trans (le_max_right _ _), Nat.zero_le _,
                Nat.two_pow_pos _, List.nodup_nil, (fun _ h => by cases h), hR'nd, hR'mem,
                hXnd, hXmem, hXlen, ?_, hvc_lt, hvc_mask⟩
              change ((vcStep (restrictToVC G₂ X) X i j
                (1 + X.length + 2 ^ X.length) (2 ^ X.length))^[tk2]
                (List.replicate k₂ 0, 0, true, false)).1.length ≤ k
              omega
          · simp only [hQok, ↓reduceIte]
            rw [fvnStep_phase2_iter G D i j k pow3k scanLim vcLim pairIdx R' true [] _ ans
              tk2 htk2_le]
            dsimp only; simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
            exact ⟨trivial, le_rfl, htk2_le.trans (le_max_right _ _), Nat.zero_le _,
              Nat.two_pow_pos _, List.nodup_nil, (fun _ h => by cases h), hR'nd, hR'mem,
              List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _,
              (fun _ h => by cases h), Nat.two_pow_pos _⟩
        · have hRf := Bool.eq_false_iff.mpr hRok
          simp only [hRf, Bool.false_eq_true, ↓reduceIte]
          have hp1 : (fvnStep G D i j k pow3k scanLim vcLim)^[scanLim + 1]
              ((pairIdx, 1, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) =
              ((pairIdx, 2, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) := by
            rw [Function.iterate_succ_apply',
              fvnStep_phase1_iter G D i j k pow3k scanLim vcLim pairIdx [] false ans scanLim le_rfl]
            unfold fvnStep
            simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, lt_irrefl, Bool.false_eq_true]
          rw [hp1, fvnStep_phase2_iter G D i j k pow3k scanLim vcLim pairIdx [] false [] _ ans
            tk2 htk2_le]
          dsimp only; simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
          exact ⟨trivial, le_rfl, htk2_le.trans (le_max_right _ _), Nat.zero_le _,
            Nat.two_pow_pos _, List.nodup_nil, (fun _ h => by cases h), List.nodup_nil,
            (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _,
            Nat.zero_le _, (fun _ h => by cases h), Nat.two_pow_pos _⟩
      · simp only [hD'le, ↓reduceIte]
        have hp1 : (fvnStep G D i j k pow3k scanLim vcLim)^[scanLim + 1]
            ((pairIdx, 1, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) =
            ((pairIdx, 2, 0), ((0, 0, []), ([], false)), ([], ([], 0, true, false), ans)) := by
          rw [Function.iterate_succ_apply',
            fvnStep_phase1_iter G D i j k pow3k scanLim vcLim pairIdx [] false ans scanLim le_rfl]
          unfold fvnStep
          simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, lt_irrefl, Bool.false_eq_true]
        rw [hp1, fvnStep_phase2_iter G D i j k pow3k scanLim vcLim pairIdx [] false [] _ ans
          tk2 htk2_le]
        dsimp only; simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
        exact ⟨trivial, le_rfl, htk2_le.trans (le_max_right _ _), Nat.zero_le _, Nat.two_pow_pos _,
          List.nodup_nil, (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h),
          List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _,
          (fun _ h => by cases h), Nat.two_pow_pos _⟩

/-! ### Public equation lemmas for downstream polynomial-time proofs -/

theorem fvnBranchSetRList_eq (G : Graph) (D S : List ℕ) :
    fvnBranchSetRList G D S =
      G.distinctVertices.filter (fun v =>
        !D.any (· == v) &&
        decide (3 ≤ (G.distinctVertices.filter (fun u =>
          !D.any (· == u) && (u == v || G.adjBool v u) && S.any (· == u))).length)) := by
  rfl

theorem fvnStep_eq (G : Graph) (D : List ℕ) (i j k pow3k scanLim vcLim : ℕ) (st : FVNState) :
    fvnStep G D i j k pow3k scanLim vcLim st =
      let pairIdx := st.1.1
      let phase := st.1.2.1
      let tick := st.1.2.2
      let sc := st.2.1.1
      let R' := st.2.1.2.1
      let active := st.2.1.2.2
      let vcX := st.2.2.1
      let vcSt := st.2.2.2.1
      let ans := st.2.2.2.2
      let maskD := pairIdx / pow3k
      let maskR := pairIdx % pow3k
      let D' := subsetByMask D maskD
      let G₁ := deleteVerts G D'
      let D₁ := D.filter (fun v => !D'.any (· == v))
      if phase == 0 then
        if tick < scanLim then
          let sc' := if D'.length ≤ k then
            let ord₁ := degenOrder G₁
            paddedScanStep G₁ ord₁ (degenBound G₁ ord₁) (smallerSideUnionStep i j) sc
          else sc
          ((pairIdx, 0, tick + 1), (sc', (R', active)), (vcX, vcSt, ans))
        else
          if D'.length ≤ k then
            let k₁ := k - D'.length
            let R := fvnBranchSetRList G₁ D₁ sc.2.2
            let R'new := subsetByMask R maskR
            if R.length ≤ 3 * k₁ && R'new.length ≤ k₁ then
              ((pairIdx, 1, 0), ((0, 0, []), (R'new, true)), (vcX, vcSt, ans))
            else
              ((pairIdx, 1, 0), ((0, 0, []), ([], false)), (vcX, vcSt, ans))
          else
            ((pairIdx, 1, 0), ((0, 0, []), ([], false)), (vcX, vcSt, ans))
      else if phase == 1 then
        if tick < scanLim then
          let sc' := if active then
            let G₂ := deleteVerts G₁ R'
            let ord₂ := degenOrder G₂
            paddedScanStep G₂ ord₂ (degenBound G₂ ord₂) (smallerSideUnionStep i j) sc
          else sc
          ((pairIdx, 1, tick + 1), (sc', (R', active)), (vcX, vcSt, ans))
        else
          if active then
            let G₂ := deleteVerts G₁ R'
            let k₂ := k - D'.length - R'.length
            let Q₂ := G₂.distinctVertices.filter (fun v => !D₁.any (· == v) && sc.2.2.any (· == v))
            if Q₂.length ≤ 2 * k₂ then
              let X := D₁ ++ Q₂
              if X.length ≤ k₂ then
                ((pairIdx, 2, 0), ((0, 0, []), (R', active)), ([], ([], 0, true, false), true))
              else
                ((pairIdx, 2, 0), ((0, 0, []), (R', active)),
                  (X, (List.replicate k₂ 0, 0, true, false), ans))
            else
              ((pairIdx, 2, 0), ((0, 0, []), (R', active)), ([], ([], 0, true, false), ans))
          else
            ((pairIdx, 2, 0), ((0, 0, []), (R', active)), ([], ([], 0, true, false), ans))
      else
        if tick < vcLim then
          let G₂ := deleteVerts G₁ R'
          let k₂ := k - D'.length - R'.length
          let vcSt' := if k₂ < vcX.length then
            vcStep (restrictToVC G₂ vcX) vcX i j (1 + vcX.length + 2 ^ vcX.length) (2 ^ vcX.length)
              vcSt
          else vcSt
          ((pairIdx, 2, tick + 1), (sc, (R', active)), (vcX, vcSt', ans))
        else
          ((pairIdx + 1, 0, 0), ((0, 0, []), ([], false)),
            ([], ([], 0, true, false), ans || vcSt.2.2.2)) := by
  rfl

end Papers.arxiv_2308_00501
