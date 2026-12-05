module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Trinity Vittadello, "Transformations
   on hypergraph families", arXiv:2309.13641 (v1), https://arxiv.org/abs/2309.13641v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13641.HyperedgeExamples

/-!
# Combined Hypergraph–Hyperedge Addition Hypergraph Transformations

This module formalizes Section 3.2.3 (`subsubsec:Transformations_Ex_HGHE`, `main.tex`, lines
746-787) of Sean Trinity Vittadello, *Transformations on hypergraph families*
(`arXiv:2309.13641v1`), under standard Lean axioms.

It develops the hypergraph–hyperedge addition partial transformation `partialCombinedAdd`
(`π^{++}_{W,H}`, `def:HGHEaddT`), the `W–H`-closedness predicate `IsWHClosedAdd`, the
distinguished collection `combinedAddDist` (`𝒮^{++}`), the maximal subsets
`combinedAddMaxSubset` (`D^{++}_X`), the hypergraph transformation `combinedAddHT`
(`prop:HGHEtadd`), the exact necessary and sufficient condition
`isHypergraphTransform_partialCombinedAdd_iff`, and a concrete `Fin 5` non-vacuity witness.

## Main declarations

- `Papers.arxiv_2309_13641.partialCombinedAdd`: the partial transformation `π^{++}_{W,H}`
  (`def:HGHEaddT`).
- `Papers.arxiv_2309_13641.IsWHClosedAdd`: `W`–`H`-closedness for addition.
- `Papers.arxiv_2309_13641.combinedAddDist`, `combinedAddMaxSubset`, `combinedAddHT`:
  the hypergraph–hyperedge addition hypergraph transformation `𝒯^{++}_{W,H}` (`prop:HGHEtadd`).
- `Papers.arxiv_2309_13641.combinedAdd_sharp_iff`,
  `Papers.arxiv_2309_13641.isHypergraphTransform_partialCombinedAdd_iff`: sharp necessary and
  sufficient condition for `(partialCombinedAdd H W 𝔛, combinedAddDist H W 𝔛)` to form a
  hypergraph transformation under the standing assumptions.
- `Papers.arxiv_2309_13641.exists_nontrivial_combinedAdd_witness`: concrete `Fin 5` non-vacuity
  witness exercising bridging hyperedge addition, bystander components, both fixed-point modes,
  and necessity of the sharp condition.

## Source correspondence and mathematical notes

- In `main.tex` (`arXiv:2309.13641v1`, lines 765-779), Proposition `prop:HGHEtadd` omits the
  additional hypothesis `𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges`
  (equivalently, `∀ X ∈ 𝔛, (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) → Disjoint H (X.oplus W).edges →
  X.meetEdges H ≠ FinHypergraph.null`). When `𝔛.Nonempty`, `∀ e ∈ H, e.verts ⊆ W.verts`, and
  `Disjoint H W.edges` all hold alongside `W ≠ null` and `∀ X ∈ 𝔛, W.VertDisjoint X`, every
  `X ∈ 𝔛` satisfies `X.meetEdges H = null` and hence `D^{++}_X = ∅ = S^{++}_X`, while
  `π^{++}_{W,H}(X) = (X ⊕ W) ⊞ H ≠ X` because `V(W) ≠ ∅` is disjoint from `V(X)`, violating
  preservation of the direct-sum decomposition. Both sufficiency (`combinedAddHT`) and necessity
  (`isHypergraphTransform_partialCombinedAdd_iff`) are proved below.
-/

public section

namespace Papers.arxiv_2309_13641

open scoped Finset

/-! ### `π^{++}_{W,H}` and `W–H`-Closedness (`main.tex`, lines 749-763) -/

section PartialAndClosed

variable {V M : Type*} {loops : Bool}

/-- The hypergraph–hyperedge addition partial transformation
`π^{++}_{W,H} : 𝔛 → FinHypergraph V M loops` (`def:HGHEaddT`, `main.tex`, lines 749-759). -/
noncomputable def partialCombinedAdd (H : Finset (TaggedEdge V M loops))
    (W : FinHypergraph V M loops) (𝔛 : Set (FinHypergraph V M loops)) :
    PartialTransform V M loops where
  dom := 𝔛
  toFun X :=
    let _ := Classical.propDecidable
      ((∀ e ∈ H, e.verts ⊆ (X.1.oplus W).verts) ∧ Disjoint H (X.1.oplus W).edges)
    if h : (∀ e ∈ H, e.verts ⊆ (X.1.oplus W).verts) ∧ Disjoint H (X.1.oplus W).edges then
      (X.1.oplus W).edgeXor H h.1
    else X.1

lemma partialCombinedAdd_def (H : Finset (TaggedEdge V M loops))
    (W : FinHypergraph V M loops) (𝔛 : Set (FinHypergraph V M loops)) :
    partialCombinedAdd H W 𝔛 =
      { dom := 𝔛
        toFun := fun X ↦
          let _ := Classical.propDecidable
            ((∀ e ∈ H, e.verts ⊆ (X.1.oplus W).verts) ∧ Disjoint H (X.1.oplus W).edges)
          if h : (∀ e ∈ H, e.verts ⊆ (X.1.oplus W).verts) ∧
              Disjoint H (X.1.oplus W).edges then
            (X.1.oplus W).edgeXor H h.1
          else X.1 } := by rfl

@[simp, grind =] theorem partialCombinedAdd_dom (H : Finset (TaggedEdge V M loops))
    (W : FinHypergraph V M loops) (𝔛 : Set (FinHypergraph V M loops)) :
    (partialCombinedAdd H W 𝔛).dom = 𝔛 := by rfl

@[simp, grind =] theorem partialCombinedAdd_apply (H : Finset (TaggedEdge V M loops))
    (W : FinHypergraph V M loops) (𝔛 : Set (FinHypergraph V M loops))
    {X : FinHypergraph V M loops} (hX : X ∈ (partialCombinedAdd H W 𝔛).dom) :
    (partialCombinedAdd H W 𝔛).apply X hX =
      (let _ := Classical.propDecidable
        ((∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges)
       if h : (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges then
         (X.oplus W).edgeXor H h.1
       else X) := by rfl

theorem partialCombinedAdd_apply_of_cond {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    {X : FinHypergraph V M loops} (hX : X ∈ (partialCombinedAdd H W 𝔛).dom)
    (hsub : ∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) (hdisj : Disjoint H (X.oplus W).edges) :
    (partialCombinedAdd H W 𝔛).apply X hX = (X.oplus W).edgeXor H hsub := by
  classical
  rw [partialCombinedAdd_apply, Subsingleton.elim (Classical.propDecidable _) inferInstance]
  split_ifs with h
  · rfl
  · exact absurd ⟨hsub, hdisj⟩ h

theorem partialCombinedAdd_apply_of_not_cond {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    {X : FinHypergraph V M loops} (hX : X ∈ (partialCombinedAdd H W 𝔛).dom)
    (hnot : ¬ ((∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges)) :
    (partialCombinedAdd H W 𝔛).apply X hX = X := by
  classical
  rw [partialCombinedAdd_apply, Subsingleton.elim (Classical.propDecidable _) inferInstance]
  split_ifs; rfl

theorem partialCombinedAdd_apply_of_not_subset {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    {X : FinHypergraph V M loops} (hX : X ∈ (partialCombinedAdd H W 𝔛).dom)
    (hnotsub : ¬ ∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) :
    (partialCombinedAdd H W 𝔛).apply X hX = X :=
  partialCombinedAdd_apply_of_not_cond hX fun h ↦ hnotsub h.1

theorem partialCombinedAdd_apply_of_not_disjoint {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    {X : FinHypergraph V M loops} (hX : X ∈ (partialCombinedAdd H W 𝔛).dom)
    (hndisj : ¬ Disjoint H (X.oplus W).edges) :
    (partialCombinedAdd H W 𝔛).apply X hX = X :=
  partialCombinedAdd_apply_of_not_cond hX fun h ↦ hndisj h.2

/-- `𝔛` is *$W$–$H$-closed for addition* if whenever `X ∈ 𝔛`, `⋃ H ⊆ V(X ⊕ W)`,
`Disjoint H (X ⊕ W).edges`, and `X.meetEdges H ≠ FinHypergraph.null`, we have
`X.meetEdges H ∈ 𝔛` (`main.tex`, lines 761-763). -/
def IsWHClosedAdd (H : Finset (TaggedEdge V M loops)) (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : Prop :=
  ∀ X ∈ 𝔛, (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) → Disjoint H (X.oplus W).edges →
    X.meetEdges H ≠ FinHypergraph.null → X.meetEdges H ∈ 𝔛

lemma isWHClosedAdd_def (H : Finset (TaggedEdge V M loops)) (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) :
    IsWHClosedAdd H W 𝔛 ↔
      ∀ X ∈ 𝔛, (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) → Disjoint H (X.oplus W).edges →
        X.meetEdges H ≠ FinHypergraph.null → X.meetEdges H ∈ 𝔛 := Iff.rfl

@[simp, grind =] theorem isWHClosedAdd_iff {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)} :
    IsWHClosedAdd H W 𝔛 ↔
      ∀ X ∈ 𝔛, (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) → Disjoint H (X.oplus W).edges →
        X.meetEdges H ≠ FinHypergraph.null → X.meetEdges H ∈ 𝔛 := Iff.rfl

theorem IsWHClosedAdd.meetEdges_mem {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    (hclosed : IsWHClosedAdd H W 𝔛) {X : FinHypergraph V M loops} (hX : X ∈ 𝔛)
    (hsub : ∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) (hdisj : Disjoint H (X.oplus W).edges)
    (hne : X.meetEdges H ≠ FinHypergraph.null) : X.meetEdges H ∈ 𝔛 :=
  hclosed X hX hsub hdisj hne

end PartialAndClosed

/-! ### Distinguished Collection `𝒮^{++}`, `D^{++}_X`, and Sharp Condition -/

section CombinedDistAndMax

variable {V M : Type*} {loops : Bool}

private lemma edgeXor_congr_left {H : Finset (TaggedEdge V M loops)}
    {A B : FinHypergraph V M loops} (hAB : A = B)
    (hA : ∀ e ∈ H, e.verts ⊆ A.verts) (hB : ∀ e ∈ H, e.verts ⊆ B.verts) :
    A.edgeXor H hA = B.edgeXor H hB := by subst hAB; rfl

private lemma partialTransform_apply_congr {π₁ π₂ : PartialTransform V M loops}
    (heq : π₁ = π₂) {X : FinHypergraph V M loops} (h₁ : X ∈ π₁.dom) (h₂ : X ∈ π₂.dom) :
    π₁.apply X h₁ = π₂.apply X h₂ := by subst heq; rfl

private lemma oplus_edges_subset_of_isStrongSub {S X W : FinHypergraph V M loops}
    (hsub : S.IsStrongSub X) : (S.oplus W).edges ⊆ (X.oplus W).edges := fun _ he ↦ by
  rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_edges_iff] at he ⊢
  exact he.imp (fun heS ↦ hsub.2 heS) id

private lemma subset_meetEdges_oplus_verts {X W : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} (hsub : ∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) :
    ∀ e ∈ H, e.verts ⊆ ((X.meetEdges H).oplus W).verts := by
  intro e he v hv
  have hvXW := hsub e he hv
  rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff] at hvXW ⊢
  rcases hvXW with hvX | hvW
  · left
    have hvC : v ∈ (X.componentOf v).verts :=
      FinHypergraph.mem_componentOf_verts_iff.mpr (FinHypergraph.VertConnected.refl hvX)
    have hC : X.componentOf v ∈ (X.meetEdges H).components :=
      FinHypergraph.mem_meetEdges_components_iff.mpr
        ⟨FinHypergraph.componentOf_mem_components hvX, e, he,
          Finset.not_disjoint_iff.mpr ⟨v, hv, hvC⟩⟩
    rw [FinHypergraph.eq_directSum_components (X.meetEdges H),
      FinHypergraph.mem_directSum_verts_iff]
    exact ⟨X.componentOf v, hC, hvC⟩
  · exact Or.inr hvW

/-- The distinguished hypergraph collection `𝒮^{++}` for `combinedAddHT` (`prop:HGHEtadd`,
`main.tex`, line 768). -/
def combinedAddDist (H : Finset (TaggedEdge V M loops)) (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : Set (FinHypergraph V M loops) :=
  { S | ∃ X ∈ 𝔛, (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
    X.meetEdges H ≠ FinHypergraph.null ∧ S = X.meetEdges H }

lemma combinedAddDist_def (H : Finset (TaggedEdge V M loops)) (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) :
    combinedAddDist H W 𝔛 =
      { S | ∃ X ∈ 𝔛, (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
        X.meetEdges H ≠ FinHypergraph.null ∧ S = X.meetEdges H } := by rfl

@[simp, grind =] theorem mem_combinedAddDist_iff {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    {S : FinHypergraph V M loops} :
    S ∈ combinedAddDist H W 𝔛 ↔
      ∃ X ∈ 𝔛, (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
        X.meetEdges H ≠ FinHypergraph.null ∧ S = X.meetEdges H := by rfl

theorem combinedAddDist_subset_dom {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    (hclosed : IsWHClosedAdd H W 𝔛) : combinedAddDist H W 𝔛 ⊆ 𝔛 := by
  rintro S ⟨X, hX, hsub, hdisj, hne, rfl⟩; exact hclosed X hX hsub hdisj hne

theorem null_notMem_combinedAddDist (H : Finset (TaggedEdge V M loops))
    (W : FinHypergraph V M loops) (𝔛 : Set (FinHypergraph V M loops)) :
    FinHypergraph.null ∉ combinedAddDist H W 𝔛 := by
  rintro ⟨X, _, _, _, hne, hEq⟩; exact hne hEq.symm

theorem mem_combinedAddDist_iff_self {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    (hclosed : IsWHClosedAdd H W 𝔛) {S : FinHypergraph V M loops} :
    S ∈ combinedAddDist H W 𝔛 ↔
      S ∈ 𝔛 ∧ (∀ e ∈ H, e.verts ⊆ (S.oplus W).verts) ∧ Disjoint H (S.oplus W).edges ∧
        S ≠ FinHypergraph.null ∧ S = S.meetEdges H := by
  refine ⟨?_, fun ⟨hS, hsub, hdisj, hne, hmeet⟩ ↦ ⟨S, hS, hsub, hdisj, hmeet ▸ hne, hmeet⟩⟩
  rintro ⟨X, hX, hsub, hdisj, hne, rfl⟩
  exact ⟨hclosed X hX hsub hdisj hne, subset_meetEdges_oplus_verts hsub,
    Finset.disjoint_of_subset_right
      (oplus_edges_subset_of_isStrongSub (X.meetEdges_isStrongSub H)) hdisj,
    hne, (X.meetEdges_idemp H).symm⟩

/-- The `𝒮^{++}`-maximal subset `D^{++}_X` for `combinedAddHT` (`prop:HGHEtadd`, `main.tex`,
lines 771-777). -/
noncomputable def combinedAddMaxSubset (H : Finset (TaggedEdge V M loops))
    (W X : FinHypergraph V M loops) : Finset (FinHypergraph V M loops) :=
  let _ := Classical.propDecidable
    ((∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
      X.meetEdges H ≠ FinHypergraph.null)
  if (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
      X.meetEdges H ≠ FinHypergraph.null then
    {X.meetEdges H}
  else ∅

lemma combinedAddMaxSubset_def (H : Finset (TaggedEdge V M loops))
    (W X : FinHypergraph V M loops) :
    combinedAddMaxSubset H W X =
      (let _ := Classical.propDecidable
        ((∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
          X.meetEdges H ≠ FinHypergraph.null)
       if (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
           X.meetEdges H ≠ FinHypergraph.null then
         {X.meetEdges H}
       else ∅) := by rfl

@[simp, grind =] theorem mem_combinedAddMaxSubset_iff {H : Finset (TaggedEdge V M loops)}
    {W X S : FinHypergraph V M loops} :
    S ∈ combinedAddMaxSubset H W X ↔
      ((∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
        X.meetEdges H ≠ FinHypergraph.null) ∧ S = X.meetEdges H := by
  classical
  rw [combinedAddMaxSubset_def, Subsingleton.elim (Classical.propDecidable _) inferInstance]
  split_ifs with h
  · rw [Finset.mem_singleton]; exact ⟨fun hs ↦ ⟨h, hs⟩, And.right⟩
  · simp [h]

theorem combinedAddMaxSubset_of_cond {H : Finset (TaggedEdge V M loops)}
    {W X : FinHypergraph V M loops} (hsub : ∀ e ∈ H, e.verts ⊆ (X.oplus W).verts)
    (hdisj : Disjoint H (X.oplus W).edges) (hne : X.meetEdges H ≠ FinHypergraph.null) :
    combinedAddMaxSubset H W X = {X.meetEdges H} := by
  ext S; rw [mem_combinedAddMaxSubset_iff, Finset.mem_singleton]
  exact ⟨And.right, fun hs ↦ ⟨⟨hsub, hdisj, hne⟩, hs⟩⟩

theorem combinedAddMaxSubset_of_not_cond {H : Finset (TaggedEdge V M loops)}
    {W X : FinHypergraph V M loops}
    (hnot : ¬ ((∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
      X.meetEdges H ≠ FinHypergraph.null)) :
    combinedAddMaxSubset H W X = ∅ := by
  ext S; simp [hnot]

private lemma compDisjoint_oplus_edgeXor_of_eq_meetEdges {S W : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} (hsub : ∀ e ∈ H, e.verts ⊆ (S.oplus W).verts)
    (hdisjE : Disjoint H (S.oplus W).edges) (hmeet : S = S.meetEdges H) :
    S.CompDisjoint ((S.oplus W).edgeXor H hsub) := by
  rw [FinHypergraph.compDisjoint_iff, Finset.disjoint_left]; intro C hCS hCXor
  obtain ⟨_, e, heH, hndisj⟩ := FinHypergraph.mem_meetEdges_components_iff.mp (hmeet ▸ hCS)
  have heNotIn : e ∉ (S.oplus W).edges := Finset.disjoint_left.mp hdisjE heH
  have heXor : e ∈ ((S.oplus W).edgeXor H hsub).edges :=
    FinHypergraph.mem_edgeXor_edges_iff.mpr (Or.inr ⟨heH, heNotIn⟩)
  have hCsub : C.components ⊆ ((S.oplus W).edgeXor H hsub).components := by
    rw [(FinHypergraph.mem_components_isConnected hCXor).components_eq_singleton]
    exact Finset.singleton_subset_iff.mpr hCXor
  have heC : e ∈ C.edges :=
    FinHypergraph.mem_edges_of_components_subset_of_not_disjoint hCsub heXor hndisj
  exact heNotIn (by
    rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_edges_iff]
    exact Or.inl ((FinHypergraph.mem_components_isStrongSub hCS).2 heC))

private lemma meetEdges_eq_of_components_subset_oplus {S X W : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} (hdisjX : W.VertDisjoint X)
    (hmeet : S = S.meetEdges H) (hsubSW : ∀ e ∈ H, e.verts ⊆ (S.oplus W).verts)
    (hcomp : S.components ⊆ X.components) :
    X.meetEdges H = S ∧ ∀ e ∈ H, e.verts ⊆ (X.oplus W).verts := by
  refine ⟨?_, fun e he v hv ↦ ?_⟩
  · apply FinHypergraph.eq_of_components_eq; ext C
    rw [FinHypergraph.mem_meetEdges_components_iff]
    refine ⟨fun ⟨hCX, e, heH, hndisj⟩ ↦ ?_, fun hCS ↦ ?_⟩
    · obtain ⟨v, hve, hvC⟩ := Finset.not_disjoint_iff.mp hndisj
      have hvNotW : v ∉ W.verts :=
        Finset.disjoint_right.mp hdisjX ((FinHypergraph.mem_components_isStrongSub hCX).1 hvC)
      have hvSW := hsubSW e heH hve
      rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff] at hvSW
      have hvS : v ∈ S.verts := hvSW.resolve_right hvNotW
      rw [FinHypergraph.eq_directSum_components S, FinHypergraph.mem_directSum_verts_iff] at hvS
      obtain ⟨C', hC'S, hvC'⟩ := hvS
      exact (FinHypergraph.mem_components_verts_disjoint_or_eq hCX (hcomp hC'S)).resolve_left
        (Finset.not_disjoint_iff.mpr ⟨v, hvC, hvC'⟩) ▸ hC'S
    · obtain ⟨_, e, heH, hndisj⟩ := FinHypergraph.mem_meetEdges_components_iff.mp (hmeet ▸ hCS)
      exact ⟨hcomp hCS, e, heH, hndisj⟩
  · have hvSW := hsubSW e he hv
    rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff] at hvSW ⊢
    exact hvSW.imp (fun hvS ↦ (FinHypergraph.isStrongSub_of_components_subset hcomp).1 hvS) id

private lemma disjoint_oplus_edges_of_components_subset {S X W : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} (hdisjX : W.VertDisjoint X)
    (hsubSW : ∀ e ∈ H, e.verts ⊆ (S.oplus W).verts) (hdisjSW : Disjoint H (S.oplus W).edges)
    (hcomp : S.components ⊆ X.components) : Disjoint H (X.oplus W).edges := by
  rw [Finset.disjoint_left]; intro e heH heXW
  rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_edges_iff] at heXW
  rcases heXW with heX | heW
  · obtain ⟨v, hve⟩ := e.verts_nonempty
    have hvNotW : v ∉ W.verts := Finset.disjoint_right.mp hdisjX (X.edge_subset e heX hve)
    have hvSW := hsubSW e heH hve
    rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff] at hvSW
    have heS : e ∈ S.edges := FinHypergraph.mem_edges_of_components_subset_of_not_disjoint
      hcomp heX (Finset.not_disjoint_iff.mpr ⟨v, hve, hvSW.resolve_right hvNotW⟩)
    exact Finset.disjoint_left.mp hdisjSW heH
      (by rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_edges_iff]; exact Or.inl heS)
  · exact Finset.disjoint_left.mp hdisjSW heH
      (by rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_edges_iff]; exact Or.inr heW)

private lemma cond_and_meetEdges_null_of_subset_W {H : Finset (TaggedEdge V M loops)}
    {W X : FinHypergraph V M loops} (hdisjX : W.VertDisjoint X)
    (hsubW : ∀ e ∈ H, e.verts ⊆ W.verts) (hdisjW : Disjoint H W.edges) :
    (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
      X.meetEdges H = FinHypergraph.null := by
  refine ⟨fun e he v hv ↦ ?_, ?_, ?_⟩
  · rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff]
    exact Or.inr (hsubW e he hv)
  · rw [Finset.disjoint_left]; intro e heH heXW
    rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_edges_iff] at heXW
    rcases heXW with heX | heW
    · obtain ⟨v, hv⟩ := e.verts_nonempty
      exact Finset.disjoint_left.mp hdisjX (hsubW e heH hv) (X.edge_subset e heX hv)
    · exact Finset.disjoint_left.mp hdisjW heH heW
  · rw [← FinHypergraph.components_eq_empty_iff, Finset.eq_empty_iff_forall_notMem]
    intro C hC
    obtain ⟨hCX, e, heH, hndisj⟩ := FinHypergraph.mem_meetEdges_components_iff.mp hC
    obtain ⟨v, hve, hvC⟩ := Finset.not_disjoint_iff.mp hndisj
    exact Finset.disjoint_left.mp hdisjX (hsubW e heH hve)
      ((FinHypergraph.mem_components_isStrongSub hCX).1 hvC)

/-- Equivalence between the global sharp condition
`𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges` and the pointwise non-nullity of
`X.meetEdges H` whenever `X ∈ 𝔛` satisfies the addition conditions. -/
theorem combinedAdd_sharp_iff {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X) :
    (𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges) ↔
      ∀ X ∈ 𝔛, (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) → Disjoint H (X.oplus W).edges →
        X.meetEdges H ≠ FinHypergraph.null := by
  constructor
  · intro hsharp X hX hsub hdisjE
    rcases hsharp with rfl | ⟨e, heH, hnotsub⟩ | hndisjW
    · exact False.elim hX
    · obtain ⟨v, hv, hvNotW⟩ := Finset.not_subset.mp hnotsub
      have hvXW := hsub e heH hv
      rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff] at hvXW
      have hvX : v ∈ X.verts := hvXW.resolve_right hvNotW
      have hC : X.componentOf v ∈ (X.meetEdges H).components :=
        FinHypergraph.mem_meetEdges_components_iff.mpr
          ⟨FinHypergraph.componentOf_mem_components hvX, e, heH,
            Finset.not_disjoint_iff.mpr ⟨v, hv,
              FinHypergraph.mem_componentOf_verts_iff.mpr
                (FinHypergraph.VertConnected.refl hvX)⟩⟩
      intro hnull; rw [hnull, FinHypergraph.null_components] at hC
      exact Finset.notMem_empty _ hC
    · exact absurd (Finset.disjoint_of_subset_right (fun e heW ↦ by
        rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_edges_iff]; exact Or.inr heW)
        hdisjE) hndisjW
  · intro hpt; by_contra hneg; push Not at hneg
    rcases hneg with ⟨⟨X, hX⟩, hsubW, hdisjW⟩
    obtain ⟨hsubXW, hdisjXW, hmeetNull⟩ :=
      cond_and_meetEdges_null_of_subset_W (hdisj X hX) hsubW hdisjW
    exact hpt X hX hsubXW hdisjXW hmeetNull

end CombinedDistAndMax

/-! ### Hypergraph Transformation `𝒯^{++}_{W,H}` and Sharp Characterization -/

section CombinedAddHT

variable {V M : Type*} {loops : Bool}

theorem isCompMaxSubset_combinedAddMaxSubset {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X) (hclosed : IsWHClosedAdd H W 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ 𝔛) :
    IsCompMaxSubset (combinedAddDist H W 𝔛) X (combinedAddMaxSubset H W X) := by
  by_cases hcond : (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
      X.meetEdges H ≠ FinHypergraph.null
  · rw [combinedAddMaxSubset_of_cond hcond.1 hcond.2.1 hcond.2.2]
    refine ⟨?_, by simp, fun h0 ↦ absurd h0 (null_notMem_combinedAddDist H W 𝔛), ?_, ?_⟩
    · intro S hS; rw [Finset.mem_coe, Finset.mem_singleton] at hS; subst hS
      exact ⟨X, hX, hcond.1, hcond.2.1, hcond.2.2, rfl⟩
    · intro T hT; rw [Finset.mem_singleton.mp hT]
      exact FinHypergraph.meetEdges_components_subset X H
    · intro S hS hcomp
      obtain ⟨_, hsubSW, hdisjSW, _, hmeet⟩ := (mem_combinedAddDist_iff_self hclosed).mp hS
      refine ⟨X.meetEdges H, Finset.mem_singleton_self _, ?_⟩
      rw [(meetEdges_eq_of_components_subset_oplus (hdisj X hX) hmeet hsubSW hcomp).1]
  · rw [combinedAddMaxSubset_of_not_cond hcond]
    refine ⟨by simp, by simp, fun h0 ↦ absurd h0 (null_notMem_combinedAddDist H W 𝔛), by simp, ?_⟩
    intro S hS hcomp
    obtain ⟨_, hsubSW, hdisjSW, hSne, hmeet⟩ := (mem_combinedAddDist_iff_self hclosed).mp hS
    have hme := meetEdges_eq_of_components_subset_oplus (hdisj X hX) hmeet hsubSW hcomp
    have hdisjXW := disjoint_oplus_edges_of_components_subset (hdisj X hX) hsubSW hdisjSW hcomp
    exact absurd ⟨hme.2, hdisjXW, hme.1.symm ▸ hSne⟩ hcond

theorem isCompMax_combinedAddDist {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X) (hclosed : IsWHClosedAdd H W 𝔛) :
    IsCompMax (combinedAddDist H W 𝔛) 𝔛 :=
  ⟨combinedAddDist_subset_dom hclosed, fun _ hX ↦ ⟨combinedAddMaxSubset H W _,
    isCompMaxSubset_combinedAddMaxSubset hdisj hclosed hX⟩⟩

private lemma combinedAdd_distSet_eq {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {𝔛 : Set (FinHypergraph V M loops)}
    (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X) (hclosed : IsWHClosedAdd H W 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ 𝔛) :
    distSet (partialCombinedAdd H W 𝔛) (combinedAddMaxSubset H W X) X =
      combinedAddMaxSubset H W X := by
  ext S; rw [mem_distSet_iff]; refine ⟨And.left, fun hS ↦ ⟨hS, ?_⟩⟩
  have hSdist := (isCompMaxSubset_combinedAddMaxSubset hdisj hclosed hX).1 (Finset.mem_coe.mpr hS)
  obtain ⟨hS𝔛, hsubSW, hdisjSW, _, _⟩ := (mem_combinedAddDist_iff_self hclosed).mp hSdist
  have hSdom : S ∈ (partialCombinedAdd H W 𝔛).dom := hS𝔛
  refine ⟨hSdom, ?_⟩
  rw [partialCombinedAdd_apply_of_cond hSdom hsubSW hdisjSW, FinHypergraph.vertDisjoint_iff,
    FinHypergraph.edgeXor_verts, ← FinHypergraph.vertDisjoint_iff, FinHypergraph.oplus_eq_union,
    FinHypergraph.vertDisjoint_union_left]
  have hcompS := (isCompMaxSubset_combinedAddMaxSubset hdisj hclosed hX).2.2.2.1 S hS
  exact ⟨(FinHypergraph.directDiff_vertDisjoint_of_components_subset hcompS).symm,
    (hdisj X hX).mono_right (FinHypergraph.directDiff_isStrongSub X S)⟩

theorem isHypergraphTransform_partialCombinedAdd {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X)
    (hclosed : IsWHClosedAdd H W 𝔛)
    (hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges) :
    IsHypergraphTransform (partialCombinedAdd H W 𝔛) (combinedAddDist H W 𝔛) := by
  have hsub : combinedAddDist H W 𝔛 ⊆ (partialCombinedAdd H W 𝔛).dom :=
    combinedAddDist_subset_dom hclosed
  have hmax : IsCompMax (combinedAddDist H W 𝔛) (partialCombinedAdd H W 𝔛).dom :=
    isCompMax_combinedAddDist hdisj hclosed
  refine ⟨hsub, ⟨fun S hS ↦ ?_, fun h0 ↦ absurd h0 (null_notMem_combinedAddDist H W 𝔛)⟩,
    hmax, fun X hX ↦ ?_⟩
  · obtain ⟨_, hsubSW, hdisjSW, _, hmeet⟩ := (mem_combinedAddDist_iff_self hclosed).mp hS
    rw [partialCombinedAdd_apply_of_cond (hsub hS) hsubSW hdisjSW]
    exact compDisjoint_oplus_edgeXor_of_eq_meetEdges hsubSW hdisjSW hmeet
  · have hD : compMaxSubset (combinedAddDist H W 𝔛) (partialCombinedAdd H W 𝔛).dom X hmax hX =
        combinedAddMaxSubset H W X :=
      compMaxSubset_eq hmax hX (isCompMaxSubset_combinedAddMaxSubset hdisj hclosed hX)
    have hSX := combinedAdd_distSet_eq hdisj hclosed hX
    dsimp only; rw [hD, hSX]
    by_cases hcond : (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges
    · have hne : X.meetEdges H ≠ FinHypergraph.null :=
        (combinedAdd_sharp_iff hdisj).mp hsharp X hX hcond.1 hcond.2
      rw [combinedAddMaxSubset_of_cond hcond.1 hcond.2 hne]
      let S := X.meetEdges H
      have hSdom : S ∈ (partialCombinedAdd H W 𝔛).dom := hclosed X hX hcond.1 hcond.2 hne
      have hSsub := subset_meetEdges_oplus_verts hcond.1
      have hSdisj : Disjoint H (S.oplus W).edges :=
        Finset.disjoint_of_subset_right
          (oplus_edges_subset_of_isStrongSub (X.meetEdges_isStrongSub H)) hcond.2
      rw [PartialTransform.imageFinset_singleton hSdom, FinHypergraph.directSum_singleton,
        FinHypergraph.directSum_singleton, partialCombinedAdd_apply_of_cond hSdom hSsub hSdisj,
        partialCombinedAdd_apply_of_cond hX hcond.1 hcond.2]
      refine ⟨by simp, by simp, ?_⟩
      have hcompS := X.meetEdges_components_subset H
      have hdisjSW : (X.directDiff S).VertDisjoint (S.oplus W) := by
        rw [FinHypergraph.oplus_eq_union, FinHypergraph.vertDisjoint_union_right]
        exact ⟨FinHypergraph.directDiff_vertDisjoint_of_components_subset hcompS,
          (hdisj X hX).symm.mono_left (FinHypergraph.directDiff_isStrongSub X S)⟩
      have hX_eq : (X.directDiff S).oplus S = X :=
        FinHypergraph.directDiff_oplus_cancel_of_components_subset hcompS
      have hXW_eq : X.oplus W = (X.directDiff S).oplus (S.oplus W) := by
        rw [FinHypergraph.oplus_eq_union]; nth_rw 1 [← hX_eq]
        rw [FinHypergraph.oplus_eq_union, FinHypergraph.oplus_eq_union, FinHypergraph.union_assoc]
      have hsubOplus : ∀ e ∈ H, e.verts ⊆ ((X.directDiff S).oplus (S.oplus W)).verts :=
        fun e he ↦ hXW_eq ▸ hcond.1 e he
      rw [edgeXor_congr_left hXW_eq hcond.1 hsubOplus,
        FinHypergraph.oplus_edgeXor_right hdisjSW hSsub hsubOplus]
    · have hnot : ¬ ((∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
          X.meetEdges H ≠ FinHypergraph.null) := fun h ↦ hcond ⟨h.1, h.2.1⟩
      rw [combinedAddMaxSubset_of_not_cond hnot, PartialTransform.imageFinset_empty,
        FinHypergraph.directSum_empty, FinHypergraph.directDiff_null,
        FinHypergraph.oplus_eq_union, FinHypergraph.union_null,
        partialCombinedAdd_apply_of_not_cond hX hcond]
      exact ⟨by simp, by simp, rfl⟩

/-- Sharp necessary and sufficient characterization of `prop:HGHEtadd`: under the standing
hypotheses `W ≠ null`, `∀ X ∈ 𝔛, W.VertDisjoint X`, and `IsWHClosedAdd H W 𝔛`,
`(partialCombinedAdd H W 𝔛, combinedAddDist H W 𝔛)` is a hypergraph transformation if and only
if `𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges`. -/
theorem isHypergraphTransform_partialCombinedAdd_iff {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} (hW : W ≠ FinHypergraph.null)
    {𝔛 : Set (FinHypergraph V M loops)} (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X)
    (hclosed : IsWHClosedAdd H W 𝔛) :
    IsHypergraphTransform (partialCombinedAdd H W 𝔛) (combinedAddDist H W 𝔛) ↔
      (𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges) := by
  refine ⟨fun hHT ↦ ?_, isHypergraphTransform_partialCombinedAdd hdisj hclosed⟩
  by_contra hneg; push Not at hneg
  rcases hneg with ⟨⟨X, hX⟩, hsubW, hdisjW⟩
  obtain ⟨hsubXW, hdisjXW, hmeetNull⟩ :=
    cond_and_meetEdges_null_of_subset_W (hdisj X hX) hsubW hdisjW
  have hXdom : X ∈ (partialCombinedAdd H W 𝔛).dom := hX
  have hD : compMaxSubset (combinedAddDist H W 𝔛) (partialCombinedAdd H W 𝔛).dom X
      hHT.2.2.1 hXdom = ∅ := by
    rw [compMaxSubset_eq hHT.2.2.1 hXdom
      (isCompMaxSubset_combinedAddMaxSubset hdisj hclosed hX), combinedAddMaxSubset_of_not_cond]
    exact fun h ↦ h.2.2 hmeetNull
  have hSX : distSet (partialCombinedAdd H W 𝔛) ∅ X = ∅ := by ext S; simp [mem_distSet_iff]
  have hspec := (hHT.2.2.2 X hXdom).2.2
  rw [hD, hSX, PartialTransform.imageFinset_empty, FinHypergraph.directSum_empty,
    FinHypergraph.directDiff_null, FinHypergraph.oplus_eq_union, FinHypergraph.union_null,
    partialCombinedAdd_apply_of_cond hXdom hsubXW hdisjXW] at hspec
  have hverts : ((X.oplus W).edgeXor H hsubXW).verts = X.verts :=
    congrArg FinHypergraph.verts hspec
  rw [FinHypergraph.edgeXor_verts, FinHypergraph.oplus_eq_union] at hverts
  apply hW; rw [FinHypergraph.null_iff, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  exact Finset.disjoint_left.mp (hdisj X hX) hv
    (by rw [← hverts, FinHypergraph.mem_union_verts_iff]; exact Or.inr hv)

/-- The hypergraph–hyperedge addition hypergraph transformation
`𝒯^{++}_{W,H} := (𝔛, π^{++}_{W,H}, 𝒮^{++})` (`prop:HGHEtadd`, `main.tex`, lines 765-779),
under the sharp hypothesis `𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges`
(which automatically entails `H.Nonempty` whenever `𝔛` is nonempty). -/
noncomputable def combinedAddHT (H : Finset (TaggedEdge V M loops))
    (W : FinHypergraph V M loops) (hW : W ≠ FinHypergraph.null)
    (𝔛 : Set (FinHypergraph V M loops)) (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X)
    (hclosed : IsWHClosedAdd H W 𝔛)
    (hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges) :
    HypergraphTransform V M loops where
  partialMap := partialCombinedAdd H W 𝔛
  dist := combinedAddDist H W 𝔛
  isHT := (isHypergraphTransform_partialCombinedAdd_iff hW hdisj hclosed).mpr hsharp

lemma combinedAddHT_def (H : Finset (TaggedEdge V M loops))
    (W : FinHypergraph V M loops) (hW : W ≠ FinHypergraph.null)
    (𝔛 : Set (FinHypergraph V M loops)) (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X)
    (hclosed : IsWHClosedAdd H W 𝔛)
    (hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges) :
    combinedAddHT H W hW 𝔛 hdisj hclosed hsharp =
      { partialMap := partialCombinedAdd H W 𝔛
        dist := combinedAddDist H W 𝔛
        isHT := (isHypergraphTransform_partialCombinedAdd_iff hW hdisj hclosed).mpr hsharp } :=
  by rfl

@[simp, grind =] theorem combinedAddHT_partialMap (H : Finset (TaggedEdge V M loops))
    (W : FinHypergraph V M loops) (hW : W ≠ FinHypergraph.null)
    (𝔛 : Set (FinHypergraph V M loops)) (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X)
    (hclosed : IsWHClosedAdd H W 𝔛)
    (hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges) :
    (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).partialMap = partialCombinedAdd H W 𝔛 := by
  rfl

@[simp, grind =] theorem combinedAddHT_dom (H : Finset (TaggedEdge V M loops))
    (W : FinHypergraph V M loops) (hW : W ≠ FinHypergraph.null)
    (𝔛 : Set (FinHypergraph V M loops)) (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X)
    (hclosed : IsWHClosedAdd H W 𝔛)
    (hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges) :
    (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).dom = 𝔛 := by rfl

@[simp, grind =] theorem combinedAddHT_dist (H : Finset (TaggedEdge V M loops))
    (W : FinHypergraph V M loops) (hW : W ≠ FinHypergraph.null)
    (𝔛 : Set (FinHypergraph V M loops)) (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X)
    (hclosed : IsWHClosedAdd H W 𝔛)
    (hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges) :
    (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).dist = combinedAddDist H W 𝔛 := by rfl

@[simp, grind =] theorem combinedAddHT_D_eq {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {hW : W ≠ FinHypergraph.null}
    {𝔛 : Set (FinHypergraph V M loops)} {hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X}
    {hclosed : IsWHClosedAdd H W 𝔛}
    {hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges}
    {X : FinHypergraph V M loops}
    (hX : X ∈ (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).dom) :
    (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).D X hX = combinedAddMaxSubset H W X :=
  compMaxSubset_eq (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).isCompMax hX
    (isCompMaxSubset_combinedAddMaxSubset hdisj hclosed hX)

@[simp, grind =] theorem combinedAddHT_S_X_eq {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {hW : W ≠ FinHypergraph.null}
    {𝔛 : Set (FinHypergraph V M loops)} {hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X}
    {hclosed : IsWHClosedAdd H W 𝔛}
    {hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges}
    {X : FinHypergraph V M loops}
    (hX : X ∈ (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).dom) :
    (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).S_X X hX = combinedAddMaxSubset H W X := by
  rw [HypergraphTransform.S_X_def, combinedAddHT_D_eq, combinedAddHT_partialMap]
  exact combinedAdd_distSet_eq hdisj hclosed hX

theorem mem_combinedAddHT_S_X_iff {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {hW : W ≠ FinHypergraph.null}
    {𝔛 : Set (FinHypergraph V M loops)} {hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X}
    {hclosed : IsWHClosedAdd H W 𝔛}
    {hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges}
    {X S : FinHypergraph V M loops}
    (hX : X ∈ (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).dom) :
    S ∈ (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).S_X X hX ↔
      ((∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges ∧
        X.meetEdges H ≠ FinHypergraph.null) ∧ S = X.meetEdges H := by
  rw [combinedAddHT_S_X_eq, mem_combinedAddMaxSubset_iff]

@[simp, grind =] theorem combinedAddHT_apply (H : Finset (TaggedEdge V M loops))
    (W : FinHypergraph V M loops) (hW : W ≠ FinHypergraph.null)
    (𝔛 : Set (FinHypergraph V M loops)) (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X)
    (hclosed : IsWHClosedAdd H W 𝔛)
    (hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges)
    {X : FinHypergraph V M loops}
    (hX : X ∈ (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).dom) :
    (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).apply X hX =
      (let _ := Classical.propDecidable
        ((∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges)
       if h : (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges then
         (X.oplus W).edgeXor H h.1
       else X) := by rfl

theorem combinedAddHT_apply_of_cond {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {hW : W ≠ FinHypergraph.null}
    {𝔛 : Set (FinHypergraph V M loops)} {hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X}
    {hclosed : IsWHClosedAdd H W 𝔛}
    {hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges}
    {X : FinHypergraph V M loops}
    (hX : X ∈ (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).dom)
    (hsub : ∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) (hdisjE : Disjoint H (X.oplus W).edges) :
    (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).apply X hX =
      (X.oplus W).edgeXor H hsub := by
  rw [HypergraphTransform.apply_def]
  exact (partialTransform_apply_congr (combinedAddHT_partialMap H W hW 𝔛 hdisj hclosed hsharp)
    hX hX).trans (partialCombinedAdd_apply_of_cond hX hsub hdisjE)

theorem combinedAddHT_apply_of_not_cond {H : Finset (TaggedEdge V M loops)}
    {W : FinHypergraph V M loops} {hW : W ≠ FinHypergraph.null}
    {𝔛 : Set (FinHypergraph V M loops)} {hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X}
    {hclosed : IsWHClosedAdd H W 𝔛}
    {hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges}
    {X : FinHypergraph V M loops}
    (hX : X ∈ (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).dom)
    (hnot : ¬ ((∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges)) :
    (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).apply X hX = X := by
  rw [HypergraphTransform.apply_def]
  exact (partialTransform_apply_congr (combinedAddHT_partialMap H W hW 𝔛 hdisj hclosed hsharp)
    hX hX).trans (partialCombinedAdd_apply_of_not_cond hX hnot)

theorem mem_combinedAddHT_support_iff {H : Finset (TaggedEdge V M loops)}
    (W : FinHypergraph V M loops) (hW : W ≠ FinHypergraph.null)
    (𝔛 : Set (FinHypergraph V M loops)) (hdisj : ∀ X ∈ 𝔛, W.VertDisjoint X)
    (hclosed : IsWHClosedAdd H W 𝔛)
    (hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges)
    {X : FinHypergraph V M loops} :
    X ∈ (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).support ↔
      X ∈ 𝔛 ∧ (∀ e ∈ H, e.verts ⊆ (X.oplus W).verts) ∧ Disjoint H (X.oplus W).edges := by
  let T := combinedAddHT H W hW 𝔛 hdisj hclosed hsharp
  refine ⟨fun hmem ↦ ?_, fun ⟨hX, hsub, hdisjE⟩ ↦ ?_⟩
  · have hX : X ∈ T.dom := T.support_subset_dom hmem
    obtain ⟨S, hS⟩ := (T.mem_support_iff_S_X_nonempty hX).mp hmem
    rw [mem_combinedAddHT_S_X_iff] at hS
    exact ⟨hX, hS.1.1, hS.1.2.1⟩
  · have hXdom : X ∈ T.dom := hX
    have hne : X.meetEdges H ≠ FinHypergraph.null :=
      (combinedAdd_sharp_iff hdisj).mp hsharp X hX hsub hdisjE
    exact (T.mem_support_iff_S_X_nonempty hXdom).mpr
      ⟨X.meetEdges H, (mem_combinedAddHT_S_X_iff hXdom).mpr ⟨⟨hsub, hdisjE, hne⟩, rfl⟩⟩

end CombinedAddHT

/-! ### Concrete Non-Vacuity Witness on `Fin 5` -/

section Witness

private def vertFin5 (v : Fin 5) : FinHypergraph (Fin 5) Unit false :=
  ⟨{v}, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

private lemma vertFin5_isConnected (v : Fin 5) : (vertFin5 v).IsConnected := by
  refine ⟨FinHypergraph.ne_null_iff_verts_nonempty.mpr ⟨v, Finset.mem_singleton_self v⟩, ?_⟩
  intro x hx y hy
  obtain rfl := Finset.mem_singleton.mp hx; obtain rfl := Finset.mem_singleton.mp hy
  exact FinHypergraph.VertConnected.refl (Finset.mem_singleton_self _)

private def singleEdgeFin5 (vs : Finset (Fin 5)) (hvs : 2 ≤ vs.card) :
    FinHypergraph (Fin 5) Unit false :=
  ⟨vs, {⟨vs, (), hvs⟩}, fun _ h ↦ by rw [Finset.mem_singleton.mp h]⟩

/-- Concrete `Fin 5` non-vacuity witness exercising `combinedAddHT`, bridging hyperedge addition
between `X` and `W`, a bystander component remaining disconnected, both fixed-point conditions
(missing vertices and non-disjoint edges), and necessity of the sharp condition. -/
theorem exists_nontrivial_combinedAdd_witness :
    ∃ (H : Finset (TaggedEdge (Fin 5) Unit false))
      (W : FinHypergraph (Fin 5) Unit false) (hW : W ≠ FinHypergraph.null)
      (𝔛 : Set (FinHypergraph (Fin 5) Unit false)) (hdisj : ∀ A ∈ 𝔛, W.VertDisjoint A)
      (hclosed : IsWHClosedAdd H W 𝔛)
      (hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges)
      (S0 X Y Z : FinHypergraph (Fin 5) Unit false)
      (e01 e13 e34 : TaggedEdge (Fin 5) Unit false),
      H.Nonempty ∧ (∀ e, e ∈ H ↔ e = e01 ∨ e = e13) ∧
        S0 ∈ 𝔛 ∧ X ∈ 𝔛 ∧ Y ∈ 𝔛 ∧ Z ∈ 𝔛 ∧
        let T := combinedAddHT H W hW 𝔛 hdisj hclosed hsharp
        (∀ hX : X ∈ T.dom, T.S_X X hX = {S0} ∧
          (T.apply X hX).verts = ({0, 1, 2, 3, 4} : Finset (Fin 5)) ∧
          (∀ e, e ∈ (T.apply X hX).edges ↔ e = e34 ∨ e = e01 ∨ e = e13) ∧
          (T.apply X hX).VertConnected 0 4 ∧ ¬ (T.apply X hX).VertConnected 0 2) ∧
        (∀ hY : Y ∈ T.dom, T.apply Y hY = Y) ∧ (∀ hZ : Z ∈ T.dom, T.apply Z hZ = Z) ∧
        X ∈ T.support ∧ Y ∉ T.support ∧ Z ∉ T.support ∧
        (∃ (H' : Finset (TaggedEdge (Fin 5) Unit false)) (W' : FinHypergraph (Fin 5) Unit false)
          (𝔛' : Set (FinHypergraph (Fin 5) Unit false)),
          H'.Nonempty ∧ W' ≠ FinHypergraph.null ∧ (∀ A ∈ 𝔛', W'.VertDisjoint A) ∧
          IsWHClosedAdd H' W' 𝔛' ∧
          ¬ IsHypergraphTransform (partialCombinedAdd H' W' 𝔛')
            (combinedAddDist H' W' 𝔛')) := by
  classical
  let e01 : TaggedEdge (Fin 5) Unit false := ⟨{0, 1}, (), by decide⟩
  let e13 : TaggedEdge (Fin 5) Unit false := ⟨{1, 3}, (), by decide⟩
  let e34 : TaggedEdge (Fin 5) Unit false := ⟨{3, 4}, (), by decide⟩
  let H : Finset (TaggedEdge (Fin 5) Unit false) := {e01, e13}
  have hH : H.Nonempty := Finset.insert_nonempty e01 {e13}
  let W := singleEdgeFin5 ({3, 4} : Finset (Fin 5)) (by decide)
  have hW : W ≠ FinHypergraph.null :=
    FinHypergraph.ne_null_iff_verts_nonempty.mpr ⟨3, by decide⟩
  let v0 := vertFin5 0; let v1 := vertFin5 1; let B := vertFin5 2
  let S0 := v0.oplus v1; let X := S0.oplus B; let Y := v0
  let Z := (singleEdgeFin5 ({0, 1} : Finset (Fin 5)) (by decide)).oplus B
  let 𝔛 : Set (FinHypergraph (Fin 5) Unit false) := {S0, X, Y, Z}
  have hv01 : v0.VertDisjoint v1 := by rw [FinHypergraph.vertDisjoint_iff]; decide
  have hS0B : S0.VertDisjoint B := by
    rw [FinHypergraph.vertDisjoint_iff]; simp [S0, v0, v1, B, vertFin5]
  have hS0_comp : ∀ C, C ∈ S0.components ↔ C = v0 ∨ C = v1 := fun C ↦ by
    dsimp only [S0]; rw [FinHypergraph.oplus_eq_union,
      FinHypergraph.mem_components_union_of_vertDisjoint hv01,
      (vertFin5_isConnected 0).components_eq_singleton,
      (vertFin5_isConnected 1).components_eq_singleton,
      Finset.mem_singleton, Finset.mem_singleton]
  have hX_comp : ∀ C, C ∈ X.components ↔ C = v0 ∨ C = v1 ∨ C = B := fun C ↦ by
    dsimp only [X]; rw [FinHypergraph.oplus_eq_union,
      FinHypergraph.mem_components_union_of_vertDisjoint hS0B, hS0_comp,
      (vertFin5_isConnected 2).components_eq_singleton, Finset.mem_singleton, or_assoc]
  have hS0_meet : S0.meetEdges H = S0 := by
    apply FinHypergraph.eq_of_components_eq; ext C
    rw [FinHypergraph.mem_meetEdges_components_iff]
    refine ⟨And.left, fun hC ↦ ⟨hC, ?_⟩⟩; rw [hS0_comp] at hC; rcases hC with rfl | rfl
    · exact ⟨e01, Finset.mem_insert_self _ _,
        Finset.not_disjoint_iff.mpr ⟨0, by decide, by simp [v0, vertFin5]⟩⟩
    · exact ⟨e01, Finset.mem_insert_self _ _,
        Finset.not_disjoint_iff.mpr ⟨1, by decide, by simp [v1, vertFin5]⟩⟩
  have hX_meet : X.meetEdges H = S0 := by
    apply FinHypergraph.eq_of_components_eq; ext C
    rw [FinHypergraph.mem_meetEdges_components_iff, hX_comp, hS0_comp]
    refine ⟨fun ⟨hC, _, heH, hndisj⟩ ↦ ?_, fun hC ↦ ?_⟩
    · rcases hC with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · obtain ⟨u, hue, huB⟩ := Finset.not_disjoint_iff.mp hndisj
        have hu2 : u = 2 := by simpa [B, vertFin5] using huB
        subst hu2; rcases Finset.mem_insert.mp heH with rfl | he13
        · exact absurd hue (by decide)
        · rw [Finset.mem_singleton.mp he13] at hue; exact absurd hue (by decide)
    · rcases hC with rfl | rfl
      · exact ⟨Or.inl rfl, e01, Finset.mem_insert_self _ _,
          Finset.not_disjoint_iff.mpr ⟨0, by decide, by simp [v0, vertFin5]⟩⟩
      · exact ⟨Or.inr (Or.inl rfl), e01, Finset.mem_insert_self _ _,
          Finset.not_disjoint_iff.mpr ⟨1, by decide, by simp [v1, vertFin5]⟩⟩
  have hdisj : ∀ A ∈ 𝔛, W.VertDisjoint A := fun A hA ↦ by
    rcases hA with rfl | rfl | rfl | hA <;> rw [FinHypergraph.vertDisjoint_iff]
    · simp [W, singleEdgeFin5, S0, v0, v1, vertFin5]
    · simp [W, singleEdgeFin5, X, S0, v0, v1, B, vertFin5]
    · simp [W, singleEdgeFin5, Y, v0, vertFin5]
    · rw [Set.mem_singleton_iff.mp hA]; simp [W, singleEdgeFin5, Z, B, vertFin5]
  have hY_notsub : ¬ ∀ e ∈ H, e.verts ⊆ (Y.oplus W).verts := fun h ↦ by
    have h1 : (1 : Fin 5) ∈ (Y.oplus W).verts := h e01 (Finset.mem_insert_self _ _) (by decide)
    simp [Y, v0, vertFin5, W, singleEdgeFin5, FinHypergraph.oplus_eq_union] at h1
  have hZ_ndisj : ¬ Disjoint H (Z.oplus W).edges := fun h ↦
    Finset.disjoint_left.mp h (Finset.mem_insert_self e01 _)
      (by simp [Z, singleEdgeFin5, FinHypergraph.oplus_eq_union, e01])
  have hclosed : IsWHClosedAdd H W 𝔛 := by
    rw [isWHClosedAdd_iff]; intro A hA hsub hdisjE _
    rcases hA with rfl | rfl | rfl | hA
    · rw [hS0_meet]; exact Or.inl rfl
    · rw [hX_meet]; exact Or.inl rfl
    · exact False.elim (hY_notsub hsub)
    · rw [Set.mem_singleton_iff.mp hA] at hdisjE; exact False.elim (hZ_ndisj hdisjE)
  have hsharp : 𝔛 = ∅ ∨ (∃ e ∈ H, ¬ e.verts ⊆ W.verts) ∨ ¬ Disjoint H W.edges :=
    Or.inr (Or.inl ⟨e01, Finset.mem_insert_self _ _, fun h ↦ by
      have h0 : (0 : Fin 5) ∈ W.verts := h (by decide); revert h0; decide⟩)
  have hX_sub : ∀ e ∈ H, e.verts ⊆ (X.oplus W).verts := fun e he v hv ↦ by
    simp only [X, S0, v0, v1, B, vertFin5, W, singleEdgeFin5, FinHypergraph.oplus_eq_union,
      FinHypergraph.mem_union_verts_iff, Finset.mem_singleton, Finset.mem_insert]
    rcases Finset.mem_insert.mp he with rfl | he13
    · rcases (by simpa [e01] using hv : v = 0 ∨ v = 1) with rfl | rfl <;> simp
    · rw [Finset.mem_singleton.mp he13] at hv
      rcases (by simpa [e13] using hv : v = 1 ∨ v = 3) with rfl | rfl <;> simp
  have hX_edges : (X.oplus W).edges = {e34} := by
    ext e; simp [X, S0, v0, v1, B, vertFin5, W, singleEdgeFin5, FinHypergraph.oplus_eq_union, e34]
  have hX_disj : Disjoint H (X.oplus W).edges := by
    rw [hX_edges, Finset.disjoint_singleton_right]; intro hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact absurd (congrArg (fun x ↦ (0 : Fin 5) ∈ x.verts) h1) (by decide)
    · exact absurd (congrArg (fun x ↦ (1 : Fin 5) ∈ x.verts) (Finset.mem_singleton.mp h2))
        (by decide)
  have hX_edges_apply :
      ∀ e, e ∈ ((X.oplus W).edgeXor H hX_sub).edges ↔ e = e34 ∨ e = e01 ∨ e = e13 := fun e ↦ by
    rw [FinHypergraph.edgeXor_edges_eq_union_of_disjoint (X.oplus W) H hX_sub hX_disj, hX_edges]
    simp only [H, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  refine ⟨H, W, hW, 𝔛, hdisj, hclosed, hsharp, S0, X, Y, Z, e01, e13, e34, hH,
    fun e ↦ by simp [H], Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr rfl)), fun hX ↦ ?_,
    fun hY ↦ combinedAddHT_apply_of_not_cond hY fun h ↦ hY_notsub h.1,
    fun hZ ↦ combinedAddHT_apply_of_not_cond hZ fun h ↦ hZ_ndisj h.2, ?_, ?_, ?_, ?_⟩
  · have hSX : (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).S_X X hX = {S0} := by
      rw [combinedAddHT_S_X_eq, combinedAddMaxSubset_of_cond hX_sub hX_disj (by
        rw [hX_meet]; exact FinHypergraph.ne_null_iff_verts_nonempty.mpr
          ⟨0, by simp [S0, v0, vertFin5, FinHypergraph.oplus_eq_union]⟩), hX_meet]
    have happly : (combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).apply X hX =
        (X.oplus W).edgeXor H hX_sub := combinedAddHT_apply_of_cond hX hX_sub hX_disj
    have hverts : ((combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).apply X hX).verts =
        ({0, 1, 2, 3, 4} : Finset (Fin 5)) := by
      rw [happly, FinHypergraph.edgeXor_verts]; ext v
      simp only [X, S0, v0, v1, B, vertFin5, W, singleEdgeFin5, FinHypergraph.oplus_eq_union,
        FinHypergraph.mem_union_verts_iff, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hedges : ∀ e, e ∈ ((combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).apply X hX).edges ↔
        e = e34 ∨ e = e01 ∨ e = e13 := fun e ↦ by rw [happly, hX_edges_apply]
    have h01 : ((combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).apply X hX).VertConnected 0 1 :=
      FinHypergraph.VertConnected.of_mem_edges ((hedges e01).mpr (Or.inr (Or.inl rfl)))
        (by decide) (by decide)
    have h13 : ((combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).apply X hX).VertConnected 1 3 :=
      FinHypergraph.VertConnected.of_mem_edges ((hedges e13).mpr (Or.inr (Or.inr rfl)))
        (by decide) (by decide)
    have h34 : ((combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).apply X hX).VertConnected 3 4 :=
      FinHypergraph.VertConnected.of_mem_edges ((hedges e34).mpr (Or.inl rfl))
        (by decide) (by decide)
    have h02 : ¬ ((combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).apply X hX).VertConnected
        0 2 := by
      rintro ⟨p, _⟩
      have hreach : ∀ {a b : Fin 5},
          ((combinedAddHT H W hW 𝔛 hdisj hclosed hsharp).apply X hX).Walk a b →
            a ≠ 2 → b ≠ 2 := by
        intro a b q; induction q with
        | nil _ => exact id
        | @cons _ v _ e he _ hv _ ih =>
          intro _; refine ih ?_
          rcases (hedges e).mp he with rfl | rfl | rfl <;>
            exact fun h ↦ absurd (h ▸ hv) (by decide)
      exact hreach p (by decide) rfl
    exact ⟨hSX, hverts, hedges, (h01.trans h13).trans h34, h02⟩
  · exact (mem_combinedAddHT_support_iff W hW 𝔛 hdisj hclosed hsharp).mpr
      ⟨Or.inr (Or.inl rfl), hX_sub, hX_disj⟩
  · exact fun hmem ↦ hY_notsub
      ((mem_combinedAddHT_support_iff W hW 𝔛 hdisj hclosed hsharp).mp hmem).2.1
  · exact fun hmem ↦ hZ_ndisj
      ((mem_combinedAddHT_support_iff W hW 𝔛 hdisj hclosed hsharp).mp hmem).2.2
  · let H' : Finset (TaggedEdge (Fin 5) Unit false) := {e34}
    let W' := (vertFin5 3).oplus (vertFin5 4)
    let 𝔛' : Set (FinHypergraph (Fin 5) Unit false) := {B}
    have hH' : H'.Nonempty := Finset.singleton_nonempty e34
    have hW' : W' ≠ FinHypergraph.null := FinHypergraph.ne_null_iff_verts_nonempty.mpr
      ⟨3, by simp [W', vertFin5, FinHypergraph.oplus_eq_union]⟩
    have hdisj' : ∀ A ∈ 𝔛', W'.VertDisjoint A := fun A hA ↦ by
      rw [Set.mem_singleton_iff.mp hA, FinHypergraph.vertDisjoint_iff]
      simp [W', B, vertFin5]
    have hclosed' : IsWHClosedAdd H' W' 𝔛' := by
      rw [isWHClosedAdd_iff]; intro A hA _ _ hne; exfalso; apply hne
      rw [Set.mem_singleton_iff.mp hA, ← FinHypergraph.components_eq_empty_iff,
        Finset.eq_empty_iff_forall_notMem]
      intro C hC
      obtain ⟨hCB, e, heH', hndisj⟩ := FinHypergraph.mem_meetEdges_components_iff.mp hC
      rw [Finset.mem_singleton.mp heH'] at hndisj
      obtain ⟨u, hue, huC⟩ := Finset.not_disjoint_iff.mp hndisj
      have hu2 : u = 2 := by
        simpa [B, vertFin5] using (FinHypergraph.mem_components_isStrongSub hCB).1 huC
      subst hu2; exact absurd hue (by decide)
    refine ⟨H', W', 𝔛', hH', hW', hdisj', hclosed', ?_⟩
    rw [isHypergraphTransform_partialCombinedAdd_iff hW' hdisj' hclosed']
    rintro (h0 | ⟨e, he, hnsub⟩ | hndisjW)
    · exact (Set.eq_empty_iff_forall_notMem.mp h0) B (Set.mem_singleton B)
    · apply hnsub; rw [Finset.mem_singleton.mp he]; intro u hu
      simp only [W', vertFin5, FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff,
        Finset.mem_singleton]
      exact (by simpa [e34] using hu : u = 3 ∨ u = 4)
    · apply hndisjW; simp [H', W', vertFin5, FinHypergraph.oplus_eq_union]

end Witness

end Papers.arxiv_2309_13641
