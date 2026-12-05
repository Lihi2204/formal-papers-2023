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
public import Papers.arxiv_2311_17010.MultiEdgeCover
public import Papers.arxiv_2311_17010.LadderStructure
public import Papers.arxiv_2311_17010.LocalComponentSolver
import Papers.arxiv_2311_17010.Obstructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Gadget Reduction and Cost Decomposition for Degree-`≤ 2` `4`-Obstruction Covering

Defines the multigraph Minimum `N`-Edge Cover gadget reduction (`lowDegMultiEdgeCoverInst`),
decoding (`decodeLowDegCover`), solver (`solveLowDegree4Obstruction`), and feasibility/cost
decomposition helpers used to prove **Lemma (`lem:degree12edgecover`)** (`main.tex:243-246`) in
`LowDegreeSolver`.

## Main definitions

* `Papers.arxiv_2311_17010.activeCorners`, `activeCornersList`, `optLocalCost`: active corners
  (those incident to an external link) and exact optimal local cover costs.
* `Papers.arxiv_2311_17010.lowDegMultiEdgeCoverInst`: the reduced multigraph Minimum `N`-Edge
  Cover instance with `ℤ` edge weights.
* `Papers.arxiv_2311_17010.solveLowDegree4Obstruction`: exact solver for `4`-Obstruction
  Covering when every chain component has cut degree at most `2`.

## Main results

* `Papers.arxiv_2311_17010.isFeasible_iff_decomp`, `coverCost_decomp`, `extShiftSum_eq`:
  exact decomposition of feasibility, cost, and Case-B shifts across external links and chain
  components.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Active Corners, Optimal Local Costs, and Monotonicity -/

/-- Corners of chain component `c` that are incident to at least one external link in
`extLinks inst`. -/
@[expose] def activeCorners (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) : Finset (Fin inst.n) :=
  (corners inst.graph c.verts).filter fun u => ∃ e ∈ extLinks inst, u ∈ e

/-- Canonical sorted list of `activeCorners inst c`. -/
@[expose] def activeCornersList (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) : List (Fin inst.n) :=
  (List.finRange inst.n).filter fun u => decide (u ∈ activeCorners inst c)

/-- Optimal integer cost of a local cover of `c` modulo externally covered corners `S`, or `none`
when no local cover exists. -/
@[expose] def optLocalCost (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n)) : Option ℤ :=
  (optLocalCover inst c S).map fun F => (coverCost inst F : ℤ)

/-- Internal helper `mem_activeCornersList_iff` for `LowDegreeSolver`. -/
theorem mem_activeCornersList_iff (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (c : ChainComponent (Fin inst.n)) (u : Fin inst.n) :
    u ∈ activeCornersList inst c ↔ u ∈ activeCorners inst c := by
  simp [activeCornersList]

/-- Internal helper `nodup_activeCornersList` for `LowDegreeSolver`. -/
theorem nodup_activeCornersList (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (c : ChainComponent (Fin inst.n)) :
    (activeCornersList inst c).Nodup :=
  (List.nodup_finRange inst.n).filter _

/-- Internal helper `toFinset_activeCornersList` for `LowDegreeSolver`. -/
theorem toFinset_activeCornersList (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (c : ChainComponent (Fin inst.n)) :
    (activeCornersList inst c).toFinset = activeCorners inst c := by
  ext u; simp [mem_activeCornersList_iff]

/-- Internal helper `activeCornersList_length_le_two` for `LowDegreeSolver`. -/
theorem activeCornersList_length_le_two (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c : ChainComponent (Fin inst.n)}
    (hc : c.IsValid inst.graph) (hdeg2 : componentDegree inst.graph c.verts ≤ 2) :
    (activeCornersList inst c).length ≤ 2 := by
  rw [← List.toFinset_card_of_nodup (nodup_activeCornersList inst c), toFinset_activeCornersList]
  have hsub : activeCorners inst c ⊆ corners inst.graph c.verts := Finset.filter_subset _ _
  have hle := Finset.card_le_card hsub
  rw [← componentDegree_eq_card_corners inst.degree_le_three hc] at hle
  omega

/-- Internal helper `isLocalCompCover_mono` for `LowDegreeSolver`. -/
theorem isLocalCompCover_mono (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (c : ChainComponent (Fin inst.n))
    {S₁ S₂ : Finset (Fin inst.n)} (hsub : S₁ ⊆ S₂) {F : Finset (Sym2 (Fin inst.n))}
    (hF : IsLocalCompCover inst c S₁ F) : IsLocalCompCover inst c S₂ F :=
  ⟨hF.1, fun v hvc hdeg hv2 => hF.2.1 v hvc hdeg fun hv1 => hv2 (hsub hv1), hF.2.2⟩

/-- Internal helper `optLocalCost_none_iff` for `LowDegreeSolver`. -/
theorem optLocalCost_none_iff (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c : ChainComponent (Fin inst.n)}
    (hc : c.IsValid inst.graph) (S : Finset (Fin inst.n)) :
    optLocalCost inst c S = none ↔ ¬ ∃ F, IsLocalCompCover inst c S F := by
  unfold optLocalCost
  rw [Option.map_eq_none_iff, optLocalCover_none_iff inst hc S]

/-- Internal helper `optLocalCost_some_iff` for `LowDegreeSolver`. -/
theorem optLocalCost_some_iff (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c : ChainComponent (Fin inst.n)}
    (_hc : c.IsValid inst.graph) (S : Finset (Fin inst.n)) (v : ℤ) :
    optLocalCost inst c S = some v ↔
      ∃ F, optLocalCover inst c S = some F ∧ (coverCost inst F : ℤ) = v := by
  unfold optLocalCost
  cases h : optLocalCover inst c S with
  | none => simp
  | some F => simp [eq_comm]

/-- Internal helper `optLocalCost_mono_le` for `LowDegreeSolver`. -/
theorem optLocalCost_mono_le (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c : ChainComponent (Fin inst.n)}
    (hc : c.IsValid inst.graph) {S₁ S₂ : Finset (Fin inst.n)} (hsub : S₁ ⊆ S₂)
    {v₁ v₂ : ℤ} (h1 : optLocalCost inst c S₁ = some v₁)
    (h2 : optLocalCost inst c S₂ = some v₂) : v₂ ≤ v₁ := by
  obtain ⟨F₁, hF₁, rfl⟩ := (optLocalCost_some_iff inst hc S₁ v₁).mp h1
  obtain ⟨F₂, hF₂, rfl⟩ := (optLocalCost_some_iff inst hc S₂ v₂).mp h2
  have h1s := (optLocalCover_some_spec inst hc S₁ hF₁).1
  have h2o := (optLocalCover_some_spec inst hc S₂ hF₂).2 F₁ (isLocalCompCover_mono inst c hsub h1s)
  exact Int.ofNat_le.mpr h2o

/-- Internal helper `optLocalCost_mono_some` for `LowDegreeSolver`. -/
theorem optLocalCost_mono_some (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c : ChainComponent (Fin inst.n)}
    (hc : c.IsValid inst.graph) {S₁ S₂ : Finset (Fin inst.n)} (hsub : S₁ ⊆ S₂)
    {v₁ : ℤ} (h1 : optLocalCost inst c S₁ = some v₁) :
    ∃ v₂, optLocalCost inst c S₂ = some v₂ ∧ v₂ ≤ v₁ := by
  obtain ⟨F₁, hF₁, _⟩ := (optLocalCost_some_iff inst hc S₁ v₁).mp h1
  have h1s := (optLocalCover_some_spec inst hc S₁ hF₁).1
  cases h2 : optLocalCost inst c S₂ with
  | none =>
    exact absurd ⟨F₁, isLocalCompCover_mono inst c hsub h1s⟩
      ((optLocalCost_none_iff inst hc S₂).mp h2)
  | some v₂ => exact ⟨v₂, rfl, optLocalCost_mono_le inst hc hsub h1 h2⟩

/-! ### Component Classification, Vertex Mapping, and Gadget Construction -/

/-- Whether a `2`-active-corner component `c` is in the strictly supermodular Case B
(`v₁ < ∞`, `v₂ < ∞`, and either `v₀ = ∞` or `v₁ + v₂ < v₀ + v₁₂`). -/
@[expose] def isCaseBComp (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) : Bool :=
  match activeCornersList inst c with
  | [c₁, c₂] =>
    match optLocalCost inst c {c₁, c₂}, optLocalCost inst c {c₁},
          optLocalCost inst c {c₂}, optLocalCost inst c ∅ with
    | some _, some _, some _, none => true
    | some v12, some v1, some v2, some v0 => decide (v1 + v2 < v0 + v12)
    | _, _, _, _ => false
  | _ => false

/-- Embed original vertex `v : Fin inst.n` into `Fin (inst.n + 2 * k)`. -/
@[expose] def lgOrig (n k : ℕ) (v : Fin n) : Fin (n + 2 * k) := ⟨v.1, by omega⟩

/-- First dummy leaf vertex of component `i : Fin k`. -/
@[expose] def lgDum1 (n k : ℕ) (i : Fin k) : Fin (n + 2 * k) := ⟨n + 2 * i.1, by omega⟩

/-- Second dummy leaf vertex of component `i : Fin k`. -/
@[expose] def lgDum2 (n k : ℕ) (i : Fin k) : Fin (n + 2 * k) := ⟨n + 2 * i.1 + 1, by omega⟩

/-- Map original vertex `v` to its multigraph terminal: merges `c₂ ↦ c₁` on Case-B components and
keeps all other vertices fixed. -/
@[expose] def lgMapVert (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (v : Fin inst.n) : Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) :=
  let comps := (findChainDecompositionData inst.graph).1
  match comps.find? fun c =>
      isCaseBComp inst c &&
      match activeCornersList inst c with
      | [_, c₂] => decide (v = c₂)
      | _ => false with
  | some c =>
    match activeCornersList inst c with
    | [c₁, _] => lgOrig inst.n comps.length c₁
    | _ => lgOrig inst.n comps.length v
  | none => lgOrig inst.n comps.length v

/-- Per-vertex external link cost shift (`≤ 0` on corners of Case-B components, `0` elsewhere). -/
@[expose] def lgVertShift (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (v : Fin inst.n) : ℤ :=
  let comps := (findChainDecompositionData inst.graph).1
  match comps.find? fun c =>
      isCaseBComp inst c &&
      match activeCornersList inst c with
      | [c₁, c₂] => decide (v = c₁ ∨ v = c₂)
      | _ => false with
  | some c =>
    match activeCornersList inst c with
    | [c₁, c₂] =>
      match optLocalCost inst c {c₁, c₂}, optLocalCost inst c {c₁}, optLocalCost inst c {c₂} with
      | some v12, some v1, some v2 =>
        if v = c₁ then v12 - v2 else if v = c₂ then v12 - v1 else 0
      | _, _, _ => 0
    | _ => 0
  | none => 0

/-- Tag distinguishing external-link edges from per-component gadget edges. -/
inductive LowDegEdgeTag (n k : ℕ) where
  /-- External link `s(u, v) ∈ extLinks inst` with `u.1 < v.1`. -/
  | ext (u v : Fin n)
  /-- Gadget edge of component `ci : Fin k` (`kind = 0, 1, 2`). -/
  | gadget (ci : Fin k) (kind : ℕ)
  deriving DecidableEq

/-- Canonical duplicate-free list of external links as ordered pairs `(u, v)` (`u.1 < v.1`). -/
@[expose] def extLinksOrderedList (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] : List (Fin inst.n × Fin inst.n) :=
  (List.finRange inst.n).flatMap fun u =>
    ((List.finRange inst.n).filter fun v =>
      decide (u.1 < v.1 ∧ s(u, v) ∈ extLinks inst)).map fun v => (u, v)

/-- Tagged gadget edges for chain component `i : Fin k`. -/
@[expose] def compGadgetTaggedEdges (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    (i : Fin (findChainDecompositionData inst.graph).1.length) :
    List (LowDegEdgeTag inst.n (findChainDecompositionData inst.graph).1.length ×
      (Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) ×
       Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) × ℤ)) :=
  let comps := (findChainDecompositionData inst.graph).1
  let k := comps.length
  let c := comps[i]
  let d1 := lgDum1 inst.n k i
  let d2 := lgDum2 inst.n k i
  match activeCornersList inst c with
  | [] => []
  | [c₁] =>
    match optLocalCost inst c {c₁}, optLocalCost inst c ∅ with
    | some v1, some v0 => [(.gadget i 0, lgOrig inst.n k c₁, d1, v0 - v1)]
    | _, _ => []
  | [c₁, c₂] =>
    if isCaseBComp inst c then
      match optLocalCost inst c {c₁, c₂}, optLocalCost inst c {c₁},
            optLocalCost inst c {c₂}, optLocalCost inst c ∅ with
      | some v12, some v1, some v2, some v0 =>
        [(.gadget i 0, lgOrig inst.n k c₁, d1, v0 + v12 - v1 - v2)]
      | _, _, _, _ => []
    else
      match optLocalCost inst c {c₁, c₂} with
      | none => []
      | some v12 =>
        (match optLocalCost inst c {c₂} with
          | some v2 => [(.gadget i 0, lgOrig inst.n k c₁, d1, v2 - v12)]
          | none => []) ++
        (match optLocalCost inst c {c₁} with
          | some v1 => [(.gadget i 1, lgOrig inst.n k c₂, d2, v1 - v12)]
          | none => []) ++
        (match optLocalCost inst c ∅ with
          | some v0 => [(.gadget i 2, lgOrig inst.n k c₁, lgOrig inst.n k c₂, v0 - v12)]
          | none => [])
  | _ => []

/-- Full list of tagged multigraph edges (external links followed by per-component gadgets). -/
@[expose] def lowDegTaggedEdges (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj] :
    List (LowDegEdgeTag inst.n (findChainDecompositionData inst.graph).1.length ×
      (Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) ×
       Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) × ℤ)) :=
  let comps := (findChainDecompositionData inst.graph).1
  let k := comps.length
  ((extLinksOrderedList inst).map fun p =>
    (.ext p.1 p.2, lgMapVert inst p.1, lgMapVert inst p.2,
      (inst.cost s(p.1, p.2) : ℤ) + lgVertShift inst p.1 + lgVertShift inst p.2)) ++
  ((List.finRange k).flatMap (compGadgetTaggedEdges inst))

/-- Required terminal vertices of the reduced multigraph `N`-Edge Cover instance. -/
@[expose] def lowDegReqVerts (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj] :
    Finset (Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length)) :=
  let data := findChainDecompositionData inst.graph
  let comps := data.1
  let k := comps.length
  let lonelyReq : Finset (Fin (inst.n + 2 * k)) :=
    (data.2.filter fun v => inst.graph.degree v = 3).image (lgOrig inst.n k)
  let compReq : Finset (Fin (inst.n + 2 * k)) :=
    (Finset.univ : Finset (Fin k)).biUnion fun i =>
      let c := comps[i]
      match activeCornersList inst c with
      | [c₁] => {lgOrig inst.n k c₁}
      | [c₁, c₂] =>
        if isCaseBComp inst c then {lgOrig inst.n k c₁}
        else {lgOrig inst.n k c₁, lgOrig inst.n k c₂}
      | _ => ∅
  lonelyReq ∪ compReq

/-! ### Disjointness and Non-Loop Properties of the Gadget Construction -/

/-- Internal helper `comps_pairwise_disjoint` for `LowDegreeSolver`. -/
theorem comps_pairwise_disjoint (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] :
    ∀ c₁ ∈ (findChainDecompositionData inst.graph).1,
      ∀ c₂ ∈ (findChainDecompositionData inst.graph).1,
      c₁ ≠ c₂ → Disjoint c₁.verts c₂.verts := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  have haux : ∀ L : List (ChainComponent (Fin inst.n)),
      (L.Pairwise fun a b => Disjoint a.verts b.verts) →
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint a.verts b.verts := by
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
  exact haux _ hspec.2.1

/-- Internal helper `activeCorner_mem_verts` for `LowDegreeSolver`. -/
theorem activeCorner_mem_verts (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c : ChainComponent (Fin inst.n)} {u : Fin inst.n}
    (hu : u ∈ activeCorners inst c) : u ∈ c.verts :=
  (mem_corners_iff.mp (Finset.mem_filter.mp hu).1).1

/-- Internal helper `activeCorner_unique_comp` for `LowDegreeSolver`. -/
theorem activeCorner_unique_comp (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c₁ c₂ : ChainComponent (Fin inst.n)}
    (hc₁ : c₁ ∈ (findChainDecompositionData inst.graph).1)
    (hc₂ : c₂ ∈ (findChainDecompositionData inst.graph).1)
    {u : Fin inst.n} (h1 : u ∈ c₁.verts) (h2 : u ∈ c₂.verts) : c₁ = c₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (comps_pairwise_disjoint inst c₁ hc₁ c₂ hc₂ hne) h1 h2

/-- Internal helper `lgMapVert_eq_caseB_or_orig` for `LowDegreeSolver`. -/
theorem lgMapVert_eq_caseB_or_orig (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (v : Fin inst.n) :
    lgMapVert inst v = lgOrig inst.n (findChainDecompositionData inst.graph).1.length v ∨
      ∃ c ∈ (findChainDecompositionData inst.graph).1, ∃ c₁ c₂,
        isCaseBComp inst c = true ∧ activeCornersList inst c = [c₁, c₂] ∧ v = c₂ ∧
        lgMapVert inst v = lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₁ := by
  unfold lgMapVert
  dsimp only
  cases hf : (findChainDecompositionData inst.graph).1.find? _ with
  | none => exact Or.inl rfl
  | some c =>
    have hc_mem := List.mem_of_find?_eq_some hf
    have hc_pred := List.find?_some hf
    simp only [Bool.and_eq_true] at hc_pred
    cases hac : activeCornersList inst c with
    | nil => rw [hac] at hc_pred; cases hc_pred.2
    | cons c₁ tl =>
      cases tl with
      | nil => rw [hac] at hc_pred; cases hc_pred.2
      | cons c₂ tl2 =>
        cases tl2 with
        | nil =>
          rw [hac] at hc_pred
          exact Or.inr ⟨c, hc_mem, c₁, c₂, hc_pred.1, hac, of_decide_eq_true hc_pred.2,
            by simp [hac]⟩
        | cons _ _ => rw [hac] at hc_pred; cases hc_pred.2

private lemma lgMapVert_ne_of_extLink (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {u v : Fin inst.n} (hne : u ≠ v)
    (hext : s(u, v) ∈ extLinks inst) :
    lgMapVert inst u ≠ lgMapVert inst v := by
  intro heq
  have horig_inj : ∀ a b : Fin inst.n,
      lgOrig inst.n (findChainDecompositionData inst.graph).1.length a =
      lgOrig inst.n (findChainDecompositionData inst.graph).1.length b → a = b := fun a b h =>
    Fin.ext (by simpa [lgOrig] using congrArg Fin.val h)
  have hnot_same : ∀ c ∈ (findChainDecompositionData inst.graph).1,
      ¬ (u ∈ c.verts ∧ v ∈ c.verts) := by
    intro c hc ⟨hu, hv⟩
    refine (Finset.mem_filter.mp hext).2 c hc fun w hw => ?_
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  rcases lgMapVert_eq_caseB_or_orig inst u with hu0 | ⟨cu, hcu, c1u, c2u, _, hacu, hc2u, hu1⟩ <;>
    rcases lgMapVert_eq_caseB_or_orig inst v with hv0 | ⟨cv, hcv, c1v, c2v, _, hacv, hc2v, hv1⟩
  · exact hne (horig_inj u v (hu0.symm.trans (heq.trans hv0)))
  · have huc1 : u = c1v := horig_inj u c1v (hu0.symm.trans (heq.trans hv1))
    have h1m : u ∈ cv.verts := huc1 ▸ activeCorner_mem_verts inst
      ((mem_activeCornersList_iff inst cv c1v).mp (by rw [hacv]; simp))
    have h2m : v ∈ cv.verts := hc2v ▸ activeCorner_mem_verts inst
      ((mem_activeCornersList_iff inst cv c2v).mp (by rw [hacv]; simp))
    exact hnot_same cv hcv ⟨h1m, h2m⟩
  · have hvc1 : c1u = v := horig_inj c1u v (hu1.symm.trans (heq.trans hv0))
    have h1m : v ∈ cu.verts := hvc1 ▸ activeCorner_mem_verts inst
      ((mem_activeCornersList_iff inst cu c1u).mp (by rw [hacu]; simp))
    have h2m : u ∈ cu.verts := hc2u ▸ activeCorner_mem_verts inst
      ((mem_activeCornersList_iff inst cu c2u).mp (by rw [hacu]; simp))
    exact hnot_same cu hcu ⟨h2m, h1m⟩
  · have hc1eq : c1u = c1v := horig_inj c1u c1v (hu1.symm.trans (heq.trans hv1))
    subst hc1eq
    have h1u : c1u ∈ cu.verts := activeCorner_mem_verts inst
      ((mem_activeCornersList_iff inst cu c1u).mp (by rw [hacu]; simp))
    have h1v : c1u ∈ cv.verts := activeCorner_mem_verts inst
      ((mem_activeCornersList_iff inst cv c1u).mp (by rw [hacv]; simp))
    have hce : cu = cv := activeCorner_unique_comp inst hcu hcv h1u h1v
    subst hce
    rw [hacu] at hacv; cases hacv
    exact hne (hc2u.trans hc2v.symm)

/-- Every tagged edge in `lowDegTaggedEdges` has distinct endpoints (no self-loops). -/
theorem lowDegTaggedEdges_no_loops (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] :
    ∀ e ∈ (lowDegTaggedEdges inst).map Prod.snd, e.1 ≠ e.2.1 := by
  intro e he
  obtain ⟨⟨tag, e'⟩, hmem, rfl⟩ := List.mem_map.mp he
  simp only [lowDegTaggedEdges, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and] at hmem
  rcases hmem with ⟨⟨u, v⟩, huv, heq⟩ | ⟨i, hi⟩
  · cases heq
    simp only [extLinksOrderedList, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq] at huv
    obtain ⟨a, b, ⟨hab, hext⟩, hp⟩ := huv
    cases hp
    dsimp only
    exact lgMapVert_ne_of_extLink inst (fun h => by rw [h] at hab; exact lt_irrefl _ hab) hext
  · unfold compGadgetTaggedEdges at hi
    dsimp only at hi
    have hnd := nodup_activeCornersList inst (findChainDecompositionData inst.graph).1[i]
    cases hac : activeCornersList inst (findChainDecompositionData inst.graph).1[i] with
    | nil => rw [hac] at hi; cases hi
    | cons c₁ tl =>
      cases tl with
      | nil =>
        rw [hac] at hi
        cases h1 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁} <;>
          cases h0 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] ∅ <;>
          simp only [h1, h0, List.mem_cons, List.not_mem_nil, or_false] at hi
        cases hi
        intro h; have := congrArg Fin.val h; unfold lgOrig lgDum1 at this; dsimp at this; omega
      | cons c₂ tl2 =>
        cases tl2 with
        | nil =>
          rw [hac] at hi hnd
          have hcne : c₁ ≠ c₂ := by simpa using (List.nodup_cons.mp hnd).1
          split_ifs at hi with hB
          · cases h12 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁, c₂} <;>
              cases h1 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁} <;>
              cases h2 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₂} <;>
              cases h0 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] ∅ <;>
              simp only [h12, h1, h2, h0, List.mem_cons, List.not_mem_nil, or_false] at hi
            cases hi
            intro h; have := congrArg Fin.val h; unfold lgOrig lgDum1 at this; dsimp at this; omega
          · cases h12 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁, c₂} with
            | none => simp only [h12, List.not_mem_nil] at hi
            | some v12 =>
              simp only [h12, List.mem_append] at hi
              rcases hi with (h | h) | h
              · cases h2 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₂} <;>
                  simp only [h2, List.mem_cons, List.not_mem_nil, or_false] at h
                cases h
                intro h'; have := congrArg Fin.val h'
                unfold lgOrig lgDum1 at this; dsimp at this; omega
              · cases h1 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁} <;>
                  simp only [h1, List.mem_cons, List.not_mem_nil, or_false] at h
                cases h
                intro h'; have := congrArg Fin.val h'
                unfold lgOrig lgDum2 at this; dsimp at this; omega
              · cases h0 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] ∅ <;>
                  simp only [h0, List.mem_cons, List.not_mem_nil, or_false] at h
                cases h
                intro h'; exact hcne (Fin.ext (by simpa [lgOrig] using congrArg Fin.val h'))
        | cons _ _ => rw [hac] at hi; cases hi

/-- The reduced multigraph Minimum `N`-Edge Cover instance with `ℤ` edge costs
(`Lemma~\ref{lem:degree12edgecover}`, `main.tex:243-246`). -/
@[expose] def lowDegMultiEdgeCoverInst (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] : MultiNEdgeCoverInstance where
  n := inst.n + 2 * (findChainDecompositionData inst.graph).1.length
  edges := (lowDegTaggedEdges inst).map Prod.snd
  no_loops := lowDegTaggedEdges_no_loops inst
  req := lowDegReqVerts inst

/-- Tagged edge entry at multigraph edge index `idx`. -/
@[expose] def lowDegTagAt (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (idx : Fin (lowDegMultiEdgeCoverInst inst).edges.length) :
    LowDegEdgeTag inst.n (findChainDecompositionData inst.graph).1.length ×
      (Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) ×
       Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) × ℤ) :=
  (lowDegTaggedEdges inst)[idx.1]'(by simpa [lowDegMultiEdgeCoverInst] using idx.2)

/-- Extract the selected external links from a multigraph edge-index subset `I`. -/
@[expose] def extractExtLinks (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length)) :
    Finset (Sym2 (Fin inst.n)) :=
  I.biUnion fun idx =>
    match lowDegTagAt inst idx with
    | (.ext u v, _) => {s(u, v)}
    | (.gadget _ _, _) => ∅

/-- Active corners of component `c` covered by external link subset `F_ext`. -/
@[expose] def extCoveredCorners (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (F_ext : Finset (Sym2 (Fin inst.n))) : Finset (Fin inst.n) :=
  (activeCorners inst c).filter fun u => ∃ e ∈ F_ext, u ∈ e

/-- Decode a multigraph `N`-edge cover `I` into a `4`-obstruction cover of `inst`: combines the
selected external links `F_ext` with the optimal local cover `optLocalCover inst c S_c` of every
chain component `c`. -/
@[expose] def decodeLowDegCover (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length)) :
    Finset (Sym2 (Fin inst.n)) :=
  let F_ext := extractExtLinks inst I
  let comps := (findChainDecompositionData inst.graph).1
  F_ext ∪ (Finset.univ : Finset (Fin comps.length)).biUnion fun i =>
    let c := comps[i]
    (optLocalCover inst c (extCoveredCorners inst c F_ext)).getD ∅

/-- Exact solver for `4`-Obstruction Covering when every chain component of `inst.graph` has cut
degree at most `2` (`Lemma~\ref{lem:degree12edgecover}`, `main.tex:243-246`). -/
@[expose] def solveLowDegree4Obstruction (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] :
    Option (Finset (Sym2 (Fin inst.n))) :=
  let comps := (findChainDecompositionData inst.graph).1
  if comps.all fun c => (optLocalCover inst c (activeCorners inst c)).isSome then
    match solveMultiNEdgeCover (lowDegMultiEdgeCoverInst inst) with
    | none => none
    | some I => some (decodeLowDegCover inst I)
  else none

/-! ### Decomposition of Feasibility and Cost Across External Links and Chain Components -/

/-- Internal helper `extLinks_disjoint_internalLinks` for `LowDegreeSolver`. -/
theorem extLinks_disjoint_internalLinks (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c : ChainComponent (Fin inst.n)}
    (hc : c ∈ (findChainDecompositionData inst.graph).1) :
    Disjoint (extLinks inst) (internalLinks inst c) := by
  rw [Finset.disjoint_left]
  intro e he_ext he_int
  exact (Finset.mem_filter.mp he_ext).2 c hc (Finset.mem_filter.mp he_int).2

/-- Internal helper `internalLinks_disjoint_of_ne` for `LowDegreeSolver`. -/
theorem internalLinks_disjoint_of_ne (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c₁ c₂ : ChainComponent (Fin inst.n)}
    (hc₁ : c₁ ∈ (findChainDecompositionData inst.graph).1)
    (hc₂ : c₂ ∈ (findChainDecompositionData inst.graph).1) (hne : c₁ ≠ c₂) :
    Disjoint (internalLinks inst c₁) (internalLinks inst c₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have h1 := (Finset.mem_filter.mp he₁).2
  have h2 := (Finset.mem_filter.mp he₂).2
  revert h1 h2
  refine Sym2.ind (fun u v h1 h2 => ?_) e
  exact Finset.disjoint_left.mp (comps_pairwise_disjoint inst c₁ hc₁ c₂ hc₂ hne)
    (h1 u (by simp)) (h2 u (by simp))

private lemma unique_extLink_of_mem_comp (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c : ChainComponent (Fin inst.n)}
    (hc : c ∈ (findChainDecompositionData inst.graph).1) {u : Fin inst.n} (hu : u ∈ c.verts)
    {e₁ e₂ : Sym2 (Fin inst.n)} (he₁ : e₁ ∈ extLinks inst) (he₂ : e₂ ∈ extLinks inst)
    (hu₁ : u ∈ e₁) (hu₂ : u ∈ e₂) : e₁ = e₂ := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  have hcval := hspec.1 c hc
  have hex_out : ∀ e ∈ extLinks inst, u ∈ e →
      ∃ w, w ∉ c.verts ∧ inst.graph.Adj u w ∧ e = s(u, w) := by
    intro e he hue
    have hlink := (Finset.mem_filter.mp he).1
    have hadj := inst.links_subset_edges e hlink
    have hnot_all := (Finset.mem_filter.mp he).2 c hc
    revert he hue hlink hadj hnot_all
    refine Sym2.ind (fun a b _ hue _ hadj hnot_all => ?_) e
    rcases Sym2.mem_iff.mp hue with rfl | rfl
    · refine ⟨b, fun hb => hnot_all fun z hz => ?_, hadj, rfl⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    · refine ⟨a, fun ha => hnot_all fun z hz => ?_, hadj.symm, Sym2.eq_swap⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  obtain ⟨w₁, hw₁_not, huw₁, rfl⟩ := hex_out e₁ he₁ hu₁
  obtain ⟨w₂, hw₂_not, huw₂, rfl⟩ := hex_out e₂ he₂ hu₂
  have hu_cor : u ∈ corners inst.graph c.verts := mem_corners_iff.mpr ⟨hu, w₁, hw₁_not, huw₁⟩
  obtain ⟨w, -, hw_uniq⟩ :=
    (existsUnique_out_neighbor_of_mem_corners inst.degree_le_three hcval hu_cor).2
  have h1 := hw_uniq w₁ ⟨hw₁_not, huw₁⟩
  have h2 := hw_uniq w₂ ⟨hw₂_not, huw₂⟩
  rw [h1, h2]

private lemma extLink_touching_comp_is_activeCorner (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c : ChainComponent (Fin inst.n)}
    (hc : c ∈ (findChainDecompositionData inst.graph).1) {u : Fin inst.n} (hu : u ∈ c.verts)
    {e : Sym2 (Fin inst.n)} (he : e ∈ extLinks inst) (hue : u ∈ e) :
    u ∈ activeCorners inst c := by
  have hlink := (Finset.mem_filter.mp he).1
  have hadj := inst.links_subset_edges e hlink
  have hnot_all := (Finset.mem_filter.mp he).2 c hc
  refine Finset.mem_filter.mpr ⟨mem_corners_iff.mpr ⟨hu, ?_⟩, e, he, hue⟩
  revert he hue hlink hadj hnot_all
  refine Sym2.ind (fun a b _ hue _ hadj hnot_all => ?_) e
  rcases Sym2.mem_iff.mp hue with rfl | rfl
  · exact ⟨b, fun hb => hnot_all fun z hz => by
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption, hadj⟩
  · exact ⟨a, fun ha => hnot_all fun z hz => by
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption, hadj.symm⟩

/-- Internal helper `isFeasible_iff_decomp` for `LowDegreeSolver`. -/
theorem isFeasible_iff_decomp (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {F : Finset (Sym2 (Fin inst.n))} (hF_sub : F ⊆ inst.links) :
    IsFeasibleObstructionCover inst F ↔
      (∀ v ∈ (findChainDecompositionData inst.graph).2, inst.graph.degree v = 3 →
        ∃ e ∈ F ∩ extLinks inst, v ∈ e) ∧
      (∀ i : Fin (findChainDecompositionData inst.graph).1.length,
        let c := (findChainDecompositionData inst.graph).1[i]
        IsLocalCompCover inst c (extCoveredCorners inst c (F ∩ extLinks inst))
          (F ∩ internalLinks inst c)) := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  set comps := (findChainDecompositionData inst.graph).1
  set lonely := (findChainDecompositionData inst.graph).2
  rw [isFeasibleObstructionCover_four_iff]
  constructor
  · rintro ⟨-, hdeg3, hsq⟩
    refine ⟨fun v hv hdv => ?_, fun i => ?_⟩
    · obtain ⟨e, heF, hve⟩ := hdeg3 v hdv
      refine ⟨e, Finset.mem_inter.mpr
        ⟨heF, Finset.mem_filter.mpr ⟨hF_sub heF, fun c hc hall => ?_⟩⟩, hve⟩
      exact Finset.disjoint_left.mp (hspec.2.2.1 c hc) hv (hall v hve)
    · set c := comps[i]
      refine ⟨Finset.inter_subset_right, fun v hvc hdv hvnot => ?_,
        fun a b c' d hsqG ha hb hc' hd => ?_⟩
      · obtain ⟨e, heF, hve⟩ := hdeg3 v hdv
        by_cases hext : e ∈ extLinks inst
        · exfalso; apply hvnot
          exact Finset.mem_filter.mpr
            ⟨extLink_touching_comp_is_activeCorner inst (List.getElem_mem _) hvc hext hve,
              e, Finset.mem_inter.mpr ⟨heF, hext⟩, hve⟩
        · have he_int : e ∈ internalLinks inst c := by
            have hnot_ext := mt (fun h => Finset.mem_filter.mpr ⟨hF_sub heF, h⟩) hext
            push Not at hnot_ext
            obtain ⟨c', hc', hall⟩ := hnot_ext
            have heq : c' = c :=
              activeCorner_unique_comp inst hc' (List.getElem_mem _) (hall v hve) hvc
            subst heq
            exact Finset.mem_filter.mpr ⟨hF_sub heF, hall⟩
          exact ⟨e, Finset.mem_inter.mpr ⟨heF, he_int⟩, hve⟩
      · have hmem_int : ∀ x y : Fin inst.n, x ∈ c.verts → y ∈ c.verts → s(x, y) ∈ F →
            s(x, y) ∈ F ∩ internalLinks inst c := fun x y hx hy hxy =>
          Finset.mem_inter.mpr ⟨hxy, Finset.mem_filter.mpr ⟨hF_sub hxy, fun z hz => by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩⟩
        rcases hsq a b c' d hsqG with h | h | h | h
        · exact Or.inl (hmem_int a b ha hb h)
        · exact Or.inr (Or.inl (hmem_int b c' hb hc' h))
        · exact Or.inr (Or.inr (Or.inl (hmem_int c' d hc' hd h)))
        · exact Or.inr (Or.inr (Or.inr (hmem_int d a hd ha h)))
  · rintro ⟨hlon, hloc⟩
    refine ⟨hF_sub, fun v hdv => ?_, fun a b c' d hsqG => ?_⟩
    · rcases hspec.2.2.2.1 v with hvlon | ⟨c, hc, hvc⟩
      · obtain ⟨e, he, hve⟩ := hlon v hvlon hdv
        exact ⟨e, (Finset.mem_inter.mp he).1, hve⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        by_cases hcov : v ∈ extCoveredCorners inst comps[i] (F ∩ extLinks inst)
        · obtain ⟨e, he, hve⟩ := (Finset.mem_filter.mp hcov).2
          exact ⟨e, (Finset.mem_inter.mp he).1, hve⟩
        · obtain ⟨e, he, hve⟩ := (hloc ⟨i, hi⟩).2.1 v hvc hdv hcov
          exact ⟨e, (Finset.mem_inter.mp he).1, hve⟩
    · obtain ⟨c, hc, ha, hb, hc', hd⟩ := hspec.2.2.2.2.2 a b c' d hsqG
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      rcases (hloc ⟨i, hi⟩).2.2 a b c' d hsqG ha hb hc' hd with h | h | h | h
      · exact Or.inl (Finset.mem_inter.mp h).1
      · exact Or.inr (Or.inl (Finset.mem_inter.mp h).1)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_inter.mp h).1))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_inter.mp h).1))

/-- Internal helper `coverCost_decomp` for `LowDegreeSolver`. -/
theorem coverCost_decomp (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    {F : Finset (Sym2 (Fin inst.n))} (hF_sub : F ⊆ inst.links) :
    coverCost inst F =
      coverCost inst (F ∩ extLinks inst) +
        ∑ i : Fin (findChainDecompositionData inst.graph).1.length,
          coverCost inst (F ∩ internalLinks inst (findChainDecompositionData inst.graph).1[i]) := by
  set comps := (findChainDecompositionData inst.graph).1
  have hpw_c : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin comps.length)) : Set _)
      (fun i : Fin comps.length => F ∩ internalLinks inst comps[i]) := by
    intro i _ j _ hij
    have hcne : comps[i] ≠ comps[j] := by
      intro heq
      have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
      have hval := hspec.1 comps[i] (List.getElem_mem _)
      have hne_v : comps[i].verts.Nonempty := by
        cases hc : comps[i] with
        | ladder S u v =>
          rw [hc] at hval; exact ⟨u[0]'(by have := hval.1; omega),
            (hval.2.2.2.1 _).mpr (List.mem_append_left _ (List.getElem_mem _))⟩
        | hexagon S z _ _ _ _ _ _ =>
          rw [hc] at hval; exact ⟨z, (hval.2.1 z).mpr (by simp)⟩
      have hdisj : Disjoint comps[i].verts comps[j].verts := by
        have haux : ∀ L : List (ChainComponent (Fin inst.n)),
            (L.Pairwise fun a b => Disjoint a.verts b.verts) →
            ∀ (p q : Fin L.length), p ≠ q → Disjoint L[p].verts L[q].verts := by
          intro L hL p q hpq
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hL p.1 q.1 p.2 q.2 hlt
          · exact (List.pairwise_iff_getElem.mp hL q.1 p.1 q.2 p.2 hgt).symm
        exact haux comps hspec.2.1 i j hij
      obtain ⟨w, hw⟩ := hne_v
      exact Finset.disjoint_left.mp hdisj hw (heq ▸ hw)
    exact (internalLinks_disjoint_of_ne inst (List.getElem_mem _) (List.getElem_mem _) hcne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hdisj_ext : Disjoint (F ∩ extLinks inst)
      ((Finset.univ : Finset (Fin comps.length)).biUnion fun i =>
        F ∩ internalLinks inst comps[i]) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact (extLinks_disjoint_internalLinks inst (List.getElem_mem _)).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hunion : F = (F ∩ extLinks inst) ∪
      (Finset.univ : Finset (Fin comps.length)).biUnion fun i =>
        F ∩ internalLinks inst comps[i] := by
    ext e
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro heF
      by_cases hext : e ∈ extLinks inst
      · exact Or.inl ⟨heF, hext⟩
      · right
        have hnot := mt (fun h => Finset.mem_filter.mpr ⟨hF_sub heF, h⟩) hext
        push Not at hnot
        obtain ⟨c, hc, hall⟩ := hnot
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        exact ⟨⟨i, hi⟩, heF, Finset.mem_filter.mpr ⟨hF_sub heF, hall⟩⟩
    · rintro (⟨heF, _⟩ | ⟨_, heF, _⟩) <;> exact heF
  simp only [coverCost_eq_sum]
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdisj_ext, Finset.sum_biUnion hpw_c]

/-! ### Component Baseline, Shift Sum, and Per-Component Gadget Exactness -/

/-- Baseline constant `C_i` contributed by component `c` to the cost identity. -/
@[expose] def compBaseline (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) : ℤ :=
  match activeCornersList inst c with
  | [] => (optLocalCost inst c ∅).getD 0
  | [c₁] => (optLocalCost inst c {c₁}).getD 0
  | [c₁, c₂] =>
    if isCaseBComp inst c then
      (optLocalCost inst c {c₁}).getD 0 + (optLocalCost inst c {c₂}).getD 0 -
        (optLocalCost inst c {c₁, c₂}).getD 0
    else (optLocalCost inst c {c₁, c₂}).getD 0
  | _ => 0

/-- Internal helper `lgVertShift_eq_on_comp` for `LowDegreeSolver`. -/
theorem lgVertShift_eq_on_comp (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c : ChainComponent (Fin inst.n)}
    (hc : c ∈ (findChainDecompositionData inst.graph).1) {u : Fin inst.n} (hu : u ∈ c.verts) :
    lgVertShift inst u =
      if isCaseBComp inst c then
        match activeCornersList inst c with
        | [c₁, c₂] =>
          match optLocalCost inst c {c₁, c₂}, optLocalCost inst c {c₁},
                optLocalCost inst c {c₂} with
          | some v12, some v1, some v2 =>
            if u = c₁ then v12 - v2 else if u = c₂ then v12 - v1 else 0
          | _, _, _ => 0
        | _ => 0
      else 0 := by
  unfold lgVertShift
  dsimp only
  cases hf : (findChainDecompositionData inst.graph).1.find? _ with
  | none =>
    split_ifs with hB
    · cases hac : activeCornersList inst c with
      | nil => rfl
      | cons c₁ tl =>
        cases tl with
        | nil => rfl
        | cons c₂ tl2 =>
          cases tl2 with
          | nil =>
            have hnot := List.find?_eq_none.mp hf c hc
            simp only [hB, hac, Bool.true_and, decide_eq_true_eq] at hnot
            cases h12 : optLocalCost inst c {c₁, c₂} <;> cases h1 : optLocalCost inst c {c₁} <;>
              cases h2 : optLocalCost inst c {c₂} <;>
              simp only [h12, h1, h2]
            split_ifs with hu1 hu2
            · exact absurd (Or.inl hu1) hnot
            · exact absurd (Or.inr hu2) hnot
            · rfl
          | cons _ _ => rfl
    · rfl
  | some c' =>
    have hc'_mem := List.mem_of_find?_eq_some hf
    have hc'_pred := List.find?_some hf
    simp only [Bool.and_eq_true] at hc'_pred
    cases hac' : activeCornersList inst c' with
    | nil => rw [hac'] at hc'_pred; cases hc'_pred.2
    | cons a₁ tl =>
      cases tl with
      | nil => rw [hac'] at hc'_pred; cases hc'_pred.2
      | cons a₂ tl2 =>
        cases tl2 with
        | nil =>
          rw [hac'] at hc'_pred
          have hu_in_c' : u ∈ c'.verts := by
            rcases of_decide_eq_true hc'_pred.2 with hu1 | hu2
            · exact hu1 ▸ activeCorner_mem_verts inst
                ((mem_activeCornersList_iff inst c' a₁).mp (by rw [hac']; simp))
            · exact hu2 ▸ activeCorner_mem_verts inst
                ((mem_activeCornersList_iff inst c' a₂).mp (by rw [hac']; simp))
          have hce : c' = c := activeCorner_unique_comp inst hc'_mem hc hu_in_c' hu
          subst hce
          simp only [hc'_pred.1, hac', ↓reduceIte]
        | cons _ _ => rw [hac'] at hc'_pred; cases hc'_pred.2

/-- Internal helper `lgVertShift_eq_zero_of_lonely` for `LowDegreeSolver`. -/
theorem lgVertShift_eq_zero_of_lonely (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {v : Fin inst.n}
    (hv : v ∈ (findChainDecompositionData inst.graph).2) :
    lgVertShift inst v = 0 := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  unfold lgVertShift; dsimp only
  cases hf : (findChainDecompositionData inst.graph).1.find? _ with
  | none => rfl
  | some c =>
    exfalso
    have hc_mem := List.mem_of_find?_eq_some hf
    have hc_pred := List.find?_some hf
    simp only [Bool.and_eq_true] at hc_pred
    cases hac : activeCornersList inst c with
    | nil => rw [hac] at hc_pred; cases hc_pred.2
    | cons c₁ tl =>
      cases tl with
      | nil => rw [hac] at hc_pred; cases hc_pred.2
      | cons c₂ tl2 =>
        cases tl2 with
        | nil =>
          rw [hac] at hc_pred
          have hvc : v ∈ c.verts := by
            rcases of_decide_eq_true hc_pred.2 with hv1 | hv2
            · exact hv1 ▸ activeCorner_mem_verts inst
                ((mem_activeCornersList_iff inst c c₁).mp (by rw [hac]; simp))
            · exact hv2 ▸ activeCorner_mem_verts inst
                ((mem_activeCornersList_iff inst c c₂).mp (by rw [hac]; simp))
          exact Finset.disjoint_left.mp (hspec.2.2.1 c hc_mem) hv hvc
        | cons _ _ => rw [hac] at hc_pred; cases hc_pred.2

/-- Internal helper `lgMapVert_eq_orig_of_lonely` for `LowDegreeSolver`. -/
theorem lgMapVert_eq_orig_of_lonely (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {v : Fin inst.n}
    (hv : v ∈ (findChainDecompositionData inst.graph).2) :
    lgMapVert inst v = lgOrig inst.n (findChainDecompositionData inst.graph).1.length v := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  rcases lgMapVert_eq_caseB_or_orig inst v with h | ⟨c, hc, c₁, c₂, _, hac, hv2, _⟩
  · exact h
  · exfalso
    have hvc : v ∈ c.verts := hv2 ▸ activeCorner_mem_verts inst
      ((mem_activeCornersList_iff inst c c₂).mp (by rw [hac]; simp))
    exact Finset.disjoint_left.mp (hspec.2.2.1 c hc) hv hvc

/-- Internal helper `lgMapVert_eq_on_comp` for `LowDegreeSolver`. -/
theorem lgMapVert_eq_on_comp (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] {c : ChainComponent (Fin inst.n)}
    (hc : c ∈ (findChainDecompositionData inst.graph).1) {u : Fin inst.n} (hu : u ∈ c.verts) :
    lgMapVert inst u =
      if isCaseBComp inst c then
        match activeCornersList inst c with
        | [c₁, c₂] =>
          if u = c₂ then lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₁
          else lgOrig inst.n (findChainDecompositionData inst.graph).1.length u
        | _ => lgOrig inst.n (findChainDecompositionData inst.graph).1.length u
      else lgOrig inst.n (findChainDecompositionData inst.graph).1.length u := by
  rcases lgMapVert_eq_caseB_or_orig inst u with h | ⟨c', hc', c₁, c₂, hB, hac, hu2, hmap⟩
  · rw [h]
    split_ifs with hBc
    · cases hac' : activeCornersList inst c with
      | nil => rfl
      | cons a₁ tl =>
        cases tl with
        | nil => rfl
        | cons a₂ tl2 =>
          cases tl2 with
          | nil =>
            dsimp only
            split_ifs with hua2
            · exfalso
              subst hua2
              unfold lgMapVert at h; dsimp only at h
              revert h
              cases hf : (findChainDecompositionData inst.graph).1.find? _ with
              | none =>
                intro _
                have hnot := List.find?_eq_none.mp hf c hc
                simp [hBc, hac'] at hnot
              | some c'' =>
                intro h
                have hc'' := List.mem_of_find?_eq_some hf
                have hp := List.find?_some hf
                simp only [Bool.and_eq_true] at hp
                cases hac'' : activeCornersList inst c'' with
                | nil => rw [hac''] at hp; cases hp.2
                | cons b₁ t =>
                  cases t with
                  | nil => rw [hac''] at hp; cases hp.2
                  | cons b₂ t2 =>
                    cases t2 with
                    | nil =>
                      rw [hac''] at hp
                      have heq2 : u = b₂ := of_decide_eq_true hp.2
                      have ha2c'' : u ∈ c''.verts := activeCorner_mem_verts inst
                        ((mem_activeCornersList_iff inst c'' u).mp (by rw [hac'', heq2]; simp))
                      have hce : c'' = c := activeCorner_unique_comp inst hc'' hc ha2c'' hu
                      subst hce; rw [hac'] at hac''; cases hac''
                      dsimp only at h; rw [hac'] at h; dsimp only at h
                      have hnd := nodup_activeCornersList inst c''
                      rw [hac'] at hnd
                      have hne : a₁ ≠ u := by simpa using (List.nodup_cons.mp hnd).1
                      exact hne (Fin.ext (by simpa [lgOrig] using congrArg Fin.val h))
                    | cons _ _ => rw [hac''] at hp; cases hp.2
            · rfl
          | cons _ _ => rfl
    · rfl
  · have huc' : u ∈ c'.verts := hu2 ▸ activeCorner_mem_verts inst
      ((mem_activeCornersList_iff inst c' c₂).mp (by rw [hac]; simp))
    have hce : c' = c := activeCorner_unique_comp inst hc' hc huc' hu
    subst hce
    rw [hmap]; simp [hB, hac, hu2]

/-- Internal helper `mem_extLinksOrderedList_iff` for `LowDegreeSolver`. -/
theorem mem_extLinksOrderedList_iff (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (u v : Fin inst.n) :
    (u, v) ∈ extLinksOrderedList inst ↔ u.1 < v.1 ∧ s(u, v) ∈ extLinks inst := by
  simp [extLinksOrderedList]

/-- Internal helper `nodup_extLinksOrderedList` for `LowDegreeSolver`. -/
theorem nodup_extLinksOrderedList (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] : (extLinksOrderedList inst).Nodup := by
  unfold extLinksOrderedList
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ((List.nodup_finRange inst.n).filter _).map fun a b h => by cases h; rfl, ?_⟩
  refine (List.nodup_finRange inst.n).imp fun {a b} hab => ?_
  intro p hp1 hp2
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hp1 hp2
  obtain ⟨_, _, rfl⟩ := hp1
  obtain ⟨_, _, h⟩ := hp2
  cases h; exact hab rfl

/-- Internal helper `compGadgetTaggedEdges_nodup_tag` for `LowDegreeSolver`. -/
theorem compGadgetTaggedEdges_nodup_tag (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    (i : Fin (findChainDecompositionData inst.graph).1.length) :
    ∀ t ∈ compGadgetTaggedEdges inst i, ∃ kind, t.1 = .gadget i kind := by
  intro t ht
  unfold compGadgetTaggedEdges at ht; dsimp only at ht
  set c := (findChainDecompositionData inst.graph).1[i]
  cases hac : activeCornersList inst c with
  | nil => rw [hac] at ht; cases ht
  | cons c₁ tl =>
    cases tl with
    | nil =>
      rw [hac] at ht
      cases h1 : optLocalCost inst c {c₁} <;> cases h0 : optLocalCost inst c ∅ <;>
        simp only [h1, h0, List.mem_cons, List.not_mem_nil, or_false] at ht
      cases ht; exact ⟨0, rfl⟩
    | cons c₂ tl2 =>
      cases tl2 with
      | nil =>
        rw [hac] at ht
        split_ifs at ht with hB
        · cases h12 : optLocalCost inst c {c₁, c₂} <;> cases h1 : optLocalCost inst c {c₁} <;>
            cases h2 : optLocalCost inst c {c₂} <;> cases h0 : optLocalCost inst c ∅ <;>
            simp only [h12, h1, h2, h0, List.mem_cons, List.not_mem_nil, or_false] at ht
          cases ht; exact ⟨0, rfl⟩
        · cases h12 : optLocalCost inst c {c₁, c₂} with
          | none => simp only [h12, List.not_mem_nil] at ht
          | some v12 =>
            simp only [h12, List.mem_append] at ht
            rcases ht with (h | h) | h
            · cases h2 : optLocalCost inst c {c₂} <;>
                simp only [h2, List.mem_cons, List.not_mem_nil, or_false] at h
              cases h; exact ⟨0, rfl⟩
            · cases h1 : optLocalCost inst c {c₁} <;>
                simp only [h1, List.mem_cons, List.not_mem_nil, or_false] at h
              cases h; exact ⟨1, rfl⟩
            · cases h0 : optLocalCost inst c ∅ <;>
                simp only [h0, List.mem_cons, List.not_mem_nil, or_false] at h
              cases h; exact ⟨2, rfl⟩
      | cons _ _ => rw [hac] at ht; cases ht

/-- Internal helper `extShiftSum_eq` for `LowDegreeSolver`. -/
theorem extShiftSum_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (F_ext : Finset (Sym2 (Fin inst.n))) (hF_ext : F_ext ⊆ extLinks inst) :
    (∑ e ∈ F_ext,
        Sym2.lift ⟨fun u v => lgVertShift inst u + lgVertShift inst v, fun _ _ => add_comm _ _⟩ e) =
      ∑ i : Fin (findChainDecompositionData inst.graph).1.length,
        ∑ u ∈ extCoveredCorners inst (findChainDecompositionData inst.graph).1[i] F_ext,
          lgVertShift inst u := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  set comps := (findChainDecompositionData inst.graph).1
  -- Rewrite each edge shift as `∑ u : Fin inst.n, if u ∈ e then lgVertShift inst u else 0`:
  have hedge : ∀ e ∈ F_ext,
      Sym2.lift ⟨fun u v => lgVertShift inst u + lgVertShift inst v, fun _ _ => add_comm _ _⟩ e =
        ∑ u : Fin inst.n, if u ∈ e then lgVertShift inst u else 0 := by
    intro e he
    have hadj := inst.links_subset_edges e (Finset.mem_filter.mp (hF_ext he)).1
    revert he hadj
    refine Sym2.ind (fun a b _ hadj => ?_) e
    have hab : a ≠ b := inst.graph.ne_of_adj hadj
    change lgVertShift inst a + lgVertShift inst b =
      ∑ u : Fin inst.n, if u ∈ s(a, b) then lgVertShift inst u else 0
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun u : Fin inst.n => u ∈ s(a, b)) = {a, b} := by
      ext u; simp [Sym2.mem_iff]
    rw [hfilt, Finset.sum_pair hab]
  rw [Finset.sum_congr rfl hedge, Finset.sum_comm]
  -- For each vertex `u`, either `u ∈ lonely` (shift = 0) or `u ∈ comps[i]` (at most 1 ext link!):
  have hverts_eq : (Finset.univ : Finset (Fin inst.n)) =
      (findChainDecompositionData inst.graph).2 ∪
        (Finset.univ : Finset (Fin comps.length)).biUnion fun i => comps[i].verts := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
    rcases hspec.2.2.2.1 u with h | ⟨c, hc, huc⟩
    · exact Or.inl h
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact Or.inr ⟨⟨i, hi⟩, huc⟩
  have hdisj_lc : Disjoint (findChainDecompositionData inst.graph).2
      ((Finset.univ : Finset (Fin comps.length)).biUnion fun i => comps[i].verts) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _; exact hspec.2.2.1 comps[i] (List.getElem_mem _)
  have hpw_c : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin comps.length)) : Set _)
      fun i : Fin comps.length => comps[i].verts := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hspec.2.1 i.1 j.1 i.2 j.2 hlt
    · exact (List.pairwise_iff_getElem.mp hspec.2.1 j.1 i.1 j.2 i.2 hgt).symm
  rw [hverts_eq, Finset.sum_union hdisj_lc, Finset.sum_biUnion hpw_c]
  have hlon0 : ∑ u ∈ (findChainDecompositionData inst.graph).2,
      ∑ e ∈ F_ext, (if u ∈ e then lgVertShift inst u else 0) = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun e _ => ?_
    simp [lgVertShift_eq_zero_of_lonely inst hu]
  rw [hlon0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  set c := comps[i]
  have hsub_ec : extCoveredCorners inst c F_ext ⊆ c.verts := fun u hu =>
    activeCorner_mem_verts inst (Finset.mem_filter.mp hu).1
  rw [← Finset.sum_subset hsub_ec]
  · refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨e₀, he₀F, hue₀⟩ := (Finset.mem_filter.mp hu).2
    rw [Finset.sum_eq_single e₀]
    · simp [hue₀]
    · intro e heF hne
      have hnot : u ∉ e := fun hue =>
        hne (unique_extLink_of_mem_comp inst (List.getElem_mem _) (hsub_ec hu)
          (hF_ext heF) (hF_ext he₀F) hue hue₀)
      simp [hnot]
    · intro hnot; exact absurd he₀F hnot
  · intro u huc hunot
    refine Finset.sum_eq_zero fun e heF => ?_
    have hnot : u ∉ e := fun hue => hunot (Finset.mem_filter.mpr
      ⟨extLink_touching_comp_is_activeCorner inst (List.getElem_mem _) huc (hF_ext heF) hue,
        e, heF, hue⟩)
    simp [hnot]

/-! ### Semantic Characterization Lemmas -/

theorem activeCorners_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) :
    activeCorners inst c =
    (corners inst.graph c.verts).filter fun u => ∃ e ∈ extLinks inst, u ∈ e
 :=
  rfl

theorem activeCornersList_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) :
    activeCornersList inst c =
    (List.finRange inst.n).filter fun u => decide (u ∈ activeCorners inst c)
 :=
  rfl

theorem optLocalCost_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n)) :
    optLocalCost inst c S =
    (optLocalCover inst c S).map fun F => (coverCost inst F : ℤ)
 :=
  rfl

theorem isCaseBComp_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) :
    isCaseBComp inst c =
    match activeCornersList inst c with
    | [c₁, c₂] =>
      match optLocalCost inst c {c₁, c₂}, optLocalCost inst c {c₁},
            optLocalCost inst c {c₂}, optLocalCost inst c ∅ with
      | some _, some _, some _, none => true
      | some v12, some v1, some v2, some v0 => decide (v1 + v2 < v0 + v12)
      | _, _, _, _ => false
    | _ => false
 :=
  rfl

theorem lgOrig_eq (n k : ℕ) (v : Fin n) :
    lgOrig n k v =
      ⟨v.1, by omega⟩ :=
  rfl

theorem lgDum1_eq (n k : ℕ) (i : Fin k) :
    lgDum1 n k i =
      ⟨n + 2 * i.1, by omega⟩ :=
  rfl

theorem lgDum2_eq (n k : ℕ) (i : Fin k) :
    lgDum2 n k i =
      ⟨n + 2 * i.1 + 1, by omega⟩ :=
  rfl

theorem lgMapVert_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (v : Fin inst.n) :
    lgMapVert inst v =
    let comps := (findChainDecompositionData inst.graph).1
    match comps.find? fun c =>
        isCaseBComp inst c &&
        match activeCornersList inst c with
        | [_, c₂] => decide (v = c₂)
        | _ => false with
    | some c =>
      match activeCornersList inst c with
      | [c₁, _] => lgOrig inst.n comps.length c₁
      | _ => lgOrig inst.n comps.length v
    | none => lgOrig inst.n comps.length v
 :=
  rfl

theorem lgVertShift_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (v : Fin inst.n) :
    lgVertShift inst v =
    let comps := (findChainDecompositionData inst.graph).1
    match comps.find? fun c =>
        isCaseBComp inst c &&
        match activeCornersList inst c with
        | [c₁, c₂] => decide (v = c₁ ∨ v = c₂)
        | _ => false with
    | some c =>
      match activeCornersList inst c with
      | [c₁, c₂] =>
        match optLocalCost inst c {c₁, c₂}, optLocalCost inst c {c₁}, optLocalCost inst c {c₂} with
        | some v12, some v1, some v2 =>
          if v = c₁ then v12 - v2 else if v = c₂ then v12 - v1 else 0
        | _, _, _ => 0
      | _ => 0
    | none => 0
 :=
  rfl

theorem extLinksOrderedList_eq (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] :
    extLinksOrderedList inst =
    (List.finRange inst.n).flatMap fun u =>
      ((List.finRange inst.n).filter fun v =>
        decide (u.1 < v.1 ∧ s(u, v) ∈ extLinks inst)).map fun v => (u, v)
 :=
  rfl

theorem compGadgetTaggedEdges_eq (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    (i : Fin (findChainDecompositionData inst.graph).1.length) :
    compGadgetTaggedEdges inst i =
    let comps := (findChainDecompositionData inst.graph).1
    let k := comps.length
    let c := comps[i]
    let d1 := lgDum1 inst.n k i
    let d2 := lgDum2 inst.n k i
    match activeCornersList inst c with
    | [] => []
    | [c₁] =>
      match optLocalCost inst c {c₁}, optLocalCost inst c ∅ with
      | some v1, some v0 => [(.gadget i 0, lgOrig inst.n k c₁, d1, v0 - v1)]
      | _, _ => []
    | [c₁, c₂] =>
      if isCaseBComp inst c then
        match optLocalCost inst c {c₁, c₂}, optLocalCost inst c {c₁},
              optLocalCost inst c {c₂}, optLocalCost inst c ∅ with
        | some v12, some v1, some v2, some v0 =>
          [(.gadget i 0, lgOrig inst.n k c₁, d1, v0 + v12 - v1 - v2)]
        | _, _, _, _ => []
      else
        match optLocalCost inst c {c₁, c₂} with
        | none => []
        | some v12 =>
          (match optLocalCost inst c {c₂} with
            | some v2 => [(.gadget i 0, lgOrig inst.n k c₁, d1, v2 - v12)]
            | none => []) ++
          (match optLocalCost inst c {c₁} with
            | some v1 => [(.gadget i 1, lgOrig inst.n k c₂, d2, v1 - v12)]
            | none => []) ++
          (match optLocalCost inst c ∅ with
            | some v0 => [(.gadget i 2, lgOrig inst.n k c₁, lgOrig inst.n k c₂, v0 - v12)]
            | none => [])
    | _ => []
 :=
  rfl

theorem lowDegTaggedEdges_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj] :
    lowDegTaggedEdges inst =
    let comps := (findChainDecompositionData inst.graph).1
    let k := comps.length
    ((extLinksOrderedList inst).map fun p =>
      (.ext p.1 p.2, lgMapVert inst p.1, lgMapVert inst p.2,
        (inst.cost s(p.1, p.2) : ℤ) + lgVertShift inst p.1 + lgVertShift inst p.2)) ++
    ((List.finRange k).flatMap (compGadgetTaggedEdges inst))
 :=
  rfl

theorem lowDegReqVerts_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj] :
    lowDegReqVerts inst =
    let data := findChainDecompositionData inst.graph
    let comps := data.1
    let k := comps.length
    let lonelyReq : Finset (Fin (inst.n + 2 * k)) :=
      (data.2.filter fun v => inst.graph.degree v = 3).image (lgOrig inst.n k)
    let compReq : Finset (Fin (inst.n + 2 * k)) :=
      (Finset.univ : Finset (Fin k)).biUnion fun i =>
        let c := comps[i]
        match activeCornersList inst c with
        | [c₁] => {lgOrig inst.n k c₁}
        | [c₁, c₂] =>
          if isCaseBComp inst c then {lgOrig inst.n k c₁}
          else {lgOrig inst.n k c₁, lgOrig inst.n k c₂}
        | _ => ∅
    lonelyReq ∪ compReq
 :=
  rfl

theorem lowDegTagAt_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (idx : Fin (lowDegMultiEdgeCoverInst inst).edges.length) :
    lowDegTagAt inst idx =
    (lowDegTaggedEdges inst)[idx.1]'(by simpa [lowDegMultiEdgeCoverInst] using idx.2)
 :=
  rfl

theorem extractExtLinks_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length)) :
    extractExtLinks inst I =
    I.biUnion fun idx =>
      match lowDegTagAt inst idx with
      | (.ext u v, _) => {s(u, v)}
      | (.gadget _ _, _) => ∅
 :=
  rfl

theorem extCoveredCorners_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (F_ext : Finset (Sym2 (Fin inst.n))) :
    extCoveredCorners inst c F_ext =
    (activeCorners inst c).filter fun u => ∃ e ∈ F_ext, u ∈ e
 :=
  rfl

theorem decodeLowDegCover_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length)) :
    decodeLowDegCover inst I =
    let F_ext := extractExtLinks inst I
    let comps := (findChainDecompositionData inst.graph).1
    F_ext ∪ (Finset.univ : Finset (Fin comps.length)).biUnion fun i =>
      let c := comps[i]
      (optLocalCover inst c (extCoveredCorners inst c F_ext)).getD ∅
 :=
  rfl

theorem solveLowDegree4Obstruction_eq (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] :
    solveLowDegree4Obstruction inst =
    let comps := (findChainDecompositionData inst.graph).1
    if comps.all fun c => (optLocalCover inst c (activeCorners inst c)).isSome then
      match solveMultiNEdgeCover (lowDegMultiEdgeCoverInst inst) with
      | none => none
      | some I => some (decodeLowDegCover inst I)
    else none
 :=
  rfl

theorem compBaseline_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) :
    compBaseline inst c =
    match activeCornersList inst c with
    | [] => (optLocalCost inst c ∅).getD 0
    | [c₁] => (optLocalCost inst c {c₁}).getD 0
    | [c₁, c₂] =>
      if isCaseBComp inst c then
        (optLocalCost inst c {c₁}).getD 0 + (optLocalCost inst c {c₂}).getD 0 -
          (optLocalCost inst c {c₁, c₂}).getD 0
      else (optLocalCost inst c {c₁, c₂}).getD 0
    | _ => 0
 :=
  rfl

theorem lowDegMultiEdgeCoverInst_n (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] :
    (lowDegMultiEdgeCoverInst inst).n =
      inst.n + 2 * (findChainDecompositionData inst.graph).1.length :=
  rfl

theorem lowDegMultiEdgeCoverInst_edges (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] :
    (lowDegMultiEdgeCoverInst inst).edges = (lowDegTaggedEdges inst).map Prod.snd :=
  rfl

theorem lowDegMultiEdgeCoverInst_edges_length (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] :
    (lowDegMultiEdgeCoverInst inst).edges.length = (lowDegTaggedEdges inst).length :=
  List.length_map _

theorem lowDegMultiEdgeCoverInst_req (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] :
    (lowDegMultiEdgeCoverInst inst).req = lowDegReqVerts inst :=
  rfl

end Papers.arxiv_2311_17010
