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


public import Papers.arxiv_2311_17010.LowDegreeSolverCore
import Mathlib.Tactic.Linarith

/-!
# Low-Degree `4`-Obstruction Tag & Gadget Edge Lemmas (`Lemma~\ref{lem:degree12edgecover}`)

Index extraction helpers (`lowDegExtIdx`, `lowDegGadIdx`) and tagged-edge endpoint/sign lemmas
connecting `lowDegMultiEdgeCoverInst` with `LowDegreeSolver`.

## Main results

* `Papers.arxiv_2311_17010.compGadgetTaggedEdges_nonneg_and_endpoints`
* `Papers.arxiv_2311_17010.lowDegTagAt_ext_spec`, `Papers.arxiv_2311_17010.lowDegTagAt_gad_spec`
-/

public section

namespace Papers.arxiv_2311_17010

/-- Internal helper `exists_idx_of_mem_lowDegTaggedEdges` for `LowDegreeSolver`. -/
theorem exists_idx_of_mem_lowDegTaggedEdges (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    {x : LowDegEdgeTag inst.n (findChainDecompositionData inst.graph).1.length ×
      (Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) ×
       Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) × ℤ)}
    (hx : x ∈ lowDegTaggedEdges inst) :
    ∃ idx : Fin (lowDegMultiEdgeCoverInst inst).edges.length,
      lowDegTagAt inst idx = x ∧
      (lowDegMultiEdgeCoverInst inst).edges[idx] = x.2 := by
  obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hx
  have hm' : m < (lowDegMultiEdgeCoverInst inst).edges.length := by
    rw [lowDegMultiEdgeCoverInst_edges_length]; exact hm
  refine ⟨⟨m, hm'⟩, hget, ?_⟩
  change ((lowDegTaggedEdges inst).map Prod.snd)[m]'(by simpa using hm) = x.2
  rw [List.getElem_map, hget]

/-- Every gadget edge of component `i` has nonnegative weight (`≥ 0`), and endpoints restricted to
`{lgOrig c₁, lgOrig c₂, lgDum1 i, lgDum2 i}`. -/
theorem compGadgetTaggedEdges_nonneg_and_endpoints (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    {i : Fin (findChainDecompositionData inst.graph).1.length}
    (hcval : (findChainDecompositionData inst.graph).1[i].IsValid inst.graph) :
    ∀ t ∈ compGadgetTaggedEdges inst i,
      0 ≤ t.2.2.2 ∧
      (∀ u : Fin inst.n, lgOrig inst.n (findChainDecompositionData inst.graph).1.length u = t.2.1 ∨
        lgOrig inst.n (findChainDecompositionData inst.graph).1.length u = t.2.2.1 →
        u ∈ activeCorners inst (findChainDecompositionData inst.graph).1[i]) := by
  intro t ht
  rw [compGadgetTaggedEdges_eq] at ht; dsimp only at ht
  have hmem_ac : ∀ u, u ∈ activeCornersList inst (findChainDecompositionData inst.graph).1[i] →
      u ∈ activeCorners inst (findChainDecompositionData inst.graph).1[i] := fun u hu =>
    (mem_activeCornersList_iff inst _ u).mp hu
  have horig_ne_d1 : ∀ u : Fin inst.n,
      lgOrig inst.n (findChainDecompositionData inst.graph).1.length u ≠
      lgDum1 inst.n (findChainDecompositionData inst.graph).1.length i := fun u h => by
    have := congrArg Fin.val h; simp only [lgOrig_eq, lgDum1_eq] at this; omega
  have horig_ne_d2 : ∀ u : Fin inst.n,
      lgOrig inst.n (findChainDecompositionData inst.graph).1.length u ≠
      lgDum2 inst.n (findChainDecompositionData inst.graph).1.length i := fun u h => by
    have := congrArg Fin.val h; simp only [lgOrig_eq, lgDum2_eq] at this; omega
  have horig_inj : ∀ a b : Fin inst.n,
      lgOrig inst.n (findChainDecompositionData inst.graph).1.length a =
      lgOrig inst.n (findChainDecompositionData inst.graph).1.length b → a = b :=
    fun a b h => Fin.ext (by simpa [lgOrig_eq] using congrArg Fin.val h)
  cases hac : activeCornersList inst (findChainDecompositionData inst.graph).1[i] with
  | nil => rw [hac] at ht; cases ht
  | cons c₁ tl =>
    cases tl with
    | nil =>
      rw [hac] at ht
      cases h1 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁} <;>
        cases h0 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] ∅ <;>
        simp only [h1, h0, List.mem_cons, List.not_mem_nil, or_false] at ht
      rename_i v1 v0
      cases ht
      refine ⟨?_, fun u hu => ?_⟩
      · have hle := optLocalCost_mono_le inst hcval (Finset.empty_subset {c₁}) h0 h1
        dsimp only; omega
      · rcases hu with h | h
        · rw [horig_inj _ _ h]; exact hmem_ac c₁ (by rw [hac]; simp)
        · exact absurd h (horig_ne_d1 u)
    | cons c₂ tl2 =>
      cases tl2 with
      | nil =>
        rw [hac] at ht
        split_ifs at ht with hB
        · cases h12 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁, c₂} <;>
            cases h1 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁} <;>
            cases h2 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₂} <;>
            cases h0 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] ∅ <;>
            simp only [h12, h1, h2, h0, List.mem_cons, List.not_mem_nil, or_false] at ht
          rename_i v12 v1 v2 v0
          cases ht
          rw [isCaseBComp_eq] at hB
          simp only [hac, h12, h1, h2, h0, decide_eq_true_eq] at hB
          refine ⟨by dsimp only; omega, fun u hu => ?_⟩
          rcases hu with h | h
          · rw [horig_inj _ _ h]; exact hmem_ac c₁ (by rw [hac]; simp)
          · exact absurd h (horig_ne_d1 u)
        · cases h12 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁, c₂} with
          | none => simp only [h12, List.not_mem_nil] at ht
          | some v12 =>
            simp only [h12, List.mem_append] at ht
            rcases ht with (h | h) | h
            · cases h2 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₂} <;>
                simp only [h2, List.mem_cons, List.not_mem_nil, or_false] at h
              rename_i v2; cases h
              have hle := optLocalCost_mono_le inst hcval (by simp : ({c₂} : Finset _) ⊆ {c₁, c₂})
                h2 h12
              refine ⟨by dsimp only; omega, fun u hu => ?_⟩
              rcases hu with h' | h'
              · rw [horig_inj _ _ h']; exact hmem_ac c₁ (by rw [hac]; simp)
              · exact absurd h' (horig_ne_d1 u)
            · cases h1 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁} <;>
                simp only [h1, List.mem_cons, List.not_mem_nil, or_false] at h
              rename_i v1; cases h
              have hle := optLocalCost_mono_le inst hcval (by simp : ({c₁} : Finset _) ⊆ {c₁, c₂})
                h1 h12
              refine ⟨by dsimp only; omega, fun u hu => ?_⟩
              rcases hu with h' | h'
              · rw [horig_inj _ _ h']; exact hmem_ac c₂ (by rw [hac]; simp)
              · exact absurd h' (horig_ne_d2 u)
            · cases h0 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] ∅ <;>
                simp only [h0, List.mem_cons, List.not_mem_nil, or_false] at h
              rename_i v0; cases h
              have hle := optLocalCost_mono_le inst hcval (Finset.empty_subset {c₁, c₂}) h0 h12
              refine ⟨by dsimp only; omega, fun u hu => ?_⟩
              rcases hu with h' | h'
              · rw [horig_inj _ _ h']; exact hmem_ac c₁ (by rw [hac]; simp)
              · rw [horig_inj _ _ h']; exact hmem_ac c₂ (by rw [hac]; simp)
      | cons _ _ => rw [hac] at ht; cases ht

/-- Filter `I` to indices of external-link edges in `lowDegMultiEdgeCoverInst inst`. -/
@[expose] def lowDegExtIdx (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length)) :
    Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length) :=
  I.filter fun idx =>
    (match lowDegTagAt inst idx with | (.ext _ _, _) => true | (.gadget _ _, _) => false) = true

/-- Filter `I` to indices of gadget edges belonging to chain component `i`. -/
@[expose] def lowDegGadIdx (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length))
    (i : Fin (findChainDecompositionData inst.graph).1.length) :
    Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length) :=
  I.filter fun idx =>
    (match lowDegTagAt inst idx with
      | (.ext _ _, _) => false | (.gadget ci _, _) => decide (ci = i)) = true

/-- Specification of an external-link tagged edge at index `idx`. -/
theorem lowDegTagAt_ext_spec (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    (idx : Fin (lowDegMultiEdgeCoverInst inst).edges.length) (u v : Fin inst.n)
    (e : Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) ×
         Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) × ℤ)
    (hget : lowDegTagAt inst idx = (.ext u v, e)) :
    u.1 < v.1 ∧ s(u, v) ∈ extLinks inst ∧
    (lowDegMultiEdgeCoverInst inst).edges[idx] = (lgMapVert inst u, lgMapVert inst v,
      (inst.cost s(u, v) : ℤ) + lgVertShift inst u + lgVertShift inst v) := by
  have hlt : idx.1 < (extLinksOrderedList inst).length := by
    by_contra hge; push Not at hge
    simp only [lowDegTagAt_eq, lowDegTaggedEdges_eq] at hget
    rw [List.getElem_append_right (by simpa using hge)] at hget
    obtain ⟨ci, _, hci⟩ := List.mem_flatMap.mp (hget ▸ List.getElem_mem _)
    obtain ⟨_, ht⟩ := compGadgetTaggedEdges_nodup_tag inst ci _ hci
    cases ht
  have hget' := hget
  simp only [lowDegTagAt_eq, lowDegTaggedEdges_eq] at hget'
  rw [List.getElem_append_left (by simpa using hlt), List.getElem_map] at hget'
  have hmem := (mem_extLinksOrderedList_iff inst u v).mp
    ((by cases hget'; rfl : (extLinksOrderedList inst)[idx.1] = (u, v)) ▸ List.getElem_mem hlt)
  refine ⟨hmem.1, hmem.2, ?_⟩
  change ((lowDegTaggedEdges inst).map Prod.snd)[idx.1]'(by
    rw [← lowDegMultiEdgeCoverInst_edges]; exact idx.2) = _
  rw [List.getElem_map]
  have heq : (lowDegTaggedEdges inst)[idx.1]'(
    (lowDegMultiEdgeCoverInst_edges_length inst) ▸ idx.2) = (.ext u v, e) := hget
  rw [heq]; cases hget'; rfl

/-- Specification of a gadget tagged edge at index `idx`. -/
theorem lowDegTagAt_gad_spec (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    (idx : Fin (lowDegMultiEdgeCoverInst inst).edges.length)
    (ci : Fin (findChainDecompositionData inst.graph).1.length) (kind : ℕ)
    (e : Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) ×
         Fin (inst.n + 2 * (findChainDecompositionData inst.graph).1.length) × ℤ)
    (hget : lowDegTagAt inst idx = (.gadget ci kind, e)) :
    (.gadget ci kind, e) ∈ compGadgetTaggedEdges inst ci ∧
    (lowDegMultiEdgeCoverInst inst).edges[idx] = e := by
  have hge : (extLinksOrderedList inst).length ≤ idx.1 := by
    by_contra hlt; push Not at hlt
    simp only [lowDegTagAt_eq, lowDegTaggedEdges_eq] at hget
    rw [List.getElem_append_left (by simpa using hlt), List.getElem_map] at hget
    cases hget
  have hmem_all : (LowDegEdgeTag.gadget ci kind, e) ∈
      (List.finRange (findChainDecompositionData inst.graph).1.length).flatMap
        (compGadgetTaggedEdges inst) := by
    have hget' := hget
    simp only [lowDegTagAt_eq, lowDegTaggedEdges_eq] at hget'
    rw [List.getElem_append_right (by simpa using hge)] at hget'
    exact hget' ▸ List.getElem_mem _
  obtain ⟨cj, _, hcj⟩ := List.mem_flatMap.mp hmem_all
  obtain ⟨_, ht⟩ := compGadgetTaggedEdges_nodup_tag inst cj _ hcj
  cases ht
  refine ⟨hcj, ?_⟩
  change ((lowDegTaggedEdges inst).map Prod.snd)[idx.1]'(by
    rw [← lowDegMultiEdgeCoverInst_edges]; exact idx.2) = e
  rw [List.getElem_map]; exact congrArg Prod.snd hget

/-- Any external edge index in `lowDegExtIdx inst I` incident to `lgOrig x` produces an external
link in `extractExtLinks inst I` with an endpoint mapping to `lgOrig x`. -/
theorem lowDegExtIdx_touch_spec (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj]
    {I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length)}
    {idx : Fin (lowDegMultiEdgeCoverInst inst).edges.length}
    (hidx : idx ∈ lowDegExtIdx inst I) (x : Fin inst.n)
    (hx : lgOrig inst.n (findChainDecompositionData inst.graph).1.length x =
            ((lowDegMultiEdgeCoverInst inst).edges[idx]).1 ∨
          lgOrig inst.n (findChainDecompositionData inst.graph).1.length x =
            ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.1) :
    ∃ e ∈ extractExtLinks inst I, ∃ u : Fin inst.n,
      u ∈ e ∧ lgMapVert inst u =
        lgOrig inst.n (findChainDecompositionData inst.graph).1.length x := by
  have hidxI := (Finset.mem_filter.mp hidx).1
  have hidxF := (Finset.mem_filter.mp hidx).2
  cases hget : lowDegTagAt inst idx with
  | mk tag ed =>
    cases tag with
    | gadget _ _ => simp only [hget] at hidxF; cases hidxF
    | ext u v =>
      have he_eq := (lowDegTagAt_ext_spec inst idx u v ed hget).2.2
      have he_in : s(u, v) ∈ extractExtLinks inst I :=
        Finset.mem_biUnion.mpr ⟨idx, hidxI, by simp [hget]⟩
      rw [he_eq] at hx
      rcases hx with h | h
      · exact ⟨s(u, v), he_in, u, by simp, h.symm⟩
      · exact ⟨s(u, v), he_in, v, by simp, h.symm⟩

/-- Characterize a Case-A gadget edge touching the first active corner `c₁`. -/
theorem lowDegGadTouch_caseA_c1 (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    {I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length)}
    (i : Fin (findChainDecompositionData inst.graph).1.length)
    {c₁ c₂ : Fin inst.n} {v12 : ℤ}
    (hac : activeCornersList inst (findChainDecompositionData inst.graph).1[i] = [c₁, c₂])
    (hBf : isCaseBComp inst (findChainDecompositionData inst.graph).1[i] = false)
    (hv12 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁, c₂} = some v12)
    {idx : Fin (lowDegMultiEdgeCoverInst inst).edges.length} (hidx : idx ∈ lowDegGadIdx inst I i)
    (htc : lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₁ =
             ((lowDegMultiEdgeCoverInst inst).edges[idx]).1 ∨
           lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₁ =
             ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.1) :
    (∃ v2, optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₂} = some v2 ∧
      ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.2 = v2 - v12) ∨
    (∃ v0, optLocalCost inst (findChainDecompositionData inst.graph).1[i] ∅ = some v0 ∧
      ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.2 = v0 - v12) := by
  have hnd := nodup_activeCornersList inst (findChainDecompositionData inst.graph).1[i]
  rw [hac] at hnd
  have hc12_ne : c₁ ≠ c₂ := by simpa using (List.nodup_cons.mp hnd).1
  have hf := (Finset.mem_filter.mp hidx).2
  cases hget : lowDegTagAt inst idx with
  | mk tag ed =>
    cases tag with
    | ext _ _ => simp only [hget] at hf; cases hf
    | gadget ci kind =>
      simp only [hget, decide_eq_true_eq] at hf; subst hf
      obtain ⟨hmem_g, hedge⟩ := lowDegTagAt_gad_spec inst idx ci kind ed hget
      rw [compGadgetTaggedEdges_eq] at hmem_g; dsimp only at hmem_g
      simp only [hac, hBf, Bool.false_eq_true, ↓reduceIte, hv12, List.mem_append] at hmem_g
      rcases hmem_g with (h | h) | h
      · cases h2 : optLocalCost inst (findChainDecompositionData inst.graph).1[ci] {c₂} <;>
          simp only [h2, List.mem_cons, List.not_mem_nil, or_false] at h
        rename_i v2; cases h; exact Or.inl ⟨v2, rfl, by rw [hedge]⟩
      · cases h1 : optLocalCost inst (findChainDecompositionData inst.graph).1[ci] {c₁} <;>
          simp only [h1, List.mem_cons, List.not_mem_nil, or_false] at h
        cases h; exfalso; rw [hedge] at htc
        rcases htc with h' | h'
        · exact hc12_ne (Fin.ext (by simpa [lgOrig_eq] using congrArg Fin.val h'))
        · have := congrArg Fin.val h'
          simp only [lgOrig_eq, lgDum2_eq] at this; omega
      · cases h0 : optLocalCost inst (findChainDecompositionData inst.graph).1[ci] ∅ <;>
          simp only [h0, List.mem_cons, List.not_mem_nil, or_false] at h
        rename_i v0; cases h; exact Or.inr ⟨v0, rfl, by rw [hedge]⟩

/-- Characterize a Case-A gadget edge touching the second active corner `c₂`. -/
theorem lowDegGadTouch_caseA_c2 (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    {I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length)}
    (i : Fin (findChainDecompositionData inst.graph).1.length)
    {c₁ c₂ : Fin inst.n} {v12 : ℤ}
    (hac : activeCornersList inst (findChainDecompositionData inst.graph).1[i] = [c₁, c₂])
    (hBf : isCaseBComp inst (findChainDecompositionData inst.graph).1[i] = false)
    (hv12 : optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁, c₂} = some v12)
    {idx : Fin (lowDegMultiEdgeCoverInst inst).edges.length} (hidx : idx ∈ lowDegGadIdx inst I i)
    (htc : lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₂ =
             ((lowDegMultiEdgeCoverInst inst).edges[idx]).1 ∨
           lgOrig inst.n (findChainDecompositionData inst.graph).1.length c₂ =
             ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.1) :
    (∃ v1, optLocalCost inst (findChainDecompositionData inst.graph).1[i] {c₁} = some v1 ∧
      ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.2 = v1 - v12) ∨
    (∃ v0, optLocalCost inst (findChainDecompositionData inst.graph).1[i] ∅ = some v0 ∧
      ((lowDegMultiEdgeCoverInst inst).edges[idx]).2.2 = v0 - v12) := by
  have hnd := nodup_activeCornersList inst (findChainDecompositionData inst.graph).1[i]
  rw [hac] at hnd
  have hc12_ne : c₁ ≠ c₂ := by simpa using (List.nodup_cons.mp hnd).1
  have hf := (Finset.mem_filter.mp hidx).2
  cases hget : lowDegTagAt inst idx with
  | mk tag ed =>
    cases tag with
    | ext _ _ => simp only [hget] at hf; cases hf
    | gadget ci kind =>
      simp only [hget, decide_eq_true_eq] at hf; subst hf
      obtain ⟨hmem_g, hedge⟩ := lowDegTagAt_gad_spec inst idx ci kind ed hget
      rw [compGadgetTaggedEdges_eq] at hmem_g; dsimp only at hmem_g
      simp only [hac, hBf, Bool.false_eq_true, ↓reduceIte, hv12, List.mem_append] at hmem_g
      rcases hmem_g with (h | h) | h
      · cases h2 : optLocalCost inst (findChainDecompositionData inst.graph).1[ci] {c₂} <;>
          simp only [h2, List.mem_cons, List.not_mem_nil, or_false] at h
        cases h; exfalso; rw [hedge] at htc
        rcases htc with h' | h'
        · exact hc12_ne (Fin.ext (by simpa [lgOrig_eq] using congrArg Fin.val h')).symm
        · have := congrArg Fin.val h'
          simp only [lgOrig_eq, lgDum1_eq] at this; omega
      · cases h1 : optLocalCost inst (findChainDecompositionData inst.graph).1[ci] {c₁} <;>
          simp only [h1, List.mem_cons, List.not_mem_nil, or_false] at h
        rename_i v1; cases h; exact Or.inl ⟨v1, rfl, by rw [hedge]⟩
      · cases h0 : optLocalCost inst (findChainDecompositionData inst.graph).1[ci] ∅ <;>
          simp only [h0, List.mem_cons, List.not_mem_nil, or_false] at h
        rename_i v0; cases h; exact Or.inr ⟨v0, rfl, by rw [hedge]⟩


/-! ### Semantic Characterization Lemmas -/

theorem lowDegExtIdx_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length)) :
    lowDegExtIdx inst I =
    I.filter fun idx =>
      (match lowDegTagAt inst idx with | (.ext _ _, _) => true | (.gadget _ _, _) => false) = true
 :=
  rfl

theorem lowDegGadIdx_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (I : Finset (Fin (lowDegMultiEdgeCoverInst inst).edges.length))
    (i : Fin (findChainDecompositionData inst.graph).1.length) :
    lowDegGadIdx inst I i =
    I.filter fun idx =>
      (match lowDegTagAt inst idx with
        | (.ext _ _, _) => false | (.gadget ci _, _) => decide (ci = i)) = true
 :=
  rfl

end Papers.arxiv_2311_17010
