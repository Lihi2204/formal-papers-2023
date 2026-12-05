module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.ComputableScale
public import Papers.arxiv_2302_04747.Preprocessing

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Computable Preprocessing, Subinstances, and Single-Root Separator

This module implements and certifies under `Turing.MultiTapeTM.ComputableInPolyTime` the recursive
building blocks shared by Algorithm 1 for both single-rooted planar DST and multi-rooted planar
MR-DST (`arXiv:2302.04747`, Sections 3–4):

* `scaledCostTable` & `MaskRepresents`: exact original-ID bitmask correspondence between recursive
  working subinstances `WorkInst` and top-level scaled edge costs.
* `WorkInst.SubOf`: uniform subinstance invariant relative to a root working instance `W₀`, giving
  a depth-independent quadratic bound on `(encWorkInst W).length`.
* `pruneWorkInst`: polynomial-time distance-bound preprocessing (`MRDSTInstance.pruneByDist`).
* `singleTermIds`: polynomial-time base-case solver for `|X| ≤ 1`.
* `buildSubInsts`: polynomial-time construction of non-empty-terminal induced subinstances
  matching Definitions 6 & 10 on the nose, with unconditional `WorkInst.SubOf` and total terminal
  count preservation.

## Main definitions

* `Papers.arxiv_2302_04747.scaledCostTable`
* `Papers.arxiv_2302_04747.WorkInst.OrigIdsValid`,
  `Papers.arxiv_2302_04747.MaskRepresents`,
  `Papers.arxiv_2302_04747.WorkInst.SubOf`
* `Papers.arxiv_2302_04747.pruneWorkInst`
* `Papers.arxiv_2302_04747.singleTermIds`
* `Papers.arxiv_2302_04747.buildOneSubInst`, `Papers.arxiv_2302_04747.buildSubInsts`

## Main results

* `Papers.arxiv_2302_04747.WorkInst.SubOf.encLength_le`
* `Papers.arxiv_2302_04747.computableInPolyTime_pruneWorkInst`,
  `Papers.arxiv_2302_04747.pruneWorkInst_spec`
* `Papers.arxiv_2302_04747.computableInPolyTime_singleTermIds`,
  `Papers.arxiv_2302_04747.singleTermIds_spec`
* `Papers.arxiv_2302_04747.computableInPolyTime_buildSubInsts`,
  `Papers.arxiv_2302_04747.buildSubInsts_subOf`,
  `Papers.arxiv_2302_04747.buildOneSubInst_edges_eq`
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open scoped Cslib.Complexity List

/-! ### Scaled Cost Table, Bitmask Representation, and Uniform Encoding-Length Invariant -/

/-- Build a length-`m₀` table mapping each original edge ID `id < m₀` to its scaled cost in
`edges` (or `0` if absent). -/
@[expose] def scaledCostTable (m₀ : ℕ) (edges : List WorkEdge) : List ℕ :=
  (List.range m₀).map fun id => (edges.find? fun e => e.2.2 == id).elim 0 fun e => e.2.1

/-- Length of `scaledCostTable m₀ edges` equals `m₀`. -/
@[simp] theorem length_scaledCostTable (m₀ : ℕ) (edges : List WorkEdge) :
    (scaledCostTable m₀ edges).length = m₀ := by
  simp [scaledCostTable]

/-- `scaledCostTable` is computable in polynomial time when `m₀` is given in unary. -/
theorem computableInPolyTime_scaledCostTable :
    ComputableInPolyTime (fun p : ℕ × List WorkEdge => scaledCostTable p.1 p.2)
      (encPair encUnary (encList encWorkEdge)) (encList encNat) := by
  unfold scaledCostTable
  let encIn := encPair encUnary (encList encWorkEdge)
  let encQ := encPair encIn encUnary
  have hrange : ComputableInPolyTime (fun p : ℕ × List WorkEdge => List.range p.1)
      encIn (encList encUnary) := by
    polytime
  have hedges : ComputableInPolyTime (fun q : (ℕ × List WorkEdge) × ℕ => q.1.2)
      encQ (encList encWorkEdge) :=
    (ComputableInPolyTime.snd encUnary (encList encWorkEdge)).comp
      (ComputableInPolyTime.fst encIn encUnary)
  have hid : ComputableInPolyTime (fun q : (ℕ × List WorkEdge) × ℕ => q.2) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encIn encUnary)
  have htest : ComputableInPolyTime
      (fun r : ((ℕ × List WorkEdge) × ℕ) × WorkEdge => r.2.2.2 == r.1.2)
      (encPair encQ encWorkEdge) encBool :=
    natBeqPoly
      ((ComputableInPolyTime.snd encQ encWorkEdge).snd'.snd')
      (hid.comp (ComputableInPolyTime.fst encQ encWorkEdge))
  have hfound := ComputableInPolyTime.findWithInput
    (encIn := encQ) (encA := encWorkEdge)
    (test := fun q e => e.2.2 == q.2) hedges htest
  have hval := ComputableInPolyTime.optionElimWithInput
    (encA := encQ) (encB := encWorkEdge) (encC := encNat)
    (body := fun _ e => e.2.1)
    hfound (ComputableInPolyTime.const 0)
    ((ComputableInPolyTime.snd encQ encWorkEdge).snd'.fst')
  exact ComputableInPolyTime.mapWithInput hrange hval

/-- When original edge IDs in `edges` are duplicate-free, `scaledCostTable` recovers every edge's
scaled cost exactly. -/
theorem getD_scaledCostTable_of_nodup (m₀ : ℕ) (edges : List WorkEdge)
    (hnd : (edges.map fun e => e.2.2).Nodup) {e : WorkEdge} (he : e ∈ edges)
    (hlt : e.2.2 < m₀) :
    (scaledCostTable m₀ edges).getD e.2.2 0 = e.2.1 := by
  have hget : (scaledCostTable m₀ edges).getD e.2.2 0 =
      (edges.find? fun x => x.2.2 == e.2.2).elim 0 fun x => x.2.1 := by
    rw [List.getD_eq_getElem _ _ (by simp [hlt])]
    simp [scaledCostTable]
  rw [hget]
  cases hf : edges.find? (fun x => x.2.2 == e.2.2) with
  | none =>
    have hno := List.find?_eq_none.mp hf e he
    exact (hno (beq_self_eq_true e.2.2)).elim
  | some x =>
    have hx_mem := List.mem_of_find?_eq_some hf
    have hx_eq : x.2.2 = e.2.2 := beq_iff_eq.mp (by simpa using List.find?_some hf)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hij : i = j := (hnd.getElem_inj_iff
      (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using hx_eq)
    subst hij
    rfl

/-- Original-ID consistency of a `WorkInst` against a top-level `costs` table of length `m₀`. -/
@[expose] def WorkInst.OrigIdsValid (W : WorkInst) (costs : List ℕ) : Prop :=
  (W.edges.map fun e => e.2.2).Nodup ∧
    ∀ e ∈ W.edges, e.2.2 < costs.length ∧ costs.getD e.2.2 0 = e.2.1

/-- `MaskRepresents W hwf m₀ mask F` states that `mask` has length `m₀` and its `true` bits are
precisely the original edge IDs of `F` inside `W`. -/
@[expose] def MaskRepresents (W : WorkInst) (hwf : W.WellFormed) (m₀ : ℕ) (mask : List Bool)
    (F : Finset (Fin (W.toMRDSTInstance hwf).graph.edges.length)) : Prop :=
  mask.length = m₀ ∧
    ∀ id, mask.getD id false = true ↔
      ∃ e ∈ F,
        (W.edges[e.val]'(by rw [← WorkInst.toMRDSTInstance_edges_length]; exact e.isLt)).2.2 =
          id

/-- When `mask` represents `F` in `W` and `W.OrigIdsValid costs`, `maskCost costs mask` equals
`edgeSetCost (W.toMRDSTInstance hwf).cost F` exactly. -/
theorem maskCost_eq_edgeSetCost_of_represents {W : WorkInst} {hwf : W.WellFormed}
    {costs : List ℕ} (hids : W.OrigIdsValid costs) {mask : List Bool}
    {F : Finset (Fin (W.toMRDSTInstance hwf).graph.edges.length)}
    (hrep : MaskRepresents W hwf costs.length mask F) :
    (maskCost costs mask : ℝ) = edgeSetCost (W.toMRDSTInstance hwf).cost F := by
  let G0 : Graph := ⟨[], List.replicate costs.length (0, 0)⟩
  have hlen0 : costs.length = G0.edges.length := by simp [G0]
  rw [maskCost_eq_edgeSetCost G0 costs hlen0 mask, edgeSetCost_eq_sum, edgeSetCost_eq_sum]
  let φ : Fin (W.toMRDSTInstance hwf).graph.edges.length → Fin G0.edges.length := fun e =>
    have he_lt : e.val < W.edges.length := by
      rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt
    ⟨(W.edges[e.val]'he_lt).2.2, by
      rw [← hlen0]; exact (hids.2 _ (List.getElem_mem he_lt)).1⟩
  have hφ_inj : Function.Injective φ := by
    intro e₁ e₂ heq
    have h1 : e₁.val < W.edges.length := by
      rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e₁.isLt
    have h2 : e₂.val < W.edges.length := by
      rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e₂.isLt
    have hv : (W.edges[e₁.val]'h1).2.2 = (W.edges[e₂.val]'h2).2.2 := congrArg Fin.val heq
    have hidx := (hids.1.getElem_inj_iff
      (hi := by simpa using h1) (hj := by simpa using h2)).mp (by simpa using hv)
    exact Fin.ext hidx
  have himg : maskToFinset G0 mask = F.image φ := by
    ext x
    rw [mem_maskToFinset, Finset.mem_image, hrep.2 x.val]
    constructor
    · rintro ⟨e, heF, heid⟩
      exact ⟨e, heF, Fin.ext heid⟩
    · rintro ⟨e, heF, rfl⟩
      exact ⟨e, heF, rfl⟩
  rw [himg, Finset.sum_image (fun _ _ _ _ h => hφ_inj h)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he_lt : e.val < W.edges.length := by
    rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt
  have hceq := (hids.2 _ (List.getElem_mem he_lt)).2
  change (costs.getD (W.edges[e.val]'he_lt).2.2 0 : ℝ) = ((W.edges[e.val]'he_lt).2.1 : ℝ)
  rw [hceq]

/-- `orMask` combines bitmask representations via `Finset.union`. -/
theorem maskRepresents_orMask {W : WorkInst} {hwf : W.WellFormed} {m₀ : ℕ}
    {m₁ m₂ : List Bool} {F₁ F₂ : Finset (Fin (W.toMRDSTInstance hwf).graph.edges.length)}
    (h₁ : MaskRepresents W hwf m₀ m₁ F₁) (h₂ : MaskRepresents W hwf m₀ m₂ F₂) :
    MaskRepresents W hwf m₀ (orMask m₁ m₂) (F₁ ∪ F₂) := by
  refine ⟨by rw [length_orMask, h₁.1], fun id => ?_⟩
  by_cases hid : id < m₀
  · rw [getD_orMask m₁ m₂ (h₁.1.symm ▸ hid), Bool.or_eq_true, h₁.2 id, h₂.2 id]
    simp only [Finset.mem_union]
    constructor
    · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact ⟨e, Or.inl he, rfl⟩
      · exact ⟨e, Or.inr he, rfl⟩
    · rintro ⟨e, he | he, rfl⟩
      · exact Or.inl ⟨e, he, rfl⟩
      · exact Or.inr ⟨e, he, rfl⟩
  · have h1l := h₁.1
    have h2l := h₂.1
    have hm₁ : m₁.getD id false = false := by
      rw [List.getD_eq_default _ _ (by omega)]
    have hm₂ : m₂.getD id false = false := by
      rw [List.getD_eq_default _ _ (by omega)]
    have hm12 : (orMask m₁ m₂).getD id false = false := by
      rw [List.getD_eq_default _ _ (by rw [length_orMask, h₁.1]; omega)]
    rw [hm12]
    constructor
    · intro h; cases h
    · rintro ⟨e, he, hid_eq⟩
      rcases Finset.mem_union.mp he with h1 | h2
      · have := (h₁.2 id).mpr ⟨e, h1, hid_eq⟩; rw [hm₁] at this; cases this
      · have := (h₂.2 id).mpr ⟨e, h2, hid_eq⟩; rw [hm₂] at this; cases this

/-- `maskOfIds m₀ []` represents the empty edge set `∅`. -/
theorem maskRepresents_empty (W : WorkInst) (hwf : W.WellFormed) (m₀ : ℕ) :
    MaskRepresents W hwf m₀ (maskOfIds m₀ []) ∅ := by
  refine ⟨length_maskOfIds m₀ [], fun id => ?_⟩
  by_cases hid : id < m₀
  · rw [getD_maskOfIds m₀ [] hid, memNat_eq_true_iff]; simp
  · rw [List.getD_eq_default _ _ (by rw [length_maskOfIds]; omega)]; simp

/-- `maskOfIds m₀ ids` represents `F` whenever `ids` matches the original IDs of `F` and every
ID in `ids` is `< m₀`. -/
theorem maskRepresents_maskOfIds {W : WorkInst} {hwf : W.WellFormed} {m₀ : ℕ}
    {ids : List ℕ} {F : Finset (Fin (W.toMRDSTInstance hwf).graph.edges.length)}
    (hlt : ∀ id ∈ ids, id < m₀)
    (hiff : ∀ id, id ∈ ids ↔
      ∃ e ∈ F,
        (W.edges[e.val]'(by simpa [WorkInst.toMRDSTInstance, WorkInst.toGraph] using e.isLt)).2.2 =
          id) :
    MaskRepresents W hwf m₀ (maskOfIds m₀ ids) F := by
  refine ⟨length_maskOfIds m₀ ids, fun id => ?_⟩
  by_cases hid : id < m₀
  · rw [getD_maskOfIds m₀ ids hid, memNat_eq_true_iff, hiff id]
  · rw [List.getD_eq_default _ _ (by rw [length_maskOfIds]; omega)]
    constructor
    · intro h; cases h
    · intro hex
      have hmem : id ∈ ids := (hiff id).mpr hex
      exact (hid (hlt id hmem)).elim

/-- Uniform subinstance invariant relative to a top-level working instance `W₀`: guarantees a
depth-independent polynomial bound on `(encWorkInst W).length`. -/
@[expose] def WorkInst.SubOf (W W₀ : WorkInst) : Prop :=
  W.verts.Nodup ∧
  W.roots.Nodup ∧
  W.terminals.Nodup ∧
  (∀ v ∈ W.verts, v ∈ W₀.verts) ∧
  W.verts.length ≤ W₀.verts.length ∧
  W.edges.length ≤ W₀.edges.length ∧
  (∀ e ∈ W.edges, e.1.1 ∈ W₀.verts ∧ e.1.2 ∈ W₀.verts ∧ ∃ e₀ ∈ W₀.edges, e.2 = e₀.2) ∧
  (∀ r ∈ W.roots, r ∈ W₀.verts) ∧
  W.roots.length ≤ W₀.verts.length ∧
  (∀ t ∈ W.terminals, t ∈ W₀.verts) ∧
  W.terminals.length ≤ W₀.terminals.length ∧
  W.est ≤ W₀.est

/-- `WorkInst.SubOf` holds reflexively for any well-formed `W₀`. -/
theorem WorkInst.SubOf.of_wellFormed {W₀ : WorkInst} (hwf : W₀.WellFormed) : W₀.SubOf W₀ := by
  have hrl : W₀.roots.length ≤ W₀.verts.length := by
    have hsub : W₀.roots.toFinset ⊆ W₀.verts.toFinset := fun r hr =>
      List.mem_toFinset.mpr (hwf.2.2.1 r (List.mem_toFinset.mp hr))
    have hcard := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hwf.2.2.2.2.1, List.toFinset_card_of_nodup hwf.1] at hcard
  exact ⟨hwf.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1, fun _ h => h, le_rfl, le_rfl,
    fun e he => ⟨(hwf.2.1 e he).1, (hwf.2.1 e he).2, e, he, rfl⟩,
    hwf.2.2.1, hrl, hwf.2.2.2.2.2.1, le_rfl, le_rfl⟩

/-- Updating `est` to a smaller value preserves `WorkInst.SubOf`. -/
theorem WorkInst.SubOf.withEst {W W₀ : WorkInst} (h : W.SubOf W₀) {est' : ℕ}
    (hle : est' ≤ W.est) : ({ W with est := est' }).SubOf W₀ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, hle.trans h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Depth-independent quadratic bound on `(encWorkInst W).length` whenever `W.SubOf W₀`. -/
theorem WorkInst.SubOf.encLength_le {W W₀ : WorkInst} (h : W.SubOf W₀) :
    (encWorkInst W).length ≤ 100 * ((encWorkInst W₀).length + 1) ^ 2 := by
  set L := (encWorkInst W₀).length
  have hV0 : (encList encNat W₀.verts).length ≤ L := encWorkInst_verts_length_le W₀
  have hE0 : (encList encWorkEdge W₀.edges).length ≤ L := encWorkInst_edges_length_le W₀
  have hT0 : (encList encNat W₀.terminals).length ≤ L := encWorkInst_terminals_length_le W₀
  have hEst0 : (encNat W₀.est).length ≤ L := encWorkInst_est_length_le W₀
  clear_value L
  have hv_le : ∀ v ∈ W₀.verts, (encNat v).length ≤ L := fun v hv =>
    (length_enc_le_of_mem_encList encNat hv).trans hV0
  have he_le : ∀ e ∈ W.edges, (encWorkEdge e).length ≤ 7 * L + 4 := by
    intro e he
    obtain ⟨h1, h2, e₀, he₀, h2eq⟩ := h.2.2.2.2.2.2.1 e he
    have hb1 : (encNat e.1.1).length ≤ L := hv_le e.1.1 h1
    have hb2 : (encNat e.1.2).length ≤ L := hv_le e.1.2 h2
    have hbe0 : (encWorkEdge e₀).length ≤ L :=
      (length_enc_le_of_mem_encList encWorkEdge he₀).trans hE0
    have hbe2 : (encPair encNat encNat e.2).length ≤ L := by
      rw [h2eq]
      have hpair : (encWorkEdge e₀).length =
          2 * (encPair encNat encNat e₀.1).length + 1 + (encPair encNat encNat e₀.2).length :=
        length_encPair e₀
      omega
    have hlen : (encWorkEdge e).length =
        2 * (2 * (encNat e.1.1).length + 1 + (encNat e.1.2).length) + 1 +
          (encPair encNat encNat e.2).length := by
      rw [length_encPair e, length_encPair e.1]
    omega
  have hV_len : W.verts.length ≤ L :=
    h.2.2.2.2.1.trans ((length_le_length_encList encNat W₀.verts).trans hV0)
  have hE_len : W.edges.length ≤ L :=
    h.2.2.2.2.2.1.trans ((length_le_length_encList encWorkEdge W₀.edges).trans hE0)
  have hR_len : W.roots.length ≤ L :=
    h.2.2.2.2.2.2.2.2.1.trans ((length_le_length_encList encNat W₀.verts).trans hV0)
  have hT_len : W.terminals.length ≤ L :=
    h.2.2.2.2.2.2.2.2.2.2.1.trans ((length_le_length_encList encNat W₀.terminals).trans hT0)
  have hencV : (encList encNat W.verts).length ≤ L * (2 * L + 1) :=
    (length_encList_le_of_forall encNat W.verts fun v hv => hv_le v (h.2.2.2.1 v hv)).trans
      (Nat.mul_le_mul_right _ hV_len)
  have hencE : (encList encWorkEdge W.edges).length ≤ L * (14 * L + 9) := by
    have h1 := (length_encList_le_of_forall encWorkEdge W.edges he_le).trans
      (Nat.mul_le_mul_right _ hE_len)
    have h2 : 2 * (7 * L + 4) + 1 = 14 * L + 9 := by omega
    rwa [h2] at h1
  have hencR : (encList encNat W.roots).length ≤ L * (2 * L + 1) :=
    (length_encList_le_of_forall encNat W.roots fun r hr => hv_le r (h.2.2.2.2.2.2.2.1 r hr)).trans
      (Nat.mul_le_mul_right _ hR_len)
  have hencT : (encList encNat W.terminals).length ≤ L * (2 * L + 1) :=
    (length_encList_le_of_forall encNat W.terminals fun t ht =>
      hv_le t (h.2.2.2.2.2.2.2.2.2.1 t ht)).trans (Nat.mul_le_mul_right _ hT_len)
  have hencEst : (encNat W.est).length ≤ L :=
    (length_encNat_mono h.2.2.2.2.2.2.2.2.2.2.2).trans hEst0
  have hexp : (encWorkInst W).length =
      2 * (encList encNat W.verts).length + 1 +
      (2 * (encList encWorkEdge W.edges).length + 1 +
      (2 * (encList encNat W.roots).length + 1 +
      (2 * (encList encNat W.terminals).length + 1 + (encNat W.est).length))) := by
    rw [encWorkInst_apply, length_encPair, length_encPair, length_encPair, length_encPair]
  set S := (L + 1) ^ 2
  have hsq : L * (2 * L + 1) ≤ 3 * S := by
    change L * (2 * L + 1) ≤ 3 * (L + 1) ^ 2; rw [sq]
    calc L * (2 * L + 1) ≤ (L + 1) * (3 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * ((L + 1) * (L + 1)) := by ring
  have hsqE : L * (14 * L + 9) ≤ 23 * S := by
    change L * (14 * L + 9) ≤ 23 * (L + 1) ^ 2; rw [sq]
    calc L * (14 * L + 9) ≤ (L + 1) * (23 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 23 * ((L + 1) * (L + 1)) := by ring
  have hL1 : L ≤ S := by
    change L ≤ (L + 1) ^ 2; rw [sq]
    calc L ≤ (L + 1) * 1 := by omega
      _ ≤ (L + 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
  have h1sq : 1 ≤ S := by
    change 1 ≤ (L + 1) ^ 2; rw [sq]; exact Nat.mul_pos (Nat.succ_pos L) (Nat.succ_pos L)
  clear_value S
  have hV2 : (encList encNat W.verts).length ≤ 3 * S := hencV.trans hsq
  have hE2 : (encList encWorkEdge W.edges).length ≤ 23 * S := hencE.trans hsqE
  have hR2 : (encList encNat W.roots).length ≤ 3 * S := hencR.trans hsq
  have hT2 : (encList encNat W.terminals).length ≤ 3 * S := hencT.trans hsq
  have hEst2 : (encNat W.est).length ≤ S := hencEst.trans hL1
  rw [hexp]
  clear h hV0 hE0 hT0 hEst0 hv_le he_le hV_len hE_len hR_len hT_len hencV hencE hencR hencT
    hencEst hsq hsqE hL1 hexp
  omega

/-! ### Polynomial-Time Distance-Bound Preprocessing (`pruneWorkInst`) -/

/-- Distance-bound preprocessing step of Algorithm 1 on a `WorkInst`: runs `multiBFS`, checks
that every terminal is reachable within distance `W.est`, and restricts vertices and edges to
distance `≤ W.est`. -/
@[expose] def pruneWorkInst (W : WorkInst) : Option WorkInst :=
  let tbl := multiBFS W.verts W.edges W.roots
  let within (v : ℕ) : Bool :=
    (tbl.getD (W.verts.idxOf v) none).elim false fun e => decide (e.1 ≤ W.est)
  if W.terminals.all within then
    let V' := W.verts.filter within
    let E' := W.edges.filter fun e => memNat e.1.1 V' && memNat e.1.2 V'
    some ⟨V', E', W.roots, W.terminals, W.est⟩
  else none

/-- Every edge of `pruneWorkInst W = some W'` belongs to `W.edges`. -/
theorem pruneWorkInst_edges_sub {W W' : WorkInst} (hpr : pruneWorkInst W = some W') :
    ∀ e ∈ W'.edges, e ∈ W.edges := by
  intro e he
  dsimp only [pruneWorkInst] at hpr
  split_ifs at hpr with hall
  injection hpr with hW'eq
  rw [← hW'eq] at he
  exact (List.mem_filter.mp he).1

/-- Every edge of `pruneWorkInst W = some W'` has both endpoints in `W'.verts`. -/
theorem pruneWorkInst_edge_endpoints {W W' : WorkInst} (hpr : pruneWorkInst W = some W') :
    ∀ e ∈ W'.edges, e.1.1 ∈ W'.verts ∧ e.1.2 ∈ W'.verts := by
  intro e he
  dsimp only [pruneWorkInst] at hpr
  split_ifs at hpr with hall
  injection hpr with hW'eq
  rw [← hW'eq] at he
  have hf := (List.mem_filter.mp he).2
  simp only [Bool.and_eq_true, memNat_eq_true_iff] at hf
  simpa [← hW'eq] using hf

/-- `pruneWorkInst` is computable in polynomial time. -/
theorem computableInPolyTime_pruneWorkInst :
    ComputableInPolyTime pruneWorkInst encWorkInst (encOption encWorkInst) := by
  have hV := encWorkInst_verts_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have hE := encWorkInst_edges_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have hR := encWorkInst_roots_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have hT := encWorkInst_terminals_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have hEst := encWorkInst_est_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have htbl0 := computableInPolyTime_multiBFS.comp ((hV.prod hE).prod hR)
  have htbl : ComputableInPolyTime (fun W : WorkInst => multiBFS W.verts W.edges W.roots)
      encWorkInst (encList encBfsEntry) := htbl0
  let encWT := encPair encWorkInst (encList encBfsEntry)
  let encWTV := encPair encWT encNat
  have hwithin : ComputableInPolyTime
      (fun q : (WorkInst × List BfsEntry) × ℕ =>
        (q.1.2.getD (q.1.1.verts.idxOf q.2) none).elim false fun e => decide (e.1 ≤ q.1.1.est))
      encWTV encBool := by
    let encE := encPair encNat (encPair encNat encNat)
    have hwt := ComputableInPolyTime.fst encWT encNat
    have hv := ComputableInPolyTime.snd encWT encNat
    have hidx := ComputableInPolyTime.idxOfWithInput (hV.comp hwt.fst') hv
    have hentry := ComputableInPolyTime.listGetDWithInput hwt.snd' hidx none
    have hle := ComputableInPolyTime.binary_le.comp
      (((ComputableInPolyTime.snd encWTV encE).fst').prod
        (hEst.comp (hwt.fst'.comp (ComputableInPolyTime.fst encWTV encE))))
    exact ComputableInPolyTime.optionElimWithInput
      (encA := encWTV) (encB := encE) (encC := encBool)
      (body := fun q e => decide (e.1 ≤ q.1.1.est))
      hentry (ComputableInPolyTime.const false) hle
  have hwt_in : ComputableInPolyTime
      (fun W : WorkInst => (W, multiBFS W.verts W.edges W.roots)) encWorkInst encWT :=
    ComputableInPolyTime.id'.prod htbl
  have hall_wt : ComputableInPolyTime
      (fun p : WorkInst × List BfsEntry =>
        p.1.terminals.all fun v =>
          (p.2.getD (p.1.verts.idxOf v) none).elim false fun e => decide (e.1 ≤ p.1.est))
      encWT encBool :=
    ComputableInPolyTime.allWithInput
      (hT.comp (ComputableInPolyTime.fst encWorkInst (encList encBfsEntry))) hwithin
  have hV'_wt : ComputableInPolyTime
      (fun p : WorkInst × List BfsEntry =>
        p.1.verts.filter fun v =>
          (p.2.getD (p.1.verts.idxOf v) none).elim false fun e => decide (e.1 ≤ p.1.est))
      encWT (encList encNat) :=
    ComputableInPolyTime.filterWithInput
      (hV.comp (ComputableInPolyTime.fst encWorkInst (encList encBfsEntry))) hwithin
  have hall := hall_wt.comp hwt_in
  have hV' := hV'_wt.comp hwt_in
  let encWV := encPair encWorkInst (encList encNat)
  have hE'_pred : ComputableInPolyTime
      (fun q : (WorkInst × List ℕ) × WorkEdge =>
        memNat q.2.1.1 q.1.2 && memNat q.2.1.2 q.1.2)
      (encPair encWV encWorkEdge) encBool := by
    have hq1 := ComputableInPolyTime.fst encWV encWorkEdge
    have hq2 := ComputableInPolyTime.snd encWV encWorkEdge
    have hm1 := computableInPolyTime_memNat.comp (hq2.fst'.fst'.prod hq1.snd')
    have hm2 := computableInPolyTime_memNat.comp (hq2.fst'.snd'.prod hq1.snd')
    exact boolAndPoly hm1 hm2
  have hE'_wv := ComputableInPolyTime.filterWithInput
    (test := fun p e => memNat e.1.1 p.2 && memNat e.1.2 p.2)
    (hE.comp (ComputableInPolyTime.fst encWorkInst (encList encNat))) hE'_pred
  have hE' := hE'_wv.comp (ComputableInPolyTime.id'.prod hV')
  have hW' : ComputableInPolyTime
      (fun W : WorkInst =>
        let tbl := multiBFS W.verts W.edges W.roots
        let within := fun v =>
          (tbl.getD (W.verts.idxOf v) none).elim false fun e => decide (e.1 ≤ W.est)
        let V' := W.verts.filter within
        let E' := W.edges.filter fun e => memNat e.1.1 V' && memNat e.1.2 V'
        (⟨V', E', W.roots, W.terminals, W.est⟩ : WorkInst))
      encWorkInst encWorkInst :=
    encWorkInst_mk_polyTime hV' hE' hR hT hEst
  have hres := hall.ite ((ComputableInPolyTime.optionSome encWorkInst).comp hW')
    (ComputableInPolyTime.const none)
  exact hres

/-- Unconditional preservation of `WorkInst.SubOf` and `OrigIdsValid` by `pruneWorkInst`. -/
theorem pruneWorkInst_subOf {W W' W₀ : WorkInst} (hsub : W.SubOf W₀)
    (hpr : pruneWorkInst W = some W') :
    W'.SubOf W₀ ∧ W'.roots = W.roots ∧ W'.terminals = W.terminals ∧ W'.est = W.est ∧
      (∀ costs, W.OrigIdsValid costs → W'.OrigIdsValid costs) := by
  dsimp only [pruneWorkInst] at hpr
  split_ifs at hpr with hall
  injection hpr with hW'
  subst hW'
  refine ⟨⟨hsub.1.filter _, hsub.2.1, hsub.2.2.1,
    fun v hv => hsub.2.2.2.1 v (List.mem_filter.mp hv).1,
    (List.length_filter_le _ _).trans hsub.2.2.2.2.1,
    (List.length_filter_le _ _).trans hsub.2.2.2.2.2.1,
    fun e he => hsub.2.2.2.2.2.2.1 e (List.mem_filter.mp he).1,
    hsub.2.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.2.2.1,
    hsub.2.2.2.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.2.2.2.2.1,
    hsub.2.2.2.2.2.2.2.2.2.2.2⟩, rfl, rfl, rfl, fun costs hids => ?_⟩
  refine ⟨?_, fun e he => hids.2 e (List.mem_filter.mp he).1⟩
  exact hids.1.sublist (List.filter_sublist.map _)

/-- Helper relating `tbl` entries to `distFromSet` in a well-formed `WorkInst`. -/
private theorem workInst_within_iff (W : WorkInst) (hwf : W.WellFormed) (v : ℕ) (hv : v ∈ W.verts) :
    let tbl := multiBFS W.verts W.edges W.roots
    let M := W.toMRDSTInstance hwf
    ((tbl.getD (W.verts.idxOf v) none).elim false fun e => decide (e.1 ≤ W.est)) = true ↔
      distFromSet M.graph M.cost M.roots v ≤ ((W.est : ℝ) : WithTop ℝ) := by
  intro tbl M
  have hi : W.verts.idxOf v < W.verts.length := List.idxOf_lt_length_iff.mpr hv
  have hvi : W.verts[W.verts.idxOf v]'hi = v := List.getElem_idxOf hi
  have hspec := multiBFS_spec W.verts W.edges W.roots hwf.1 hwf.2.1 hwf.2.2.1
    (W.verts.idxOf v) hi
  rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi)]
  cases hval : tbl[W.verts.idxOf v]'(by rw [length_multiBFS]; exact hi) with
  | none =>
    simp only [Option.elim_none, Bool.false_eq_true, false_iff]
    have hnot := hspec.1.mp hval
    rw [hvi] at hnot
    have htop : distFromSet M.graph M.cost M.roots v = ⊤ := by
      obtain ⟨r, hr, hdeq⟩ := exists_mem_distFromSet_eq (G := M.graph) (c := M.cost)
        M.roots_nonempty v
      rw [hdeq]
      exact not_not.mp (mt dist_ne_top_iff_reachable.mp fun hreach => hnot ⟨r, hr, hreach⟩)
    rw [htop]
    exact not_le_of_gt (WithTop.coe_lt_top (W.est : ℝ))
  | some entry =>
    rcases entry with ⟨d, h, p⟩
    simp only [Option.elim_some, decide_eq_true_eq]
    have hd := (hspec.2 d h p hval).2.1
    rw [hvi] at hd
    change ((d : ℝ) : WithTop ℝ) = distFromSet M.graph M.cost M.roots v at hd
    rw [← hd, WithTop.coe_le_coe]
    exact Nat.cast_le.symm

/-- Exact correctness of `pruneWorkInst` matching `MRDSTInstance.pruneByDist`:
preserves well-formedness, planarity, distance bound `≤ W.est`, exact bitmask lifting back to `W`,
and preserves feasibility & `optCost` whenever `M.Feasible` and `M.optCost ≤ W.est`. -/
theorem pruneWorkInst_spec (W : WorkInst) (hwf : W.WellFormed) :
    let M := W.toMRDSTInstance hwf
    (∀ W', pruneWorkInst W = some W' →
      ∃ hwf' : W'.WellFormed,
        let M' := W'.toMRDSTInstance hwf'
        W'.roots = W.roots ∧ W'.terminals = W.terminals ∧ W'.est = W.est ∧
        (IsPlanar M.graph → IsPlanar M'.graph) ∧
        (∀ v ∈ M'.graph.vertices,
          distFromSet M'.graph M'.cost M'.roots v ≤ ((W.est : ℝ) : WithTop ℝ)) ∧
        (∀ (m₀ : ℕ) (mask : List Bool) (F' : Finset (Fin M'.graph.edges.length)),
          (W.edges.map fun e => e.2.2).Nodup →
          MaskRepresents W' hwf' m₀ mask F' →
          ∃ F : Finset (Fin M.graph.edges.length),
            MaskRepresents W hwf m₀ mask F ∧
            (M'.IsFeasible F' → M.IsFeasible F) ∧
            edgeSetCost M.cost F = edgeSetCost M'.cost F') ∧
        (M.Feasible → M.optCost ≤ (W.est : ℝ) →
          M'.Feasible ∧ M'.optCost ≤ M.optCost)) ∧
    (M.Feasible → M.optCost ≤ (W.est : ℝ) → ∃ W', pruneWorkInst W = some W') := by
  intro M
  let tbl := multiBFS W.verts W.edges W.roots
  let within (v : ℕ) : Bool :=
    (tbl.getD (W.verts.idxOf v) none).elim false fun e => decide (e.1 ≤ W.est)
  have hwithin_mem : ∀ v, v ∈ W.verts.filter within ↔
      v ∈ W.verts ∧ distFromSet M.graph M.cost M.roots v ≤ ((W.est : ℝ) : WithTop ℝ) := by
    intro v
    rw [List.mem_filter]
    constructor
    · rintro ⟨hv, hw⟩; exact ⟨hv, (workInst_within_iff W hwf v hv).mp hw⟩
    · rintro ⟨hv, hd⟩; exact ⟨hv, (workInst_within_iff W hwf v hv).mpr hd⟩
  constructor
  · intro W' hpr
    dsimp only [pruneWorkInst] at hpr
    split_ifs at hpr with hall
    injection hpr with hW'_eq
    subst hW'_eq
    let V' := W.verts.filter within
    let E' := W.edges.filter fun e => memNat e.1.1 V' && memNat e.1.2 V'
    have hroots_V' : ∀ r ∈ W.roots, r ∈ V' := by
      intro r hr
      refine (hwithin_mem r).mpr ⟨hwf.2.2.1 r hr, ?_⟩
      have hrM : r ∈ M.roots := List.mem_toFinset.mpr hr
      exact ((distFromSet_le hrM).trans_eq (dist_self M.cost_nonneg r)).trans
        (WithTop.coe_le_coe.mpr (Nat.cast_nonneg W.est))
    have hterms_V' : ∀ t ∈ W.terminals, t ∈ V' := by
      intro t ht
      rw [List.mem_filter]
      exact ⟨hwf.2.2.2.2.2.1 t ht, List.all_eq_true.mp hall t ht⟩
    have hwf' : (⟨V', E', W.roots, W.terminals, W.est⟩ : WorkInst).WellFormed := by
      refine ⟨hwf.1.filter _, ?_, hroots_V', hwf.2.2.2.1, hwf.2.2.2.2.1,
        hterms_V', hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2⟩
      intro e he
      have hf := (List.mem_filter.mp he).2
      simp only [Bool.and_eq_true, memNat_eq_true_iff] at hf
      exact hf
    let W' : WorkInst := ⟨V', E', W.roots, W.terminals, W.est⟩
    let M' := W'.toMRDSTInstance hwf'
    have hlenM : M.graph.edges.length = W.edges.length :=
      WorkInst.toMRDSTInstance_edges_length W hwf
    have hlenM' : M'.graph.edges.length = E'.length :=
      WorkInst.toMRDSTInstance_edges_length W' hwf'
    have hM_edge : ∀ e : Fin M.graph.edges.length,
        M.graph.edges[e] = (W.edges[e.val]'(hlenM ▸ e.isLt)).1 := fun e => by
      change (W.edges.map Prod.fst)[e.val]'e.isLt = (W.edges[e.val]'(hlenM ▸ e.isLt)).1
      exact List.getElem_map _
    have hM'_edge : ∀ j : Fin M'.graph.edges.length,
        M'.graph.edges[j] = (E'[j.val]'(hlenM' ▸ j.isLt)).1 := fun j => by
      change (E'.map Prod.fst)[j.val]'j.isLt = (E'[j.val]'(hlenM' ▸ j.isLt)).1
      exact List.getElem_map _
    refine ⟨hwf', rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · -- Planarity: `M'.graph.edges <+ M.graph.edges`.
      intro hP
      have hsub : M'.graph.edges <+ M.graph.edges := List.filter_sublist.map Prod.fst
      have hPmid := isPlanar_of_sublist_edges M.valid hsub hP
      have hVmid : ValidGraph ⟨M.graph.vertices, M'.graph.edges⟩ := by
        rw [validGraph_iff]
        intro p hp
        have hV := M.valid; rw [validGraph_iff] at hV
        exact hV p (hsub.subset hp)
      exact isPlanar_of_edges_eq hVmid M'.valid rfl hPmid
    · -- Every vertex in `V'` has `distFromSet M' ≤ W.est`.
      intro v hv
      obtain ⟨-, hdv⟩ := (hwithin_mem v).mp hv
      obtain ⟨r, hr, hdeq⟩ := exists_mem_distFromSet_eq (G := M.graph) (c := M.cost)
        M.roots_nonempty v
      have htop : dist M.graph M.cost r v ≠ ⊤ := by
        intro ht; rw [hdeq, ht] at hdv
        exact not_le_of_gt (WithTop.coe_lt_top (W.est : ℝ)) hdv
      obtain ⟨p, hp, hpcost, -⟩ :=
        exists_min_dipath_of_reachable M.cost_nonneg (dist_ne_top_iff_reachable.mp htop)
      have hpc_le : walkCost M.cost p ≤ (W.est : ℝ) := by
        rw [hdeq, ← hpcost] at hdv; exact WithTop.coe_le_coe.mp hdv
      have hall_e := dipath_edges_le_bound hr (hp.isDiwalk.mono (Finset.subset_univ _)) hpc_le
      have hlift : ∀ (a : ℕ) (l : List (Fin M.graph.edges.length)),
          IsDiwalk M.graph Finset.univ a v l →
          (∀ e ∈ l, (M.graph.edges[e]).1 ∈ V' ∧ (M.graph.edges[e]).2 ∈ V') →
          ∃ l' : List (Fin M'.graph.edges.length),
            IsDiwalk M'.graph Finset.univ a v l' ∧ walkCost M'.cost l' = walkCost M.cost l := by
        intro a l hl hlu
        induction l generalizing a with
        | nil =>
          rw [isDiwalk_nil] at hl; subst hl
          exact ⟨[], by rw [isDiwalk_nil], by simp [walkCost_nil]⟩
        | cons e es ih =>
          rw [isDiwalk_cons] at hl
          have he_lt : e.val < W.edges.length := hlenM ▸ e.isLt
          have h12 := hlu e List.mem_cons_self
          rw [hM_edge e] at h12
          have he_E' : W.edges[e.val]'he_lt ∈ E' := by
            rw [List.mem_filter]
            refine ⟨List.getElem_mem he_lt, ?_⟩
            simp only [Bool.and_eq_true, memNat_eq_true_iff]
            exact h12
          obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he_E'
          let jF : Fin M'.graph.edges.length := ⟨j, hlenM'.symm ▸ hj⟩
          have hge : M'.graph.edges[jF] = M.graph.edges[e] := by
            rw [hM'_edge jF, hM_edge e]; exact congrArg Prod.fst hj_eq
          have hce : M'.cost jF = M.cost e := by
            change ((E'[j]'hj).2.1 : ℝ) = ((W.edges[e.val]'he_lt).2.1 : ℝ)
            rw [hj_eq]
          obtain ⟨es', hes', hce'⟩ := ih _ hl.2.2 fun x hx => hlu x (List.mem_cons_of_mem e hx)
          exact ⟨jF :: es', by
            rw [isDiwalk_cons]; exact ⟨Finset.mem_univ _, by rw [hge]; exact hl.2.1,
              by rw [hge]; exact hes'⟩, by rw [walkCost_cons, walkCost_cons, hce, hce']⟩
      obtain ⟨p', hp', hpc'⟩ := hlift r p (hp.isDiwalk.mono (Finset.subset_univ _)) fun e he => by
        have he_lt : e.val < W.edges.length := hlenM ▸ e.isLt
        have h12 := hwf.2.1 _ (List.getElem_mem he_lt)
        have hd1 := (hall_e e he).1
        have hd2 := (hall_e e he).2.1
        rw [hM_edge e] at hd1 hd2 ⊢
        exact ⟨(hwithin_mem _).mpr ⟨h12.1, hd1⟩, (hwithin_mem _).mpr ⟨h12.2, hd2⟩⟩
      have hr' : r ∈ M'.roots := hr
      exact ((distFromSet_le hr').trans (dist_le_walkCost M'.cost_nonneg hp')).trans
        (WithTop.coe_le_coe.mpr (by linarith))
    · -- Bitmask lifting from `M'` back to `M` with identical mask and cost.
      intro m₀ mask F' hnd_ids hrep'
      let F : Finset (Fin M.graph.edges.length) := Finset.univ.filter fun e =>
        ∃ e' ∈ F', (W.edges[e.val]'(hlenM ▸ e.isLt)).2.2 = (E'[e'.val]'(hlenM' ▸ e'.isLt)).2.2
      have he_match : ∀ e' : Fin M'.graph.edges.length,
          ∃ e : Fin M.graph.edges.length,
            W.edges[e.val]'(hlenM ▸ e.isLt) = E'[e'.val]'(hlenM' ▸ e'.isLt) := by
        intro e'
        have he'_lt : e'.val < E'.length := hlenM' ▸ e'.isLt
        have hmem : E'[e'.val]'he'_lt ∈ W.edges := (List.mem_filter.mp (List.getElem_mem he'_lt)).1
        obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hmem
        exact ⟨⟨k, hlenM.symm ▸ hk⟩, hk_eq⟩
      classical
      choose emb hemb using he_match
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        have h1 : a.val < E'.length := hlenM' ▸ a.isLt
        have h2 : b.val < E'.length := hlenM' ▸ b.isLt
        have hndE' : (E'.map fun e => e.2.2).Nodup := hnd_ids.sublist (List.filter_sublist.map _)
        have hval : (E'[a.val]'h1).2.2 = (E'[b.val]'h2).2.2 := by
          have ha := hemb a; have hb := hemb b
          rw [← ha, ← hb, hab]
        exact Fin.ext ((hndE'.getElem_inj_iff
          (hi := by simpa using h1) (hj := by simpa using h2)).mp (by simpa using hval))
      have hF_eq : F = F'.image emb := by
        ext e
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨e', he'F, hid⟩
          refine ⟨e', he'F, ?_⟩
          have h1 : (emb e').val < W.edges.length := hlenM ▸ (emb e').isLt
          have h2 : e.val < W.edges.length := hlenM ▸ e.isLt
          have hveq : (W.edges[(emb e').val]'h1).2.2 = (W.edges[e.val]'h2).2.2 := by
            rw [hemb e']; exact hid.symm
          exact Fin.ext ((hnd_ids.getElem_inj_iff
            (hi := by simpa using h1) (hj := by simpa using h2)).mp (by simpa using hveq))
        · rintro ⟨e', he'F, rfl⟩
          exact ⟨e', he'F, by rw [hemb e']⟩
      refine ⟨F, ?_, ?_, ?_⟩
      · refine ⟨hrep'.1, fun id => ?_⟩
        rw [hrep'.2 id, hF_eq]
        constructor
        · rintro ⟨e', he'F, hid⟩
          exact ⟨emb e', Finset.mem_image_of_mem _ he'F, by rw [hemb e']; exact hid⟩
        · rintro ⟨e, heF, hid⟩
          obtain ⟨e', he'F, rfl⟩ := Finset.mem_image.mp heF
          exact ⟨e', he'F, by rw [← hemb e']; exact hid⟩
      · intro hfeas'
        rw [MRDSTInstance.isFeasible_iff M' F'] at hfeas'
        rw [MRDSTInstance.isFeasible_iff M F]
        intro t ht
        obtain ⟨r, hr, hreach'⟩ := hfeas' t ht
        refine ⟨r, hr, ?_⟩
        obtain ⟨p', hp'⟩ := reachable_iff_exists_isDipath.mp hreach'
        have hlift_w : ∀ (a : ℕ) (l : List (Fin M'.graph.edges.length)),
            IsDiwalk M'.graph F' a t l → IsDiwalk M.graph F a t (l.map emb) := by
          intro a l hl
          induction l generalizing a with
          | nil => rw [List.map_nil, isDiwalk_nil]; rw [isDiwalk_nil] at hl; exact hl
          | cons e' es' ih =>
            rw [isDiwalk_cons] at hl; rw [List.map_cons, isDiwalk_cons]
            have hge : M.graph.edges[emb e'] = M'.graph.edges[e'] := by
              rw [hM_edge (emb e'), hM'_edge e']; exact congrArg Prod.fst (hemb e')
            exact ⟨by rw [hF_eq]; exact Finset.mem_image_of_mem _ hl.1,
              by rw [hge]; exact hl.2.1, by rw [hge]; exact ih _ hl.2.2⟩
        exact Reachable.of_isDiwalk (hlift_w r p' hp'.isDiwalk)
      · rw [hF_eq, edgeSetCost_eq_sum, edgeSetCost_eq_sum,
          Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
        refine Finset.sum_congr rfl fun e' _ => ?_
        change ((W.edges[(emb e').val]'(hlenM ▸ (emb e').isLt)).2.1 : ℝ) =
          ((E'[e'.val]'(hlenM' ▸ e'.isLt)).2.1 : ℝ)
        rw [hemb e']
    · -- Feasibility & `M'.optCost ≤ M.optCost` when `M.Feasible` and `M.optCost ≤ W.est`.
      intro hF hopt_le
      obtain ⟨F_opt, hF_opt, hopt_eq⟩ := M.exists_opt_solution hF
      rw [MRDSTInstance.isFeasible_iff M F_opt] at hF_opt
      obtain ⟨φ, hφ_eq⟩ := exists_list_filter_equiv W.edges
        (fun e => memNat e.1.1 V' && memNat e.1.2 V')
      let back : Fin M'.graph.edges.length → Fin M.graph.edges.length := fun j =>
        ⟨(φ ⟨j.val, hlenM' ▸ j.isLt⟩).1.val, hlenM.symm ▸ (φ ⟨j.val, hlenM' ▸ j.isLt⟩).1.isLt⟩
      have hback_inj : Function.Injective back := fun a b hab => by
        have hval : (back a).val = (back b).val := congrArg Fin.val hab
        have hsub : (⟨a.val, hlenM' ▸ a.isLt⟩ : Fin E'.length) = ⟨b.val, hlenM' ▸ b.isLt⟩ :=
          φ.injective (Subtype.ext (Fin.ext hval))
        exact Fin.ext (congrArg (@Fin.val E'.length) hsub)
      have hback_get : ∀ j : Fin M'.graph.edges.length,
          E'[j.val]'(hlenM' ▸ j.isLt) = W.edges[(back j).val]'(hlenM ▸ (back j).isLt) :=
        fun j => hφ_eq ⟨j.val, hlenM' ▸ j.isLt⟩
      let F' : Finset (Fin M'.graph.edges.length) := Finset.univ.filter fun j => back j ∈ F_opt
      have hF'_feas : M'.IsFeasible F' := by
        rw [MRDSTInstance.isFeasible_iff M' F']
        intro t ht
        obtain ⟨r, hr, hreach⟩ := hF_opt t ht
        obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
        have hpc : walkCost M.cost p ≤ (W.est : ℝ) := by
          have h1 : walkCost M.cost p ≤ edgeSetCost M.cost F_opt := by
            rw [hp.walkCost_eq_edgeSetCost]
            exact edgeSetCost_mono M.cost_nonneg fun e he =>
              hp.isDiwalk.mem_edges (List.mem_toFinset.mp he)
          linarith
        have hall_e := dipath_edges_le_bound hr (hp.isDiwalk.mono (Finset.subset_univ _)) hpc
        refine ⟨r, hr, ?_⟩
        have hlift : ∀ (a : ℕ) (l : List (Fin M.graph.edges.length)),
            IsDiwalk M.graph F_opt a t l →
            (∀ e ∈ l, (M.graph.edges[e]).1 ∈ V' ∧ (M.graph.edges[e]).2 ∈ V') →
            Reachable M'.graph F' a t := by
          intro a l hl hlu
          induction l generalizing a with
          | nil => rw [isDiwalk_nil] at hl; subst hl; exact Reachable.refl _ _ _
          | cons e es ih =>
            rw [isDiwalk_cons] at hl
            have h12 := hlu e List.mem_cons_self
            rw [hM_edge e] at h12
            have he_lt : e.val < W.edges.length := hlenM ▸ e.isLt
            have hpred : (memNat (W.edges[e.val]'he_lt).1.1 V' &&
                memNat (W.edges[e.val]'he_lt).1.2 V') = true := by
              simp only [Bool.and_eq_true, memNat_eq_true_iff]; exact h12
            let j0 := φ.symm ⟨⟨e.val, he_lt⟩, hpred⟩
            let jF : Fin M'.graph.edges.length := ⟨j0.val, hlenM'.symm ▸ j0.isLt⟩
            have hbj : back jF = e := by
              apply Fin.ext
              change (φ j0).1.val = e.val
              simp [j0]
            have hjF_in : jF ∈ F' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj ▸ hl.1⟩
            have hge : M'.graph.edges[jF] = M.graph.edges[e] := by
              rw [hM'_edge jF, hM_edge e]
              have hbg := hback_get jF
              rw [hbj] at hbg
              exact congrArg Prod.fst hbg
            have hstep : Reachable M'.graph F' a (M.graph.edges[e]).2 :=
              Reachable.of_isDiwalk (p := [jF]) (by
                rw [isDiwalk_cons, isDiwalk_nil]
                exact ⟨hjF_in, by rw [hge]; exact hl.2.1, by rw [hge]⟩)
            exact hstep.trans (ih _ hl.2.2 fun x hx => hlu x (List.mem_cons_of_mem e hx))
        exact hlift r p hp.isDiwalk fun e he => by
          have he_lt : e.val < W.edges.length := hlenM ▸ e.isLt
          have h12 := hwf.2.1 _ (List.getElem_mem he_lt)
          have hd1 := (hall_e e he).1
          have hd2 := (hall_e e he).2.1
          rw [hM_edge e] at hd1 hd2 ⊢
          exact ⟨(hwithin_mem _).mpr ⟨h12.1, hd1⟩, (hwithin_mem _).mpr ⟨h12.2, hd2⟩⟩
      have hcost_le : edgeSetCost M'.cost F' ≤ edgeSetCost M.cost F_opt := by
        have hcost_img : edgeSetCost M'.cost F' = edgeSetCost M.cost (F'.image back) := by
          rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum,
            Finset.sum_image (fun _ _ _ _ h => hback_inj h)]
          refine Finset.sum_congr rfl fun j _ => ?_
          change ((E'[j.val]'(hlenM' ▸ j.isLt)).2.1 : ℝ) =
            ((W.edges[(back j).val]'(hlenM ▸ (back j).isLt)).2.1 : ℝ)
          rw [hback_get j]
        rw [hcost_img]
        exact edgeSetCost_mono M.cost_nonneg fun e he => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
          exact (Finset.mem_filter.mp hj).2
      exact ⟨(MRDSTInstance.feasible_iff_exists M').mpr ⟨F', hF'_feas⟩,
        (M'.optCost_le hF'_feas).trans (hcost_le.trans hopt_eq.le)⟩
  · -- When `M.Feasible` and `M.optCost ≤ W.est`, `pruneWorkInst W` returns `some _`.
    intro hF hopt_le
    obtain ⟨F_opt, hF_opt, hopt_eq⟩ := M.exists_opt_solution hF
    rw [MRDSTInstance.isFeasible_iff M F_opt] at hF_opt
    have hall : W.terminals.all within = true := by
      rw [List.all_eq_true]
      intro t ht
      have htM : t ∈ M.terminals := List.mem_toFinset.mpr ht
      obtain ⟨r, hr, hreach⟩ := hF_opt t htM
      obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
      have hle : distFromSet M.graph M.cost M.roots t ≤ ((W.est : ℝ) : WithTop ℝ) := by
        have h1 : distFromSet M.graph M.cost M.roots t ≤ (walkCost M.cost p : WithTop ℝ) :=
          (distFromSet_le hr).trans
            (dist_le_walkCost M.cost_nonneg (hp.isDiwalk.mono (Finset.subset_univ _)))
        have h2 : walkCost M.cost p ≤ edgeSetCost M.cost F_opt := by
          rw [hp.walkCost_eq_edgeSetCost]
          exact edgeSetCost_mono M.cost_nonneg fun e he =>
            hp.isDiwalk.mem_edges (List.mem_toFinset.mp he)
        exact h1.trans (WithTop.coe_le_coe.mpr (by linarith))
      exact (workInst_within_iff W hwf t (hwf.2.2.2.2.2.1 t ht)).mpr hle
    refine ⟨⟨W.verts.filter within,
        W.edges.filter fun e =>
          memNat e.1.1 (W.verts.filter within) && memNat e.1.2 (W.verts.filter within),
        W.roots, W.terminals, W.est⟩, ?_⟩
    change (if W.terminals.all within then some _ else none) = some _
    rw [hall]
    rfl

/-! ### Polynomial-Time Base-Case Solver (`singleTermIds`) -/

/-- Base-case solver for `|W.terminals| ≤ 1`: returns `some []` when `W.terminals = []`, and
otherwise returns the `multiBFS` shortest-path edge IDs to the unique terminal iff its distance is
at most `W.est`. -/
@[expose] def singleTermIds (W : WorkInst) : Option (List ℕ) :=
  match W.terminals with
  | [] => some []
  | t :: _ =>
    let tbl := multiBFS W.verts W.edges W.roots
    (tbl.getD (W.verts.idxOf t) none).elim none fun entry =>
      if entry.1 ≤ W.est then some (traceBfs W.verts W.edges tbl t).1.2.2 else none

/-- `singleTermIds` is computable in polynomial time. -/
theorem computableInPolyTime_singleTermIds :
    ComputableInPolyTime singleTermIds encWorkInst (encOption (encList encNat)) := by
  have hV := encWorkInst_verts_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have hE := encWorkInst_edges_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have hR := encWorkInst_roots_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have hT := encWorkInst_terminals_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  have hEst := encWorkInst_est_polyTime (ComputableInPolyTime.id' (encIn := encWorkInst))
  let encE := encPair encNat (encPair encNat encNat)
  have hisNil : ComputableInPolyTime (fun W : WorkInst => W.terminals.length == 0)
      encWorkInst encBool :=
    natBeqPoly
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp hT))
      (ComputableInPolyTime.const 0)
  have hhead : ComputableInPolyTime (fun W : WorkInst => W.terminals.getD 0 0)
      encWorkInst encNat :=
    ComputableInPolyTime.listGetDWithInput hT (ComputableInPolyTime.const 0) 0
  have htbl0 := computableInPolyTime_multiBFS.comp ((hV.prod hE).prod hR)
  have htbl : ComputableInPolyTime (fun W : WorkInst => multiBFS W.verts W.edges W.roots)
      encWorkInst (encList encBfsEntry) := htbl0
  have hidx := ComputableInPolyTime.idxOfWithInput hV hhead
  have hentry := ComputableInPolyTime.listGetDWithInput htbl hidx none
  have htrace0 := computableInPolyTime_traceBfs.comp (((hV.prod hE).prod htbl).prod hhead)
  have hids : ComputableInPolyTime
      (fun W : WorkInst => (traceBfs W.verts W.edges (multiBFS W.verts W.edges W.roots)
        (W.terminals.getD 0 0)).1.2.2) encWorkInst (encList encNat) :=
    htrace0.fst'.snd'.snd'
  have hbranch := ComputableInPolyTime.optionElimWithInput
    (encA := encWorkInst) (encB := encE) (encC := encOption (encList encNat))
    (body := fun W entry =>
      if decide (entry.1 ≤ W.est) then
        some (traceBfs W.verts W.edges (multiBFS W.verts W.edges W.roots)
          (W.terminals.getD 0 0)).1.2.2
      else none)
    hentry (ComputableInPolyTime.const none)
    ((ComputableInPolyTime.binary_le.comp
        ((ComputableInPolyTime.snd encWorkInst encE).fst'.prod
          (hEst.comp (ComputableInPolyTime.fst encWorkInst encE)))).ite
      ((ComputableInPolyTime.optionSome (encList encNat)).comp
        (hids.comp (ComputableInPolyTime.fst encWorkInst encE)))
      (ComputableInPolyTime.const none))
  have hcomb := hisNil.ite (ComputableInPolyTime.const (some [])) hbranch
  have heq : singleTermIds = fun W =>
      if (W.terminals.length == 0) then some []
      else ((multiBFS W.verts W.edges W.roots).getD
        (W.verts.idxOf (W.terminals.getD 0 0)) none).elim
        none fun entry =>
          if decide (entry.1 ≤ W.est) then
            some (traceBfs W.verts W.edges (multiBFS W.verts W.edges W.roots)
              (W.terminals.getD 0 0)).1.2.2
          else none := by
    funext W
    cases hT : W.terminals with
    | nil => simp [singleTermIds, hT]
    | cons t ts => simp [singleTermIds, hT, decide_eq_true_eq]
  rw [heq]
  exact hcomb

/-- Exact correctness of `singleTermIds` when `W.terminals.length ≤ 1`:
returns an optimal feasible solution bitmask (of cost `≤ W.est` and `≤ M.optCost`) whenever one
exists within `W.est`. -/
theorem singleTermIds_spec (W : WorkInst) (hwf : W.WellFormed) (costs : List ℕ)
    (hids : W.OrigIdsValid costs) (hlen : W.terminals.length ≤ 1) :
    let M := W.toMRDSTInstance hwf
    (∀ ids, singleTermIds W = some ids →
      ∃ F : Finset (Fin M.graph.edges.length),
        MaskRepresents W hwf costs.length (maskOfIds costs.length ids) F ∧
        M.IsFeasible F ∧
        edgeSetCost M.cost F ≤ (W.est : ℝ) ∧
        edgeSetCost M.cost F ≤ M.optCost) ∧
    (M.Feasible → M.optCost ≤ (W.est : ℝ) → ∃ ids, singleTermIds W = some ids) := by
  intro M
  cases hT : W.terminals with
  | nil =>
    have hM_T : M.terminals = ∅ := by simp [M, WorkInst.toMRDSTInstance_terminals, hT]
    have hfeas0 : M.IsFeasible ∅ := by
      rw [MRDSTInstance.isFeasible_iff M ∅]; intro t ht; rw [hM_T] at ht; cases ht
    have hopt0 : M.optCost = 0 := by
      apply le_antisymm
      · exact (M.optCost_le hfeas0).trans_eq (edgeSetCost_empty _)
      · exact M.optCost_nonneg
    refine ⟨fun ids h => ?_, fun _ _ => ⟨[], by simp [singleTermIds, hT]⟩⟩
    simp only [singleTermIds, hT, Option.some.injEq] at h
    subst h
    exact ⟨∅, maskRepresents_empty W hwf costs.length, hfeas0,
      by simp [edgeSetCost_empty], by simp [edgeSetCost_empty, hopt0]⟩
  | cons t ts =>
    have hts : ts = [] := by rw [hT] at hlen; cases ts with | nil => rfl | cons _ _ => simp at hlen
    subst hts
    let tbl := multiBFS W.verts W.edges W.roots
    have ht_V : t ∈ W.verts := hwf.2.2.2.2.2.1 t (by simp [hT])
    have hi : W.verts.idxOf t < W.verts.length := List.idxOf_lt_length_iff.mpr ht_V
    have hvi : W.verts[W.verts.idxOf t]'hi = t := List.getElem_idxOf hi
    have hM_T : M.terminals = {t} := by simp [M, WorkInst.toMRDSTInstance_terminals, hT]
    constructor
    · intro ids hsome
      simp only [singleTermIds, hT] at hsome
      rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi)] at hsome
      cases hval : tbl[W.verts.idxOf t]'(by rw [length_multiBFS]; exact hi) with
      | none => rw [hval] at hsome; simp at hsome
      | some entry =>
        rcases entry with ⟨d, h, p⟩
        rw [hval] at hsome
        simp only [Option.elim_some] at hsome
        split_ifs at hsome with hle
        injection hsome with hids_eq
        subst hids_eq
        have hspec := multiBFS_spec W.verts W.edges W.roots hwf.1 hwf.2.1 hwf.2.2.1 _ hi
        have htr := traceBfs_spec W.verts W.edges W.roots hwf.1 hwf.2.1 hwf.2.2.1 _ hi d h p hval
        rw [hvi] at htr
        obtain ⟨hr_mem, hlt_e, hdip, hwc, -, -, hids_map⟩ := htr
        let q : List (Fin M.graph.edges.length) :=
          (traceBfs W.verts W.edges tbl t).1.2.1.attach.map fun x => ⟨x.1, hlt_e x.1 x.2⟩
        let F : Finset (Fin M.graph.edges.length) := q.toFinset
        have hF_feas : M.IsFeasible F := by
          rw [MRDSTInstance.isFeasible_iff M F]
          intro x hx
          rw [hM_T] at hx
          have hxt : x = t := Finset.mem_singleton.mp hx
          rw [hxt]
          refine ⟨(traceBfs W.verts W.edges tbl t).2, hr_mem, Reachable.of_isDiwalk (p := q) ?_⟩
          have hgen : ∀ (a : ℕ) (l : List (Fin M.graph.edges.length)),
              IsDiwalk M.graph Finset.univ a t l → (∀ e ∈ l, e ∈ F) → IsDiwalk M.graph F a t l := by
            intro a l hl hmem
            induction l generalizing a with
            | nil => rw [isDiwalk_nil] at hl ⊢; exact hl
            | cons e es ih =>
              rw [isDiwalk_cons] at hl ⊢
              exact ⟨hmem e List.mem_cons_self, hl.2.1,
                ih _ hl.2.2 fun y hy => hmem y (List.mem_cons_of_mem e hy)⟩
          exact hgen _ q (hdip.isDiwalk.mono (Finset.subset_univ _))
            fun e he => List.mem_toFinset.mpr he
        have hF_cost : edgeSetCost M.cost F = (d : ℝ) := by
          have hwalk := hdip.walkCost_eq_edgeSetCost (c := M.cost)
          change walkCost M.cost q = edgeSetCost M.cost F at hwalk
          rw [← hwalk]
          exact hwc
        have hd_eq : ((d : ℝ) : WithTop ℝ) = distFromSet M.graph M.cost M.roots t := by
          have := (hspec.2 d h p hval).2.1; rwa [hvi] at this
        have hF_opt : edgeSetCost M.cost F ≤ M.optCost := by
          obtain ⟨F_opt, hF_opt, hopt_eq⟩ :=
            M.exists_opt_solution ((MRDSTInstance.feasible_iff_exists M).mpr ⟨F, hF_feas⟩)
          rw [MRDSTInstance.isFeasible_iff M F_opt] at hF_opt
          obtain ⟨r₀, hr₀, hreach₀⟩ := hF_opt t (by simp [hM_T])
          obtain ⟨p₀, hp₀⟩ := reachable_iff_exists_isDipath.mp hreach₀
          have h1 : distFromSet M.graph M.cost M.roots t ≤ (walkCost M.cost p₀ : WithTop ℝ) :=
            (distFromSet_le hr₀).trans
              (dist_le_walkCost M.cost_nonneg (hp₀.isDiwalk.mono (Finset.subset_univ _)))
          have h2 : walkCost M.cost p₀ ≤ edgeSetCost M.cost F_opt := by
            rw [hp₀.walkCost_eq_edgeSetCost]
            exact edgeSetCost_mono M.cost_nonneg fun e he =>
              hp₀.isDiwalk.mem_edges (List.mem_toFinset.mp he)
          rw [← hd_eq, WithTop.coe_le_coe] at h1
          linarith
        have hiff_ids : ∀ id, id ∈ (traceBfs W.verts W.edges tbl t).1.2.2 ↔
            ∃ e ∈ F,
              (W.edges[e.val]'(by rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt)
                ).2.2 = id := by
          intro id
          rw [hids_map, List.mem_map]
          constructor
          · rintro ⟨idx, hidx, rfl⟩
            have hidx_lt : idx < W.edges.length := by
              have := hlt_e idx hidx; simpa using this
            rw [List.getD_eq_getElem _ _ hidx_lt]
            exact ⟨⟨idx, hlt_e idx hidx⟩, List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_attach _ _, rfl⟩), rfl⟩
          · rintro ⟨e, heF, rfl⟩
            obtain ⟨⟨idx, hidx⟩, -, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp heF)
            have hidx_val : idx = e.val := congrArg Fin.val heq
            subst hidx_val
            have he_lt : e.val < W.edges.length := by
              rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt
            exact ⟨e.val, hidx, by rw [List.getD_eq_getElem _ _ he_lt]⟩
        refine ⟨F, maskRepresents_maskOfIds (fun id hid => ?_) hiff_ids, hF_feas,
          by rw [hF_cost]; exact_mod_cast hle, hF_opt⟩
        obtain ⟨e, -, rfl⟩ := (hiff_ids id).mp hid
        have he_lt : e.val < W.edges.length := by
          rw [← WorkInst.toMRDSTInstance_edges_length W hwf]; exact e.isLt
        exact (hids.2 _ (List.getElem_mem he_lt)).1
    · intro hF hopt_le
      obtain ⟨F_opt, hF_opt, hopt_eq⟩ := M.exists_opt_solution hF
      rw [MRDSTInstance.isFeasible_iff M F_opt] at hF_opt
      obtain ⟨r₀, hr₀, hreach₀⟩ := hF_opt t (by simp [hM_T])
      obtain ⟨p₀, hp₀⟩ := reachable_iff_exists_isDipath.mp hreach₀
      have hdist_le : distFromSet M.graph M.cost M.roots t ≤ ((W.est : ℝ) : WithTop ℝ) := by
        have h1 : distFromSet M.graph M.cost M.roots t ≤ (walkCost M.cost p₀ : WithTop ℝ) :=
          (distFromSet_le hr₀).trans
            (dist_le_walkCost M.cost_nonneg (hp₀.isDiwalk.mono (Finset.subset_univ _)))
        have h2 : walkCost M.cost p₀ ≤ edgeSetCost M.cost F_opt := by
          rw [hp₀.walkCost_eq_edgeSetCost]
          exact edgeSetCost_mono M.cost_nonneg fun e he =>
            hp₀.isDiwalk.mem_edges (List.mem_toFinset.mp he)
        exact h1.trans (WithTop.coe_le_coe.mpr (by linarith))
      have hwithin := (workInst_within_iff W hwf t ht_V).mpr hdist_le
      rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi)] at hwithin
      cases hval : tbl[W.verts.idxOf t]'(by rw [length_multiBFS]; exact hi) with
      | none => rw [hval] at hwithin; simp at hwithin
      | some entry =>
        rw [hval] at hwithin
        simp only [Option.elim_some, decide_eq_true_eq] at hwithin
        refine ⟨(traceBfs W.verts W.edges tbl t).1.2.2, ?_⟩
        simp only [singleTermIds, hT]
        rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi), hval]
        simp [hwithin, tbl]

/-! ### Polynomial-Time Induced Subinstance Builder (`buildSubInsts`) -/

/-- Build a single contracted-induced subinstance for component `C` of `W \ Tverts`. -/
@[expose] def buildOneSubInst (W : WorkInst) (Tverts : List ℕ) (rT : ℕ) (C : List ℕ) : WorkInst :=
  let Vsub := rT :: C
  let Esub := (W.edges.filter fun e =>
    !(memNat e.1.1 Tverts && memNat e.1.2 Tverts) &&
    (memNat e.1.1 Tverts || memNat e.1.1 C) &&
    (memNat e.1.2 Tverts || memNat e.1.2 C)).map fun e =>
      ((if memNat e.1.1 Tverts then rT else e.1.1,
        if memNat e.1.2 Tverts then rT else e.1.2), e.2)
  let Rsub := rT :: W.roots.filter fun r => memNat r C
  let Xsub := W.terminals.filter fun t => memNat t C
  ⟨Vsub, Esub, Rsub, Xsub, W.est⟩

/-- Vertex list of `buildOneSubInst`. -/
theorem buildOneSubInst_verts (W : WorkInst) (Tverts : List ℕ) (rT : ℕ) (C : List ℕ) :
    (buildOneSubInst W Tverts rT C).verts = rT :: C := rfl

/-- Edge list of `buildOneSubInst`. -/
theorem buildOneSubInst_edges (W : WorkInst) (Tverts : List ℕ) (rT : ℕ) (C : List ℕ) :
    (buildOneSubInst W Tverts rT C).edges =
      (W.edges.filter fun e =>
        !(memNat e.1.1 Tverts && memNat e.1.2 Tverts) &&
        (memNat e.1.1 Tverts || memNat e.1.1 C) &&
        (memNat e.1.2 Tverts || memNat e.1.2 C)).map fun e =>
          ((if memNat e.1.1 Tverts then rT else e.1.1,
            if memNat e.1.2 Tverts then rT else e.1.2), e.2) := rfl

/-- Root list of `buildOneSubInst`. -/
theorem buildOneSubInst_roots (W : WorkInst) (Tverts : List ℕ) (rT : ℕ) (C : List ℕ) :
    (buildOneSubInst W Tverts rT C).roots = rT :: W.roots.filter fun r => memNat r C := rfl

/-- Terminal list of `buildOneSubInst`. -/
theorem buildOneSubInst_terminals (W : WorkInst) (Tverts : List ℕ) (rT : ℕ) (C : List ℕ) :
    (buildOneSubInst W Tverts rT C).terminals = W.terminals.filter fun t => memNat t C := rfl

/-- Cost estimate of `buildOneSubInst`. -/
theorem buildOneSubInst_est (W : WorkInst) (Tverts : List ℕ) (rT : ℕ) (C : List ℕ) :
    (buildOneSubInst W Tverts rT C).est = W.est := rfl

/-- `buildOneSubInst` is computable in polynomial time. -/
private theorem computableInPolyTime_buildOneSubInst :
    ComputableInPolyTime
      (fun q : ((WorkInst × List ℕ) × ℕ) × List ℕ => buildOneSubInst q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encWorkInst (encList encNat)) encNat) (encList encNat))
      encWorkInst := by
  let encWT := encPair encWorkInst (encList encNat)
  let encWTR := encPair encWT encNat
  let encIn := encPair encWTR (encList encNat)
  have hwtr := ComputableInPolyTime.fst encWTR (encList encNat)
  have hC := ComputableInPolyTime.snd encWTR (encList encNat)
  have hW := hwtr.fst'.fst'
  have hT := hwtr.fst'.snd'
  have hrT := hwtr.snd'
  have hVsub := (ComputableInPolyTime.cons encNat).comp (hrT.prod hC)
  let encInE := encPair encIn encWorkEdge
  have hq := ComputableInPolyTime.fst encIn encWorkEdge
  have he := ComputableInPolyTime.snd encIn encWorkEdge
  have h1T := computableInPolyTime_memNat.comp (he.fst'.fst'.prod (hT.comp hq))
  have h2T := computableInPolyTime_memNat.comp (he.fst'.snd'.prod (hT.comp hq))
  have h1C := computableInPolyTime_memNat.comp (he.fst'.fst'.prod (hC.comp hq))
  have h2C := computableInPolyTime_memNat.comp (he.fst'.snd'.prod (hC.comp hq))
  have hnotBoth := boolNotPoly (boolAndPoly h1T h2T)
  have h1in := ComputableInPolyTime.bool_or.comp (h1T.prod h1C)
  have h2in := ComputableInPolyTime.bool_or.comp (h2T.prod h2C)
  have hpred : ComputableInPolyTime
      (fun p : (((WorkInst × List ℕ) × ℕ) × List ℕ) × WorkEdge =>
        !(memNat p.2.1.1 p.1.1.1.2 && memNat p.2.1.2 p.1.1.1.2) &&
        (memNat p.2.1.1 p.1.1.1.2 || memNat p.2.1.1 p.1.2) &&
        (memNat p.2.1.2 p.1.1.1.2 || memNat p.2.1.2 p.1.2))
      (encPair encIn encWorkEdge) encBool := boolAndPoly (boolAndPoly hnotBoth h1in) h2in
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun p e =>
      !(memNat e.1.1 p.1.1.2 && memNat e.1.2 p.1.1.2) &&
      (memNat e.1.1 p.1.1.2 || memNat e.1.1 p.2) &&
      (memNat e.1.2 p.1.1.2 || memNat e.1.2 p.2))
    (encWorkInst_edges_polyTime hW) hpred
  have hmap1 := h1T.ite (hrT.comp hq) he.fst'.fst'
  have hmap2 := h2T.ite (hrT.comp hq) he.fst'.snd'
  have hmap_edge : ComputableInPolyTime
      (fun q : (((WorkInst × List ℕ) × ℕ) × List ℕ) × WorkEdge =>
        ((if memNat q.2.1.1 q.1.1.1.2 then q.1.1.2 else q.2.1.1,
          if memNat q.2.1.2 q.1.1.1.2 then q.1.1.2 else q.2.1.2), q.2.2))
      (encPair encIn encWorkEdge) encWorkEdge := (hmap1.prod hmap2).prod he.snd'
  have hEsub := ComputableInPolyTime.mapWithInput
    (f := fun p e =>
      ((if memNat e.1.1 p.1.1.2 then p.1.2 else e.1.1,
        if memNat e.1.2 p.1.1.2 then p.1.2 else e.1.2), e.2))
    hfilt hmap_edge
  have hmemC : ComputableInPolyTime
      (fun q : (((WorkInst × List ℕ) × ℕ) × List ℕ) × ℕ => memNat q.2 q.1.2)
      (encPair encIn encNat) encBool :=
    computableInPolyTime_memNat.comp
      ((ComputableInPolyTime.snd encIn encNat).prod
        (hC.comp (ComputableInPolyTime.fst encIn encNat)))
  have hRfilt := ComputableInPolyTime.filterWithInput
    (test := fun p v => memNat v p.2) (encWorkInst_roots_polyTime hW) hmemC
  have hRsub := (ComputableInPolyTime.cons encNat).comp (hrT.prod hRfilt)
  have hXsub := ComputableInPolyTime.filterWithInput
    (test := fun p v => memNat v p.2) (encWorkInst_terminals_polyTime hW) hmemC
  exact encWorkInst_mk_polyTime hVsub hEsub hRsub hXsub (encWorkInst_est_polyTime hW)

/-- Build all non-empty-terminal induced subinstances of `W` after removing `Tverts` and
contracting `Tverts` to `rT` (Definitions 6 & 10). -/
@[expose] def buildSubInsts (W : WorkInst) (Tverts : List ℕ) (rT : ℕ) : List WorkInst :=
  let comps := weakCompsAfter W.verts (W.edges.map Prod.fst) Tverts
  let nonEmpty := comps.filter fun C => W.terminals.any fun t => memNat t C
  nonEmpty.map (buildOneSubInst W Tverts rT)

/-- `buildSubInsts` is computable in polynomial time. -/
theorem computableInPolyTime_buildSubInsts :
    ComputableInPolyTime (fun p : (WorkInst × List ℕ) × ℕ => buildSubInsts p.1.1 p.1.2 p.2)
      (encPair (encPair encWorkInst (encList encNat)) encNat) (encList encWorkInst) := by
  let encWT := encPair encWorkInst (encList encNat)
  let encIn := encPair encWT encNat
  have hW := (ComputableInPolyTime.fst encWT encNat).fst'
  have hT := (ComputableInPolyTime.fst encWT encNat).snd'
  have hV := encWorkInst_verts_polyTime hW
  have hE := encWorkInst_edges_polyTime hW
  have hrawE := ComputableInPolyTime.mapWithInput (f := fun _ (e : WorkEdge) => e.1) hE
    (ComputableInPolyTime.snd encIn encWorkEdge).fst'
  have hcomps0 := computableInPolyTime_weakCompsAfter.comp ((hV.prod hrawE).prod hT)
  have hcomps : ComputableInPolyTime
      (fun p : (WorkInst × List ℕ) × ℕ =>
        weakCompsAfter p.1.1.verts (p.1.1.edges.map Prod.fst) p.1.2)
      encIn (encList (encList encNat)) := hcomps0
  let encInC := encPair encIn (encList encNat)
  have hnonempty_pred : ComputableInPolyTime
      (fun q : ((WorkInst × List ℕ) × ℕ) × List ℕ => q.1.1.1.terminals.any fun t => memNat t q.2)
      encInC encBool :=
    ComputableInPolyTime.anyWithInput
      (encWorkInst_terminals_polyTime (hW.comp (ComputableInPolyTime.fst encIn (encList encNat))))
      (computableInPolyTime_memNat.comp
        ((ComputableInPolyTime.snd encInC encNat).prod
          ((ComputableInPolyTime.snd encIn (encList encNat)).comp
            (ComputableInPolyTime.fst encInC encNat))))
  have hnonempty := ComputableInPolyTime.filterWithInput
    (test := fun p C => p.1.1.terminals.any fun t => memNat t C)
    hcomps hnonempty_pred
  have hres := ComputableInPolyTime.mapWithInput
    (f := fun p C => buildOneSubInst p.1.1 p.1.2 p.2 C)
    hnonempty computableInPolyTime_buildOneSubInst
  exact hres

/-- Unconditional structural invariants of `buildSubInsts`: preserves `SubOf` and `OrigIdsValid`,
every returned subinstance has `≥ 1` terminal, and the sum of terminal counts across all returned
subinstances is at most `W.terminals.length`. -/
theorem buildSubInsts_subOf {W W₀ : WorkInst} (hsub : W.SubOf W₀)
    {Tverts : List ℕ} {rT : ℕ} (hrT_V : rT ∈ W.verts) (hrT_T : rT ∈ Tverts)
    (hedges_W : ∀ e ∈ W.edges, e.1.1 ∈ W.verts ∧ e.1.2 ∈ W.verts) :
    (∀ sub ∈ buildSubInsts W Tverts rT,
      sub.SubOf W₀ ∧ 1 ≤ sub.terminals.length ∧ sub.est = W.est ∧
      (∀ costs, W.OrigIdsValid costs → sub.OrigIdsValid costs)) ∧
    ((buildSubInsts W Tverts rT).map fun s => s.terminals.length).sum ≤ W.terminals.length := by
  have hwc := weakCompsAfter_spec W.verts (W.edges.map Prod.fst) Tverts hsub.1 (fun e he => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hedges_W x hx)
  let comps := weakCompsAfter W.verts (W.edges.map Prod.fst) Tverts
  let nonEmpty := comps.filter fun C => W.terminals.any fun t => memNat t C
  constructor
  · intro sub hmem
    obtain ⟨C, hC_ne, rfl⟩ := List.mem_map.mp hmem
    have hC := (List.mem_filter.mp hC_ne).1
    have hC_hasT := (List.mem_filter.mp hC_ne).2
    obtain ⟨hC_nd, hC_nonempty, hC_in⟩ := hwc.1 C hC
    have hC_sub_sdiff := subset_of_mem_weakComponentsAfterRemoval hC_in
    have hC_sub_W : ∀ v ∈ C, v ∈ W.verts := fun v hv =>
      mem_vertexFinset.mp (Finset.mem_sdiff.mp (hC_sub_sdiff (List.mem_toFinset.mpr hv))).1
    have hrT_not_C : rT ∉ C := fun h =>
      (Finset.mem_sdiff.mp (hC_sub_sdiff (List.mem_toFinset.mpr h))).2 (List.mem_toFinset.mpr hrT_T)
    have hVsub_nd : (rT :: C).Nodup := List.nodup_cons.mpr ⟨hrT_not_C, hC_nd⟩
    have hVsub_sub_W : ∀ v ∈ rT :: C, v ∈ W.verts := by
      intro v hv; rcases List.mem_cons.mp hv with rfl | h; exacts [hrT_V, hC_sub_W v h]
    have hVsub_len : (rT :: C).length ≤ W.verts.length := by
      have hcard := Finset.card_le_card (s := (rT :: C).toFinset) (t := W.verts.toFinset)
        fun v hv => List.mem_toFinset.mpr (hVsub_sub_W v (List.mem_toFinset.mp hv))
      rwa [List.toFinset_card_of_nodup hVsub_nd, List.toFinset_card_of_nodup hsub.1] at hcard
    have hRsub_nd : (rT :: W.roots.filter fun r => memNat r C).Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => ?_, hsub.2.1.filter _⟩
      exact hrT_not_C ((memNat_eq_true_iff _ _).mp (List.mem_filter.mp h).2)
    have hRsub_sub_W : ∀ r ∈ rT :: W.roots.filter fun r => memNat r C, r ∈ W.verts := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact hrT_V
      · exact hC_sub_W r ((memNat_eq_true_iff _ _).mp (List.mem_filter.mp h).2)
    have hRsub_len : (rT :: W.roots.filter fun r => memNat r C).length ≤ W₀.verts.length := by
      have hcard := Finset.card_le_card
        (s := (rT :: W.roots.filter fun r => memNat r C).toFinset) (t := W.verts.toFinset)
        fun r hr => List.mem_toFinset.mpr (hRsub_sub_W r (List.mem_toFinset.mp hr))
      rw [List.toFinset_card_of_nodup hRsub_nd, List.toFinset_card_of_nodup hsub.1] at hcard
      exact hcard.trans hsub.2.2.2.2.1
    have h1T : 1 ≤ (W.terminals.filter fun t => memNat t C).length := by
      rw [List.any_eq_true] at hC_hasT
      obtain ⟨t, ht, htC⟩ := hC_hasT
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ht, htC⟩)
    have hEsub_len : (buildOneSubInst W Tverts rT C).edges.length ≤ W₀.edges.length := by
      simp only [buildOneSubInst, List.length_map]
      exact (List.length_filter_le _ _).trans hsub.2.2.2.2.2.1
    refine ⟨⟨hVsub_nd, hRsub_nd, hsub.2.2.1.filter _,
      fun v hv => hsub.2.2.2.1 v (hVsub_sub_W v hv),
      hVsub_len.trans hsub.2.2.2.2.1, hEsub_len,
      fun e he => ?_,
      fun r hr => hsub.2.2.2.1 r (hRsub_sub_W r hr), hRsub_len,
      fun t ht => hsub.2.2.2.2.2.2.2.2.2.1 t (List.mem_filter.mp ht).1,
      (List.length_filter_le _ _).trans hsub.2.2.2.2.2.2.2.2.2.2.1,
      hsub.2.2.2.2.2.2.2.2.2.2.2⟩, h1T, rfl, fun costs hids => ?_⟩
    · simp only [buildOneSubInst, List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      have he₀_W := (List.mem_filter.mp he₀).1
      obtain ⟨h1, h2, e_orig, he_orig, heq2⟩ := hsub.2.2.2.2.2.2.1 e₀ he₀_W
      dsimp only
      exact ⟨by split_ifs; exacts [hsub.2.2.2.1 rT hrT_V, h1],
        by split_ifs; exacts [hsub.2.2.2.1 rT hrT_V, h2], e_orig, he_orig, heq2⟩
    · refine ⟨?_, fun e he => ?_⟩
      · have hmap : ((buildOneSubInst W Tverts rT C).edges.map fun e => e.2.2) =
            ((W.edges.filter fun e =>
              !(memNat e.1.1 Tverts && memNat e.1.2 Tverts) &&
              (memNat e.1.1 Tverts || memNat e.1.1 C) &&
              (memNat e.1.2 Tverts || memNat e.1.2 C)).map fun e => e.2.2) := by
          simp only [buildOneSubInst, List.map_map]; rfl
        rw [hmap]
        exact hids.1.sublist (List.filter_sublist.map _)
      · simp only [buildOneSubInst, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        exact hids.2 e₀ (List.mem_filter.mp he₀).1
  · -- Pairwise disjointness of `comps` bounds total terminal count by `W.terminals.length`.
    have hmap_sum : ((buildSubInsts W Tverts rT).map fun s => s.terminals.length).sum =
        (nonEmpty.map fun C => (W.terminals.filter fun t => memNat t C).length).sum := by
      simp only [buildSubInsts, nonEmpty, comps, List.map_map]; rfl
    rw [hmap_sum]
    have hle_comps : (nonEmpty.map fun C => (W.terminals.filter fun t => memNat t C).length).sum ≤
        (comps.map fun C => (W.terminals.filter fun t => memNat t C).length).sum := by
      have hsub_sum : ∀ {l₁ l₂ : List (List ℕ)}, l₁ <+ l₂ →
          (l₁.map fun C => (W.terminals.filter fun t => memNat t C).length).sum ≤
          (l₂.map fun C => (W.terminals.filter fun t => memNat t C).length).sum := by
        intro l₁ l₂ h
        induction h with
        | slnil => exact le_rfl
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
        | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
      exact hsub_sum List.filter_sublist
    refine hle_comps.trans ?_
    have hcomp_nd : (comps.map List.toFinset).Nodup := hwc.2.1
    have hsum_eq : (comps.map fun C => (W.terminals.filter fun t => memNat t C).length).sum =
        ∑ C ∈ weakComponentsAfterRemoval ⟨W.verts, W.edges.map Prod.fst⟩ Tverts.toFinset,
          (C ∩ W.terminals.toFinset).card := by
      rw [← hwc.2.2, List.sum_toFinset _ hcomp_nd, List.map_map]
      congr 1
      refine List.map_congr_left fun C _ => ?_
      dsimp only [Function.comp_apply]
      have hset : (W.terminals.filter fun t => memNat t C).toFinset =
          C.toFinset ∩ W.terminals.toFinset := by
        ext x; simp [memNat_eq_true_iff, and_comm]
      rw [← hset, List.toFinset_card_of_nodup (hsub.2.2.1.filter _)]
    rw [hsum_eq, ← List.toFinset_card_of_nodup hsub.2.2.1]
    exact sum_card_inter_terminals_le ⟨W.verts, W.edges.map Prod.fst⟩ Tverts.toFinset
      W.terminals.toFinset

/-- Exact edge-list identity between `buildOneSubInst` and `contractedSubgraph` when `rT ∈ Tverts`.
-/
theorem buildOneSubInst_edges_eq (W : WorkInst) (Tverts : List ℕ) (rT : ℕ) (hrT : rT ∈ Tverts)
    (C : List ℕ) :
    (buildOneSubInst W Tverts rT C).toGraph.edges =
      (contractedSubgraph W.toGraph Tverts.toFinset rT C.toFinset).edges := by
  classical
  rw [contractedSubgraph_edges_eq, WorkInst.toGraph_edges, WorkInst.toGraph_edges]
  simp only [buildOneSubInst, List.map_map, List.filter_map]
  have hfilt : W.edges.filter (fun e =>
      !(memNat e.1.1 Tverts && memNat e.1.2 Tverts) &&
      (memNat e.1.1 Tverts || memNat e.1.1 C) &&
      (memNat e.1.2 Tverts || memNat e.1.2 C)) =
      W.edges.filter (subEdgePred Tverts.toFinset rT C.toFinset ∘ Prod.fst) := by
    refine List.filter_congr fun e _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, Bool.or_eq_true, memNat_eq_true_iff,
      subEdgePred_iff (List.mem_toFinset.mpr hrT), Finset.mem_union, List.mem_toFinset]
    have h1 := memNat_eq_true_iff e.1.1 Tverts
    have h2 := memNat_eq_true_iff e.1.2 Tverts
    have h1f : memNat e.1.1 Tverts = false ↔ e.1.1 ∉ Tverts := by
      cases hm : memNat e.1.1 Tverts <;> simp [← h1, hm]
    have h2f : memNat e.1.2 Tverts = false ↔ e.1.2 ∉ Tverts := by
      cases hm : memNat e.1.2 Tverts <;> simp [← h2, hm]
    rw [h1f, h2f]
    tauto
  rw [hfilt]
  refine List.map_congr_left fun e _ => ?_
  dsimp only [Function.comp_apply, Prod.map]
  congr 1
  · by_cases h : e.1.1 ∈ Tverts
    · rw [contractMap_of_mem (List.mem_toFinset.mpr h), (memNat_eq_true_iff _ _).mpr h]; rfl
    · rw [contractMap_of_notMem (by simpa using h)]
      have hf : memNat e.1.1 Tverts = false := by
        cases hm : memNat e.1.1 Tverts with
        | false => rfl
        | true => exact (h ((memNat_eq_true_iff _ _).mp hm)).elim
      simp [hf]
  · by_cases h : e.1.2 ∈ Tverts
    · rw [contractMap_of_mem (List.mem_toFinset.mpr h), (memNat_eq_true_iff _ _).mpr h]; rfl
    · rw [contractMap_of_notMem (by simpa using h)]
      have hf : memNat e.1.2 Tverts = false := by
        cases hm : memNat e.1.2 Tverts with
        | false => rfl
        | true => exact (h ((memNat_eq_true_iff _ _).mp hm)).elim
      simp [hf]

end Papers.arxiv_2302_04747
