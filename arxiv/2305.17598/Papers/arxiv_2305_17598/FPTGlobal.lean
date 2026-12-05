module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Crane, Brian Lavallee, Blair D.
   Sullivan, Nate Veldt, "Overlapping and Robust Edge-Colored Clustering in Hypergraphs",
   arXiv:2305.17598, https://arxiv.org/abs/2305.17598. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17598.Defs
public import CslibFrontier.Computability.Complexity.Parameterized
import Papers.arxiv_2305_17598.FPTCore
import Papers.arxiv_2305_17598.FPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Finset.Card

/-!
# Fixed-parameter tractability of Global ECC (Theorem 5.5, `thm:goecc-fpt`)

This module formalizes **Theorem 5.5 (`thm:goecc-fpt`)** of Crane–Lavallee–Sullivan–Veldt
(`arXiv:2305.17598`): `GlobalECC` is in `FPT` with respect to `t + b`, via 4-way branching on
conflicts of two active incident hyperedges of distinct uncovered colors (`O(4^(t + b) r |E|)`).

## Main results

* `Papers.arxiv_2305_17598.GlobalECC_mem_FPT` (Theorem 5.5, `thm:goecc-fpt`).
-/

public section

namespace Papers.arxiv_2305_17598

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Theorem 5.5 (`thm:goecc-fpt`): `GlobalECC` is in `FPT` with respect to `t + b` -/

section Theorem55

/-- Indices `ci < (distinctColors H).length` of colors incident to `V[vi]` under `delE` that are
not yet marked in the extra-color table `extra`. -/
private def uncovColorIdxs (H : EncodedHypergraph) (delE extra : List Bool) (vi : ℕ) : List ℕ :=
  let V := distinctVerts H
  let C := distinctColors H
  let act := activeIncColors H delE (V.getD vi 0)
  (C.zipIdx.filter fun p ↦ !(extra.getD (vi * C.length + p.2) false) && decide (p.1 ∈ act)).map
    Prod.snd

/-- List of vertex indices `vi < (distinctVerts H).length` that currently have a Global ECC
conflict (`≥ 2` uncovered active incident colors). -/
private def globalConflictVerts (H : EncodedHypergraph) (delE extra : List Bool) : List ℕ :=
  (List.range (distinctVerts H).length).filter fun vi ↦
    decide (2 ≤ (uncovColorIdxs H delE extra vi).length)

/-- One 4-way branching step for Theorem 5.5 on state `(delE, extra)`:
`0`: delete `e₁`, `1`: delete `e₂`, `2`: mark `(vi, ci₁)`, `3`: mark `(vi, ci₂)`. -/
private def globalStep (H : EncodedHypergraph) (st : List Bool × List Bool) (choice : ℕ) :
    List Bool × List Bool :=
  let bad := globalConflictVerts H st.1 st.2
  if bad.length == 0 then st
  else
    let vi := bad.headD 0
    let V := distinctVerts H
    let C := distinctColors H
    let v := V.getD vi 0
    let ucs := uncovColorIdxs H st.1 st.2 vi
    let ci₁ := ucs.getD 0 0
    let ci₂ := ucs.getD 1 0
    let c₁ := C.getD ci₁ 0
    let c₂ := C.getD ci₂ 0
    if choice == 0 then (setBit st.1 (firstEdgeOfColor H st.1 v c₁), st.2)
    else if choice == 1 then (setBit st.1 (firstEdgeOfColor H st.1 v c₂), st.2)
    else if choice == 2 then (st.1, setBit st.2 (vi * C.length + ci₁))
    else (st.1, setBit st.2 (vi * C.length + ci₂))

/-- Padding exponent for Theorem 5.5: `2 * (min m t + min (|V| * m) b)`. -/
private def globalPadExp (x : ECCInstance) : ℕ :=
  let m := x.graph.edges.length
  let nV := (distinctVerts x.graph).length
  2 * (min m x.t + min (nV * m) x.b)

/-- Padded Theorem 5.5 decider simulating all `N` paths of length `t' + b'`. -/
private def globalSearchPadded (x : ECCInstance) (N : ℕ) : Bool :=
  let H := x.graph
  let m := H.edges.length
  let nV := (distinctVerts H).length
  let nC := (distinctColors H).length
  if decide (m ≤ x.t) then true
  else if decide (nV * m ≤ x.b) then true
  else
    let t' := min m x.t
    let b' := min (nV * m) x.b
    (List.range N).any fun r ↦
      let cs := unpackChoices (t' + b') 2 3 r
      let initSt := (List.replicate m false, List.replicate (nV * nC) false)
      let finalSt := cs.foldl (globalStep H) initSt
      decide (finalSt.1.count true ≤ t') && decide (finalSt.2.count true ≤ b') &&
        ((globalConflictVerts H finalSt.1 finalSt.2).length == 0)

private theorem length_globalStep (H : EncodedHypergraph) (st : List Bool × List Bool)
    (choice : ℕ) :
    (globalStep H st choice).1.length = st.1.length ∧
      (globalStep H st choice).2.length = st.2.length := by
  unfold globalStep
  dsimp only
  split_ifs <;> simp [length_setBit]

private theorem global_sound_of_no_conflict (H : EncodedHypergraph)
    {delE extra : List Bool} {b : ℕ}
    (hlenE : extra.length = (distinctVerts H).length * (distinctColors H).length)
    (hcnt : extra.count true ≤ b)
    (hno : (globalConflictVerts H delE extra).length = 0) :
    (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).CanSatisfyGlobal b := by
  have hne : (H.toEdgeColoredHypergraph.deleteEdges (maskToEdgeSet H delE)).colors.Nonempty := by
    rw [EdgeColoredHypergraph.deleteEdges_colors]; exact H.colors_nonempty
  rw [EdgeColoredHypergraph.canSatisfyGlobal_iff _ _ hne]
  let V := distinctVerts H
  let C := distinctColors H
  let X := maskToEdgeSet H delE
  -- For each `vi < V.length`, define the marked active colors at `V[vi]`.
  let markedAt : Fin V.length → Finset (Fin C.length) := fun vi ↦
    Finset.univ.filter fun ci : Fin C.length ↦ extra.getD (vi.1 * C.length + ci.1) false = true
  have hdeg_le : ∀ vi : Fin V.length,
      (H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree (V[vi]) - 1 ≤
        (markedAt vi).card := by
    intro vi
    have hvV : V[vi] ∈ H.vertices := mem_distinctVerts.1 (List.getElem_mem vi.isLt)
    have hVget : V.getD vi.1 0 = V[vi] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem vi.isLt, Option.getD_some]
      rfl
    have huncov_le1 : (uncovColorIdxs H delE extra vi.1).length ≤ 1 := by
      by_contra h2
      have hmem : vi.1 ∈ globalConflictVerts H delE extra :=
        List.mem_filter.2 ⟨List.mem_range.2 vi.isLt, decide_eq_true (by omega)⟩
      have hpos := List.length_pos_of_mem hmem
      omega
    -- Every color `c ∈ activeIncColors H delE V[vi]` lies in `C` (marked or uncovered).
    have hact_in_C : ∀ c ∈ activeIncColors H delE V[vi], c ∈ C := by
      intro c hc
      rw [mem_activeIncColors_iff hvV, EdgeColoredHypergraph.mem_incColors_iff] at hc
      obtain ⟨e, -, -, rfl⟩ := hc
      rw [EdgeColoredHypergraph.deleteEdges_color,
        EncodedHypergraph.toEdgeColoredHypergraph_color]
      exact mem_distinctColors.2 (List.mem_map.2 ⟨H.edges[e], List.getElem_mem _, rfl⟩)
    let actIdxs : Finset (Fin C.length) :=
      Finset.univ.filter fun ci : Fin C.length ↦ C[ci] ∈ activeIncColors H delE V[vi]
    have hact_card : actIdxs.card = (activeIncColors H delE V[vi]).length := by
      have himg : actIdxs.image (fun ci : Fin C.length ↦ C[ci]) =
          (activeIncColors H delE V[vi]).toFinset := by
        ext c
        simp only [actIdxs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_toFinset]
        constructor
        · rintro ⟨ci, hci, rfl⟩; exact hci
        · intro hc
          obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem (hact_in_C c hc)
          exact ⟨⟨ci, hci⟩, hc, rfl⟩
      have hinjC : Function.Injective (fun ci : Fin C.length ↦ C[ci]) := fun a b hab ↦
        Fin.ext ((List.Nodup.getElem_inj_iff (nodup_distinctColors H)).1 hab)
      rw [← List.toFinset_card_of_nodup (nodup_activeIncColors H delE V[vi]), ← himg,
        Finset.card_image_of_injective actIdxs hinjC]
    have hsdiff_le : (actIdxs \ markedAt vi).card ≤ 1 := by
      calc (actIdxs \ markedAt vi).card
          ≤ (uncovColorIdxs H delE extra vi.1).toFinset.card := by
            refine Finset.card_le_card_of_injOn Fin.val (fun ci hci ↦ ?_)
              (fun _ _ _ _ h ↦ Fin.ext h)
            rw [Finset.mem_coe, Finset.mem_sdiff] at hci
            obtain ⟨hact_ci, hnot_m⟩ := hci
            simp only [actIdxs, markedAt, Finset.mem_filter, Finset.mem_univ,
              true_and] at hact_ci hnot_m
            have hfalse : extra.getD (vi.1 * C.length + ci.1) false = false := by
              cases h : extra.getD (vi.1 * C.length + ci.1) false <;> simp_all
            rw [Finset.mem_coe, List.mem_toFinset]
            unfold uncovColorIdxs
            simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_true_eq]
            exact ⟨(C[ci], ci.1), ⟨mem_zipIdx_iff'.2 ⟨ci.isLt, rfl⟩, hfalse, by rwa [hVget]⟩, rfl⟩
        _ ≤ (uncovColorIdxs H delE extra vi.1).length := List.toFinset_card_le _
        _ ≤ 1 := huncov_le1
    have hcard_le : actIdxs.card ≤ (markedAt vi).card + (actIdxs \ markedAt vi).card := by
      have : actIdxs ⊆ markedAt vi ∪ (actIdxs \ markedAt vi) := fun x hx ↦ by
        by_cases hm : x ∈ markedAt vi
        · exact Finset.mem_union_left _ hm
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hm⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    rw [← length_activeIncColors_eq_chromaticDegree hvV, ← hact_card]
    omega
  -- Sum `(markedAt vi).card` over `vi` and inject into `Fin extra.length` where `extra = true`.
  have hsum_marked : ∑ vi : Fin V.length, (markedAt vi).card ≤ extra.count true := by
    rw [count_true_eq_card_fin]
    let f : (Σ _ : Fin V.length, Fin C.length) → Fin extra.length := fun p ↦
      ⟨p.1.1 * C.length + p.2.1, by
        rw [hlenE]
        calc p.1.1 * C.length + p.2.1
            < p.1.1 * C.length + C.length := Nat.add_lt_add_left p.2.isLt _
          _ = (p.1.1 + 1) * C.length := by ring
          _ ≤ V.length * C.length := Nat.mul_le_mul_right _ p.1.isLt⟩
    have hf_inj : Function.Injective f := by
      intro p q hpq
      have heq : p.1.1 * C.length + p.2.1 = q.1.1 * C.length + q.2.1 := congrArg Fin.val hpq
      have hCpos : 0 < C.length := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
      have h1 : p.1.1 = q.1.1 := by
        have hdiv := congrArg (· / C.length) heq
        rwa [Nat.mul_comm p.1.1 C.length, Nat.mul_comm q.1.1 C.length,
          Nat.mul_add_div hCpos, Nat.mul_add_div hCpos,
          Nat.div_eq_of_lt p.2.isLt, Nat.div_eq_of_lt q.2.isLt, Nat.add_zero, Nat.add_zero] at hdiv
      have h2 : p.2.1 = q.2.1 := by rw [h1] at heq; omega
      cases p; cases q
      have hp1 : _ = _ := Fin.ext h1
      have hp2 : _ = _ := Fin.ext h2
      subst hp1; subst hp2; rfl
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn f ?_ (fun _ _ _ _ h ↦ hf_inj h)
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, markedAt,
      Finset.mem_filter] at hp ⊢
    exact hp
  have hsum_verts :
      ∑ v ∈ (H.toEdgeColoredHypergraph.deleteEdges X).verts,
        ((H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree v - 1) =
      ∑ vi : Fin V.length,
        ((H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree (V[vi]) - 1) := by
    have hVimg : Finset.univ.image (fun vi : Fin V.length ↦ V[vi]) =
        (distinctVerts H).toFinset := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.getElem_mem i.isLt,
        fun hv ↦ let ⟨i, hi, h⟩ := List.getElem_of_mem hv; ⟨⟨i, hi⟩, h⟩⟩
    rw [EdgeColoredHypergraph.deleteEdges_verts, ← toFinset_distinctVerts H, ← hVimg,
      Finset.sum_image]
    intro a _ b _ hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_distinctVerts H)).1 hab)
  rw [hsum_verts]
  exact (Finset.sum_le_sum fun vi _ ↦ hdeg_le vi).trans (hsum_marked.trans hcnt)

private theorem nodup_map_snd_filter_zipIdx {α : Type*} (l : List α) (p : α × ℕ → Bool) :
    ((l.zipIdx.filter p).map Prod.snd).Nodup := by
  have hsub : ((l.zipIdx.filter p).map Prod.snd).Sublist (l.zipIdx.map Prod.snd) :=
    (List.filter_sublist).map Prod.snd
  have hrange : l.zipIdx.map Prod.snd = List.range l.length := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
  exact hsub.nodup (hrange ▸ List.nodup_range)

private theorem mem_uncovColorIdxs_iff {H : EncodedHypergraph} {delE extra : List Bool}
    {vi ci : ℕ} :
    ci ∈ uncovColorIdxs H delE extra vi ↔
      ∃ hci : ci < (distinctColors H).length,
        extra.getD (vi * (distinctColors H).length + ci) false = false ∧
        (distinctColors H)[ci]'hci ∈ activeIncColors H delE ((distinctVerts H).getD vi 0) := by
  unfold uncovColorIdxs
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨c, idx⟩, ⟨hzip, hfalse, hmem⟩, rfl⟩
    obtain ⟨hci, hget⟩ := mem_zipIdx_iff'.1 hzip
    exact ⟨hci, hfalse, by simpa [hget] using hmem⟩
  · rintro ⟨hci, hfalse, hmem⟩
    exact ⟨((distinctColors H)[ci]'hci, ci), ⟨mem_zipIdx_iff'.2 ⟨hci, rfl⟩, hfalse, hmem⟩, rfl⟩

private theorem exists_globalChoices (H : EncodedHypergraph) (t b : ℕ)
    (X : Finset (Fin H.edges.length)) (hXt : X.card ≤ t)
    (hsat : (H.toEdgeColoredHypergraph.deleteEdges X).CanSatisfyGlobal b) :
    ∃ cs : List ℕ, cs.length = t + b ∧ (∀ c ∈ cs, c ≤ 3) ∧
      let st := cs.foldl (globalStep H)
        (List.replicate H.edges.length false,
          List.replicate ((distinctVerts H).length * (distinctColors H).length) false)
      st.1.count true ≤ t ∧ st.2.count true ≤ b ∧
        (globalConflictVerts H st.1 st.2).length = 0 := by
  classical
  have hne : (H.toEdgeColoredHypergraph.deleteEdges X).colors.Nonempty := by
    rw [EdgeColoredHypergraph.deleteEdges_colors]; exact H.colors_nonempty
  rw [EdgeColoredHypergraph.canSatisfyGlobal_iff _ _ hne] at hsat
  let V := distinctVerts H
  let C := distinctColors H
  let freeColor : Fin V.length → Option ℕ := fun vi ↦
    if h : ((H.toEdgeColoredHypergraph.deleteEdges X).incColors V[vi]).Nonempty then some h.choose
    else none
  let targetExtra : Finset (Fin V.length × Fin C.length) :=
    Finset.univ.filter fun p ↦
      C[p.2] ∈ (H.toEdgeColoredHypergraph.deleteEdges X).incColors V[p.1] ∧
        some C[p.2] ≠ freeColor p.1
  have htarget_card : targetExtra.card ≤ b := by
    have hper : ∀ vi : Fin V.length,
        (Finset.univ.filter fun ci : Fin C.length ↦
          C[ci] ∈ (H.toEdgeColoredHypergraph.deleteEdges X).incColors V[vi] ∧
            some C[ci] ≠ freeColor vi).card ≤
          (H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree V[vi] - 1 := by
      intro vi
      rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
      by_cases hneI : ((H.toEdgeColoredHypergraph.deleteEdges X).incColors V[vi]).Nonempty
      · have hfree : freeColor vi = some hneI.choose := by
          dsimp only [freeColor]; split_ifs; rfl
        have hsub : (Finset.univ.filter fun ci : Fin C.length ↦
            C[ci] ∈ (H.toEdgeColoredHypergraph.deleteEdges X).incColors V[vi] ∧
              some C[ci] ≠ freeColor vi).image (fun ci : Fin C.length ↦ C[ci]) ⊆
            ((H.toEdgeColoredHypergraph.deleteEdges X).incColors V[vi]).erase hneI.choose := by
          intro c hc
          obtain ⟨ci, hci, rfl⟩ := Finset.mem_image.1 hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfree, ne_eq,
            Option.some.injEq] at hci
          exact Finset.mem_erase.2 ⟨hci.2, hci.1⟩
        rw [← Finset.card_image_of_injective _ (fun a b hab ↦
          Fin.ext ((List.Nodup.getElem_inj_iff (nodup_distinctColors H)).1 hab))]
        exact (Finset.card_le_card hsub).trans
          (by rw [Finset.card_erase_of_mem hneI.choose_spec])
      · have hemp : (H.toEdgeColoredHypergraph.deleteEdges X).incColors V[vi] = ∅ :=
          Finset.not_nonempty_iff_eq_empty.1 hneI
        have hzero : (Finset.univ.filter fun ci : Fin C.length ↦
            C[ci] ∈ (H.toEdgeColoredHypergraph.deleteEdges X).incColors V[vi] ∧
              some C[ci] ≠ freeColor vi) = ∅ := by
          ext ci
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hmem
          rw [hemp] at hmem
          exact (Finset.notMem_empty _ hmem).elim
        rw [hzero, Finset.card_empty]
        exact Nat.zero_le _
    have hsplit : targetExtra.card =
        ∑ vi : Fin V.length,
          (Finset.univ.filter fun ci : Fin C.length ↦
            C[ci] ∈ (H.toEdgeColoredHypergraph.deleteEdges X).incColors V[vi] ∧
              some C[ci] ≠ freeColor vi).card := by
      have heq : targetExtra = (Finset.univ : Finset (Fin V.length)).biUnion fun vi ↦
          (Finset.univ.filter fun ci : Fin C.length ↦
            C[ci] ∈ (H.toEdgeColoredHypergraph.deleteEdges X).incColors V[vi] ∧
              some C[ci] ≠ freeColor vi).map
            ⟨fun ci ↦ (vi, ci), fun a b h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨vi, ci⟩
        simp only [targetExtra, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_filter]
        exact ⟨fun h ↦ ⟨vi, ci, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ by cases heq; exact h⟩
      rw [heq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun vi _ ↦ Finset.card_map _
      · intro vi₁ _ vi₂ _ hne_vi
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        obtain ⟨_, -, rfl⟩ := hp1
        obtain ⟨_, -, heq_p⟩ := hp2
        exact hne_vi (Prod.mk.inj heq_p).1.symm
    have hsum_verts :
        ∑ vi : Fin V.length,
          ((H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree V[vi] - 1) =
        ∑ v ∈ (H.toEdgeColoredHypergraph.deleteEdges X).verts,
          ((H.toEdgeColoredHypergraph.deleteEdges X).chromaticDegree v - 1) := by
      have hVimg : Finset.univ.image (fun vi : Fin V.length ↦ V[vi]) =
          (distinctVerts H).toFinset := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.getElem_mem i.isLt,
          fun hv ↦ let ⟨i, hi, h⟩ := List.getElem_of_mem hv; ⟨⟨i, hi⟩, h⟩⟩
      rw [EdgeColoredHypergraph.deleteEdges_verts, ← toFinset_distinctVerts H, ← hVimg,
        Finset.sum_image]
      intro a _ b _ hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_distinctVerts H)).1 hab)
    rw [hsplit]
    exact (Finset.sum_le_sum fun vi _ ↦ hper vi).trans (hsum_verts ▸ hsat)
  let extraSet : List Bool → Finset (Fin V.length × Fin C.length) := fun extra ↦
    Finset.univ.filter fun p ↦ extra.getD (p.1.1 * C.length + p.2.1) false = true
  have hextraSet_card : ∀ extra : List Bool, extra.length = V.length * C.length →
      (extraSet extra).card = extra.count true := by
    intro extra hlen
    rw [count_true_eq_card_fin]
    let f : (Fin V.length × Fin C.length) → Fin extra.length := fun p ↦
      ⟨p.1.1 * C.length + p.2.1, by
        rw [hlen]
        calc p.1.1 * C.length + p.2.1
            < p.1.1 * C.length + C.length := Nat.add_lt_add_left p.2.isLt _
          _ = (p.1.1 + 1) * C.length := by ring
          _ ≤ V.length * C.length := Nat.mul_le_mul_right _ p.1.isLt⟩
    refine Finset.card_bij (fun p _ ↦ f p) ?_ ?_ ?_
    · intro p hp
      simp only [extraSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _ q _ hpq
      have heq : p.1.1 * C.length + p.2.1 = q.1.1 * C.length + q.2.1 := congrArg Fin.val hpq
      have hCpos : 0 < C.length := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
      have h1 : p.1.1 = q.1.1 := by
        have hdiv := congrArg (· / C.length) heq
        rwa [Nat.mul_comm p.1.1 C.length, Nat.mul_comm q.1.1 C.length,
          Nat.mul_add_div hCpos, Nat.mul_add_div hCpos,
          Nat.div_eq_of_lt p.2.isLt, Nat.div_eq_of_lt q.2.isLt, Nat.add_zero, Nat.add_zero] at hdiv
      have h2 : p.2.1 = q.2.1 := by rw [h1] at heq; omega
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro idx hidx
      have hidx_lt : idx.1 < V.length * C.length := hlen ▸ idx.isLt
      have hCpos : 0 < C.length := by
        by_contra hC0
        have : C.length = 0 := by omega
        simp [this] at hidx_lt
      have hq_lt : idx.1 / C.length < V.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr_lt : idx.1 % C.length < C.length := Nat.mod_lt _ hCpos
      let p : Fin V.length × Fin C.length := (⟨idx.1 / C.length, hq_lt⟩, ⟨idx.1 % C.length, hr_lt⟩)
      have hdiv_mod : p.1.1 * C.length + p.2.1 = idx.1 := by
        simpa [p, mul_comm] using Nat.div_add_mod idx.1 C.length
      refine ⟨p, ?_, Fin.ext hdiv_mod⟩
      simp only [extraSet, Finset.mem_filter, Finset.mem_univ, true_and, hdiv_mod]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      exact hidx
  have hmain : ∀ (steps : ℕ) (st : List Bool × List Bool),
      st.1.length = H.edges.length →
      st.2.length = V.length * C.length →
      maskToEdgeSet H st.1 ⊆ X →
      extraSet st.2 ⊆ targetExtra →
      X.card + targetExtra.card ≤ st.1.count true + st.2.count true + steps →
      ∃ cs : List ℕ, cs.length = steps ∧ (∀ c ∈ cs, c ≤ 3) ∧
        let st' := cs.foldl (globalStep H) st
        st'.1.count true ≤ t ∧ st'.2.count true ≤ b ∧
          (globalConflictVerts H st'.1 st'.2).length = 0 := by
    intro steps
    induction steps with
    | zero =>
      intro st hlen1 hlen2 hsubX hsubE hsum
      have h1 : (maskToEdgeSet H st.1).card = st.1.count true :=
        card_maskToEdgeSet_eq_count H st.1 hlen1
      have h2 : (extraSet st.2).card = st.2.count true := hextraSet_card st.2 hlen2
      have hleX : st.1.count true ≤ X.card := h1 ▸ Finset.card_le_card hsubX
      have hleE : st.2.count true ≤ targetExtra.card := h2 ▸ Finset.card_le_card hsubE
      have heqX : maskToEdgeSet H st.1 = X :=
        Finset.eq_of_subset_of_card_le hsubX (by omega)
      have heqE : extraSet st.2 = targetExtra :=
        Finset.eq_of_subset_of_card_le hsubE (by omega)
      refine ⟨[], rfl, by simp, by simp only [List.foldl_nil]; omega,
        by simp only [List.foldl_nil]; omega, ?_⟩
      simp only [List.foldl_nil]
      by_contra hpos
      have hne_bad : globalConflictVerts H st.1 st.2 ≠ [] := fun h ↦ hpos (by simp [h])
      obtain ⟨vi, hvi⟩ := List.exists_mem_of_ne_nil _ hne_bad
      obtain ⟨hvi_r, h2u⟩ := List.mem_filter.1 hvi
      rw [List.mem_range] at hvi_r
      rw [decide_eq_true_eq] at h2u
      let ucs := uncovColorIdxs H st.1 st.2 vi
      have hnodup_u : ucs.Nodup := nodup_map_snd_filter_zipIdx C _
      have hlen_u : 2 ≤ ucs.length := h2u
      have h0lt : 0 < ucs.length := by omega
      have h1lt : 1 < ucs.length := by omega
      have hne_ci : ucs[0]'h0lt ≠ ucs[1]'h1lt := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hnodup_u).1 heq
        omega
      obtain ⟨hci0, hfalse0, hmem0⟩ := mem_uncovColorIdxs_iff.1 (List.getElem_mem h0lt)
      obtain ⟨hci1, hfalse1, hmem1⟩ := mem_uncovColorIdxs_iff.1 (List.getElem_mem h1lt)
      have hvV : V[vi]'hvi_r ∈ H.vertices := mem_distinctVerts.1 (List.getElem_mem hvi_r)
      have hVget : V.getD vi 0 = V[vi]'hvi_r := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi_r, Option.getD_some]
      rw [hVget, mem_activeIncColors_iff hvV, heqX] at hmem0 hmem1
      have hnot0 : (⟨vi, hvi_r⟩, ⟨ucs[0]'h0lt, hci0⟩) ∉ targetExtra := by
        rw [← heqE]
        intro hmem
        have htrue : st.2.getD (vi * C.length + ucs[0]'h0lt) false = true :=
          (Finset.mem_filter.1 hmem).2
        rw [hfalse0] at htrue
        simp at htrue
      have hnot1 : (⟨vi, hvi_r⟩, ⟨ucs[1]'h1lt, hci1⟩) ∉ targetExtra := by
        rw [← heqE]
        intro hmem
        have htrue : st.2.getD (vi * C.length + ucs[1]'h1lt) false = true :=
          (Finset.mem_filter.1 hmem).2
        rw [hfalse1] at htrue
        simp at htrue
      have hf0 : some C[ucs[0]'h0lt] = freeColor ⟨vi, hvi_r⟩ := by
        by_contra hne_f
        exact hnot0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem0, hne_f⟩)
      have hf1 : some C[ucs[1]'h1lt] = freeColor ⟨vi, hvi_r⟩ := by
        by_contra hne_f
        exact hnot1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem1, hne_f⟩)
      have hCeq : C[ucs[0]'h0lt]'hci0 = C[ucs[1]'h1lt]'hci1 := Option.some.inj (hf0.trans hf1.symm)
      exact hne_ci ((List.Nodup.getElem_inj_iff (nodup_distinctColors H)).1 hCeq)
    | succ k ih =>
      intro st hlen1 hlen2 hsubX hsubE hsum
      have h1 : (maskToEdgeSet H st.1).card = st.1.count true :=
        card_maskToEdgeSet_eq_count H st.1 hlen1
      have h2 : (extraSet st.2).card = st.2.count true := hextraSet_card st.2 hlen2
      have hleX : st.1.count true ≤ X.card := h1 ▸ Finset.card_le_card hsubX
      have hleE : st.2.count true ≤ targetExtra.card := h2 ▸ Finset.card_le_card hsubE
      by_cases hno : (globalConflictVerts H st.1 st.2).length = 0
      · have hstep0 : globalStep H st 0 = st := by
          unfold globalStep; dsimp only
          have hb0 : ((globalConflictVerts H st.1 st.2).length == 0) = true := beq_iff_eq.2 hno
          simp [hb0]
        have hnoop : ∀ n, ((List.replicate n 0).foldl (globalStep H) st) = st := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn => simp only [List.replicate_succ, List.foldl_cons, hstep0, ihn]
        refine ⟨List.replicate (k + 1) 0, List.length_replicate,
          fun c hc ↦ by rw [(List.mem_replicate.1 hc).2]; decide, ?_⟩
        rw [hnoop (k + 1)]
        exact ⟨by omega, by omega, hno⟩
      · -- Active conflict at `vi = bad.headD 0` with two distinct uncovered colors `ci₁ ≠ ci₂`.
        let bad := globalConflictVerts H st.1 st.2
        have hbad_ne : bad ≠ [] := fun h ↦ hno (by simp [bad, h])
        let vi := bad.headD 0
        have hvi_bad : vi ∈ bad := by
          cases h : bad with
          | nil => exact (hbad_ne h).elim
          | cons a tl => simp [vi, h]
        obtain ⟨hvi_r, h2u⟩ := List.mem_filter.1 hvi_bad
        rw [List.mem_range] at hvi_r
        rw [decide_eq_true_eq] at h2u
        have hvV : V[vi]'hvi_r ∈ H.vertices := mem_distinctVerts.1 (List.getElem_mem hvi_r)
        have hVget : V.getD vi 0 = V[vi]'hvi_r := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi_r, Option.getD_some]
        let ucs := uncovColorIdxs H st.1 st.2 vi
        have hnodup_u : ucs.Nodup := nodup_map_snd_filter_zipIdx C _
        have hlen_u : 2 ≤ ucs.length := h2u
        have h0lt : 0 < ucs.length := by omega
        have h1lt : 1 < ucs.length := by omega
        let ci₁ := ucs.getD 0 0
        let ci₂ := ucs.getD 1 0
        have hci₁_eq : ci₁ = ucs[0]'h0lt := by
          dsimp only [ci₁]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0lt, Option.getD_some]
        have hci₂_eq : ci₂ = ucs[1]'h1lt := by
          dsimp only [ci₂]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1lt, Option.getD_some]
        have hne_ci : ci₁ ≠ ci₂ := by
          rw [hci₁_eq, hci₂_eq]
          intro heq
          have := (List.Nodup.getElem_inj_iff hnodup_u).1 heq
          omega
        obtain ⟨hci₁_lt, hfalse_e1, hmem_c1⟩ :=
          mem_uncovColorIdxs_iff.1 (hci₁_eq ▸ List.getElem_mem h0lt)
        obtain ⟨hci₂_lt, hfalse_e2, hmem_c2⟩ :=
          mem_uncovColorIdxs_iff.1 (hci₂_eq ▸ List.getElem_mem h1lt)
        have hCget1 : C.getD ci₁ 0 = C[ci₁]'hci₁_lt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci₁_lt, Option.getD_some]
        have hCget2 : C.getD ci₂ 0 = C[ci₂]'hci₂_lt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci₂_lt, Option.getD_some]
        rw [hVget] at hmem_c1 hmem_c2
        obtain ⟨he₁_lt, he₁_false, he₁_inc, he₁_col⟩ := firstEdgeOfColor_spec hvV hmem_c1
        obtain ⟨he₂_lt, he₂_false, he₂_inc, he₂_col⟩ := firstEdgeOfColor_spec hvV hmem_c2
        have hbne : (bad.length == 0) = false := beq_false_of_ne hno
        -- Helper to finish once we pick a valid choice `ch ≤ 3` whose next state `st'` advances.
        have hstep_ok : ∀ (ch : ℕ), ch ≤ 3 →
            maskToEdgeSet H (globalStep H st ch).1 ⊆ X →
            extraSet (globalStep H st ch).2 ⊆ targetExtra →
            (globalStep H st ch).1.count true + (globalStep H st ch).2.count true =
              st.1.count true + st.2.count true + 1 →
            ∃ cs : List ℕ, cs.length = k + 1 ∧ (∀ c ∈ cs, c ≤ 3) ∧
              let st' := cs.foldl (globalStep H) st
              st'.1.count true ≤ t ∧ st'.2.count true ≤ b ∧
                (globalConflictVerts H st'.1 st'.2).length = 0 := by
          intro ch hch hsubX' hsubE' hinc
          have hlens := length_globalStep H st ch
          obtain ⟨rest, hrest_len, hrest_le, hrest_res⟩ := ih (globalStep H st ch)
            (hlens.1.trans hlen1) (hlens.2.trans hlen2) hsubX' hsubE' (by omega)
          refine ⟨ch :: rest, by simp [hrest_len], ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.1 hc with rfl | hr
            · exact hch
            · exact hrest_le c hr
          · simpa [List.foldl_cons] using hrest_res
        -- Case split on `e₁ ∈ X`, `e₂ ∈ X`, or neither (forcing a `targetExtra` move).
        by_cases he1X : (⟨firstEdgeOfColor H st.1 (V[vi]'hvi_r) (C[ci₁]'hci₁_lt), he₁_lt⟩ :
            Fin H.edges.length) ∈ X
        · have hst0 : globalStep H st 0 =
              (setBit st.1 (firstEdgeOfColor H st.1 (V[vi]'hvi_r) (C[ci₁]'hci₁_lt)), st.2) := by
            unfold globalStep; dsimp only
            simp only [show globalConflictVerts H st.1 st.2 = bad from rfl, hbne,
              Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
              show bad.headD 0 = vi from rfl, show distinctVerts H = V from rfl,
              show distinctColors H = C from rfl, hVget,
              show uncovColorIdxs H st.1 st.2 vi = ucs from rfl,
              show ucs.getD 0 0 = ci₁ from rfl, hCget1]
          refine hstep_ok 0 (by decide) ?_ (by rw [hst0]; exact hsubE) ?_
          · rw [hst0]
            intro e he
            rw [mem_maskToEdgeSet_iff, getD_setBit] at he
            split_ifs at he with hm
            · exact (Fin.ext hm.1 : e = ⟨_, he₁_lt⟩) ▸ he1X
            · exact hsubX (mem_maskToEdgeSet_iff.2 he)
          · rw [hst0, count_setBit_of_false st.1 (hlen1 ▸ he₁_lt) he₁_false]
            dsimp only; omega
        · by_cases he2X : (⟨firstEdgeOfColor H st.1 (V[vi]'hvi_r) (C[ci₂]'hci₂_lt), he₂_lt⟩ :
              Fin H.edges.length) ∈ X
          · have hst1 : globalStep H st 1 =
                (setBit st.1 (firstEdgeOfColor H st.1 (V[vi]'hvi_r) (C[ci₂]'hci₂_lt)), st.2) := by
              unfold globalStep; dsimp only
              simp only [show globalConflictVerts H st.1 st.2 = bad from rfl, hbne,
                Bool.false_eq_true, ↓reduceIte, show (1 == 0) = false from rfl, beq_self_eq_true,
                show bad.headD 0 = vi from rfl, show distinctVerts H = V from rfl,
                show distinctColors H = C from rfl, hVget,
                show uncovColorIdxs H st.1 st.2 vi = ucs from rfl,
                show ucs.getD 1 0 = ci₂ from rfl, hCget2]
            refine hstep_ok 1 (by decide) ?_ (by rw [hst1]; exact hsubE) ?_
            · rw [hst1]
              intro e he
              rw [mem_maskToEdgeSet_iff, getD_setBit] at he
              split_ifs at he with hm
              · exact (Fin.ext hm.1 : e = ⟨_, he₂_lt⟩) ▸ he2X
              · exact hsubX (mem_maskToEdgeSet_iff.2 he)
            · rw [hst1, count_setBit_of_false st.1 (hlen1 ▸ he₂_lt) he₂_false]
              dsimp only; omega
          · -- Neither `e₁` nor `e₂` is in `X`, so both colors remain incident in `H \ X`.
            have hc1_X : C[ci₁]'hci₁_lt ∈ (H.toEdgeColoredHypergraph.deleteEdges X).incColors
                (V[vi]'hvi_r) := by
              rw [EdgeColoredHypergraph.mem_incColors_iff]
              let e : Fin H.edges.length := ⟨_, he₁_lt⟩
              have he_mem : e ∈ H.toEdgeColoredHypergraph.edges := by
                rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _
              have he_del : e ∈ (H.toEdgeColoredHypergraph.deleteEdges X).edges :=
                (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2 ⟨he_mem, he1X⟩
              refine ⟨e, he_del, ?_, ?_⟩
              · rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ he_del,
                  EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
                exact ⟨he₁_inc, hvV⟩
              · rw [EdgeColoredHypergraph.deleteEdges_color,
                  EncodedHypergraph.toEdgeColoredHypergraph_color]
                exact he₁_col
            have hc2_X : C[ci₂]'hci₂_lt ∈ (H.toEdgeColoredHypergraph.deleteEdges X).incColors
                (V[vi]'hvi_r) := by
              rw [EdgeColoredHypergraph.mem_incColors_iff]
              let e : Fin H.edges.length := ⟨_, he₂_lt⟩
              have he_mem : e ∈ H.toEdgeColoredHypergraph.edges := by
                rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.mem_univ _
              have he_del : e ∈ (H.toEdgeColoredHypergraph.deleteEdges X).edges :=
                (EdgeColoredHypergraph.mem_deleteEdges_edges_iff _ _).2 ⟨he_mem, he2X⟩
              refine ⟨e, he_del, ?_, ?_⟩
              · rw [EdgeColoredHypergraph.deleteEdges_inc_of_mem _ _ he_del,
                  EncodedHypergraph.mem_toEdgeColoredHypergraph_inc]
                exact ⟨he₂_inc, hvV⟩
              · rw [EdgeColoredHypergraph.deleteEdges_color,
                  EncodedHypergraph.toEdgeColoredHypergraph_color]
                exact he₂_col
            have hCne : C[ci₁]'hci₁_lt ≠ C[ci₂]'hci₂_lt := fun h ↦
              hne_ci ((List.Nodup.getElem_inj_iff (nodup_distinctColors H)).1 h)
            have hidx_inj : ∀ p : Fin V.length × Fin C.length,
                ∀ (ci : ℕ) (hci : ci < C.length),
                p.1.1 * C.length + p.2.1 = vi * C.length + ci →
                p = (⟨vi, hvi_r⟩, ⟨ci, hci⟩) := by
              intro p ci hci heq
              have hCpos : 0 < C.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hci
              have h1 : p.1.1 = vi := by
                have hdiv := congrArg (· / C.length) heq
                rwa [Nat.mul_comm p.1.1 C.length, Nat.mul_comm vi C.length,
                  Nat.mul_add_div hCpos, Nat.mul_add_div hCpos,
                  Nat.div_eq_of_lt p.2.isLt, Nat.div_eq_of_lt hci, Nat.add_zero, Nat.add_zero]
                  at hdiv
              have h2 : p.2.1 = ci := by rw [h1] at heq; omega
              exact Prod.ext (Fin.ext h1) (Fin.ext h2)
            by_cases hnf1 : some (C[ci₁]'hci₁_lt) ≠ freeColor ⟨vi, hvi_r⟩
            · have hp1_mem : (⟨vi, hvi_r⟩, ⟨ci₁, hci₁_lt⟩) ∈ targetExtra :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hc1_X, hnf1⟩
              have hpos_idx : vi * C.length + ci₁ < st.2.length := by
                rw [hlen2]
                calc vi * C.length + ci₁ < vi * C.length + C.length := Nat.add_lt_add_left hci₁_lt _
                  _ = (vi + 1) * C.length := by ring
                  _ ≤ V.length * C.length := Nat.mul_le_mul_right _ hvi_r
              have hst2 : globalStep H st 2 = (st.1, setBit st.2 (vi * C.length + ci₁)) := by
                unfold globalStep; dsimp only
                simp only [show globalConflictVerts H st.1 st.2 = bad from rfl, hbne,
                  Bool.false_eq_true, ↓reduceIte, show (2 == 0) = false from rfl,
                  show (2 == 1) = false from rfl, beq_self_eq_true]
                rfl
              refine hstep_ok 2 (by decide) (by rw [hst2]; exact hsubX) ?_ ?_
              · rw [hst2]
                intro p hp
                simp only [extraSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  getD_setBit] at hp
                split_ifs at hp with hm
                · exact (hidx_inj p ci₁ hci₁_lt hm.1) ▸ hp1_mem
                · exact hsubE (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
              · rw [hst2, count_setBit_of_false st.2 hpos_idx hfalse_e1]
                dsimp only; omega
            · have hnf2 : some (C[ci₂]'hci₂_lt) ≠ freeColor ⟨vi, hvi_r⟩ := by
                intro heq2
                push Not at hnf1
                exact hCne (Option.some.inj (hnf1.trans heq2.symm))
              have hp2_mem : (⟨vi, hvi_r⟩, ⟨ci₂, hci₂_lt⟩) ∈ targetExtra :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hc2_X, hnf2⟩
              have hpos_idx : vi * C.length + ci₂ < st.2.length := by
                rw [hlen2]
                calc vi * C.length + ci₂ < vi * C.length + C.length := Nat.add_lt_add_left hci₂_lt _
                  _ = (vi + 1) * C.length := by ring
                  _ ≤ V.length * C.length := Nat.mul_le_mul_right _ hvi_r
              have hst3 : globalStep H st 3 = (st.1, setBit st.2 (vi * C.length + ci₂)) := by
                unfold globalStep; dsimp only
                simp only [show globalConflictVerts H st.1 st.2 = bad from rfl, hbne,
                  Bool.false_eq_true, ↓reduceIte, show (3 == 0) = false from rfl,
                  show (3 == 1) = false from rfl, show (3 == 2) = false from rfl]
                rfl
              refine hstep_ok 3 (by decide) (by rw [hst3]; exact hsubX) ?_ ?_
              · rw [hst3]
                intro p hp
                simp only [extraSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  getD_setBit] at hp
                split_ifs at hp with hm
                · exact (hidx_inj p ci₂ hci₂_lt hm.1) ▸ hp2_mem
                · exact hsubE (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
              · rw [hst3, count_setBit_of_false st.2 hpos_idx hfalse_e2]
                dsimp only; omega
  exact hmain (t + b)
    (List.replicate H.edges.length false, List.replicate (V.length * C.length) false)
    List.length_replicate List.length_replicate
    (by
      intro e he
      rw [mem_maskToEdgeSet_iff, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp), List.getElem_replicate] at he
      simp at he)
    (by
      intro p hp
      simp only [extraSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hlt : p.1.1 * C.length + p.2.1 < V.length * C.length :=
        calc p.1.1 * C.length + p.2.1
            < p.1.1 * C.length + C.length := Nat.add_lt_add_left p.2.isLt _
          _ = (p.1.1 + 1) * C.length := by ring
          _ ≤ V.length * C.length := Nat.mul_le_mul_right _ p.1.isLt
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hlt),
        List.getElem_replicate] at hp
      simp at hp)
    (by
      dsimp only
      rw [List.count_replicate, List.count_replicate]
      simp; omega)

private theorem computableInPolyTime_uncovColorIdxs :
    ComputableInPolyTime
      (fun q : (EncodedHypergraph × (List Bool × List Bool)) × ℕ ↦
        uncovColorIdxs q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encEncodedHypergraph (encPair encBits encBits)) encUnary)
      (encList encUnary) := by
  unfold uncovColorIdxs
  let encSt := encPair encBits encBits
  let encHSt := encPair encEncodedHypergraph encSt
  let encQ := encPair encHSt encUnary
  let encCN := encPair encNat encUnary
  let encQCN := encPair encQ encCN
  have hH : ComputableInPolyTime
      (fun q : (EncodedHypergraph × (List Bool × List Bool)) × ℕ ↦ q.1.1)
      encQ encEncodedHypergraph :=
    (ComputableInPolyTime.fst encEncodedHypergraph encSt).comp
      (ComputableInPolyTime.fst encHSt encUnary)
  have hdelE : ComputableInPolyTime
      (fun q : (EncodedHypergraph × (List Bool × List Bool)) × ℕ ↦ q.1.2.1) encQ encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd encEncodedHypergraph encSt).comp
        (ComputableInPolyTime.fst encHSt encUnary))
  have hextra : ComputableInPolyTime
      (fun q : (EncodedHypergraph × (List Bool × List Bool)) × ℕ ↦ q.1.2.2) encQ encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd encEncodedHypergraph encSt).comp
        (ComputableInPolyTime.fst encHSt encUnary))
  have hvi := ComputableInPolyTime.snd encHSt encUnary
  have hV := computableInPolyTime_distinctVerts.comp hH
  have hC := computableInPolyTime_distinctColors.comp hH
  have hCzip := (ComputableInPolyTime.zipIdx encNat).comp hC
  have hClen := (ComputableInPolyTime.length_list encNat).comp hC
  have hv := ComputableInPolyTime.listGetDWithInput hV hvi 0
  have hact := computableInPolyTime_activeIncColors.comp ((hH.prod hdelE).prod hv)
  have hidx : ComputableInPolyTime
      (fun p : ((EncodedHypergraph × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ) ↦
        p.1.2 * (distinctColors p.1.1.1).length + p.2.2)
      encQCN encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (hvi.comp (ComputableInPolyTime.fst encQ encCN))
        (hClen.comp (ComputableInPolyTime.fst encQ encCN)))
      ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd encQ encCN))
  have hnot := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput
      (hextra.comp (ComputableInPolyTime.fst encQ encCN)) hidx false)
  have hmem := ComputableInPolyTime.decide_mem
    (hact.comp (ComputableInPolyTime.fst encQ encCN))
    ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd encQ encCN))
  have hflt := ComputableInPolyTime.filterWithInput
    (test := fun (q : (EncodedHypergraph × (List Bool × List Bool)) × ℕ) (p : ℕ × ℕ) ↦
      !(q.1.2.2.getD (q.2 * (distinctColors q.1.1).length + p.2) false) &&
        decide (p.1 ∈ activeIncColors q.1.1 q.1.2.1 ((distinctVerts q.1.1).getD q.2 0)))
    hCzip (ComputableInPolyTime.bool_and' hnot hmem)
  exact ComputableInPolyTime.mapWithInput
    (f := fun (_ : (EncodedHypergraph × (List Bool × List Bool)) × ℕ) (p : ℕ × ℕ) ↦ p.2)
    hflt ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd encQ encCN))

private theorem computableInPolyTime_globalConflictVerts :
    ComputableInPolyTime
      (fun p : EncodedHypergraph × (List Bool × List Bool) ↦
        globalConflictVerts p.1 p.2.1 p.2.2)
      (encPair encEncodedHypergraph (encPair encBits encBits)) (encList encUnary) := by
  unfold globalConflictVerts
  let encSt := encPair encBits encBits
  let encHSt := encPair encEncodedHypergraph encSt
  have hH := ComputableInPolyTime.fst encEncodedHypergraph encSt
  have hrng := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encNat).comp (computableInPolyTime_distinctVerts.comp hH))
  have hlen := (ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_uncovColorIdxs
  have htest := ComputableInPolyTime.unary_le' (.const 2) hlen
  exact ComputableInPolyTime.filterWithInput
    (test := fun (p : EncodedHypergraph × (List Bool × List Bool)) (vi : ℕ) ↦
      decide (2 ≤ (uncovColorIdxs p.1 p.2.1 p.2.2 vi).length))
    hrng htest

private theorem computableInPolyTime_globalStep :
    ComputableInPolyTime
      (fun p : (EncodedHypergraph × (List Bool × List Bool)) × ℕ ↦
        globalStep p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedHypergraph (encPair encBits encBits)) encUnary)
      (encPair encBits encBits) := by
  unfold globalStep
  let encSt := encPair encBits encBits
  let encHSt := encPair encEncodedHypergraph encSt
  let encP := encPair encHSt encUnary
  have hHSt := ComputableInPolyTime.fst encHSt encUnary
  have hH := (ComputableInPolyTime.fst encEncodedHypergraph encSt).comp hHSt
  have hst := (ComputableInPolyTime.snd encEncodedHypergraph encSt).comp hHSt
  have hdelE := (ComputableInPolyTime.fst encBits encBits).comp hst
  have hextra := (ComputableInPolyTime.snd encBits encBits).comp hst
  have hch := ComputableInPolyTime.snd encHSt encUnary
  have hbad := computableInPolyTime_globalConflictVerts.comp hHSt
  have hcond := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encUnary).comp hbad) (.const 0)
  have hvi := (ComputableInPolyTime.headD (encA := encUnary) 0).comp hbad
  have hV := computableInPolyTime_distinctVerts.comp hH
  have hC := computableInPolyTime_distinctColors.comp hH
  have hClen := (ComputableInPolyTime.length_list encNat).comp hC
  have hv := ComputableInPolyTime.listGetDWithInput hV hvi 0
  have hucs := computableInPolyTime_uncovColorIdxs.comp (hHSt.prod hvi)
  have hci₁ := ComputableInPolyTime.listGetDWithInput hucs (.const 0) 0
  have hci₂ := ComputableInPolyTime.listGetDWithInput hucs (.const 1) 0
  have hc₁ := ComputableInPolyTime.listGetDWithInput hC hci₁ 0
  have hc₂ := ComputableInPolyTime.listGetDWithInput hC hci₂ 0
  have he₁ := computableInPolyTime_firstEdgeOfColor.comp (((hH.prod hdelE).prod hv).prod hc₁)
  have he₂ := computableInPolyTime_firstEdgeOfColor.comp (((hH.prod hdelE).prod hv).prod hc₂)
  have hbr0 := (computableInPolyTime_setBit.comp (hdelE.prod he₁)).prod hextra
  have hbr1 := (computableInPolyTime_setBit.comp (hdelE.prod he₂)).prod hextra
  have hidx₁ := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hvi hClen) hci₁
  have hidx₂ := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hvi hClen) hci₂
  have hbr2 := hdelE.prod (computableInPolyTime_setBit.comp (hextra.prod hidx₁))
  have hbr3 := hdelE.prod (computableInPolyTime_setBit.comp (hextra.prod hidx₂))
  exact ComputableInPolyTime.ite' hcond hst
    (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hch (.const 0)) hbr0
      (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hch (.const 1)) hbr1
        (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hch (.const 2)) hbr2 hbr3)))

private theorem computableInPolyTime_globalSearchPadded :
    ComputableInPolyTime (fun p : ECCInstance × ℕ ↦ globalSearchPadded p.1 p.2)
      (encPair encECCInstance encUnary) encBool := by
  let encP := encPair encECCInstance encUnary
  let encQ := encPair encP encUnary
  let encSt := encPair encBits encBits
  have hH := computableInPolyTime_eccInstance_graph
    (ComputableInPolyTime.fst encECCInstance encUnary)
  have ht := computableInPolyTime_eccInstance_t (ComputableInPolyTime.fst encECCInstance encUnary)
  have hb := computableInPolyTime_eccInstance_b (ComputableInPolyTime.fst encECCInstance encUnary)
  have hm := (ComputableInPolyTime.length_list encColoredEdge).comp
    (computableInPolyTime_encodedHypergraph_edges hH)
  have hnV := (ComputableInPolyTime.length_list encNat).comp
    (computableInPolyTime_distinctVerts.comp hH)
  have hcond1 := ComputableInPolyTime.binary_le' (ComputableInPolyTime.unary_to_binary.comp hm) ht
  have hcond2 := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_mul' hnV hm)) hb
  have hH_q := hH.comp (ComputableInPolyTime.fst encP encUnary)
  have ht_q := ht.comp (ComputableInPolyTime.fst encP encUnary)
  have hb_q := hb.comp (ComputableInPolyTime.fst encP encUnary)
  have hm_q := hm.comp (ComputableInPolyTime.fst encP encUnary)
  have hnV_q := hnV.comp (ComputableInPolyTime.fst encP encUnary)
  have hnC_q := (ComputableInPolyTime.length_list encNat).comp
    (computableInPolyTime_distinctColors.comp hH_q)
  have ht'_q := ComputableInPolyTime.binary_min_unary' hm_q ht_q
  have hb'_q := ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.unary_mul' hnV_q hm_q) hb_q
  have hcs := computableInPolyTime_unpackChoices (ComputableInPolyTime.unary_add' ht'_q hb'_q)
    (.const 2) (.const 3) (ComputableInPolyTime.snd encP encUnary)
  have hinit : ComputableInPolyTime
      (fun q : (ECCInstance × ℕ) × ℕ ↦
        (List.replicate q.1.1.graph.edges.length false,
          List.replicate ((distinctVerts q.1.1.graph).length * (distinctColors q.1.1.graph).length)
            false))
      encQ encSt :=
    (ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.replicate hm_q (.const false))).prod
      (ComputableInPolyTime.listToBits.comp
        (ComputableInPolyTime.replicate (ComputableInPolyTime.unary_mul' hnV_q hnC_q)
          (.const false)))
  have hfold : ComputableInPolyTime
      (fun q : (ECCInstance × ℕ) × ℕ ↦
        (unpackChoices
          (min q.1.1.graph.edges.length q.1.1.t +
            min ((distinctVerts q.1.1.graph).length * q.1.1.graph.edges.length) q.1.1.b)
          2 3 q.2).foldl
          (globalStep q.1.1.graph)
          (List.replicate q.1.1.graph.edges.length false,
            List.replicate ((distinctVerts q.1.1.graph).length *
              (distinctColors q.1.1.graph).length) false))
      encQ encSt :=
    ComputableInPolyTime.foldlWith_of_bounded_growth
      (par := fun q : (ECCInstance × ℕ) × ℕ ↦ q.1.1.graph)
      (step := globalStep)
      hH_q hcs hinit computableInPolyTime_globalStep (.const 0)
      fun q st c _ ↦ by
        have hlen := length_globalStep q.1.1.graph st c
        simp only [encSt, length_encPair, encBits_apply, hlen.1, hlen.2, Nat.add_zero, le_refl]
  have hf1 := (ComputableInPolyTime.fst encBits encBits).comp hfold
  have hf2 := (ComputableInPolyTime.snd encBits encBits).comp hfold
  have hok1 := ComputableInPolyTime.unary_le'
    (ComputableInPolyTime.bitsCountWithInput hf1 (.const true)) ht'_q
  have hok2 := ComputableInPolyTime.unary_le'
    (ComputableInPolyTime.bitsCountWithInput hf2 (.const true)) hb'_q
  have hok3 := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encUnary).comp
      (computableInPolyTime_globalConflictVerts.comp (hH_q.prod hfold)))
    (.const 0)
  have hcand : ComputableInPolyTime
      (fun q : (ECCInstance × ℕ) × ℕ ↦
        let st := (unpackChoices
          (min q.1.1.graph.edges.length q.1.1.t +
            min ((distinctVerts q.1.1.graph).length * q.1.1.graph.edges.length) q.1.1.b)
          2 3 q.2).foldl
          (globalStep q.1.1.graph)
          (List.replicate q.1.1.graph.edges.length false,
            List.replicate ((distinctVerts q.1.1.graph).length *
              (distinctColors q.1.1.graph).length) false)
        decide (st.1.count true ≤ min q.1.1.graph.edges.length q.1.1.t) &&
          decide (st.2.count true ≤
            min ((distinctVerts q.1.1.graph).length * q.1.1.graph.edges.length) q.1.1.b) &&
          ((globalConflictVerts q.1.1.graph st.1 st.2).length == 0))
      encQ encBool :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hok1 hok2) hok3
  have hany := ComputableInPolyTime.anyWithInput
    (test := fun (p : ECCInstance × ℕ) (r : ℕ) ↦
      let st := (unpackChoices
        (min p.1.graph.edges.length p.1.t +
          min ((distinctVerts p.1.graph).length * p.1.graph.edges.length) p.1.b)
        2 3 r).foldl
        (globalStep p.1.graph)
        (List.replicate p.1.graph.edges.length false,
          List.replicate ((distinctVerts p.1.graph).length *
            (distinctColors p.1.graph).length) false)
      decide (st.1.count true ≤ min p.1.graph.edges.length p.1.t) &&
        decide (st.2.count true ≤
          min ((distinctVerts p.1.graph).length * p.1.graph.edges.length) p.1.b) &&
        ((globalConflictVerts p.1.graph st.1 st.2).length == 0))
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encECCInstance encUnary)) hcand
  unfold globalSearchPadded
  exact ComputableInPolyTime.ite' hcond1 (.const true)
    (ComputableInPolyTime.ite' hcond2 (.const true) hany)

/-- **Theorem 5.5 (`thm:goecc-fpt`)**: `GlobalECC` is fixed-parameter tractable (`FPT`) with
respect to `t + b`. -/
theorem GlobalECC_mem_FPT : GlobalECC ∈ FPT encECCInstance (fun x ↦ x.t + x.b) := by
  have hν : ComputableInPolyTime globalPadExp encECCInstance encUnary := by
    unfold globalPadExp
    have hH := computableInPolyTime_eccInstance_graph ComputableInPolyTime.id'
    have hm := (ComputableInPolyTime.length_list encColoredEdge).comp
      (computableInPolyTime_encodedHypergraph_edges hH)
    have hnV := (ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_distinctVerts.comp hH)
    have ht := computableInPolyTime_eccInstance_t ComputableInPolyTime.id'
    have hb := computableInPolyTime_eccInstance_b ComputableInPolyTime.id'
    exact ComputableInPolyTime.unary_mul' (.const 2)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.binary_min_unary' hm ht)
        (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.unary_mul' hnV hm) hb))
  refine mem_FPT_of_pad (F := fun k ↦ 2 * k)
    computableInPolyTime_globalSearchPadded hν (fun x ↦ ?_) (fun x ↦ ?_)
  · unfold globalPadExp
    dsimp only
    have h1 : min x.graph.edges.length x.t ≤ x.t := Nat.min_le_right _ _
    have h2 : min ((distinctVerts x.graph).length * x.graph.edges.length) x.b ≤ x.b :=
      Nat.min_le_right _ _
    omega
  · rw [mem_GlobalECC_iff, EdgeColoredHypergraph.hasGlobalSolution_iff_exists_deleteEdges]
    unfold globalSearchPadded globalPadExp
    dsimp only
    by_cases hmt : x.graph.edges.length ≤ x.t
    · simp only [decide_eq_true hmt, ↓reduceIte, iff_true]
      have hsub : Finset.univ ⊆ x.graph.toEdgeColoredHypergraph.edges := by
        rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]
      exact ⟨Finset.univ, hsub, by simpa using hmt, canSatisfyGlobal_deleteEdges_univ _ _⟩
    · simp only [decide_eq_false hmt, Bool.false_eq_true, ↓reduceIte]
      by_cases hvmb : (distinctVerts x.graph).length * x.graph.edges.length ≤ x.b
      · simp only [decide_eq_true hvmb, ↓reduceIte, iff_true]
        refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
        rw [EdgeColoredHypergraph.canSatisfyGlobal_iff _ _
          (by rw [EdgeColoredHypergraph.deleteEdges_colors]; exact x.graph.colors_nonempty)]
        have hdeg : ∀ v, (x.graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree v ≤
            x.graph.edges.length := fun v ↦ by
          rw [EdgeColoredHypergraph.chromaticDegree_eq_card_incColors]
          have hsub : (x.graph.toEdgeColoredHypergraph.deleteEdges ∅).incColors v ⊆
              Finset.univ.image (x.graph.toEdgeColoredHypergraph.deleteEdges ∅).color := by
            intro c hc
            obtain ⟨e, -, -, rfl⟩ := (EdgeColoredHypergraph.mem_incColors_iff _).1 hc
            exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        calc ∑ v ∈ (x.graph.toEdgeColoredHypergraph.deleteEdges ∅).verts,
              ((x.graph.toEdgeColoredHypergraph.deleteEdges ∅).chromaticDegree v - 1)
            ≤ ∑ _v ∈ (x.graph.toEdgeColoredHypergraph.deleteEdges ∅).verts,
                x.graph.edges.length :=
              Finset.sum_le_sum fun v _ ↦ (Nat.sub_le _ _).trans (hdeg v)
          _ = (distinctVerts x.graph).length * x.graph.edges.length := by
              rw [Finset.sum_const, smul_eq_mul, EdgeColoredHypergraph.deleteEdges_verts,
                ← toFinset_distinctVerts, List.toFinset_card_of_nodup (nodup_distinctVerts _)]
          _ ≤ x.b := hvmb
      · simp only [decide_eq_false hvmb, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
          List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        have ht'_eq : min x.graph.edges.length x.t = x.t := Nat.min_eq_right (by omega)
        have hb'_eq : min ((distinctVerts x.graph).length * x.graph.edges.length) x.b = x.b :=
          Nat.min_eq_right (by omega)
        constructor
        · rintro ⟨X, -, hXt, hsat⟩
          obtain ⟨cs, hcs_len, hcs_le, h1, h2, h3⟩ :=
            exists_globalChoices x.graph x.t x.b X hXt hsat
          obtain ⟨r, hr_lt, hcs_eq⟩ := exists_unpackChoices_eq (by decide : 3 < 2 ^ 2) cs hcs_len
            hcs_le
          refine ⟨r, ?_, ?_⟩
          · rw [ht'_eq, hb'_eq, Nat.mul_comm]
            exact hr_lt
          · rw [ht'_eq, hb'_eq, hcs_eq]
            exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨r, -, ⟨h1, h2⟩, h3⟩
          let cs := unpackChoices
            (min x.graph.edges.length x.t +
              min ((distinctVerts x.graph).length * x.graph.edges.length) x.b) 2 3 r
          let st := cs.foldl (globalStep x.graph)
            (List.replicate x.graph.edges.length false,
              List.replicate ((distinctVerts x.graph).length *
                (distinctColors x.graph).length) false)
          have hlen_st : st.2.length =
              (distinctVerts x.graph).length * (distinctColors x.graph).length := by
            have hinv : ∀ (l : List ℕ) (s : List Bool × List Bool),
                (l.foldl (globalStep x.graph) s).2.length = s.2.length := by
              intro l; induction l with
              | nil => intro s; rfl
              | cons c tl ih =>
                intro s; simp only [List.foldl_cons, ih, (length_globalStep _ _ _).2]
            rw [hinv, List.length_replicate]
          have hsub : maskToEdgeSet x.graph st.1 ⊆ x.graph.toEdgeColoredHypergraph.edges := by
            rw [EncodedHypergraph.toEdgeColoredHypergraph_edges]; exact Finset.subset_univ _
          have h1' : st.1.count true ≤ x.t := by
            change st.1.count true ≤ min x.graph.edges.length x.t at h1; omega
          have h2' : st.2.count true ≤ x.b := by
            change st.2.count true ≤
              min ((distinctVerts x.graph).length * x.graph.edges.length) x.b at h2
            omega
          exact ⟨maskToEdgeSet x.graph st.1, hsub,
            (card_maskToEdgeSet_le_count _ _).trans h1',
            global_sound_of_no_conflict x.graph hlen_st h2' h3⟩

end Theorem55

end Papers.arxiv_2305_17598
