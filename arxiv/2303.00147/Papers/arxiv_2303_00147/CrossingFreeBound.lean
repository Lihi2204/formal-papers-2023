module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PolygonGeometry
public import Papers.arxiv_2303_00147.CrossingFreeDefs
public import Papers.arxiv_2303_00147.CrossingFreeLeftEdge
public import Papers.arxiv_2303_00147.CrossingFreeTriangulation
public import Papers.arxiv_2303_00147.CrossingFreeTiling
public import Papers.arxiv_2303_00147.CrossingFreeEuler
public import Papers.arxiv_2303_00147.CrossingFreeDual

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Upper Bound on Crossing-Free Straight-Line Graphs

Proves the Ajtai–Chvátal–Newborn–Szemerédi / Sharir–Welzl exponential bound on the number of
crossing-free straight-line graphs on any finite planar point set `P`:

* `exists_low_deg_indep_set`: every maximal crossing-free graph on `P ∪ {A, B, C}` contains an
  independent set `I ⊆ P` of size `|I| ≥ |P| / 24` whose vertices all have degree `≤ 11`.
* `card_maxCrossingFreeGraphs_le_pow`: `(maxCrossingFreeGraphs A B C P).card ≤ M ^ P.card`.
* `card_connectedSubsets_deg_le_three`: at most `8 ^ k` connected subsets of size `≤ k` in a
  degree-`≤ 3` graph containing a fixed root.
* `card_crossingFreeGraphs_le_pow`: `∃ C ≥ 1, ∀ P, (crossingFreeGraphs P).card ≤ C ^ P.card`.

## Main results

* `card_connectedSubsets_deg_le_three`
* `exists_low_deg_indep_set`
* `card_maxCrossingFreeGraphs_le_pow`
* `card_crossingFreeGraphs_le_pow`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

section BFSBound

variable {α : Type*} [DecidableEq α]

/-- Single neighbor-slot update during BFS encoding. -/
private def bfsSlotEnc (S : Finset α) (cand : Option α) (q : List α) (vis : Finset α) :
    List α × Finset α × Bool :=
  match cand with
  | none => (q, vis, false)
  | some w =>
      if w ∈ S ∧ w ∉ vis then (q ++ [w], insert w vis, true) else (q, vis, false)

/-- Single neighbor-slot update during BFS decoding. -/
private def bfsSlotDec (cand : Option α) (b : Bool) (q : List α) (vis : Finset α) :
    List α × Finset α :=
  match cand with
  | none => (q, vis)
  | some w => if b then (q ++ [w], insert w vis) else (q, vis)

/-- One BFS step processing up to 3 neighbor slots of `u` during encoding. -/
private def bfsStepEnc (S : Finset α) (nbr : α → Fin 3 → Option α) (u : α)
    (q : List α) (vis : Finset α) : List α × Finset α × (Fin 3 → Bool) :=
  let r0 := bfsSlotEnc S (nbr u 0) q vis
  let r1 := bfsSlotEnc S (nbr u 1) r0.1 r0.2.1
  let r2 := bfsSlotEnc S (nbr u 2) r1.1 r1.2.1
  (r2.1, r2.2.1, fun i ↦ match i with | ⟨0, _⟩ => r0.2.2 | ⟨1, _⟩ => r1.2.2 | ⟨2, _⟩ => r2.2.2)

/-- One BFS step processing up to 3 neighbor slots of `u` during decoding. -/
private def bfsStepDec (nbr : α → Fin 3 → Option α) (u : α) (b : Fin 3 → Bool)
    (q : List α) (vis : Finset α) : List α × Finset α :=
  let r0 := bfsSlotDec (nbr u 0) (b 0) q vis
  let r1 := bfsSlotDec (nbr u 1) (b 1) r0.1 r0.2
  bfsSlotDec (nbr u 2) (b 2) r1.1 r1.2

/-- `k`-step BFS encoder producing a `(Fin 3 → Bool)` code per step together with final state. -/
private def bfsRunEnc (S : Finset α) (nbr : α → Fin 3 → Option α) :
    (k : ℕ) → List α → Finset α → List α × Finset α × (Fin k → Fin 3 → Bool)
  | 0, q, vis => (q, vis, fun i ↦ Fin.elim0 i)
  | k + 1, [], vis =>
      let res := bfsRunEnc S nbr k [] vis
      (res.1, res.2.1, Fin.cons (fun _ ↦ false) res.2.2)
  | k + 1, u :: q, vis =>
      let st := bfsStepEnc S nbr u q vis
      let res := bfsRunEnc S nbr k st.1 st.2.1
      (res.1, res.2.1, Fin.cons st.2.2 res.2.2)

/-- `k`-step BFS decoder replaying the queue from the emitted bits. -/
private def bfsRunDec (nbr : α → Fin 3 → Option α) :
    (k : ℕ) → List α → Finset α → (Fin k → Fin 3 → Bool) → Finset α
  | 0, _, vis, _ => vis
  | k + 1, [], vis, f => bfsRunDec nbr k [] vis (Fin.tail f)
  | k + 1, u :: q, vis, f =>
      let st := bfsStepDec nbr u (f 0) q vis
      bfsRunDec nbr k st.1 st.2 (Fin.tail f)

private theorem bfsSlotDec_bfsSlotEnc (S : Finset α) (cand : Option α) (q : List α)
    (vis : Finset α) :
    let r := bfsSlotEnc S cand q vis
    bfsSlotDec cand r.2.2 q vis = (r.1, r.2.1) := by
  cases cand with
  | none => rfl
  | some w =>
      by_cases h : w ∈ S ∧ w ∉ vis <;> simp [bfsSlotEnc, bfsSlotDec, h]

private theorem bfsStepDec_bfsStepEnc (S : Finset α) (nbr : α → Fin 3 → Option α) (u : α)
    (q : List α) (vis : Finset α) :
    let st := bfsStepEnc S nbr u q vis
    bfsStepDec nbr u st.2.2 q vis = (st.1, st.2.1) := by
  dsimp only [bfsStepEnc, bfsStepDec]
  have h0 := bfsSlotDec_bfsSlotEnc S (nbr u 0) q vis
  dsimp only at h0
  rw [h0]
  have h1 := bfsSlotDec_bfsSlotEnc S (nbr u 1) (bfsSlotEnc S (nbr u 0) q vis).1
    (bfsSlotEnc S (nbr u 0) q vis).2.1
  dsimp only at h1
  rw [h1]
  exact bfsSlotDec_bfsSlotEnc S (nbr u 2) _ _

private theorem bfsRunDec_bfsRunEnc (S : Finset α) (nbr : α → Fin 3 → Option α) :
    ∀ (k : ℕ) (q : List α) (vis : Finset α),
      let res := bfsRunEnc S nbr k q vis
      bfsRunDec nbr k q vis res.2.2 = res.2.1
  | 0, _, _ => rfl
  | k + 1, [], vis => by
      dsimp only [bfsRunEnc, bfsRunDec]
      rw [Fin.tail_cons]
      exact bfsRunDec_bfsRunEnc S nbr k [] vis
  | k + 1, u :: q, vis => by
      dsimp only [bfsRunEnc, bfsRunDec]
      rw [Fin.cons_zero, Fin.tail_cons]
      have hst := bfsStepDec_bfsStepEnc S nbr u q vis
      dsimp only at hst
      rw [hst]
      exact bfsRunDec_bfsRunEnc S nbr k _ _

/-- Helper: invariant properties of a single `bfsSlotEnc` call. -/
private theorem bfsSlotEnc_spec (S : Finset α) (cand : Option α) (q : List α) (vis : Finset α)
    (hq_sub : ∀ x ∈ q, x ∈ vis) (hvis_sub : vis ⊆ S) :
    let r := bfsSlotEnc S cand q vis
    (vis ⊆ r.2.1) ∧ (r.2.1 ⊆ S) ∧ (∀ x ∈ r.1, x ∈ r.2.1) ∧
    (∀ x ∈ q, x ∈ r.1) ∧
    (∀ x ∈ r.2.1, x ∉ r.1 → x ∈ vis ∧ x ∉ q) ∧
    (∀ x ∈ vis, x ∉ q → x ∉ r.1) ∧
    (∀ w, cand = some w → w ∈ S → w ∈ r.2.1) := by
  cases cand with
  | none =>
      refine ⟨Subset.rfl, hvis_sub, hq_sub, fun _ hx ↦ hx, fun _ hx hnq ↦ ⟨hx, hnq⟩,
        fun _ _ hnq ↦ hnq, fun _ h _ ↦ by cases h⟩
  | some w =>
      dsimp only [bfsSlotEnc]
      split_ifs with h
      · refine ⟨Finset.subset_insert w vis, Finset.insert_subset h.1 hvis_sub, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hxq | hxw
          · exact Finset.mem_insert_of_mem (hq_sub x hxq)
          · rw [List.mem_singleton.mp hxw]; exact Finset.mem_insert_self w vis
        · intro x hx; exact List.mem_append_left _ hx
        · intro x hx hnr
          rcases Finset.mem_insert.mp hx with rfl | hxvis
          · exact False.elim (hnr (List.mem_append_right _ (List.mem_singleton_self x)))
          · exact ⟨hxvis, fun hxq ↦ hnr (List.mem_append_left _ hxq)⟩
        · intro x hxvis hnq hxr
          rcases List.mem_append.mp hxr with hxq | hxw
          · exact hnq hxq
          · rw [List.mem_singleton.mp hxw] at hxvis; exact h.2 hxvis
        · intro w' hw' _; cases hw'; exact Finset.mem_insert_self w vis
      · refine ⟨Subset.rfl, hvis_sub, hq_sub, fun _ hx ↦ hx, fun _ hx hnq ↦ ⟨hx, hnq⟩,
          fun _ _ hnq ↦ hnq, fun w' hw' hwS ↦ ?_⟩
        cases hw'
        by_contra hnw; exact h ⟨hwS, hnw⟩

/-- Helper: invariant and processed-set progress for one `bfsStepEnc` call. -/
private theorem bfsStepEnc_spec {adj : α → α → Prop} (S : Finset α)
    (nbr : α → Fin 3 → Option α)
    (hnbr : ∀ u ∈ S, ∀ y ∈ S, adj u y → ∃ i : Fin 3, nbr u i = some y)
    {u : α} {q : List α} {vis : Finset α}
    (hq_sub : ∀ x ∈ u :: q, x ∈ vis) (hq_nd : (u :: q).Nodup) (hvis_sub : vis ⊆ S)
    (hclosed : ∀ x ∈ vis, x ∉ u :: q → ∀ y ∈ S, adj x y → y ∈ vis) :
    let st := bfsStepEnc S nbr u q vis
    (st.2.1 ⊆ S) ∧ (∀ x ∈ st.1, x ∈ st.2.1) ∧
    (st.1.Nodup) ∧
    (∀ x ∈ st.2.1, x ∉ st.1 → ∀ y ∈ S, adj x y → y ∈ st.2.1) ∧
    (st.2.1 \ st.1.toFinset = insert u (vis \ (u :: q).toFinset)) := by
  have hu_vis : u ∈ vis := hq_sub u (List.mem_cons_self ..)
  have hu_S : u ∈ S := hvis_sub hu_vis
  have hu_nq : u ∉ q := (List.nodup_cons.mp hq_nd).1
  have hq_nd' : q.Nodup := (List.nodup_cons.mp hq_nd).2
  have hq_sub' : ∀ x ∈ q, x ∈ vis := fun x hx ↦ hq_sub x (List.mem_cons_of_mem u hx)
  have hslot_nd : ∀ (cand : Option α) (q₀ : List α) (v₀ : Finset α),
      q₀.Nodup → (∀ x ∈ q₀, x ∈ v₀) → (bfsSlotEnc S cand q₀ v₀).1.Nodup := by
    intro cand q₀ v₀ hnd hsub
    cases cand with
    | none => exact hnd
    | some w =>
        dsimp only [bfsSlotEnc]
        split_ifs with hw
        · rw [List.nodup_append]
          exact ⟨hnd, List.nodup_singleton w, fun a ha b hb heq ↦ by
            rw [List.mem_singleton.mp hb] at heq; subst heq; exact hw.2 (hsub a ha)⟩
        · exact hnd
  let r0 := bfsSlotEnc S (nbr u 0) q vis
  let r1 := bfsSlotEnc S (nbr u 1) r0.1 r0.2.1
  let r2 := bfsSlotEnc S (nbr u 2) r1.1 r1.2.1
  have s0 := bfsSlotEnc_spec S (nbr u 0) q vis hq_sub' hvis_sub
  have s1 := bfsSlotEnc_spec S (nbr u 1) r0.1 r0.2.1 s0.2.2.1 s0.2.1
  have s2 := bfsSlotEnc_spec S (nbr u 2) r1.1 r1.2.1 s1.2.2.1 s1.2.1
  have hnd0 : r0.1.Nodup := hslot_nd _ q vis hq_nd' hq_sub'
  have hnd1 : r1.1.Nodup := hslot_nd _ r0.1 r0.2.1 hnd0 s0.2.2.1
  have hnd2 : r2.1.Nodup := hslot_nd _ r1.1 r1.2.1 hnd1 s1.2.2.1
  have hvis_sub2 : vis ⊆ r2.2.1 := s0.1.trans (s1.1.trans s2.1)
  have hproc_back : ∀ x ∈ r2.2.1, x ∉ r2.1 → x ∈ vis ∧ x ∉ q := by
    intro x hx hnr2
    obtain ⟨hx1, hnr1⟩ := s2.2.2.2.2.1 x hx hnr2
    obtain ⟨hx0, hnr0⟩ := s1.2.2.2.2.1 x hx1 hnr1
    exact s0.2.2.2.2.1 x hx0 hnr0
  have hproc_fwd : ∀ x ∈ vis, x ∉ q → x ∉ r2.1 := by
    intro x hx hnq
    have h0 := s0.2.2.2.2.2.1 x hx hnq
    have h1 := s1.2.2.2.2.2.1 x (s0.1 hx) h0
    exact s2.2.2.2.2.2.1 x (s1.1 (s0.1 hx)) h1
  refine ⟨s2.2.1, s2.2.2.1, hnd2, ?_, ?_⟩
  · intro x hx hnr2 y hyS hxy
    obtain ⟨hxvis, hxq⟩ := hproc_back x hx hnr2
    by_cases hxu : x = u
    · subst hxu
      obtain ⟨i, hi⟩ := hnbr x hu_S y hyS hxy
      match i with
      | ⟨0, _⟩ => exact s2.1 (s1.1 (s0.2.2.2.2.2.2 y hi hyS))
      | ⟨1, _⟩ => exact s2.1 (s1.2.2.2.2.2.2 y hi hyS)
      | ⟨2, _⟩ => exact s2.2.2.2.2.2.2 y hi hyS
    · have hxn : x ∉ u :: q := by simp [hxu, hxq]
      exact hvis_sub2 (hclosed x hxvis hxn y hyS hxy)
  · ext x
    simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert, List.mem_cons, not_or]
    constructor
    · rintro ⟨hx2, hnr2⟩
      obtain ⟨hxvis, hxq⟩ := hproc_back x hx2 hnr2
      by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr ⟨hxvis, hxu, hxq⟩
    · rintro (rfl | ⟨hxvis, _, hxq⟩)
      · exact ⟨hvis_sub2 hu_vis, hproc_fwd x hu_vis hu_nq⟩
      · exact ⟨hvis_sub2 hxvis, hproc_fwd x hxvis hxq⟩

/-- Helper: after `k` steps with `S.card ≤ k`, `bfsRunEnc` recovers `S` whenever `S` is
connected from `t₀`. -/
private theorem bfsRunEnc_eq_of_connected {adj : α → α → Prop} {S : Finset α} {t₀ : α}
    (nbr : α → Fin 3 → Option α)
    (hnbr : ∀ u ∈ S, ∀ y ∈ S, adj u y → ∃ i : Fin 3, nbr u i = some y)
    (hconn : IsDualConnected adj t₀ S) {k : ℕ} (hk : S.card ≤ k) :
    (bfsRunEnc S nbr k [t₀] {t₀}).2.1 = S := by
  have hgen : ∀ (m : ℕ) (q : List α) (vis : Finset α),
      vis ⊆ S → (∀ x ∈ q, x ∈ vis) → q.Nodup →
      (∀ x ∈ vis, x ∉ q → ∀ y ∈ S, adj x y → y ∈ vis) →
      S.card ≤ (vis \ q.toFinset).card + m →
      t₀ ∈ vis →
      (bfsRunEnc S nbr m q vis).2.1 = S := by
    intro m
    induction m with
    | zero =>
        intro q vis hvis_sub _ _ _ hcard _
        have hsub : vis \ q.toFinset ⊆ S := Finset.sdiff_subset.trans hvis_sub
        have heq : vis \ q.toFinset = S :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        exact Finset.Subset.antisymm hvis_sub (heq ▸ Finset.sdiff_subset)
    | succ m ih =>
        intro q vis hvis_sub hq_sub hq_nd hclosed hcard ht₀
        cases q with
        | nil =>
            have hvis_eq : vis = S := by
              refine Finset.Subset.antisymm hvis_sub fun y hyS ↦ ?_
              have hgen_reach : ∀ z, Relation.ReflTransGen
                  (fun x y ↦ x ∈ S ∧ y ∈ S ∧ adj x y) t₀ z → z ∈ vis := by
                intro z hz
                induction hz with
                | refl => exact ht₀
                | @tail b c _ hbc ihb => exact hclosed b ihb (by simp) c hbc.2.1 hbc.2.2
              exact hgen_reach y ((isDualConnected_iff.mp hconn).2 y hyS)
            have hstay : ∀ (n : ℕ), (bfsRunEnc S nbr n [] vis).2.1 = vis := by
              intro n; induction n with
              | zero => rfl
              | succ n ihn => exact ihn
            rw [show (bfsRunEnc S nbr (m + 1) [] vis).2.1 = (bfsRunEnc S nbr m [] vis).2.1 from
              rfl, hstay m, hvis_eq]
        | cons u q' =>
            have hsp := bfsStepEnc_spec S nbr hnbr hq_sub hq_nd hvis_sub hclosed
            dsimp only [bfsRunEnc]
            have hu_not_proc : u ∉ vis \ (u :: q').toFinset := by simp
            have hproc_card :
                ((bfsStepEnc S nbr u q' vis).2.1 \ (bfsStepEnc S nbr u q' vis).1.toFinset).card =
                (vis \ (u :: q').toFinset).card + 1 := by
              rw [hsp.2.2.2.2, Finset.card_insert_of_notMem hu_not_proc]
            have ht₀' : t₀ ∈ (bfsStepEnc S nbr u q' vis).2.1 := by
              have hsub_vis : vis ⊆ (bfsStepEnc S nbr u q' vis).2.1 := by
                intro x hx
                by_cases hxq : x ∈ u :: q'
                · rcases List.mem_cons.mp hxq with rfl | hx'
                  · have : x ∈ (bfsStepEnc S nbr x q' vis).2.1 \
                        (bfsStepEnc S nbr x q' vis).1.toFinset := by
                      rw [hsp.2.2.2.2]; exact Finset.mem_insert_self _ _
                    exact (Finset.mem_sdiff.mp this).1
                  · have s0 := bfsSlotEnc_spec S (nbr u 0) q' vis
                      (fun z hz ↦ hq_sub z (List.mem_cons_of_mem u hz)) hvis_sub
                    have s1 := bfsSlotEnc_spec S (nbr u 1) _ _ s0.2.2.1 s0.2.1
                    have s2 := bfsSlotEnc_spec S (nbr u 2) _ _ s1.2.2.1 s1.2.1
                    exact s2.1 (s1.1 (s0.1 hx))
                · have : x ∈ (bfsStepEnc S nbr u q' vis).2.1 \
                      (bfsStepEnc S nbr u q' vis).1.toFinset := by
                    rw [hsp.2.2.2.2]; exact Finset.mem_insert_of_mem
                      (Finset.mem_sdiff.mpr ⟨hx, by simpa using hxq⟩)
                  exact (Finset.mem_sdiff.mp this).1
              exact hsub_vis ht₀
            exact ih _ _ hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 (by omega) ht₀'
  have ht₀S : t₀ ∈ S := (isDualConnected_iff.mp hconn).1
  exact hgen k [t₀] {t₀} (Finset.singleton_subset_iff.mpr ht₀S)
    (fun x hx ↦ by simpa using hx) (List.nodup_singleton t₀)
    (fun x hx hnx ↦ False.elim (hnx (by simpa using hx)))
    (by simp [hk]) (Finset.mem_singleton_self _)

end BFSBound

/-- **Connected Subsets of Degree-`≤ 3` Graph Bound**: In any finite vertex set `T` with adjacency
`adj` of maximum degree `≤ 3`, the number of `adj`-connected subsets `S ⊆ T` of size `≤ k`
containing a fixed root `t₀ ∈ T` is at most `8 ^ k`. -/
theorem card_connectedSubsets_deg_le_three {α : Type*} {T : Finset α} {adj : α → α → Prop}
    [DecidableRel adj] (hdeg : ∀ t ∈ T, (T.filter (adj t)).card ≤ 3)
    (t₀ : α) (k : ℕ) [DecidablePred (fun S : Finset α ↦ S.card ≤ k ∧ IsDualConnected adj t₀ S)] :
    (T.powerset.filter (fun S ↦ S.card ≤ k ∧ IsDualConnected adj t₀ S)).card ≤ 8 ^ k := by
  classical
  let nbr : α → Fin 3 → Option α := fun u i ↦ (T.filter (adj u)).toList[i.1]?
  have hnbr : ∀ u ∈ T, ∀ y ∈ T, adj u y → ∃ i : Fin 3, nbr u i = some y := by
    intro u hu y hy hadj
    have hy_mem : y ∈ (T.filter (adj u)).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hy, hadj⟩)
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hy_mem
    have hlen : (T.filter (adj u)).toList.length ≤ 3 := by
      rw [Finset.length_toList]; exact hdeg u hu
    refine ⟨⟨idx, by omega⟩, ?_⟩
    dsimp only [nbr]
    rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]
  let enc : Finset α → (Fin k → Fin 3 → Bool) := fun S ↦ (bfsRunEnc S nbr k [t₀] {t₀}).2.2
  have hinj : Set.InjOn enc
      (T.powerset.filter (fun S ↦ S.card ≤ k ∧ IsDualConnected adj t₀ S) : Set (Finset α)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)
    have hsub1 : S₁ ⊆ T := Finset.mem_powerset.mp h1.1
    have hsub2 : S₂ ⊆ T := Finset.mem_powerset.mp h2.1
    have hd1 : bfsRunDec nbr k [t₀] {t₀} (enc S₁) = S₁ := by
      dsimp only [enc]
      rw [bfsRunDec_bfsRunEnc]
      exact bfsRunEnc_eq_of_connected nbr (fun u hu y hy ↦ hnbr u (hsub1 hu) y (hsub1 hy))
        h1.2.2 h1.2.1
    have hd2 : bfsRunDec nbr k [t₀] {t₀} (enc S₂) = S₂ := by
      dsimp only [enc]
      rw [bfsRunDec_bfsRunEnc]
      exact bfsRunEnc_eq_of_connected nbr (fun u hu y hy ↦ hnbr u (hsub2 hu) y (hsub2 hy))
        h2.2.2 h2.2.1
    rw [← hd1, ← hd2, heq]
  have hle := Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle

/-- Every maximal crossing-free graph `E` on `P ∪ {A, B, C}` admits an independent set `I ⊆ P`
satisfying `P.card ≤ 24 * I.card` and `deg_E(v) ≤ 11` for all `v ∈ I`. -/
theorem exists_low_deg_indep_set {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hABC : 0 < orient2D A B C)
    (hP : ∀ p ∈ P, p ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))))
    (hmax : IsMaxCF A B C P E) :
    ∃ I ⊆ P,
      P.card ≤ 24 * I.card ∧
      (∀ u ∈ I, ∀ w ∈ I, s(u, w) ∉ E) ∧
      (∀ v ∈ I, ((enclosedVerts A B C P).filter (fun u ↦ s(v, u) ∈ E)).card ≤ 11) := by
  classical
  let V := enclosedVerts A B C P
  have hmax' := isMaxCF_iff.mp hmax
  have hcf := isCrossingFreeGraph_iff.mp hmax'.1
  let deg : EuclideanSpace ℝ (Fin 2) → ℕ := fun v ↦ (V.filter (fun u ↦ s(v, u) ∈ E)).card
  -- Handshaking lemma: `∑ v ∈ V, deg v = 2 * E.card`.
  have hdeg_eq : ∀ v ∈ V, deg v = (E.filter (fun e ↦ v ∈ e)).card := by
    intro v hv
    refine Finset.card_bij (fun u _ ↦ s(v, u))
      (fun u hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, Sym2.mem_mk_left v u⟩)
      (fun u₁ _ u₂ _ heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1)
      (fun e he ↦ ?_)
    have hm := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ x y =>
        have hxy := mem_allPairs_iff.mp (hcf.1 hm.1)
        rcases Sym2.mem_iff.mp hm.2 with rfl | rfl
        · exact ⟨y, Finset.mem_filter.mpr ⟨hxy.2.1, hm.1⟩, rfl⟩
        · exact ⟨x, Finset.mem_filter.mpr ⟨hxy.1, Sym2.eq_swap ▸ hm.1⟩, Sym2.eq_swap⟩
  have hedge_card : ∀ e ∈ E, (V.filter (fun v ↦ v ∈ e)).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
        have hxy := mem_allPairs_iff.mp (hcf.1 he)
        have hfilt : V.filter (fun v ↦ v ∈ s(x, y)) = {x, y} := by
          ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> [exact hxy.1; exact hxy.2.1],
            h⟩⟩
        rw [hfilt, Finset.card_pair hxy.2.2]
  have hhandshake : ∑ v ∈ V, deg v = 2 * E.card := by
    have hdbl : ∑ v ∈ V, (E.filter (fun e ↦ v ∈ e)).card =
        ∑ e ∈ E, (V.filter (fun v ↦ v ∈ e)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [Finset.sum_congr rfl hdeg_eq, hdbl, Finset.sum_congr rfl hedge_card, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hAB : A ≠ B := fun h ↦ by rw [h, orient2D_self_left] at hABC; exact lt_irrefl 0 hABC
  have hBC : B ≠ C := fun h ↦ by rw [h, orient2D_self_right] at hABC; exact lt_irrefl 0 hABC
  have hCA : C ≠ A := fun h ↦ by rw [h, orient2D_self_outer] at hABC; exact lt_irrefl 0 hABC
  have hA_notP : A ∉ P := fun h ↦ by
    have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP A h)
    rw [baryWeight_third] at this; exact lt_irrefl 0 this.2.1
  have hB_notP : B ∉ P := fun h ↦ by
    have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP B h)
    rw [baryWeight_second] at this; exact lt_irrefl 0 this.1
  have hC_notP : C ∉ P := fun h ↦ by
    have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP C h)
    rw [baryWeight_third] at this; exact lt_irrefl 0 this.1
  have hdegA : 2 ≤ deg A := by
    have hsub : ({B, C} : Finset _) ⊆ V.filter (fun u ↦ s(A, u) ∈ E) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl)), hmax'.2.1⟩
      · exact Finset.mem_filter.mpr ⟨mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl))),
          by rw [Sym2.eq_swap]; exact hmax'.2.2.2.1⟩
    exact (Finset.card_pair hBC).symm.trans_le (Finset.card_le_card hsub)
  have hdegB : 2 ≤ deg B := by
    have hsub : ({A, C} : Finset _) ⊆ V.filter (fun u ↦ s(B, u) ∈ E) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨mem_enclosedVerts_iff.mpr (Or.inl rfl),
          by rw [Sym2.eq_swap]; exact hmax'.2.1⟩
      · exact Finset.mem_filter.mpr ⟨mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl))),
          hmax'.2.2.1⟩
    exact (Finset.card_pair hCA.symm).symm.trans_le (Finset.card_le_card hsub)
  have hdegC : 2 ≤ deg C := by
    have hsub : ({A, B} : Finset _) ⊆ V.filter (fun u ↦ s(C, u) ∈ E) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨mem_enclosedVerts_iff.mpr (Or.inl rfl), hmax'.2.2.2.1⟩
      · exact Finset.mem_filter.mpr ⟨mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl)),
          by rw [Sym2.eq_swap]; exact hmax'.2.2.1⟩
    exact (Finset.card_pair hAB).symm.trans_le (Finset.card_le_card hsub)
  have hV_eq : V = insert A (insert B (insert C P)) := by
    ext x; simp [V, mem_enclosedVerts_iff]
  have hsum_V : ∑ v ∈ V, deg v = deg A + deg B + deg C + ∑ v ∈ P, deg v := by
    rw [hV_eq, Finset.sum_insert (by simp [hAB, hCA.symm, hA_notP]),
      Finset.sum_insert (by simp [hBC, hB_notP]), Finset.sum_insert hC_notP]
    omega
  have hE_card := card_edges_isMaxCF_eq hABC hP hmax
  have hsum_P : ∑ v ∈ P, deg v ≤ 6 * P.card := by omega
  let Low := P.filter (fun v ↦ deg v ≤ 11)
  have hLow_sub : Low ⊆ P := Finset.filter_subset _ _
  have hHigh_bound : 12 * (P \ Low).card ≤ ∑ v ∈ P, deg v := by
    calc 12 * (P \ Low).card = ∑ _v ∈ P \ Low, 12 := by simp [mul_comm]
      _ ≤ ∑ v ∈ P \ Low, deg v := Finset.sum_le_sum fun v hv ↦ by
          have hm := Finset.mem_sdiff.mp hv
          have hnot : ¬ deg v ≤ 11 := fun h ↦ hm.2 (Finset.mem_filter.mpr ⟨hm.1, h⟩)
          omega
      _ ≤ ∑ v ∈ P, deg v := Finset.sum_le_sum_of_subset Finset.sdiff_subset
  have hP_le_Low : P.card ≤ 2 * Low.card := by
    have hsplit : (P \ Low).card + Low.card = P.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hLow_sub]
      have := Finset.card_le_card hLow_sub; omega
    omega
  -- Greedily extract an independent set `I ⊆ Low` with `Low.card ≤ 12 * I.card`.
  have hgreedy : ∀ (n : ℕ) (R : Finset (EuclideanSpace ℝ (Fin 2))), R.card ≤ n → R ⊆ Low →
      ∃ I ⊆ R, R.card ≤ 12 * I.card ∧ ∀ u ∈ I, ∀ w ∈ I, s(u, w) ∉ E := by
    intro n
    induction n with
    | zero =>
        intro R hR _
        have hR0 : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hR)
        subst hR0
        exact ⟨∅, Subset.rfl, by simp, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | succ n ih =>
        intro R hR hR_sub
        by_cases hRe : R = ∅
        · subst hRe
          exact ⟨∅, Subset.rfl, by simp, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
        · obtain ⟨v, hvR⟩ := Finset.nonempty_iff_ne_empty.mpr hRe
          let R' := (R.erase v).filter (fun u ↦ s(v, u) ∉ E)
          have hR'_sub_R : R' ⊆ R := (Finset.filter_subset _ _).trans (Finset.erase_subset v R)
          have hv_notR' : v ∉ R' := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
          have hR'_lt : R'.card < R.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hR'_sub_R, fun h ↦ hv_notR' (h ▸ hvR)⟩)
          have hdiff_sub : R \ R' ⊆ insert v (V.filter (fun u ↦ s(v, u) ∈ E)) := by
            intro u hu
            obtain ⟨huR, hu_notR'⟩ := Finset.mem_sdiff.mp hu
            by_cases huv : u = v
            · exact Finset.mem_insert.mpr (Or.inl huv)
            · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
                ⟨mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inr (hLow_sub (hR_sub huR))))), ?_⟩))
              by_contra hnotE
              exact hu_notR' (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv, huR⟩, hnotE⟩)
          have hdeg_v : deg v ≤ 11 := (Finset.mem_filter.mp (hR_sub hvR)).2
          have hdiff_card : (R \ R').card ≤ 12 := by
            have h1 := (Finset.card_le_card hdiff_sub).trans (Finset.card_insert_le _ _)
            dsimp only [deg] at hdeg_v; omega
          have hR_le : R.card ≤ R'.card + 12 := by
            have := Finset.card_sdiff_add_card_eq_card hR'_sub_R; omega
          obtain ⟨I', hI'_sub, hI'_card, hI'_indep⟩ :=
            ih R' (by omega) (hR'_sub_R.trans hR_sub)
          have hv_notI' : v ∉ I' := fun h ↦ hv_notR' (hI'_sub h)
          refine ⟨insert v I', Finset.insert_subset hvR (hI'_sub.trans hR'_sub_R), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hv_notI']; omega
          · intro u hu w hw
            rcases Finset.mem_insert.mp hu with rfl | hu' <;>
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact fun h ↦ (mem_allPairs_iff.mp (hcf.1 h)).2.2 rfl
            · exact (Finset.mem_filter.mp (hI'_sub hw')).2
            · rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp (hI'_sub hu')).2
            · exact hI'_indep u hu' w hw'
  obtain ⟨I, hI_sub_Low, hLow_le, hI_indep⟩ := hgreedy Low.card Low le_rfl Subset.rfl
  exact ⟨I, hI_sub_Low.trans hLow_sub, by omega, hI_indep,
    fun v hv ↦ (Finset.mem_filter.mp (hI_sub_Low hv)).2⟩

/-- Deterministic reconstruction of `E` from `(I, E', N)` where `E'` extends `E \ inc(I)` and
`N v` is the set of neighbors of `v ∈ I` in `E`. -/
private noncomputable def reconstructCF
    (I : Finset (EuclideanSpace ℝ (Fin 2)))
    (E' : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))))
    (N : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let okEdge : Sym2 (EuclideanSpace ℝ (Fin 2)) → Prop :=
    Sym2.lift ⟨fun x y ↦
      (∀ v ∈ I, v ∉ openSegment ℝ x y) ∧
      (∀ v ∈ I, ∀ u ∈ N v, SegmentsNoncrossing x y v u),
      fun x y ↦ propext ⟨
        fun ⟨h1, h2⟩ ↦ ⟨fun v hv ↦ openSegment_symm ℝ x y ▸ h1 v hv,
          fun v hv u hu ↦ (h2 v hv u hu).swap_left⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun v hv ↦ openSegment_symm ℝ y x ▸ h1 v hv,
          fun v hv u hu ↦ (h2 v hv u hu).swap_left⟩⟩⟩
  exact E'.filter okEdge ∪ I.biUnion (fun v ↦ (N v).image (fun u ↦ s(v, u)))

/-- Helper: `reconstructCF I E' N = E` whenever `E` is maximal crossing-free on `P ∪ {A, B, C}`,
`I ⊆ P` is independent in `E`, `E'` is crossing-free on `(P \ I) ∪ {A, B, C}` containing
`E \ inc(I)`, and `N v = {u ∈ V' | s(v, u) ∈ E}` for `v ∈ I`. -/
private theorem reconstructCF_eq {A B C : EuclideanSpace ℝ (Fin 2)}
    {P I : Finset (EuclideanSpace ℝ (Fin 2))}
    {E E' : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    {N : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))}
    (hABC : 0 < orient2D A B C)
    (hP : ∀ p ∈ P, p ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))))
    (hmax : IsMaxCF A B C P E)
    (hI_sub : I ⊆ P)
    (hI_indep : ∀ u ∈ I, ∀ w ∈ I, s(u, w) ∉ E)
    (hcf' : IsCrossingFreeGraph (enclosedVerts A B C (P \ I)) E')
    (hE₀_sub : E.filter (fun e ↦ ∀ w ∈ I, w ∉ e) ⊆ E')
    (hN : ∀ v ∈ I, N v = (enclosedVerts A B C (P \ I)).filter (fun u ↦ s(v, u) ∈ E)) :
    reconstructCF I E' N = E := by
  classical
  let V := enclosedVerts A B C P
  let V' := enclosedVerts A B C (P \ I)
  have hmax_spec := isMaxCF_iff.mp hmax
  have hcf := isCrossingFreeGraph_iff.mp hmax_spec.1
  have hcf'_spec := isCrossingFreeGraph_iff.mp hcf'
  have hV'_sub_V : V' ⊆ V := fun x hx ↦ by
    rcases mem_enclosedVerts_iff.mp hx with rfl | rfl | rfl | hp
    · exact mem_enclosedVerts_iff.mpr (Or.inl rfl)
    · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl))
    · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
    · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mp hp).1)))
  have hV_split : ∀ w ∈ V, w ∈ V' ∨ w ∈ I := fun w hw ↦ by
    rcases mem_enclosedVerts_iff.mp hw with rfl | rfl | rfl | hp
    · exact Or.inl (mem_enclosedVerts_iff.mpr (Or.inl rfl))
    · exact Or.inl (mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl)))
    · exact Or.inl (mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
    · by_cases hwI : w ∈ I
      · exact Or.inr hwI
      · exact Or.inl (mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inr
          (Finset.mem_sdiff.mpr ⟨hp, hwI⟩)))))
  have hI_disj_V' : ∀ v ∈ I, v ∉ V' := by
    intro v hvI hvV'
    have hvP : v ∈ P := hI_sub hvI
    rcases mem_enclosedVerts_iff.mp hvV' with rfl | rfl | rfl | hp
    · have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP v hvP)
      rw [baryWeight_third] at this; exact lt_irrefl 0 this.2.1
    · have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP v hvP)
      rw [baryWeight_second] at this; exact lt_irrefl 0 this.1
    · have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP v hvP)
      rw [baryWeight_third] at this; exact lt_irrefl 0 this.1
    · exact (Finset.mem_sdiff.mp hp).2 hvI
  ext e
  induction e using Sym2.ind with
  | _ x y =>
      dsimp only [reconstructCF]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        Sym2.lift_mk]
      constructor
      · rintro (⟨hxyE', hno_I, hnc_star⟩ | ⟨v, hvI, u, huN, heq⟩)
        · have hxy_V' := mem_allPairs_iff.mp (hcf'_spec.1 hxyE')
          refine hmax_spec.2.2.2.2 x y (hV'_sub_V hxy_V'.1) (hV'_sub_V hxy_V'.2.1) hxy_V'.2.2 ?_ ?_
          · refine Set.disjoint_left.mpr fun w hw_open hwV ↦ ?_
            rcases hV_split w (Finset.mem_coe.mp hwV) with hwV' | hwI
            · exact Set.disjoint_left.mp (hcf'_spec.2.1 x y hxyE') hw_open (Finset.mem_coe.mpr hwV')
            · exact hno_I w hwI hw_open
          · intro a b habE hne_e
            by_cases hinc : ∀ w ∈ I, w ∉ s(a, b)
            · have habE' : s(a, b) ∈ E' := hE₀_sub (Finset.mem_filter.mpr ⟨habE, hinc⟩)
              exact hcf'_spec.2.2 x y a b hxyE' habE' hne_e
            · push Not at hinc
              obtain ⟨v, hvI, hv_ab⟩ := hinc
              have hab_V := mem_allPairs_iff.mp (hcf.1 habE)
              rcases Sym2.mem_iff.mp hv_ab with rfl | rfl
              · have hbV' : b ∈ V' := (hV_split b hab_V.2.1).resolve_right
                  fun hbI ↦ hI_indep v hvI b hbI habE
                have hbN : b ∈ N v := by rw [hN v hvI]; exact Finset.mem_filter.mpr ⟨hbV', habE⟩
                exact hnc_star v hvI b hbN
              · have haV' : a ∈ V' := (hV_split a hab_V.1).resolve_right
                  fun haI ↦ hI_indep a haI v hvI habE
                have haN : a ∈ N v := by
                  rw [hN v hvI]; exact Finset.mem_filter.mpr ⟨haV', Sym2.eq_swap ▸ habE⟩
                exact (hnc_star v hvI a haN).swap_right
        · rw [← heq]; rw [hN v hvI] at huN; exact (Finset.mem_filter.mp huN).2
      · intro hxyE
        by_cases hinc : ∀ w ∈ I, w ∉ s(x, y)
        · left
          refine ⟨hE₀_sub (Finset.mem_filter.mpr ⟨hxyE, hinc⟩),
            fun v hvI hv_open ↦ Set.disjoint_left.mp (hcf.2.1 x y hxyE) hv_open
              (Finset.mem_coe.mpr
                (mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inr (hI_sub hvI)))))),
            fun v hvI u huN ↦ ?_⟩
          rw [hN v hvI] at huN
          have hvuE : s(v, u) ∈ E := (Finset.mem_filter.mp huN).2
          have hne : s(x, y) ≠ s(v, u) := fun h ↦ hinc v hvI (h ▸ Sym2.mem_mk_left v u)
          exact hcf.2.2 x y v u hxyE hvuE hne
        · right
          push Not at hinc
          obtain ⟨v, hvI, hv_xy⟩ := hinc
          have hxy_V := mem_allPairs_iff.mp (hcf.1 hxyE)
          rcases Sym2.mem_iff.mp hv_xy with rfl | rfl
          · have hyV' : y ∈ V' := (hV_split y hxy_V.2.1).resolve_right
              fun hyI ↦ hI_indep v hvI y hyI hxyE
            exact ⟨v, hvI, y, by rw [hN v hvI]; exact Finset.mem_filter.mpr ⟨hyV', hxyE⟩, rfl⟩
          · have hxV' : x ∈ V' := (hV_split x hxy_V.1).resolve_right
              fun hxI ↦ hI_indep x hxI v hvI hxyE
            exact ⟨v, hvI, x, by
              rw [hN v hvI]; exact Finset.mem_filter.mpr ⟨hxV', Sym2.eq_swap ▸ hxyE⟩,
              Sym2.eq_swap⟩

/-- Helper: any crossing-free graph `E₀` on `enclosedVerts A B C P` already containing the outer
triangle edges `AB, BC, CA` extends greedily to a maximal crossing-free graph `E'`. -/
private theorem exists_superset_isMaxCF_of_enclosed {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {E₀ : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hcf : IsCrossingFreeGraph (enclosedVerts A B C P) E₀)
    (hAB : s(A, B) ∈ E₀) (hBC : s(B, C) ∈ E₀) (hCA : s(C, A) ∈ E₀) :
    ∃ E', E₀ ⊆ E' ∧ IsMaxCF A B C P E' := by
  classical
  let V := enclosedVerts A B C P
  have hgen : ∀ (k : ℕ) (E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))),
      (allPairs V \ E).card ≤ k → IsCrossingFreeGraph V E →
      s(A, B) ∈ E → s(B, C) ∈ E → s(C, A) ∈ E →
      ∃ E', E ⊆ E' ∧ IsMaxCF A B C P E' := by
    intro k
    induction k with
    | zero =>
        intro E hk hE h1 h2 h3
        refine ⟨E, Subset.rfl, isMaxCF_iff.mpr ⟨hE, h1, h2, h3, fun u v hu hv huv _ _ ↦ ?_⟩⟩
        have hmem : s(u, v) ∈ allPairs V := mem_allPairs_iff.mpr ⟨hu, hv, huv⟩
        by_contra hnot
        have hpos : 0 < (allPairs V \ E).card :=
          Finset.card_pos.mpr ⟨s(u, v), Finset.mem_sdiff.mpr ⟨hmem, hnot⟩⟩
        omega
    | succ k ih =>
        intro E hk hE h1 h2 h3
        by_cases hmax : IsMaxCF A B C P E
        · exact ⟨E, Subset.rfl, hmax⟩
        · rw [isMaxCF_iff] at hmax
          push Not at hmax
          obtain ⟨u, v, hu, hv, huv, hdisj, hnc, hnotE⟩ := hmax hE h1 h2 h3
          let E1 := insert s(u, v) E
          have hE_spec := isCrossingFreeGraph_iff.mp hE
          have hE1_cf : IsCrossingFreeGraph V E1 := by
            rw [isCrossingFreeGraph_iff]
            refine ⟨Finset.insert_subset (mem_allPairs_iff.mpr ⟨hu, hv, huv⟩) hE_spec.1,
              fun x y hxy ↦ ?_, fun x₁ y₁ x₂ y₂ hm1 hm2 hne ↦ ?_⟩
            · rcases Finset.mem_insert.mp hxy with heq | hmem
              · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hdisj
                · exact openSegment_symm ℝ x y ▸ hdisj
              · exact hE_spec.2.1 x y hmem
            · rcases Finset.mem_insert.mp hm1 with h1' | h1' <;>
              rcases Finset.mem_insert.mp hm2 with h2' | h2'
              · exact False.elim (hne (h1'.trans h2'.symm))
              · rcases Sym2.eq_iff.mp h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hnc x₂ y₂ h2' (h1' ▸ hne)
                · exact (hnc x₂ y₂ h2' (h1' ▸ hne)).swap_left
              · rcases Sym2.eq_iff.mp h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (hnc x₁ y₁ h1' (h2' ▸ hne.symm)).symm
                · exact (hnc x₁ y₁ h1' (h2' ▸ hne.symm)).symm.swap_right
              · exact hE_spec.2.2 x₁ y₁ x₂ y₂ h1' h2' hne
          have hsub_sdiff : allPairs V \ E1 ⊂ allPairs V \ E := by
            refine Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert _ _), fun heq ↦ ?_⟩
            have hmem : s(u, v) ∈ allPairs V \ E :=
              Finset.mem_sdiff.mpr ⟨mem_allPairs_iff.mpr ⟨hu, hv, huv⟩, hnotE⟩
            rw [← heq] at hmem
            exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self _ _)
          have hk1 : (allPairs V \ E1).card ≤ k := by
            have := Finset.card_lt_card hsub_sdiff; omega
          obtain ⟨E', hE1_sub, hmax'⟩ := ih E1 hk1 hE1_cf
            (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2)
            (Finset.mem_insert_of_mem h3)
          exact ⟨E', (Finset.subset_insert _ _).trans hE1_sub, hmax'⟩
  exact hgen (allPairs V \ E₀).card E₀ le_rfl hcf hAB hBC hCA

/-- **Exponential Upper Bound for Maximal Crossing-Free Graphs**: For any enclosing triangle
`Δ(A, B, C)` (`0 < orient2D A B C`) and any finite interior point set `P`, the number of maximal
crossing-free straight-line graphs on `P ∪ {A, B, C}` is at most `(2 ^ 24 * 8 ^ 165) ^ P.card`. -/
theorem card_maxCrossingFreeGraphs_le_pow {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : 0 < orient2D A B C) :
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ p ∈ P, p ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))) →
      (maxCrossingFreeGraphs A B C P).card ≤ (2 ^ 24 * 8 ^ 165) ^ P.card := by
  classical
  let M : ℕ := 2 ^ 24 * 8 ^ 165
  have hmain : ∀ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))), P.card = n →
      (∀ p ∈ P, p ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))) →
      (maxCrossingFreeGraphs A B C P).card ≤ M ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro P hPn hP
        by_cases hn0 : n = 0
        · subst hn0
          have hP0 : P = ∅ := Finset.card_eq_zero.mp hPn
          subst hP0
          have hsub : maxCrossingFreeGraphs A B C ∅ ⊆ {{s(A, B), s(B, C), s(C, A)}} := by
            intro E hE
            have hmax := isMaxCF_iff.mp (mem_maxCrossingFreeGraphs_iff.mp hE)
            have hcf := isCrossingFreeGraph_iff.mp hmax.1
            rw [Finset.mem_singleton]
            ext e
            simp only [Finset.mem_insert, Finset.mem_singleton]
            induction e using Sym2.ind with
            | _ x y =>
                constructor
                · intro heE
                  have hxy := mem_allPairs_iff.mp (hcf.1 heE)
                  have hx : x = A ∨ x = B ∨ x = C := by
                    rcases mem_enclosedVerts_iff.mp hxy.1 with rfl | rfl | rfl | hp
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr rfl)
                    · exact False.elim (Finset.notMem_empty _ hp)
                  have hy : y = A ∨ y = B ∨ y = C := by
                    rcases mem_enclosedVerts_iff.mp hxy.2.1 with rfl | rfl | rfl | hp
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr rfl)
                    · exact False.elim (Finset.notMem_empty _ hp)
                  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
                  · exact False.elim (hxy.2.2 rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr Sym2.eq_swap)
                  · exact Or.inl Sym2.eq_swap
                  · exact False.elim (hxy.2.2 rfl)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inr (Or.inl Sym2.eq_swap)
                  · exact False.elim (hxy.2.2 rfl)
                · rintro (h | h | h)
                  · rw [h]; exact hmax.2.1
                  · rw [h]; exact hmax.2.2.1
                  · rw [h]; exact hmax.2.2.2.1
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          let GoodI : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
            P.powerset.filter (fun I ↦ n ≤ 24 * I.card)
          let Bucket : Finset (EuclideanSpace ℝ (Fin 2)) →
              Finset (Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))) := fun I ↦
            (maxCrossingFreeGraphs A B C P).filter (fun E ↦
              (∀ u ∈ I, ∀ w ∈ I, s(u, w) ∉ E) ∧
              (∀ v ∈ I, ((enclosedVerts A B C P).filter (fun u ↦ s(v, u) ∈ E)).card ≤ 11))
          have hcov : maxCrossingFreeGraphs A B C P ⊆ GoodI.biUnion Bucket := by
            intro E hE
            have hmax := mem_maxCrossingFreeGraphs_iff.mp hE
            obtain ⟨I, hI_sub, hI_card, hI_indep, hI_deg⟩ :=
              exists_low_deg_indep_set hABC hP hmax
            refine Finset.mem_biUnion.mpr ⟨I,
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI_sub, hPn ▸ hI_card⟩,
              Finset.mem_filter.mpr ⟨hE, hI_indep, hI_deg⟩⟩
          -- Bound each `Bucket I` for `I ∈ GoodI`.
          have hbucket_bound : ∀ I ∈ GoodI, 2 ^ n * (Bucket I).card ≤ M ^ n := by
            intro I hI
            have hIm := Finset.mem_filter.mp hI
            have hI_sub : I ⊆ P := Finset.mem_powerset.mp hIm.1
            have hI_ge : n ≤ 24 * I.card := hIm.2
            have hI_pos : 0 < I.card := by omega
            have hI_le : I.card ≤ n := hPn ▸ Finset.card_le_card hI_sub
            have hP'_card : (P \ I).card = n - I.card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hI_sub, hPn]
            have hP'_int : ∀ p ∈ P \ I, p ∈ interior (convexHull ℝ ({A, B, C} : Set _)) :=
              fun p hp ↦ hP p (Finset.mem_sdiff.mp hp).1
            have hIH : (maxCrossingFreeGraphs A B C (P \ I)).card ≤ M ^ (n - I.card) :=
              ih (n - I.card) (by omega) (P \ I) hP'_card hP'_int
            -- For each `E' ∈ maxCF(P \ I)` and `v ∈ I`, pick a canonical root triangle `t₀ E' v`.
            have hex_root : ∀ (E' : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))),
                E' ∈ maxCrossingFreeGraphs A B C (P \ I) → ∀ v ∈ I,
                ∃ t₀ ∈ emptyTriangles A B C (P \ I) E',
                  v ∈ convexHull ℝ (t₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
              intro E' hE' v hvI
              have hmax' := mem_maxCrossingFreeGraphs_iff.mp hE'
              have hv_hull : v ∈ convexHull ℝ ({A, B, C} : Set _) :=
                interior_subset (hP v (hI_sub hvI))
              rw [← union_emptyTriangles_eq_convexHull hABC hP'_int hmax'] at hv_hull
              simp only [Set.mem_iUnion] at hv_hull
              obtain ⟨t₀, ht₀, hvt₀⟩ := hv_hull
              exact ⟨t₀, ht₀, hvt₀⟩
            let rootTri : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) →
                EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) := fun E' v ↦
              if h : E' ∈ maxCrossingFreeGraphs A B C (P \ I) ∧ v ∈ I then
                (hex_root E' h.1 v h.2).choose
              else ∅
            let Cands : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) →
                EuclideanSpace ℝ (Fin 2) → Finset (Finset (Finset (EuclideanSpace ℝ (Fin 2)))) :=
              fun E' v ↦ (emptyTriangles A B C (P \ I) E').powerset.filter (fun S ↦
                S.card ≤ 165 ∧ IsDualConnected dualAdj (rootTri E' v) S)
            let TupleSet : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) →
                Finset ((v : {x // x ∈ I}) → Finset (Finset (EuclideanSpace ℝ (Fin 2)))) :=
              fun E' ↦ Fintype.piFinset (fun v : {x // x ∈ I} ↦ Cands E' v.1)
            let BigSet := (maxCrossingFreeGraphs A B C (P \ I)).sigma TupleSet
            -- For each `E ∈ Bucket I`, pick `(E', S_•) ∈ BigSet`.
            have hex_code : ∀ E ∈ Bucket I,
                ∃ p ∈ BigSet, reconstructCF I p.1
                  (fun v ↦ if hv : v ∈ I then (p.2 ⟨v, hv⟩).biUnion id else ∅) = E := by
              intro E hE
              have hEm := Finset.mem_filter.mp hE
              have hmax := mem_maxCrossingFreeGraphs_iff.mp hEm.1
              have hmax_s := isMaxCF_iff.mp hmax
              have hcf := isCrossingFreeGraph_iff.mp hmax_s.1
              let E₀ := E.filter (fun e ↦ ∀ w ∈ I, w ∉ e)
              have hE₀_mem : ∀ e, e ∈ E₀ ↔ e ∈ E ∧ ∀ w ∈ I, w ∉ e :=
                fun e ↦ by simp only [E₀, Finset.mem_filter]
              have hE₀_cf : IsCrossingFreeGraph (enclosedVerts A B C (P \ I)) E₀ := by
                rw [isCrossingFreeGraph_iff]
                refine ⟨fun e he ↦ ?_, fun u w he ↦ ?_, fun u₁ v₁ u₂ v₂ h1 h2 hne ↦
                  hcf.2.2 u₁ v₁ u₂ v₂ ((hE₀_mem _).mp h1).1 ((hE₀_mem _).mp h2).1 hne⟩
                · have hm := (hE₀_mem e).mp he
                  induction e using Sym2.ind with
                  | _ x y =>
                      have hxy := mem_allPairs_iff.mp (hcf.1 hm.1)
                      refine mem_allPairs_iff.mpr ⟨?_, ?_, hxy.2.2⟩
                      · rcases mem_enclosedVerts_iff.mp hxy.1 with rfl | rfl | rfl | hp
                        · exact mem_enclosedVerts_iff.mpr (Or.inl rfl)
                        · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl))
                        · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
                        · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inr
                            (Finset.mem_sdiff.mpr ⟨hp,
                              fun hI ↦ hm.2 x hI (Sym2.mem_mk_left x y)⟩))))
                      · rcases mem_enclosedVerts_iff.mp hxy.2.1 with rfl | rfl | rfl | hp
                        · exact mem_enclosedVerts_iff.mpr (Or.inl rfl)
                        · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl))
                        · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
                        · exact mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inr
                            (Finset.mem_sdiff.mpr ⟨hp,
                              fun hI ↦ hm.2 y hI (Sym2.mem_mk_right x y)⟩))))
                · have hsub_V :
                      (↑(enclosedVerts A B C (P \ I)) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
                      (↑(enclosedVerts A B C P) : Set (EuclideanSpace ℝ (Fin 2))) := by
                    intro x hx
                    rcases mem_enclosedVerts_iff.mp (Finset.mem_coe.mp hx) with
                      rfl | rfl | rfl | hp
                    · exact Finset.mem_coe.mpr (mem_enclosedVerts_iff.mpr (Or.inl rfl))
                    · exact Finset.mem_coe.mpr (mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl)))
                    · exact Finset.mem_coe.mpr (mem_enclosedVerts_iff.mpr
                        (Or.inr (Or.inr (Or.inl rfl))))
                    · exact Finset.mem_coe.mpr (mem_enclosedVerts_iff.mpr
                        (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mp hp).1))))
                  exact (hcf.2.1 u w ((hE₀_mem _).mp he).1).mono_right hsub_V
              have hA_notI : A ∉ I := fun h ↦ by
                have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP A (hI_sub h))
                rw [baryWeight_third] at this; exact lt_irrefl 0 this.2.1
              have hB_notI : B ∉ I := fun h ↦ by
                have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP B (hI_sub h))
                rw [baryWeight_second] at this; exact lt_irrefl 0 this.1
              have hC_notI : C ∉ I := fun h ↦ by
                have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP C (hI_sub h))
                rw [baryWeight_third] at this; exact lt_irrefl 0 this.1
              have hAB₀ : s(A, B) ∈ E₀ := (hE₀_mem _).mpr ⟨hmax_s.2.1, fun w hwI hwe ↦ by
                rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact hA_notI hwI
                · exact hB_notI hwI⟩
              have hBC₀ : s(B, C) ∈ E₀ := (hE₀_mem _).mpr ⟨hmax_s.2.2.1, fun w hwI hwe ↦ by
                rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact hB_notI hwI
                · exact hC_notI hwI⟩
              have hCA₀ : s(C, A) ∈ E₀ := (hE₀_mem _).mpr ⟨hmax_s.2.2.2.1, fun w hwI hwe ↦ by
                rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact hC_notI hwI
                · exact hA_notI hwI⟩
              obtain ⟨E', hE₀_sub_E', hmax'⟩ :=
                exists_superset_isMaxCF_of_enclosed hE₀_cf hAB₀ hBC₀ hCA₀
              have hE'_mem : E' ∈ maxCrossingFreeGraphs A B C (P \ I) :=
                mem_maxCrossingFreeGraphs_iff.mpr hmax'
              have hex_S : ∀ v : {x // x ∈ I}, ∃ S ∈ Cands E' v.1,
                  S.biUnion id = (enclosedVerts A B C (P \ I)).filter (fun u ↦ s(v.1, u) ∈ E) := by
                intro v
                have hrt_spec := (hex_root E' hE'_mem v.1 v.2).choose_spec
                have hrt_eq : rootTri E' v.1 = (hex_root E' hE'_mem v.1 v.2).choose := by
                  dsimp only [rootTri]; simp only [hE'_mem, v.2, and_self, ↓reduceDIte]
                obtain ⟨S, hSpow, hScard, hSconn, hSbiU⟩ :=
                  exists_dualConnected_cover_star hABC hP hmax hI_sub hEm.2.1 hmax'
                    (fun e he ↦
                      hE₀_sub_E' ((hE₀_mem e).mpr (by simpa only [Finset.mem_filter] using he)))
                    v.2 (hEm.2.2 v.1 v.2) hrt_spec.1 hrt_spec.2
                exact ⟨S, Finset.mem_filter.mpr ⟨hSpow, hScard, hrt_eq.symm ▸ hSconn⟩, hSbiU⟩
              let f : (v : {x // x ∈ I}) → Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
                fun v ↦ (hex_S v).choose
              refine ⟨⟨E', f⟩, Finset.mem_sigma.mpr ⟨hE'_mem, Fintype.mem_piFinset.mpr
                fun v ↦ (hex_S v).choose_spec.1⟩, ?_⟩
              refine reconstructCF_eq hABC hP hmax hI_sub hEm.2.1 (isMaxCF_iff.mp hmax').1
                (fun e he ↦
                  hE₀_sub_E' ((hE₀_mem e).mpr (by simpa only [Finset.mem_filter] using he)))
                fun v hvI ↦ ?_
              simp only [hvI, ↓reduceDIte]
              exact (hex_S ⟨v, hvI⟩).choose_spec.2
            have hBucket_le : (Bucket I).card ≤ BigSet.card := by
              refine Finset.card_le_card_of_injOn
                (fun E ↦ if h : E ∈ Bucket I then (hex_code E h).choose else ⟨∅, fun _ ↦ ∅⟩)
                (fun E hE ↦ by
                  have hE' : E ∈ Bucket I := Finset.mem_coe.mp hE
                  simp only [hE', ↓reduceDIte]
                  exact Finset.mem_coe.mpr (hex_code E hE').choose_spec.1)
                (fun E₁ hE₁ E₂ hE₂ heq ↦ by
                  have h1 : E₁ ∈ Bucket I := Finset.mem_coe.mp hE₁
                  have h2 : E₂ ∈ Bucket I := Finset.mem_coe.mp hE₂
                  simp only [h1, h2, ↓reduceDIte] at heq
                  have hr1 := (hex_code E₁ h1).choose_spec.2
                  have hr2 := (hex_code E₂ h2).choose_spec.2
                  rw [← hr1, ← hr2, heq])
            have hBig_le : BigSet.card ≤ M ^ (n - I.card) * (8 ^ 165) ^ I.card := by
              rw [Finset.card_sigma]
              calc ∑ E' ∈ maxCrossingFreeGraphs A B C (P \ I), (TupleSet E').card
                  ≤ ∑ _E' ∈ maxCrossingFreeGraphs A B C (P \ I), (8 ^ 165) ^ I.card := by
                      refine Finset.sum_le_sum fun E' hE' ↦ ?_
                      rw [Fintype.card_piFinset]
                      calc ∏ v : {x // x ∈ I}, (Cands E' v.1).card
                          ≤ ∏ _v : {x // x ∈ I}, 8 ^ 165 :=
                              Finset.prod_le_prod fun v _ ↦ by
                                have hmax' := mem_maxCrossingFreeGraphs_iff.mp hE'
                                exact card_connectedSubsets_deg_le_three
                                  (fun t ht ↦ card_dualAdj_emptyTriangles_le_three hmax' ht)
                                  (rootTri E' v.1) 165
                        _ = (8 ^ 165) ^ I.card := by
                              rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
                _ = (maxCrossingFreeGraphs A B C (P \ I)).card * (8 ^ 165) ^ I.card := by
                      rw [Finset.sum_const, smul_eq_mul]
                _ ≤ M ^ (n - I.card) * (8 ^ 165) ^ I.card :=
                      Nat.mul_le_mul_right _ hIH
            calc 2 ^ n * (Bucket I).card
                ≤ 2 ^ n * (M ^ (n - I.card) * (8 ^ 165) ^ I.card) :=
                    Nat.mul_le_mul_left _ (hBucket_le.trans hBig_le)
              _ ≤ 2 ^ (24 * I.card) * (M ^ (n - I.card) * (8 ^ 165) ^ I.card) :=
                    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hI_ge)
              _ = M ^ (n - I.card) * ((2 ^ 24) ^ I.card * (8 ^ 165) ^ I.card) := by
                    rw [pow_mul]; ring
              _ = M ^ (n - I.card) * M ^ I.card := by rw [← mul_pow]
              _ = M ^ (n - I.card + I.card) := by rw [pow_add]
              _ = M ^ n := by rw [Nat.sub_add_cancel hI_le]
          have hGoodI_card : GoodI.card ≤ 2 ^ n := by
            calc GoodI.card ≤ P.powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = 2 ^ P.card := Finset.card_powerset P
              _ = 2 ^ n := by rw [hPn]
          have hmul : 2 ^ n * (maxCrossingFreeGraphs A B C P).card ≤ 2 ^ n * M ^ n := by
            calc 2 ^ n * (maxCrossingFreeGraphs A B C P).card
                ≤ 2 ^ n * (GoodI.biUnion Bucket).card :=
                    Nat.mul_le_mul_left _ (Finset.card_le_card hcov)
              _ ≤ 2 ^ n * ∑ I ∈ GoodI, (Bucket I).card :=
                    Nat.mul_le_mul_left _ Finset.card_biUnion_le
              _ = ∑ I ∈ GoodI, 2 ^ n * (Bucket I).card := Finset.mul_sum _ _ _
              _ ≤ ∑ _I ∈ GoodI, M ^ n := Finset.sum_le_sum hbucket_bound
              _ = GoodI.card * M ^ n := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ 2 ^ n * M ^ n := Nat.mul_le_mul_right _ hGoodI_card
          exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  intro P hP
  exact hmain P.card P rfl hP

/-- **Exponential Upper Bound on Crossing-Free Straight-Line Graphs** (Ajtai–Chvátal–Newborn–
Szemerédi / Sharir–Welzl): There exists a universal constant `C ≥ 1` such that every finite planar
point set `P` admits at most `C ^ P.card` crossing-free straight-line graphs. -/
theorem card_crossingFreeGraphs_le_pow :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      (crossingFreeGraphs P).card ≤ C ^ P.card := by
  classical
  let M : ℕ := 2 ^ 24 * 8 ^ 165
  refine ⟨64 * M, Nat.succ_le_of_lt (by dsimp only [M]; positivity), fun P ↦ ?_⟩
  by_cases hP0 : P = ∅
  · subst hP0
    have hsub : crossingFreeGraphs ∅ ⊆ {∅} := by
      intro E hE
      have hcf := isCrossingFreeGraph_iff.mp (mem_crossingFreeGraphs_iff.mp hE)
      rw [Finset.mem_singleton]
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      induction e using Sym2.ind with
      | _ x y => exact Finset.notMem_empty x (mem_allPairs_iff.mp (hcf.1 he)).1
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP0)
    obtain ⟨A, B, C, hABC, hP⟩ := exists_enclosingTriangle P
    have hcov : crossingFreeGraphs P ⊆ (maxCrossingFreeGraphs A B C P).biUnion Finset.powerset := by
      intro G hG
      obtain ⟨E, hG_sub_E, hmaxE⟩ :=
        exists_superset_isMaxCF hABC hP (mem_crossingFreeGraphs_iff.mp hG)
      exact Finset.mem_biUnion.mpr ⟨E, mem_maxCrossingFreeGraphs_iff.mpr hmaxE,
        Finset.mem_powerset.mpr hG_sub_E⟩
    have hmax_le := card_maxCrossingFreeGraphs_le_pow hABC P hP
    calc (crossingFreeGraphs P).card
        ≤ ((maxCrossingFreeGraphs A B C P).biUnion Finset.powerset).card :=
            Finset.card_le_card hcov
      _ ≤ ∑ E ∈ maxCrossingFreeGraphs A B C P, E.powerset.card := Finset.card_biUnion_le
      _ = ∑ _E ∈ maxCrossingFreeGraphs A B C P, 2 ^ (3 * P.card + 3) :=
            Finset.sum_congr rfl fun E hE ↦ by
              rw [Finset.card_powerset,
                card_edges_isMaxCF_eq hABC hP (mem_maxCrossingFreeGraphs_iff.mp hE)]
      _ = (maxCrossingFreeGraphs A B C P).card * 2 ^ (3 * P.card + 3) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M ^ P.card * 2 ^ (3 * P.card + 3) := Nat.mul_le_mul_right _ hmax_le
      _ ≤ M ^ P.card * 64 ^ P.card := by
            refine Nat.mul_le_mul_left _ ?_
            have h1 : 2 ^ (3 * P.card + 3) ≤ 2 ^ (6 * P.card) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            simpa [pow_mul] using h1
      _ = (64 * M) ^ P.card := by rw [← mul_pow, mul_comm]

end Papers.arxiv_2303_00147
