module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerem Geva, Matthew J. Katz, Joseph S. B.
   Mitchell, Eli Packer, "Minimum-link $C$-Oriented Paths Visiting a Sequence of Regions in the
   Plane", arXiv:2302.06776, https://arxiv.org/abs/2302.06776. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06776.StageI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariants, Claim 6, and $O(|C|^2 n^2)$ Time Bound for Stage I

This module proves that Stage I (`runStageIM`) maintains the full geometric invariant
`StageILayerInv` across every segment `e_0, ..., e_{n+1}`, establishes Claim 6
(`|I(e_i, c_j)| ≤ 2i + 1` and `|I^+(e_i, c_j)| ≤ 2i + 1`), and proves the exact
$O(|C|^2 (n+1)^2)$ running-time bound in `Cslib.Algorithms.Lean.TimeM`.

## Main definitions

* `StageILayerInv`: Inductive layer invariant bundling soundness, nonemptiness, Lemma 3.1
  inclusion, parallel fullness, and Claim 6 interval-count bounds.

## Main results

* `runStagePrefixM_spec`: Inductive specification of `runStagePrefixM` across `0 ≤ k ≤ n + 1`.
* `claim6_interval_count_bounds`: Claim 6 (`main.tex:565-568`, ).
* `runStageIM_time_le`: Exact $O(|C|^2 (n+1)^2)$ tick bound for Stage I.
-/

public section

namespace Papers.arxiv_2302_06776

open Cslib.Algorithms.Lean

/-! ### Path extension helpers for Stage I soundness -/

/-- Helper: extending a `VisitsInOrder` path ending at `q ∈ e_{i+1}` gives a path visiting
`prefixSegs (i + 1)`. -/
private theorem visitsInOrder_snoc {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    {i : ℕ} (hi : i ≤ n) {π : COrientedPath C}
    (hvis : π.VisitsInOrder (inst.prefixSegs i (by omega)))
    (hend : π.endpoint ∈ (inst.extSeg ⟨i + 1, by omega⟩).toSet) :
    π.VisitsInOrder (inst.prefixSegs (i + 1) (by omega)) := by
  obtain ⟨pos, hm, hmem⟩ := (COrientedPath.visitsInOrder_iff _ _).1 hvis
  rw [COrientedPath.visitsInOrder_iff]
  refine ⟨fun j ↦ if hj : j.1 < i then pos ⟨j.1, hj⟩ else π.endPos, ?_, ?_⟩
  · intro j₁ j₂ hj
    dsimp only; split_ifs with h1 h2 h2
    · exact hm ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩ hj
    · exact COrientedPath.PathPos.le_endPos _
    · exfalso; have : j₁.1 ≤ j₂.1 := hj; omega
    · exact COrientedPath.PathPos.le_refl _
  · intro j
    dsimp only; split_ifs with hj
    · have hseg : inst.prefixSegs (i + 1) (by omega) j =
          inst.prefixSegs i (by omega) ⟨j.1, hj⟩ := by
        rw [inst.prefixSegs_apply, inst.prefixSegs_apply]
      rw [hseg]; exact hmem ⟨j.1, hj⟩
    · rw [COrientedPath.evalPos_endPos]
      have hseg : inst.prefixSegs (i + 1) (by omega) j = inst.extSeg ⟨i + 1, by omega⟩ := by
        rw [inst.prefixSegs_apply]; congr 1; ext; dsimp; omega
      rw [hseg]; exact hend

/-- Soundness of `+0` (`PT`) extension: keeps link count `k` and orientation `c`. -/
private theorem reachableIn_of_PT {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    {i k : ℕ} (hi : i ≤ n) {c p q : Plane} (hc : c ∈ C.dirs)
    (hp : inst.ReachableIn i (by omega) k p c)
    (hpt : q ∈ PT {p} c) (hq : q ∈ (inst.extSeg ⟨i + 1, by omega⟩).toSet) :
    inst.ReachableIn (i + 1) (by omega) k q c := by
  obtain ⟨π, hstart, hend, hlen, hvis, hne, hlast⟩ := (inst.reachableIn_iff _ _ _ _ _).1 hp
  obtain ⟨p', hp', t, ht, rfl⟩ := mem_PT_iff.1 hpt
  have hp'_eq : p' = p := Set.mem_singleton_iff.1 hp'
  subst p'
  let l : Link C := ⟨c, t, hc, ht⟩
  let π' := π.pushLink l
  have hend' : π'.endpoint = p + t • c := by
    simp only [π', COrientedPath.pushLink_endpoint, hend, l]
  rw [inst.reachableIn_iff]
  refine ⟨π', (π.pushLink_start l).trans hstart, hend',
    (π.pushLink_length_of_eq l hne hlast).trans hlen,
    visitsInOrder_snoc inst hi (π.pushLink_visitsInOrder l _ hvis) (hend'.symm ▸ hq),
    π.pushLink_links_ne_nil l, π.pushLink_lastDir l⟩

/-- Soundness of `+1` (`ψ`) extension: increases link count by `1` for `c_a ≠ c_j`. -/
private theorem reachableIn_of_psi {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    {i k : ℕ} (hi : i ≤ n) {c_a c_j p q : Plane} (hca : c_a ∈ C.dirs) (hcj : c_j ∈ C.dirs)
    (hne_dir : c_a ≠ c_j) (hp : inst.ReachableIn i (by omega) k p c_a)
    (hpsi : q ∈ psi {p} c_a c_j) (hq : q ∈ (inst.extSeg ⟨i + 1, by omega⟩).toSet) :
    inst.ReachableIn (i + 1) (by omega) (k + 1) q c_j := by
  obtain ⟨π, hstart, hend, hlen, hvis, hne, hlast⟩ := (inst.reachableIn_iff _ _ _ _ _).1 hp
  obtain ⟨p', hp', t₁, t₂, ht1, ht2, rfl⟩ := mem_psi_iff.1 hpsi
  have hp'_eq : p' = p := Set.mem_singleton_iff.1 hp'
  subst p'
  let l0 : Link C := ⟨c_a, t₁, hca, ht1⟩
  let l1 : Link C := ⟨c_j, t₂, hcj, ht2⟩
  let π0 := π.pushLink l0
  let π1 := π0.pushLink l1
  have hend1 : π1.endpoint = p + t₁ • c_a + t₂ • c_j := by
    simp only [π1, π0, COrientedPath.pushLink_endpoint, hend, l0, l1]
  have hlen1 : π1.length = k + 1 := by
    have h0 := π.pushLink_length_of_eq l0 hne hlast
    have h1 := π0.pushLink_length_of_ne l1 (π.pushLink_links_ne_nil l0)
      (by rw [π.pushLink_lastDir l0]; exact hne_dir)
    dsimp only [π1, π0] at h1 ⊢; omega
  rw [inst.reachableIn_iff]
  refine ⟨π1, by simp only [π1, π0, COrientedPath.pushLink_start, hstart], hend1, hlen1,
    visitsInOrder_snoc inst hi
      (π0.pushLink_visitsInOrder l1 _ (π.pushLink_visitsInOrder l0 _ hvis)) (hend1.symm ▸ hq),
    π0.pushLink_links_ne_nil l1, π0.pushLink_lastDir l1⟩

/-- Helper: there exists a direction `w ∈ C.dirs` distinct from any two given vectors. -/
private theorem exists_dir_ne_two (C : OrientationSet) (u v : Plane) :
    ∃ w ∈ C.dirs, w ≠ u ∧ w ≠ v := by
  classical
  have hcard : 2 < C.dirs.card := by have h4 : 4 ≤ C.dirs.card := C.four_le_card; omega
  have hpos : 0 < ((C.dirs.erase u).erase v).card := by
    have h1 : C.dirs.card - 1 ≤ (C.dirs.erase u).card := Finset.pred_card_le_card_erase
    have h2 : (C.dirs.erase u).card - 1 ≤ ((C.dirs.erase u).erase v).card :=
      Finset.pred_card_le_card_erase
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
  exact ⟨w, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw),
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw), Finset.ne_of_mem_erase hw⟩

/-- Soundness of `+2` (`Δ`) extension: if `p` is reachable in `k` links ending in `c_a` and
`q ∈ Δ({p}, c_a) ∩ e_{i+1}`, then `q` is reachable in `k + 2` links ending in `c_j`. -/
private theorem reachableIn_of_delta {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    {i k : ℕ} (hi : i ≤ n) {c_a c_j p q : Plane} (hca : c_a ∈ C.dirs) (hcj : c_j ∈ C.dirs)
    (hp : inst.ReachableIn i (by omega) k p c_a)
    (hdel : q ∈ deltaRegion C {p} c_a) (hq : q ∈ (inst.extSeg ⟨i + 1, by omega⟩).toSet) :
    inst.ReachableIn (i + 1) (by omega) (k + 2) q c_j := by
  obtain ⟨π, hstart, hend, hlen, hvis, hne, hlast⟩ := (inst.reachableIn_iff _ _ _ _ _).1 hp
  have hpsi_mid : ∃ c_m ∈ C.dirs, c_m ≠ c_a ∧ q ∈ psi {p} c_a c_m := by
    rcases (mem_deltaRegion_iff).1 hdel with hL | hR
    · refine ⟨C.cwNext (-c_a), C.cwNext_mem _, ?_, hL⟩
      intro heq; have := det2_self_cwNext_neg_pos hca; rw [heq, det2_self] at this; linarith
    · refine ⟨C.cwPrev (-c_a), C.cwPrev_mem _, ?_, hR⟩
      intro heq; have := det2_self_cwPrev_neg_neg hca; rw [heq, det2_self] at this; linarith
  obtain ⟨c_m, hcm, hcm_ne, hq_psi⟩ := hpsi_mid
  obtain ⟨p', hp', t₁, t₂, ht1, ht2, rfl⟩ := mem_psi_iff.1 hq_psi
  have hp'_eq : p' = p := Set.mem_singleton_iff.1 hp'
  subst p'
  by_cases hmj : c_m ≠ c_j
  · let l0 : Link C := ⟨c_a, t₁, hca, ht1⟩
    let l1 : Link C := ⟨c_m, t₂, hcm, ht2⟩
    let l2 : Link C := ⟨c_j, 0, hcj, le_rfl⟩
    let π0 := π.pushLink l0
    let π1 := π0.pushLink l1
    let π2 := π1.pushLink l2
    have hend2 : π2.endpoint = p + t₁ • c_a + t₂ • c_m := by
      simp only [π2, π1, π0, COrientedPath.pushLink_endpoint, hend, l0, l1, l2, zero_smul, add_zero]
    have hlen2 : π2.length = k + 2 := by
      have h0 := π.pushLink_length_of_eq l0 hne hlast
      have h1 := π0.pushLink_length_of_ne l1 (π.pushLink_links_ne_nil l0)
        (by rw [π.pushLink_lastDir l0]; exact hcm_ne.symm)
      have h2 := π1.pushLink_length_of_ne l2 (π0.pushLink_links_ne_nil l1)
        (by rw [π0.pushLink_lastDir l1]; exact hmj)
      dsimp only [π2, π1, π0] at h1 h2 ⊢; omega
    rw [inst.reachableIn_iff]
    refine ⟨π2, by simp only [π2, π1, π0, COrientedPath.pushLink_start, hstart], hend2, hlen2,
      visitsInOrder_snoc inst hi (π1.pushLink_visitsInOrder l2 _
        (π0.pushLink_visitsInOrder l1 _ (π.pushLink_visitsInOrder l0 _ hvis))) (hend2.symm ▸ hq),
      π1.pushLink_links_ne_nil l2, π1.pushLink_lastDir l2⟩
  · push Not at hmj; subst hmj
    obtain ⟨w, hw, hw_ca, hw_cm⟩ := exists_dir_ne_two C c_a c_m
    let l0 : Link C := ⟨c_a, t₁, hca, ht1⟩
    let l1 : Link C := ⟨w, 0, hw, le_rfl⟩
    let l2 : Link C := ⟨c_m, t₂, hcm, ht2⟩
    let π0 := π.pushLink l0
    let π1 := π0.pushLink l1
    let π2 := π1.pushLink l2
    have hend2 : π2.endpoint = p + t₁ • c_a + t₂ • c_m := by
      simp only [π2, π1, π0, COrientedPath.pushLink_endpoint, hend, l0, l1, l2, zero_smul, add_zero]
    have hlen2 : π2.length = k + 2 := by
      have h0 := π.pushLink_length_of_eq l0 hne hlast
      have h1 := π0.pushLink_length_of_ne l1 (π.pushLink_links_ne_nil l0)
        (by rw [π.pushLink_lastDir l0]; exact hw_ca.symm)
      have h2 := π1.pushLink_length_of_ne l2 (π0.pushLink_links_ne_nil l1)
        (by rw [π0.pushLink_lastDir l1]; exact hw_cm)
      dsimp only [π2, π1, π0] at h1 h2 ⊢; omega
    rw [inst.reachableIn_iff]
    refine ⟨π2, by simp only [π2, π1, π0, COrientedPath.pushLink_start, hstart], hend2, hlen2,
      visitsInOrder_snoc inst hi (π1.pushLink_visitsInOrder l2 _
        (π0.pushLink_visitsInOrder l1 _ (π.pushLink_visitsInOrder l0 _ hvis))) (hend2.symm ▸ hq),
      π1.pushLink_links_ne_nil l2, π1.pushLink_lastDir l2⟩

/-- Soundness of Lemma 4.2 full-segment `+2` coverage for arbitrary starting length `k`. -/
private theorem reachableIn_of_nonAdj {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    {i k : ℕ} (hi : i ≤ n) {c_a c_j p q : Plane} (hca : c_a ∈ C.dirs) (hcj : c_j ∈ C.dirs)
    (hna : ¬ IsAdjDir C c_a c_j) (hp : inst.ReachableIn i (by omega) k p c_a)
    (hq : q ∈ (inst.extSeg ⟨i + 1, by omega⟩).toSet) :
    inst.ReachableIn (i + 1) (by omega) (k + 2) q c_j := by
  have h1 : c_j ≠ C.cwPrev c_a := fun h ↦ hna ((isAdjDir_iff C c_a c_j).2 (Or.inl h))
  have h2 : c_j ≠ c_a := fun h ↦ hna ((isAdjDir_iff C c_a c_j).2 (Or.inr (Or.inl h)))
  have h3 : c_j ≠ C.cwNext c_a := fun h ↦ hna ((isAdjDir_iff C c_a c_j).2 (Or.inr (Or.inr h)))
  obtain ⟨π, hstart, hend, hlen, hvis, hne, hlast⟩ := (inst.reachableIn_iff _ _ _ _ _).1 hp
  obtain ⟨c, hc, _, q_mid, hqm, hq_ray⟩ :=
    lemma4_2_two_turn_covers_plane (a := {p}) (Set.singleton_nonempty p) hca hcj h1 h2 h3 q
  obtain ⟨p', hp', t₁, t₂, ht1, ht2, hqm_eq⟩ := mem_psi_iff.1 hqm
  have hp'_eq : p' = p := Set.mem_singleton_iff.1 hp'
  subst p'
  obtain ⟨t₃, ht3, hq_eq⟩ := mem_Ray_iff.1 hq_ray
  have hfinish : ∀ (l0 l1 l2 : Link C), l0.dir = c_a → l1.dir ≠ c_a → l1.dir ≠ l2.dir →
      l2.dir = c_j → q = p + l0.len • l0.dir + l1.len • l1.dir + l2.len • l2.dir →
      inst.ReachableIn (i + 1) (by omega) (k + 2) q c_j := by
    intro l0 l1 l2 hl0 hl1 hl12 hl2 hsum
    let π0 := π.pushLink l0
    let π1 := π0.pushLink l1
    let π2 := π1.pushLink l2
    have hend2 : π2.endpoint = q := by
      simp only [π2, π1, π0, COrientedPath.pushLink_endpoint, hend, hsum]
    have hlen2 : π2.length = k + 2 := by
      have h0' := π.pushLink_length_of_eq l0 hne (hlast.trans hl0.symm)
      have h1' := π0.pushLink_length_of_ne l1 (π.pushLink_links_ne_nil l0)
        (by rw [π.pushLink_lastDir l0, hl0]; exact hl1.symm)
      have h2' := π1.pushLink_length_of_ne l2 (π0.pushLink_links_ne_nil l1)
        (by rw [π0.pushLink_lastDir l1]; exact hl12)
      dsimp only [π2, π1, π0] at h1' h2' ⊢; omega
    rw [inst.reachableIn_iff]
    refine ⟨π2, by simp only [π2, π1, π0, COrientedPath.pushLink_start, hstart], hend2, hlen2,
      visitsInOrder_snoc inst hi (π1.pushLink_visitsInOrder l2 _
        (π0.pushLink_visitsInOrder l1 _ (π.pushLink_visitsInOrder l0 _ hvis))) (hend2.symm ▸ hq),
      π1.pushLink_links_ne_nil l2, by rw [π1.pushLink_lastDir l2, hl2]⟩
  by_cases hca_eq : c = c_a
  · obtain ⟨w, hw, hw_ca, hw_cj⟩ := exists_dir_ne_two C c_a c_j
    exact hfinish ⟨c_a, t₁ + t₂, hca, add_nonneg ht1 ht2⟩ ⟨w, 0, hw, le_rfl⟩ ⟨c_j, t₃, hcj, ht3⟩
      rfl hw_ca hw_cj rfl (by simp [hq_eq, hqm_eq, hca_eq, add_smul, add_assoc])
  · by_cases hcj_eq : c = c_j
    · obtain ⟨w, hw, hw_ca, hw_cj⟩ := exists_dir_ne_two C c_a c_j
      exact hfinish ⟨c_a, t₁, hca, ht1⟩ ⟨w, 0, hw, le_rfl⟩ ⟨c_j, t₂ + t₃, hcj, add_nonneg ht2 ht3⟩
        rfl hw_ca hw_cj rfl (by simp [hq_eq, hqm_eq, hcj_eq, add_smul, add_assoc])
    · exact hfinish ⟨c_a, t₁, hca, ht1⟩ ⟨c, t₂, hc, ht2⟩ ⟨c_j, t₃, hcj, ht3⟩
        rfl hca_eq hcj_eq rfl (by rw [hq_eq, hqm_eq])

/-- Soundness of Case C `+3` full-segment coverage (generalized Claim 5 for arbitrary `k`). -/
private theorem reachableIn_add_three_general {C : OrientationSet} {n : ℕ}
    (inst : ProblemInstance C n) {i k : ℕ} (hi : i ≤ n) {c_a c_j p q : Plane}
    (hca : c_a ∈ C.dirs) (hcj : c_j ∈ C.dirs)
    (hp : inst.ReachableIn i (by omega) k p c_a)
    (hq : q ∈ (inst.extSeg ⟨i + 1, by omega⟩).toSet) :
    inst.ReachableIn (i + 1) (by omega) (k + 3) q c_j := by
  obtain ⟨π, hstart, hend, hlen, hvis, hne, hlast⟩ := (inst.reachableIn_iff _ _ _ _ _).1 hp
  let v := C.cwNext c_a
  have hv : v ∈ C.dirs := C.cwNext_mem c_a
  have hdet : det2 c_a v ≠ 0 := ne_of_lt (C.det2_cwNext_neg hca)
  have hcr := cramer_plane hdet (q - p)
  let α := det2 (q - p) v / det2 c_a v
  let β := det2 c_a (q - p) / det2 c_a v
  have hqp : q = p + α • c_a + β • v := by
    calc q = p + (q - p) := by abel
      _ = p + (α • c_a + β • v) := by rw [hcr]
      _ = p + α • c_a + β • v := by abel
  let v' : Plane := if 0 ≤ β then v else -v
  let b : ℝ := if 0 ≤ β then β else -β
  have hv'_mem : v' ∈ C.dirs := by
    dsimp only [v']; split_ifs
    · exact hv
    · exact C.neg_mem v hv
  have hb_nn : 0 ≤ b := by dsimp only [b]; split_ifs <;> linarith
  have hbv' : b • v' = β • v := by
    dsimp only [v', b]; split_ifs
    · rfl
    · simp
  have hv'_ne_ca : v' ≠ c_a := fun h ↦ by
    have h0 : det2 c_a v' = 0 := by rw [h, det2_self]
    dsimp only [v'] at h0; split_ifs at h0
    · exact hdet h0
    · rw [det2_neg_right, neg_eq_zero] at h0; exact hdet h0
  have hv'_ne_neg_ca : v' ≠ -c_a := fun h ↦ by
    have h0 : det2 c_a v' = 0 := by rw [h, det2_neg_right, det2_self, neg_zero]
    dsimp only [v'] at h0; split_ifs at h0
    · exact hdet h0
    · rw [det2_neg_right, neg_eq_zero] at h0; exact hdet h0
  by_cases hα : 0 ≤ α
  · obtain ⟨w, hw, hw_v', hw_cj⟩ := exists_dir_ne_two C v' c_j
    let l0 : Link C := ⟨c_a, α, hca, hα⟩
    let l1 : Link C := ⟨v', b, hv'_mem, hb_nn⟩
    let l2 : Link C := ⟨w, 0, hw, le_rfl⟩
    let l3 : Link C := ⟨c_j, 0, hcj, le_rfl⟩
    let π0 := π.pushLink l0; let π1 := π0.pushLink l1
    let π2 := π1.pushLink l2; let π3 := π2.pushLink l3
    have hend3 : π3.endpoint = q := by
      simp only [π3, π2, π1, π0, COrientedPath.pushLink_endpoint, hend, l0, l1, l2, l3,
        zero_smul, add_zero, hbv', hqp]
    have hlen3 : π3.length = k + 3 := by
      have h0 := π.pushLink_length_of_eq l0 hne hlast
      have h1 := π0.pushLink_length_of_ne l1 (π.pushLink_links_ne_nil l0)
        (by rw [π.pushLink_lastDir l0]; exact hv'_ne_ca.symm)
      have h2 := π1.pushLink_length_of_ne l2 (π0.pushLink_links_ne_nil l1)
        (by rw [π0.pushLink_lastDir l1]; exact hw_v'.symm)
      have h3 := π2.pushLink_length_of_ne l3 (π1.pushLink_links_ne_nil l2)
        (by rw [π1.pushLink_lastDir l2]; exact hw_cj)
      dsimp only [π3, π2, π1, π0] at h1 h2 h3 ⊢; omega
    rw [inst.reachableIn_iff]
    refine ⟨π3, by simp only [π3, π2, π1, π0, COrientedPath.pushLink_start, hstart], hend3, hlen3,
      visitsInOrder_snoc inst hi (π2.pushLink_visitsInOrder l3 _ (π1.pushLink_visitsInOrder l2 _
        (π0.pushLink_visitsInOrder l1 _ (π.pushLink_visitsInOrder l0 _ hvis)))) (hend3.symm ▸ hq),
      π2.pushLink_links_ne_nil l3, π2.pushLink_lastDir l3⟩
  · have hna : 0 ≤ -α := by linarith
    have hnca : -c_a ≠ c_a := C.neg_ne_self_of_mem hca
    by_cases hvj : v' ≠ c_j
    · let l1 : Link C := ⟨-c_a, -α, C.neg_mem c_a hca, hna⟩
      let l2 : Link C := ⟨v', b, hv'_mem, hb_nn⟩
      let l3 : Link C := ⟨c_j, 0, hcj, le_rfl⟩
      let π1 := π.pushLink l1; let π2 := π1.pushLink l2; let π3 := π2.pushLink l3
      have hend3 : π3.endpoint = q := by
        simp only [π3, π2, π1, COrientedPath.pushLink_endpoint, hend, l1, l2, l3,
          zero_smul, add_zero, neg_smul, smul_neg, neg_neg, hbv', hqp]
      have hlen3 : π3.length = k + 3 := by
        have h1 := π.pushLink_length_of_ne l1 hne (by rw [hlast]; exact hnca.symm)
        have h2 := π1.pushLink_length_of_ne l2 (π.pushLink_links_ne_nil l1)
          (by rw [π.pushLink_lastDir l1]; exact hv'_ne_neg_ca.symm)
        have h3 := π2.pushLink_length_of_ne l3 (π1.pushLink_links_ne_nil l2)
          (by rw [π1.pushLink_lastDir l2]; exact hvj)
        dsimp only [π3, π2, π1] at h2 h3 ⊢; omega
      rw [inst.reachableIn_iff]
      refine ⟨π3, by simp only [π3, π2, π1, COrientedPath.pushLink_start, hstart], hend3, hlen3,
        visitsInOrder_snoc inst hi (π2.pushLink_visitsInOrder l3 _
          (π1.pushLink_visitsInOrder l2 _ (π.pushLink_visitsInOrder l1 _ hvis))) (hend3.symm ▸ hq),
        π2.pushLink_links_ne_nil l3, π2.pushLink_lastDir l3⟩
    · push Not at hvj
      let l1 : Link C := ⟨v', 0, hv'_mem, le_rfl⟩
      let l2 : Link C := ⟨-c_a, -α, C.neg_mem c_a hca, hna⟩
      let l3 : Link C := ⟨c_j, b, hcj, hb_nn⟩
      let π1 := π.pushLink l1; let π2 := π1.pushLink l2; let π3 := π2.pushLink l3
      have hend3 : π3.endpoint = q := by
        simp only [π3, π2, π1, COrientedPath.pushLink_endpoint, hend, l1, l2, l3,
          zero_smul, add_zero, neg_smul, smul_neg, neg_neg, ← hvj, hbv', hqp]
      have hlen3 : π3.length = k + 3 := by
        have h1 := π.pushLink_length_of_ne l1 hne (by rw [hlast]; exact hv'_ne_ca.symm)
        have h2 := π1.pushLink_length_of_ne l2 (π.pushLink_links_ne_nil l1)
          (by rw [π.pushLink_lastDir l1]; exact hv'_ne_neg_ca)
        have h3 := π2.pushLink_length_of_ne l3 (π1.pushLink_links_ne_nil l2)
          (by rw [π1.pushLink_lastDir l2]; dsimp only [l2, l3]
              rw [← hvj]; exact hv'_ne_neg_ca.symm)
        dsimp only [π3, π2, π1] at h2 h3 ⊢; omega
      rw [inst.reachableIn_iff]
      refine ⟨π3, by simp only [π3, π2, π1, COrientedPath.pushLink_start, hstart], hend3, hlen3,
        visitsInOrder_snoc inst hi (π2.pushLink_visitsInOrder l3 _
          (π1.pushLink_visitsInOrder l2 _ (π.pushLink_visitsInOrder l1 _ hvis))) (hend3.symm ▸ hq),
        π2.pushLink_links_ne_nil l3, π2.pushLink_lastDir l3⟩

/-! ### Parallel-ray full-segment coverage helper -/

/-- If `q ∈ Plane` does NOT belong to `e'` and a ray `Ray q c` parallel to `e'` (`c = ±e'.dir`)
hits `e'`, then `Ray q c` covers ALL of `e'`. -/
private theorem seg_subset_ray_of_parallel {C : OrientationSet} {e' : OrientedSegment C}
    {c q r : Plane} (hpar : c = e'.dir ∨ c = -e'.dir) (hq_not : q ∉ e'.toSet)
    (hr_e' : r ∈ e'.toSet) (hr_ray : r ∈ Ray q c) :
    e'.toSet ⊆ Ray q c := by
  obtain ⟨u₀, ⟨hu0_lo, hu0_hi⟩, rfl⟩ := (e'.mem_toSet_iff).1 hr_e'
  obtain ⟨t₀, ht₀, hreq⟩ := mem_Ray_iff.1 hr_ray
  intro p hp
  obtain ⟨u, ⟨hu_lo, hu_hi⟩, rfl⟩ := (e'.mem_toSet_iff).1 hp
  rw [mem_Ray_iff]
  rcases hpar with rfl | rfl
  · have hq_eq : q = e'.point (u₀ - t₀) := by
      have : q = e'.point u₀ - t₀ • e'.dir := by rw [hreq]; abel
      rw [this]; simp only [OrientedSegment.point_eq_add_smul, sub_smul]; abel
    have hq_lt0 : u₀ - t₀ < 0 := by
      by_contra hge; push Not at hge
      exact hq_not ((e'.mem_toSet_iff).2 ⟨u₀ - t₀, ⟨hge, by linarith⟩, hq_eq⟩)
    refine ⟨u - (u₀ - t₀), by linarith, ?_⟩
    rw [hq_eq]; simp only [OrientedSegment.point_eq_add_smul, sub_smul]; abel
  · have hq_eq : q = e'.point (u₀ + t₀) := by
      have : q = e'.point u₀ - t₀ • (-e'.dir) := by rw [hreq]; abel
      rw [this]; simp only [OrientedSegment.point_eq_add_smul, smul_neg, add_smul]; abel
    have hq_gtL : e'.len < u₀ + t₀ := by
      by_contra hle; push Not at hle
      exact hq_not ((e'.mem_toSet_iff).2 ⟨u₀ + t₀, ⟨by linarith, hle⟩, hq_eq⟩)
    refine ⟨u₀ + t₀ - u, by linarith, ?_⟩
    rw [hq_eq]; simp only [OrientedSegment.point_eq_add_smul, smul_neg, add_smul, sub_smul]; abel

/-! ### Stage I Layer Invariant & Step Preservation -/

/-- Inductive invariant maintained by Stage I at every layer `0 ≤ i ≤ n + 1`. -/
public structure StageILayerInv {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    (i : ℕ) (hi : i ≤ n + 1) (st : LayerState C (inst.extSeg ⟨i, by omega⟩).len) : Prop where
  /-- `dist ≥ 1` (`dist = 1` at `e_0` and `dist = l(e_i)` for `i ≥ 1`). -/
  one_le_dist : 1 ≤ st.dist
  /-- Nonemptiness: at least one orientation `c ∈ C.dirs` has a nonempty interval list `st.I c`. -/
  nonempty : ∃ c ∈ C.dirs, (st.I c).list ≠ []
  /-- Soundness of `I`: every point in `(st.I c).unionSet e_i` is reachable in `st.dist` links. -/
  sound_I : ∀ c ∈ C.dirs, ∀ p ∈ (st.I c).unionSet (inst.extSeg ⟨i, by omega⟩),
    inst.ReachableIn i hi st.dist p c
  /-- Soundness of `IPlus`: every point in `(st.IPlus c).unionSet e_i` is reachable in
  `st.dist + 1` links. -/
  sound_IPlus : ∀ c ∈ C.dirs, ∀ p ∈ (st.IPlus c).unionSet (inst.extSeg ⟨i, by omega⟩),
    inst.ReachableIn i hi (st.dist + 1) p c
  /-- Lemma 3.1 inclusion: `(st.I c₁).unionSet e_i ⊆ (st.IPlus c₂).unionSet e_i` for `c₁ ≠ c₂`. -/
  lemma31 : ∀ c₁ ∈ C.dirs, ∀ c₂ ∈ C.dirs, c₁ ≠ c₂ →
    (st.I c₁).unionSet (inst.extSeg ⟨i, by omega⟩) ⊆
      (st.IPlus c₂).unionSet (inst.extSeg ⟨i, by omega⟩)
  /-- Parallel fullness: whenever `c = ±e_i.dir` and `st.I c` is nonempty, it covers `e_i`. -/
  par_full : ∀ c ∈ C.dirs,
    (c = (inst.extSeg ⟨i, by omega⟩).dir ∨ c = -(inst.extSeg ⟨i, by omega⟩).dir) →
    (st.I c).list ≠ [] →
    (st.I c).unionSet (inst.extSeg ⟨i, by omega⟩) = (inst.extSeg ⟨i, by omega⟩).toSet
  /-- Claim 6 interval-count bound: `|I(e_i, c)| ≤ 2i + 1` and `|I^+(e_i, c)| ≤ 2i + 1`. -/
  card_bound : ∀ c ∈ C.dirs, (st.I c).card ≤ 2 * i + 1 ∧ (st.IPlus c).card ≤ 2 * i + 1

/-- Base case `i = 0`: `initLayer0 inst` satisfies `StageILayerInv`. -/
public theorem initLayer0_inv {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n) :
    StageILayerInv inst 0 (Nat.zero_le _) (initLayer0 inst) where
  one_le_dist := by rw [initLayer0_dist]
  nonempty := ⟨C.cwDir ⟨0, by have := C.two_le_halfCard; omega⟩, C.cwDir_mem _, by
    rw [initLayer0_I, IntervalList.singleton_list]; simp⟩
  sound_I := fun c hc p hp ↦ by
    rw [initLayer0_I, IntervalList.singleton_unionSet, SubInterval.full_toSet,
      inst.extSeg_zero_toSet, Set.mem_singleton_iff] at hp
    subst hp
    rw [initLayer0_dist, inst.reachableIn_iff]
    let π : COrientedPath C := ⟨inst.s, [⟨c, 0, hc, le_rfl⟩], fun _ h ↦ by simp at h⟩
    refine ⟨π, rfl, by rw [COrientedPath.endpoint_eq_add_displacement]; simp [π], rfl,
      (COrientedPath.visitsInOrder_iff _ _).2 ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j⟩, by simp [π], by rw [COrientedPath.lastDir_eq_getLast]; simp [π]⟩
  sound_IPlus := fun c hc p hp ↦ by
    rw [initLayer0_IPlus, IntervalList.singleton_unionSet, SubInterval.full_toSet,
      inst.extSeg_zero_toSet, Set.mem_singleton_iff] at hp
    subst hp
    rw [initLayer0_dist, inst.reachableIn_iff]
    let π : COrientedPath C :=
      ⟨inst.s, [⟨-c, 0, C.neg_mem c hc, le_rfl⟩, ⟨c, 0, hc, le_rfl⟩], fun i hi ↦ by
        simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0; simpa using C.neg_ne_self_of_mem hc⟩
    refine ⟨π, rfl, by rw [COrientedPath.endpoint_eq_add_displacement]; simp [π], rfl,
      (COrientedPath.visitsInOrder_iff _ _).2 ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j⟩, by simp [π], by rw [COrientedPath.lastDir_eq_getLast]; simp [π]⟩
  lemma31 := fun _ _ _ _ _ _ hp ↦ by
    rw [initLayer0_I] at hp
    rw [initLayer0_IPlus]
    exact hp
  par_full := fun c _ _ _ ↦ by
    rw [initLayer0_I, IntervalList.singleton_unionSet, SubInterval.full_toSet]
  card_bound := fun c _ ↦ by
    rw [initLayer0_I, initLayer0_IPlus, IntervalList.singleton_card]
    exact ⟨by omega, by omega⟩

/-- Helper: `il.list ≠ [] ↔ (il.unionSet e).Nonempty`. -/
public theorem IntervalList.list_ne_nil_iff_nonempty {C : OrientationSet} {e : OrientedSegment C}
    (il : IntervalList e.len) :
    il.list ≠ [] ↔ (il.unionSet e).Nonempty := by
  constructor
  · intro hne
    obtain ⟨iv, hiv⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨e.point iv.lo, (il.mem_unionSet_iff e).2 ⟨iv, hiv, iv.point_lo_mem_toSet e⟩⟩
  · rintro ⟨p, hp⟩ hnil
    obtain ⟨iv, hiv, _⟩ := (il.mem_unionSet_iff e).1 hp
    rw [hnil] at hiv; simp at hiv

/-- Inductive step `i → i + 1`: `stepStageIM` preserves `StageILayerInv` and executes in
`≤ 120 * C.card ^ 2 * (i + 1)` ticks. -/
public theorem stepStageIM_spec {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    (hne_st : n = 0 → inst.s ≠ inst.t) {i : ℕ} (hi : i ≤ n)
    (st : LayerState C (inst.extSeg ⟨i, by omega⟩).len)
    (hinv : StageILayerInv inst i (by omega) st) :
    StageILayerInv inst (i + 1) (by omega)
      (stepStageIM (inst.extSeg ⟨i, by omega⟩) (inst.extSeg ⟨i + 1, by omega⟩) st).ret ∧
    (stepStageIM (inst.extSeg ⟨i, by omega⟩) (inst.extSeg ⟨i + 1, by omega⟩) st).time ≤
      120 * C.card ^ 2 * (i + 1) := by
  let e := inst.extSeg ⟨i, by omega⟩
  let e' := inst.extSeg ⟨i + 1, by omega⟩
  have hdisj : Disjoint e.toSet e'.toSet := inst.consecutive_disjoint hne_st i hi
  let M := 2 * i + 1
  have hp0_all := computeAllDirsM_spec IntervalList.empty (computePlus0M e e' st) C.dirList
  have hp1_all := computeAllDirsM_spec IntervalList.empty (computePlus1M e e' st) C.dirList
  have hp2_all := computeAllDirsM_spec IntervalList.empty (computePlus2M e e' st) C.dirList
  let p0 := (computeAllDirsM IntervalList.empty (computePlus0M e e' st) C.dirList).ret
  let p1 := (computeAllDirsM IntervalList.empty (computePlus1M e e' st) C.dirList).ret
  let p2 := (computeAllDirsM IntervalList.empty (computePlus2M e e' st) C.dirList).ret
  have hp0_spec : ∀ c ∈ C.dirs,
      (p0 c).unionSet e' = PT ((st.I c).unionSet e) c ∩ e'.toSet ∧
      (p0 c).card ≤ M ∧
      (computePlus0M e e' st c).time ≤ 4 * M + 4 := by
    intro c hc
    have hsp := mapPtListM_spec e e' (st.I c) hc
    have heq := hp0_all.1 c (C.mem_dirList_iff.2 hc)
    rw [computePlus0M_eq] at heq ⊢
    have hMc := (hinv.card_bound c hc).1
    refine ⟨by dsimp only [p0]; rw [heq]; exact hsp.1,
      le_trans (by dsimp only [p0]; rw [heq]; exact hsp.2.1) hMc, ?_⟩
    have ht := hsp.2.2
    change (st.I c).list.length ≤ M at hMc
    change (mapPtListM e e' (st.I c) c).time ≤ 4 * (st.I c).list.length + 4 at ht
    omega
  have hp1_spec : ∀ c ∈ C.dirs,
      (p1 c).unionSet e' =
        (PT ((st.IPlus c).unionSet e) c ∪
         ⋃ c_a ∈ C.dirs, if c_a = c then ∅ else psi ((st.I c_a).unionSet e) c_a c) ∩ e'.toSet ∧
      (p1 c).card ≤ M + 2 ∧
      (computePlus1M e e' st c).time ≤ (C.card + 2) * (8 * M + 10) := by
    intro c hc
    have hsp := computePlus1M_spec hdisj st hc hinv.lemma31 M hinv.card_bound
    have heq := hp1_all.1 c (C.mem_dirList_iff.2 hc)
    exact ⟨by dsimp only [p1]; rw [heq]; exact hsp.1,
      by dsimp only [p1]; rw [heq]; exact hsp.2.1, hsp.2.2⟩
  have hp2_spec : ∀ c ∈ C.dirs,
      ((∃ c_a ∈ C.dirs, (st.I c_a).list ≠ [] ∧ ¬ IsAdjDir C c_a c) ∧
        (p2 c).unionSet e' = e'.toSet ∨
       (∀ c_a ∈ C.dirs, (st.I c_a).list ≠ [] → IsAdjDir C c_a c) ∧
        (p2 c).unionSet e' =
          ((⋃ c_d ∈ C.dirs, deltaRegion C ((st.I c_d).unionSet e) c_d) ∪
           (⋃ c_b ∈ C.dirs, if c_b = c then ∅ else psi ((st.IPlus c_b).unionSet e) c_b c)) ∩
            e'.toSet) ∧
      (p2 c).card ≤ M + 2 ∧
      (computePlus2M e e' st c).time ≤ (C.card + 2) * (26 * M + 32) := by
    intro c hc
    have hsp := computePlus2M_spec (e' := e') st hc hinv.nonempty hinv.par_full M hinv.card_bound
    have heq := hp2_all.1 c (C.mem_dirList_iff.2 hc)
    exact ⟨by dsimp only [p2]; rw [heq]; exact hsp.1,
      by dsimp only [p2]; rw [heq]; exact hsp.2.1, hsp.2.2⟩
  -- Soundness helpers for `p0`, `p1`, `p2`:
  have hsound_p0 : ∀ c ∈ C.dirs, ∀ q ∈ (p0 c).unionSet e',
      inst.ReachableIn (i + 1) (by omega) st.dist q c := by
    intro c hc q hq
    rw [(hp0_spec c hc).1] at hq
    obtain ⟨hpt, hqe'⟩ := hq
    obtain ⟨p, hp, t, ht, rfl⟩ := mem_PT_iff.1 hpt
    exact reachableIn_of_PT inst hi hc (hinv.sound_I c hc p hp)
      (mem_PT_iff.2 ⟨p, Set.mem_singleton p, t, ht, rfl⟩) hqe'
  have hsound_p1 : ∀ c ∈ C.dirs, ∀ q ∈ (p1 c).unionSet e',
      inst.ReachableIn (i + 1) (by omega) (st.dist + 1) q c := by
    intro c hc q hq
    rw [(hp1_spec c hc).1] at hq
    obtain ⟨hpt | hpsi, hqe'⟩ := hq
    · obtain ⟨p, hp, t, ht, rfl⟩ := mem_PT_iff.1 hpt
      exact reachableIn_of_PT inst hi hc (hinv.sound_IPlus c hc p hp)
        (mem_PT_iff.2 ⟨p, Set.mem_singleton p, t, ht, rfl⟩) hqe'
    · obtain ⟨c_a, hca, hp_psi⟩ := Set.mem_iUnion₂.1 hpsi
      by_cases hceq : c_a = c
      · simp [hceq] at hp_psi
      · simp only [hceq, ↓reduceIte] at hp_psi
        obtain ⟨p, hp, t₁, t₂, ht1, ht2, rfl⟩ := mem_psi_iff.1 hp_psi
        exact reachableIn_of_psi inst hi hca hc hceq (hinv.sound_I c_a hca p hp)
          (mem_psi_iff.2 ⟨p, Set.mem_singleton p, t₁, t₂, ht1, ht2, rfl⟩) hqe'
  have hsound_p2 : ∀ c ∈ C.dirs, ∀ q ∈ (p2 c).unionSet e',
      inst.ReachableIn (i + 1) (by omega) (st.dist + 2) q c := by
    intro c hc q hq
    rcases (hp2_spec c hc).1 with ⟨⟨c_a, hca, hne_a, hna⟩, heq⟩ | ⟨_, heq⟩
    · rw [heq] at hq
      obtain ⟨p, hp⟩ := (IntervalList.list_ne_nil_iff_nonempty (st.I c_a)).1 hne_a
      exact reachableIn_of_nonAdj inst hi hca hc hna (hinv.sound_I c_a hca p hp) hq
    · rw [heq] at hq
      obtain ⟨hdel | hpsi, hqe'⟩ := hq
      · obtain ⟨c_d, hcd, hqd⟩ := Set.mem_iUnion₂.1 hdel
        obtain ⟨p, hp, hhalf⟩ := (deltaRegion_eq_union_halfPlanes hcd).1 hqd
        exact reachableIn_of_delta inst hi hcd hc (hinv.sound_I c_d hcd p hp)
          ((deltaRegion_eq_union_halfPlanes hcd).2 ⟨p, Set.mem_singleton p, hhalf⟩) hqe'
      · obtain ⟨c_b, hcb, hqp⟩ := Set.mem_iUnion₂.1 hpsi
        by_cases hceq : c_b = c
        · simp [hceq] at hqp
        · simp only [hceq, ↓reduceIte] at hqp
          obtain ⟨p, hp, t₁, t₂, ht1, ht2, rfl⟩ := mem_psi_iff.1 hqp
          exact reachableIn_of_psi inst hi hcb hc hceq (hinv.sound_IPlus c_b hcb p hp)
            (mem_psi_iff.2 ⟨p, Set.mem_singleton p, t₁, t₂, ht1, ht2, rfl⟩) hqe'
  -- Nonemptiness of `p2`: pick `c_a` nonempty in `st.I`, then `-c_a` triggers Lemma 4.2.
  have hp2_ne : ∃ c ∈ C.dirs, (p2 c).list ≠ [] := by
    obtain ⟨c_a, hca, hne_a⟩ := hinv.nonempty
    have hna : ¬ IsAdjDir C c_a (-c_a) := by
      rw [isAdjDir_iff]
      rintro (h1 | h2 | h3)
      · have := C.det2_cwPrev_pos hca; rw [← h1, det2_neg_right, det2_self, neg_zero] at this
        linarith
      · exact C.neg_ne_self_of_mem hca h2
      · have := C.det2_cwNext_neg hca; rw [← h3, det2_neg_right, det2_self, neg_zero] at this
        linarith
    refine ⟨-c_a, C.neg_mem c_a hca, (IntervalList.list_ne_nil_iff_nonempty (p2 (-c_a))).2 ?_⟩
    rcases (hp2_spec (-c_a) (C.neg_mem c_a hca)).1 with ⟨_, heq⟩ | ⟨hall, _⟩
    · rw [heq]; exact ⟨e'.base, e'.base_mem_toSet⟩
    · exact absurd (hall c_a hca hne_a) hna
  -- Time sum bounds for `p0`, `p1`, `p2`:
  have hsum_le : ∀ (B : ℕ) (f : Plane → TimeM ℕ (IntervalList e'.len)),
      (∀ c ∈ C.dirs, (f c).time ≤ B) →
      (computeAllDirsM IntervalList.empty f C.dirList).time ≤ C.card * B := by
    intro B f hf
    rw [(computeAllDirsM_spec IntervalList.empty f C.dirList).2]
    have hle := List.sum_le_length_nsmul (C.dirList.map fun c ↦ (f c).time) B fun x hx ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact hf c (C.mem_dirList_iff.1 hc)
    simpa only [List.length_map, C.dirList_length, smul_eq_mul] using hle
  have ht0 : (computeAllDirsM IntervalList.empty (computePlus0M e e' st) C.dirList).time ≤
      C.card * (4 * M + 4) := hsum_le _ _ fun c hc ↦ (hp0_spec c hc).2.2
  have ht1 : (computeAllDirsM IntervalList.empty (computePlus1M e e' st) C.dirList).time ≤
      C.card * ((C.card + 2) * (8 * M + 10)) := hsum_le _ _ fun c hc ↦ (hp1_spec c hc).2.2
  have ht2 : (computeAllDirsM IntervalList.empty (computePlus2M e e' st) C.dirList).time ≤
      C.card * ((C.card + 2) * (26 * M + 32)) := hsum_le _ _ fun c hc ↦ (hp2_spec c hc).2.2
  have hC4 : 4 ≤ C.card := C.four_le_card
  have htotal_bound :
      C.card * (4 * M + 4) + C.card * ((C.card + 2) * (8 * M + 10)) + (2 * C.card + 2) +
        C.card * ((C.card + 2) * (26 * M + 32)) ≤ 120 * C.card ^ 2 * (i + 1) := by
    have hM_eq : M = 2 * i + 1 := rfl
    rw [hM_eq]
    nlinarith
  dsimp only [e, e'] at ht0 ht1 ht2
  rw [stepStageIM_eq]
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  by_cases hany0 : C.dirList.any (fun c ↦ !(p0 c).list.isEmpty) = true
  · -- Case A: `dist' = st.dist`, `I' = p0`, `IPlus' = p1`.
    have hany0' : C.dirList.any (fun c ↦
        !((computeAllDirsM IntervalList.empty
          (computePlus0M (inst.extSeg ⟨i, by omega⟩) (inst.extSeg ⟨i + 1, by omega⟩) st)
          C.dirList).ret c).list.isEmpty) = true := hany0
    simp only [hany0', ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
    refine ⟨{
      one_le_dist := hinv.one_le_dist
      nonempty := by
        obtain ⟨c, hcl, hne_b⟩ := List.any_eq_true.1 hany0
        simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne_b
        exact ⟨c, C.mem_dirList_iff.1 hcl, hne_b⟩
      sound_I := hsound_p0
      sound_IPlus := hsound_p1
      lemma31 := fun c₁ hc1 c₂ hc2 hne q hq ↦ by
        rw [(hp0_spec c₁ hc1).1] at hq
        rw [(hp1_spec c₂ hc2).1]
        refine ⟨Or.inr (Set.mem_iUnion₂.2 ⟨c₁, hc1, ?_⟩), hq.2⟩
        simp only [hne, ↓reduceIte]
        exact PT_subset_psi hq.1
      par_full := fun c hc hpar hne ↦ by
        apply Set.Subset.antisymm ((p0 c).unionSet_subset e')
        obtain ⟨r, hr⟩ := (IntervalList.list_ne_nil_iff_nonempty (p0 c)).1 hne
        rw [(hp0_spec c hc).1] at hr
        obtain ⟨hpt, hre'⟩ := hr
        obtain ⟨p, hp, t, ht, rfl⟩ := mem_PT_iff.1 hpt
        have hp_not : p ∉ e'.toSet :=
          Set.disjoint_left.1 hdisj ((st.I c).unionSet_subset e hp)
        have hsub_ray := seg_subset_ray_of_parallel hpar hp_not hre'
          (mem_Ray_iff.2 ⟨t, ht, rfl⟩)
        intro q hq
        rw [(hp0_spec c hc).1]
        obtain ⟨t', ht', rfl⟩ := mem_Ray_iff.1 (hsub_ray hq)
        exact ⟨mem_PT_iff.2 ⟨p, hp, t', ht', rfl⟩, hq⟩
      card_bound := fun c hc ↦
        ⟨le_trans (hp0_spec c hc).2.1 (by omega), (hp1_spec c hc).2.1⟩ }, by omega⟩
  · have hany0' : C.dirList.any (fun c ↦
        !((computeAllDirsM IntervalList.empty
          (computePlus0M (inst.extSeg ⟨i, by omega⟩) (inst.extSeg ⟨i + 1, by omega⟩) st)
          C.dirList).ret c).list.isEmpty) = false := Bool.eq_false_iff.2 hany0
    simp only [hany0', Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind]
    have hp0_emp : ∀ c ∈ C.dirs, (p0 c).unionSet e' = ∅ := by
      intro c hc
      have hnil : (p0 c).list = [] := by
        by_contra hne
        apply hany0
        exact List.any_eq_true.2 ⟨c, C.mem_dirList_iff.2 hc, by
          simp [List.isEmpty_eq_false_iff.2 hne]⟩
      ext q; simp [IntervalList.mem_unionSet_iff, hnil]
    by_cases hany1 : C.dirList.any (fun c ↦ !(p1 c).list.isEmpty) = true
    · -- Case B: `dist' = st.dist + 1`, `I' = p1`, `IPlus' = p2`.
      have hany1' : C.dirList.any (fun c ↦
          !((computeAllDirsM IntervalList.empty
            (computePlus1M (inst.extSeg ⟨i, by omega⟩) (inst.extSeg ⟨i + 1, by omega⟩) st)
            C.dirList).ret c).list.isEmpty) = true := hany1
      simp only [hany1', ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
      refine ⟨{
        one_le_dist := by dsimp only; have := hinv.one_le_dist; omega
        nonempty := by
          obtain ⟨c, hcl, hne_b⟩ := List.any_eq_true.1 hany1
          simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne_b
          exact ⟨c, C.mem_dirList_iff.1 hcl, hne_b⟩
        sound_I := hsound_p1
        sound_IPlus := hsound_p2
        lemma31 := fun c₁ hc1 c₂ hc2 hne q hq ↦ by
          rw [(hp1_spec c₁ hc1).1] at hq
          rcases (hp2_spec c₂ hc2).1 with ⟨_, heq⟩ | ⟨_, heq⟩
          · rw [heq]; exact hq.2
          · rw [heq]
            refine ⟨?_, hq.2⟩
            rcases hq.1 with hpt | hpsi
            · refine Or.inr (Set.mem_iUnion₂.2 ⟨c₁, hc1, ?_⟩)
              simp only [hne, ↓reduceIte]; exact PT_subset_psi hpt
            · obtain ⟨c_a, hca, hp_psi⟩ := Set.mem_iUnion₂.1 hpsi
              by_cases hca1 : c_a = c₁
              · simp [hca1] at hp_psi
              · simp only [hca1, ↓reduceIte] at hp_psi
                by_cases hopp : c₁ = -c_a
                · -- `q ∈ ψ(I(c_a), c_a, -c_a) = PT(I(c_a), c_a) ∪ PT(I(c_a), -c_a)`;
                  -- first term is impossible because `p0 c_a = ∅`!
                  obtain ⟨p, hp, t₁, t₂, ht1, ht2, rfl⟩ := mem_psi_iff.1 hp_psi
                  by_cases ht12 : t₂ ≤ t₁
                  · exfalso
                    have hpt0 :
                        p + t₁ • c_a + t₂ • c₁ ∈ PT ((st.I c_a).unionSet e) c_a ∩ e'.toSet :=
                      ⟨mem_PT_iff.2 ⟨p, hp, t₁ - t₂, by linarith, by
                        rw [hopp]; simp [smul_neg, sub_smul]; abel⟩, hq.2⟩
                    rw [← (hp0_spec c_a hca).1, hp0_emp c_a hca] at hpt0
                    exact hpt0
                  · refine Or.inr (Set.mem_iUnion₂.2 ⟨c₁, hc1, ?_⟩)
                    simp only [hne, ↓reduceIte]
                    have hp_plus : p ∈ (st.IPlus c₁).unionSet e :=
                      hinv.lemma31 c_a hca c₁ hc1 hca1 hp
                    exact PT_subset_psi (mem_PT_iff.2 ⟨p, hp_plus, t₂ - t₁, by linarith, by
                      rw [hopp]; simp [smul_neg, sub_smul]; abel⟩)
                · exact Or.inl (Set.mem_iUnion₂.2 ⟨c_a, hca,
                    psi_subset_deltaRegion hca hc1 hopp hp_psi⟩)
        par_full := fun c hc hpar hne ↦ by
          apply Set.Subset.antisymm ((p1 c).unionSet_subset e')
          obtain ⟨r, hr⟩ := (IntervalList.list_ne_nil_iff_nonempty (p1 c)).1 hne
          rw [(hp1_spec c hc).1] at hr
          obtain ⟨hpt | hpsi, hre'⟩ := hr
          · obtain ⟨p, hp, t, ht, rfl⟩ := mem_PT_iff.1 hpt
            have hp_not : p ∉ e'.toSet :=
              Set.disjoint_left.1 hdisj ((st.IPlus c).unionSet_subset e hp)
            have hsub_ray := seg_subset_ray_of_parallel hpar hp_not hre'
              (mem_Ray_iff.2 ⟨t, ht, rfl⟩)
            intro q hq
            rw [(hp1_spec c hc).1]
            obtain ⟨t', ht', rfl⟩ := mem_Ray_iff.1 (hsub_ray hq)
            exact ⟨Or.inl (mem_PT_iff.2 ⟨p, hp, t', ht', rfl⟩), hq⟩
          · obtain ⟨c_a, hca, hqp⟩ := Set.mem_iUnion₂.1 hpsi
            by_cases hceq : c_a = c
            · simp [hceq] at hqp
            · simp only [hceq, ↓reduceIte] at hqp
              obtain ⟨p, hp, t₁, t₂, ht1, ht2, rfl⟩ := mem_psi_iff.1 hqp
              have hq1_not : p + t₁ • c_a ∉ e'.toSet := fun hin ↦ by
                have hmem : p + t₁ • c_a ∈ (p0 c_a).unionSet e' := by
                  rw [(hp0_spec c_a hca).1]
                  exact ⟨mem_PT_iff.2 ⟨p, hp, t₁, ht1, rfl⟩, hin⟩
                rw [hp0_emp c_a hca] at hmem; exact hmem
              have hsub_ray := seg_subset_ray_of_parallel hpar hq1_not hre'
                (mem_Ray_iff.2 ⟨t₂, ht2, rfl⟩)
              intro q hq
              rw [(hp1_spec c hc).1]
              obtain ⟨t₂', ht2', rfl⟩ := mem_Ray_iff.1 (hsub_ray hq)
              refine ⟨Or.inr (Set.mem_iUnion₂.2 ⟨c_a, hca, ?_⟩), hq⟩
              simp only [hceq, ↓reduceIte]
              exact mem_psi_iff.2 ⟨p, hp, t₁, t₂', ht1, ht2', rfl⟩
        card_bound := fun c hc ↦ ⟨(hp1_spec c hc).2.1, (hp2_spec c hc).2.1⟩ }, by omega⟩
    · -- Case C: `dist' = st.dist + 2`, `I' = p2`, `IPlus' = full`.
      have hany1' : C.dirList.any (fun c ↦
          !((computeAllDirsM IntervalList.empty
            (computePlus1M (inst.extSeg ⟨i, by omega⟩) (inst.extSeg ⟨i + 1, by omega⟩) st)
            C.dirList).ret c).list.isEmpty) = false := Bool.eq_false_iff.2 hany1
      simp only [hany1', Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
      have hp1_emp : ∀ c ∈ C.dirs, (p1 c).unionSet e' = ∅ := by
        intro c hc
        have hnil : (p1 c).list = [] := by
          by_contra hne
          apply hany1
          exact List.any_eq_true.2 ⟨c, C.mem_dirList_iff.2 hc, by
            simp [List.isEmpty_eq_false_iff.2 hne]⟩
        ext q; simp [IntervalList.mem_unionSet_iff, hnil]
      refine ⟨{
        one_le_dist := by dsimp only; have := hinv.one_le_dist; omega
        nonempty := hp2_ne
        sound_I := hsound_p2
        sound_IPlus := fun c hc q hq ↦ by
          simp only [IntervalList.singleton_unionSet, SubInterval.full_toSet] at hq
          obtain ⟨c_a, hca, hne_a⟩ := hinv.nonempty
          obtain ⟨p, hp⟩ := (IntervalList.list_ne_nil_iff_nonempty (st.I c_a)).1 hne_a
          exact reachableIn_add_three_general inst hi hca hc (hinv.sound_I c_a hca p hp) hq
        lemma31 := fun c₁ _ _ _ _ q hq ↦ by
          simp only [IntervalList.singleton_unionSet, SubInterval.full_toSet]
          exact (p2 c₁).unionSet_subset e' hq
        par_full := fun c hc hpar hne ↦ by
          apply Set.Subset.antisymm ((p2 c).unionSet_subset e')
          rcases (hp2_spec c hc).1 with ⟨_, heq⟩ | ⟨_, heq⟩
          · rw [heq]
          · obtain ⟨r, hr⟩ := (IntervalList.list_ne_nil_iff_nonempty (p2 c)).1 hne
            rw [heq] at hr
            obtain ⟨hdel | hpsi, hre'⟩ := hr
            · -- Impossible: `Δ(I(c_d), c_d) ∩ e' ⊆ p1(cwNext(-c_d)) ∪ p1(cwPrev(-c_d)) = ∅`!
              exfalso
              obtain ⟨c_d, hcd, hqd⟩ := Set.mem_iUnion₂.1 hdel
              rcases (mem_deltaRegion_iff).1 hqd with hL | hR
              · have hneL : c_d ≠ C.cwNext (-c_d) := fun h ↦ by
                  have := det2_self_cwNext_neg_pos hcd; rw [← h, det2_self] at this; linarith
                have hmem : r ∈ (p1 (C.cwNext (-c_d))).unionSet e' := by
                  rw [(hp1_spec _ (C.cwNext_mem _)).1]
                  refine ⟨Or.inr (Set.mem_iUnion₂.2 ⟨c_d, hcd, ?_⟩), hre'⟩
                  simp only [hneL, ↓reduceIte]; exact hL
                rw [hp1_emp _ (C.cwNext_mem _)] at hmem; exact hmem
              · have hneR : c_d ≠ C.cwPrev (-c_d) := fun h ↦ by
                  have := det2_self_cwPrev_neg_neg hcd; rw [← h, det2_self] at this; linarith
                have hmem : r ∈ (p1 (C.cwPrev (-c_d))).unionSet e' := by
                  rw [(hp1_spec _ (C.cwPrev_mem _)).1]
                  refine ⟨Or.inr (Set.mem_iUnion₂.2 ⟨c_d, hcd, ?_⟩), hre'⟩
                  simp only [hneR, ↓reduceIte]; exact hR
                rw [hp1_emp _ (C.cwPrev_mem _)] at hmem; exact hmem
            · obtain ⟨c_b, hcb, hqp⟩ := Set.mem_iUnion₂.1 hpsi
              by_cases hceq : c_b = c
              · simp [hceq] at hqp
              · simp only [hceq, ↓reduceIte] at hqp
                obtain ⟨p, hp, t₁, t₂, ht1, ht2, rfl⟩ := mem_psi_iff.1 hqp
                have hq1_not : p + t₁ • c_b ∉ e'.toSet := fun hin ↦ by
                  have hmem : p + t₁ • c_b ∈ (p1 c_b).unionSet e' := by
                    rw [(hp1_spec c_b hcb).1]
                    exact ⟨Or.inl (mem_PT_iff.2 ⟨p, hp, t₁, ht1, rfl⟩), hin⟩
                  rw [hp1_emp c_b hcb] at hmem; exact hmem
                have hsub_ray := seg_subset_ray_of_parallel hpar hq1_not hre'
                  (mem_Ray_iff.2 ⟨t₂, ht2, rfl⟩)
                intro q hq
                rw [heq]
                obtain ⟨t₂', ht2', rfl⟩ := mem_Ray_iff.1 (hsub_ray hq)
                refine ⟨Or.inr (Set.mem_iUnion₂.2 ⟨c_b, hcb, ?_⟩), hq⟩
                simp only [hceq, ↓reduceIte]
                exact mem_psi_iff.2 ⟨p, hp, t₁, t₂', ht1, ht2', rfl⟩
        card_bound := fun c hc ↦
          ⟨(hp2_spec c hc).2.1, by dsimp only; rw [IntervalList.singleton_card]; omega⟩ }, by omega⟩

/-! ### Prefix invariant, Claim 6, and $O(|C|^2 (n+1)^2)$ running time of `runStageIM` -/

/-- Specification of `runStagePrefixM`: preserves `StageILayerInv` for every layer `0 ≤ j ≤ k`,
preserves recurrence `layers (j+1) = stepStageIM ... (layers j)`, and runs in
`≤ 120 * C.card ^ 2 * k ^ 2 + C.card + 1` ticks. -/
public theorem runStagePrefixM_spec {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    (hne_st : n = 0 → inst.s ≠ inst.t) (k : ℕ) (hk : k ≤ n + 1) :
    (∀ j : Fin (k + 1), StageILayerInv inst j.1 (by omega) ((runStagePrefixM inst k hk).ret j)) ∧
    (∀ (j : ℕ) (hj : j < k),
      (runStagePrefixM inst k hk).ret ⟨j + 1, by omega⟩ =
        (stepStageIM (inst.extSeg ⟨j, by omega⟩) (inst.extSeg ⟨j + 1, by omega⟩)
          ((runStagePrefixM inst k hk).ret ⟨j, by omega⟩)).ret) ∧
    (runStagePrefixM inst k hk).time ≤ 120 * C.card ^ 2 * k ^ 2 + C.card + 1 := by
  induction k with
  | zero =>
    rw [runStagePrefixM_zero_eq]
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      add_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and]
    refine ⟨fun j ↦ ?_, by omega⟩
    rcases j with ⟨jv, hjv⟩
    have hj0 : jv = 0 := by omega
    subst hj0
    rw [castLayerState_rfl]
    exact initLayer0_inv inst
  | succ k ih =>
    obtain ⟨hinv_prev, hstep_prev, htime_prev⟩ := ih (by omega)
    let prev := (runStagePrefixM inst k (by omega)).ret
    have hstep := stepStageIM_spec inst hne_st (by omega : k ≤ n)
      (prev ⟨k, Nat.lt_succ_self k⟩) (hinv_prev ⟨k, Nat.lt_succ_self k⟩)
    rw [runStagePrefixM_succ_eq]
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · by_cases hjk : j.1 ≤ k
      · simp only [hjk, ↓reduceDIte]
        exact hinv_prev ⟨j.1, Nat.lt_succ_of_le hjk⟩
      · rcases j with ⟨jv, hjv⟩
        dsimp only at hjk ⊢
        simp only [hjk, ↓reduceDIte]
        have hjeq : jv = k + 1 := by omega
        subst hjeq
        rw [castLayerState_rfl]
        exact hstep.1
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq
      · have h1 : j + 1 ≤ k := by omega
        have h2 : j ≤ k := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact hstep_prev j hlt
      · subst j
        have h1 : ¬ (k + 1 ≤ k) := by omega
        have h2 : k ≤ k := le_rfl
        simp only [h1, h2, ↓reduceDIte, castLayerState_rfl]
    · have ht1 := htime_prev
      have ht2 := hstep.2
      dsimp only [prev] at ht2
      have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      have hmul : 120 * C.card ^ 2 * (k + 1) ^ 2 =
          120 * C.card ^ 2 * k ^ 2 + 120 * C.card ^ 2 * (2 * k + 1) := by nlinarith
      have hge : 120 * C.card ^ 2 * (k + 1) ≤ 120 * C.card ^ 2 * (2 * k + 1) := by nlinarith
      omega

/-- **Claim 6** (`main.tex:565-568`, ):
for every `0 ≤ i ≤ n + 1` and every `c_j ∈ C`, `|I(e_i, c_j)| ≤ 2i + 1` and
`|I^+(e_i, c_j)| ≤ 2i + 1`. -/
public theorem claim6_interval_count_bounds {C : OrientationSet} {n : ℕ}
    (inst : ProblemInstance C n) (hne_st : n = 0 → inst.s ≠ inst.t)
    (i : Fin (n + 2)) {c_j : Plane} (hcj : c_j ∈ C.dirs) :
    (((runStageIM inst).ret i).I c_j).card ≤ 2 * i.1 + 1 ∧
    (((runStageIM inst).ret i).IPlus c_j).card ≤ 2 * i.1 + 1 := by
  rw [runStageIM_eq]
  exact ((runStagePrefixM_spec inst hne_st (n + 1) le_rfl).1 i).card_bound c_j hcj

/-- **Stage I $O(|C|^2 (n+1)^2)$ running-time bound** (`main.tex:597-602`). -/
public theorem runStageIM_time_le {C : OrientationSet} {n : ℕ} (inst : ProblemInstance C n)
    (hne_st : n = 0 → inst.s ≠ inst.t) :
    (runStageIM inst).time ≤ 122 * C.card ^ 2 * (n + 1) ^ 2 := by
  rw [runStageIM_eq]
  have ht := (runStagePrefixM_spec inst hne_st (n + 1) le_rfl).2.2
  have hC4 : 4 ≤ C.card := C.four_le_card
  have hn1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  nlinarith


end Papers.arxiv_2302_06776
