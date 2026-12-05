module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Hasheminejad, Pouria Ramazi,
   "Equilibration of Coordinating Imitation and Best-Response Dynamics", arXiv:2306.03243 (v1),
   https://arxiv.org/abs/2306.03243v1, DOI: https://doi.org/10.1109/LCSYS.2023.3292049. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03243.BranchPeriod

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Equilibration of Starlike and Sparse-Tree Populations

This file proves the main equilibration theorems of `arXiv:2306.03243v1` for starlike networks
(`lem_starlike_branchingAgent`, `prop_starlike`, Section 3.3, `main.tex:496-628`) and sparse-tree
networks (`th_sparseThree`, Section 3.4, `main.tex:235-237, 640-663`), together with concrete
non-vacuity instantiations (`exampleSparseTree`, `exampleTwoBranchSparseTree`).

## Main declarations

- `lem_starlike_branchingAgent`: Lemma `lem_starlike_branchingAgent` (`main.tex:496-502`), showing
  that a starlike tree equilibrates whenever its branching agent switches only finitely many times.
- `prop_starlike`: Proposition `prop_starlike` (`main.tex:510-513`), showing that every starlike
  tree equilibrates under coordinating best-response and imitation dynamics with an arbitrary
  persistent activation sequence.
- `th_sparseThree`: Theorem `th_sparseThree` (`main.tex:235-237`), showing that every sparse tree
  (every two distinct branching agents lie at distance strictly greater than `2`) equilibrates
  under coordinating best-response and imitation dynamics with an arbitrary persistent activation
  sequence.
- `exampleSparseTree`, `exampleTwoBranchSparseTree`, `exampleSparseTree_equilibrates`,
  `exampleTwoBranchSparseTree_equilibrates`: concrete finite sparse trees (one with a single
  branching agent and one with two branching agents at distance `3`) verifying joint hypothesis
  satisfiability.

## Source correspondence

Formalizes Section 3.3 (`sec_starlikes`, `main.tex:496-628`) and Section 3.4 (`main.tex:634-663`)
together with Theorem `th_sparseThree` (`main.tex:235-237`) of `arXiv:2306.03243v1`.

## Formalization Notes

None in the declarations of this file.
-/

public section

namespace Papers.arxiv_2306_03243

/-! ### 1. Periodic settling of branching agents implies full periodic equilibrium -/

private theorem isStarlike_unique_branching {V : Type*} {G : SimpleGraph V}
    (hSt : G.IsStarlike) {r y : V} (hr : G.IsBranchVertex r) (hy : G.IsBranchVertex y) :
    y = r :=
  hSt.subsingleton_branchVertexSet hy hr

private theorem isStarlike_not_branching_of_ne {V : Type*} {G : SimpleGraph V}
    (hSt : G.IsStarlike) {r y : V} (hr : G.IsBranchVertex r) (hne : y ≠ r) :
    ¬ G.IsBranchVertex y :=
  fun hy ↦ hne (isStarlike_unique_branching hSt hr hy)

private theorem eq_active_of_succ_ne {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) {t : ℕ} {v : V}
    (hsw : trajectory G π rule a x₀ (t + 1) v ≠ trajectory G π rule a x₀ t v) :
    a t = v :=
  (eq_active_of_trajectory_succ_ne G π rule a x₀ hsw).symm

private theorem trajectory_succ_eq_other_of_succ_ne {V : Type*} [Fintype V]
    (G : SimpleGraph V) (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule)
    (a : ℕ → V) (x₀ : V → Strategy) {t : ℕ} {v : V}
    (hsw : trajectory G π rule a x₀ (t + 1) v ≠ trajectory G π rule a x₀ t v) :
    trajectory G π rule a x₀ (t + 1) v = (trajectory G π rule a x₀ t v).other := by
  have hact := eq_active_of_succ_ne G π rule a x₀ hsw
  rw [trajectory_succ, hact, step_self] at hsw ⊢
  exact Strategy.ne_iff_eq_other.mp hsw

private theorem trajectory_eq_of_no_switch {V : Type*} [Fintype V]
    (G : SimpleGraph V) (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule)
    (a : ℕ → V) (x₀ : V → Strategy) (v : V) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂)
    (hno : ∀ t, t₁ ≤ t → t < t₂ →
      trajectory G π rule a x₀ (t + 1) v = trajectory G π rule a x₀ t v) :
    trajectory G π rule a x₀ t₂ v = trajectory G π rule a x₀ t₁ v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact (hno (t₁ + k) (by omega) (by omega)).trans
      (ih (by omega) fun t ht1 ht2 ↦ hno t ht1 (by omega))

private theorem branchPath_endPt_ncard_le_one_of_not_branching {V : Type*} {G : SimpleGraph V}
    {r w : V} (B : BranchPath G r w) (hnb : ¬ G.IsBranchVertex B.endPt) :
    (G.neighborSet B.endPt).ncard ≤ 1 := by
  have h2 := B.two_le_len
  rcases B.end_leaf_or_branching (by omega) with h1 | hbr
  · rw [B.endPt_eq]; omega
  · rw [B.endPt_eq] at hnb; exact absurd hbr hnb

private theorem no_switch_w_at_max_cnt_of_periodic {V : Type*} [Fintype V]
    {G : SimpleGraph V} {π : V → Matrix Strategy Strategy ℝ}
    (rule : V → UpdateRule) (hπ : ∀ w, IsCoordinatingPayoff (π w))
    (b : ℕ → V) (x₀ : V → Strategy) {t₀ T_per : ℕ} (hT_pos : 1 ≤ T_per)
    (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t)
    (hper_x : ∀ t ≥ t₀, trajectory G π rule b x₀ (t + T_per) = trajectory G π rule b x₀ t)
    {r w : V} (B : BranchPath G r w)
    (hr_fix : ∀ t ≥ t₀,
      trajectory G π rule b x₀ (t + 1) r = trajectory G π rule b x₀ t r)
    (hend_fix : (G.neighborSet B.endPt).ncard ≤ 1 ∨
      ∀ t ≥ t₀,
        trajectory G π rule b x₀ (t + 1) B.endPt = trajectory G π rule b x₀ t B.endPt)
    (hz_deg : ∀ h3 : 2 < B.len, (G.neighborSet (B.vert ⟨2, h3⟩)).ncard ≤ 2)
    {t₁ : ℕ} (ht₁ : t₀ ≤ t₁)
    (ht₁_max : ∀ t ≥ t₀,
      neighborStrategyCount G (trajectory G π rule b x₀ t) r (trajectory G π rule b x₀ t₀ r) ≤
        neighborStrategyCount G (trajectory G π rule b x₀ t₁) r (trajectory G π rule b x₀ t₀ r))
    (ht₁_w : trajectory G π rule b x₀ t₁ w = trajectory G π rule b x₀ t₀ r)
    (hsw1 : trajectory G π rule b x₀ (t₁ + 1) w ≠ trajectory G π rule b x₀ t₁ w) :
    False := by
  let traj := trajectory G π rule b x₀
  let C₀ := traj t₀ r
  have h2 := B.two_le_len
  have hper_mul : ∀ n : ℕ, ∀ t ≥ t₀,
      b (t + n * T_per) = b t ∧ traj (t + n * T_per) = traj t := by
    intro n; induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      have h1 := ih t ht
      rw [show t + (n + 1) * T_per = (t + n * T_per) + T_per by ring]
      exact ⟨(hper_b _ (by omega)).trans h1.1, (hper_x _ (by omega)).trans h1.2⟩
  have hr_eq : ∀ t ≥ t₀, traj t r = C₀ := fun t ht ↦
    trajectory_eq_of_no_switch G π rule b x₀ r ht fun s hs _ ↦ hr_fix s hs
  have hb_t1 : b t₁ = w := eq_active_of_succ_ne G π rule b x₀ hsw1
  have hsw1_upd : updateAgent G π rule w (traj t₁) ≠ traj t₁ w := by
    simpa [traj, trajectory_succ, hb_t1] using hsw1
  by_cases hm2 : B.len = 2
  · have hlast_eq : B.vert ⟨1, by omega⟩ = B.endPt := by
      rw [B.endPt_eq]
      refine congrArg B.vert (Fin.ext ?_); change 1 = B.len - 1; omega
    have hw_end : w = B.endPt := (B.vert_one (by omega)).symm.trans hlast_eq
    rcases hend_fix with hleaf | hfix_end
    · obtain ⟨z₀, hadj_wz, hz₀_oth⟩ := exists_adj_eq_other_of_updateAgent_ne G (hπ w) hsw1_upd
      have hz₀_r : z₀ = r := by
        by_contra hne
        have hsub : ({r, z₀} : Set V) ⊆ G.neighborSet w := fun v hv ↦ by
          rcases hv with rfl | rfl
          · exact (B.vert_zero (by omega) ▸ B.vert_one (by omega) ▸
              B.adj 0 (by omega) (by omega)).symm
          · exact hadj_wz
        have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_pair (fun h ↦ hne h.symm), hw_end] at hcard
        omega
      change traj t₁ z₀ = (traj t₁ w).other at hz₀_oth
      change traj t₁ w = C₀ at ht₁_w
      rw [hz₀_r, hr_eq t₁ ht₁, ht₁_w] at hz₀_oth
      exact Strategy.ne_other C₀ hz₀_oth
    · exact hsw1 (hw_end ▸ hfix_end t₁ ht₁)
  · have h3 : 2 < B.len := by omega
    let v := B.vert
    have hv : AdmitsLinearGraph G v := B.admitsLinearGraph
    have hnum_anti : ∀ t ≥ t₀, numSections (traj (t + 1) ∘ v) ≤ numSections (traj t ∘ v) := by
      intro t ht
      refine numSections_trajectory_succ_le_of_admitsLinearGraph G rule hπ hv b x₀ t ?_ ?_
      · intro hm; right; change traj (t + 1) (B.vert ⟨0, hm⟩) = traj t (B.vert ⟨0, hm⟩)
        rw [B.vert_zero hm]; exact hr_fix t ht
      · intro hm
        have hlast_eq : v ⟨B.len - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = B.endPt := by
          rw [B.endPt_eq]
        rw [hlast_eq]
        exact hend_fix.imp_right fun h ↦ h t ht
    have hnum_le_of_le : ∀ s₁ s₂, t₀ ≤ s₁ → s₁ ≤ s₂ →
        numSections (traj s₂ ∘ v) ≤ numSections (traj s₁ ∘ v) := by
      intro s₁ s₂ hs1 h12
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc]
        exact (hnum_anti (s₁ + k) (by omega)).trans (ih (by omega))
    have hnum_const : ∀ t ≥ t₀, numSections (traj t ∘ v) = numSections (traj t₀ ∘ v) := by
      intro t ht
      have hle1 := hnum_le_of_le t₀ t le_rfl ht
      have hmul_le : t - t₀ + 1 ≤ (t - t₀ + 1) * T_per := Nat.le_mul_of_pos_right _ hT_pos
      have hq : t ≤ t₀ + (t - t₀ + 1) * T_per := by omega
      have hle2 := hnum_le_of_le t (t₀ + (t - t₀ + 1) * T_per) ht hq
      rw [(hper_mul (t - t₀ + 1) t₀ le_rfl).2] at hle2
      exact le_antisymm hle1 hle2
    have hw_sw_succ : traj (t₁ + 1) w = C₀.other := by
      have hs := trajectory_succ_eq_other_of_succ_ne G π rule b x₀ hsw1
      change traj (t₁ + 1) w = (traj t₁ w).other at hs
      change traj t₁ w = C₀ at ht₁_w
      rwa [ht₁_w] at hs
    let S_w := (Finset.Ico (t₁ + 1) (t₁ + 1 + T_per)).filter fun t ↦ traj (t + 1) w ≠ traj t w
    have hSw_ne : S_w.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hnot_mem : t₁ + T_per ∉ S_w := by simp [hempty]
      simp only [S_w, Finset.mem_filter, Finset.mem_Ico, not_and, not_not] at hnot_mem
      have hstep := hnot_mem ⟨by omega, by omega⟩
      have h1 : traj (t₁ + T_per + 1) w = traj (t₁ + 1) w := by
        rw [show t₁ + T_per + 1 = (t₁ + 1) + T_per by omega]
        exact congrFun (hper_x (t₁ + 1) (by omega)) w
      have h2' : traj (t₁ + T_per) w = traj t₁ w := congrFun (hper_x t₁ ht₁) w
      rw [h1, h2', hw_sw_succ] at hstep
      change C₀.other = traj t₁ w at hstep
      change traj t₁ w = C₀ at ht₁_w
      rw [ht₁_w] at hstep
      exact Strategy.other_ne C₀ hstep
    let t₂ := S_w.min' hSw_ne
    have ht₂_mem := Finset.mem_filter.mp (Finset.min'_mem S_w hSw_ne)
    have ht₂_gt : t₁ < t₂ := by have := (Finset.mem_Ico.mp ht₂_mem.1).1; omega
    have hsw2 : traj (t₂ + 1) w ≠ traj t₂ w := ht₂_mem.2
    have hb_t2 : b t₂ = w := eq_active_of_succ_ne G π rule b x₀ hsw2
    have hsw2_upd : updateAgent G π rule w (traj t₂) ≠ traj t₂ w := by
      simpa [traj, trajectory_succ, hb_t2] using hsw2
    have ht₂_w : traj t₂ w = C₀.other := by
      refine (trajectory_eq_of_no_switch G π rule b x₀ w (by omega) fun t h1 h2 ↦ ?_).trans
        hw_sw_succ
      have hnot : t ∉ S_w := fun hm ↦ by
        have := Finset.min'_le S_w t hm; change t₂ ≤ t at this; omega
      simp only [S_w, Finset.mem_filter, Finset.mem_Ico, not_and, not_not] at hnot
      exact hnot ⟨h1, by have := (Finset.mem_Ico.mp ht₂_mem.1).2; omega⟩
    let z := v ⟨2, h3⟩
    have hadj_rw : G.Adj r w := by
      have ha := B.adj 0 (by omega) (by omega)
      rwa [B.vert_zero (by omega), B.vert_one (by omega)] at ha
    have hadj_wz : G.Adj w z := by
      have ha := B.adj 1 (by omega) h3
      rwa [B.vert_one (by omega)] at ha
    have hdeg_w : (G.neighborSet w).ncard = 2 := by
      rw [← B.vert_one (by omega)]; exact B.interior_ncard 1 (by omega) (by omega) h3
    have hne_rz : r ≠ z := fun h ↦ by
      have hv := congrArg Fin.val (B.injective ((B.vert_zero (by omega)).trans h))
      dsimp at hv; omega
    have hz_t1 : traj t₁ z = C₀.other := by
      by_contra hz_not
      have hz_C0 : traj t₁ z = C₀ := (Strategy.eq_or_eq_other C₀ (traj t₁ z)).resolve_right hz_not
      obtain ⟨u', hadj_wu, hu'_oth⟩ := exists_adj_eq_other_of_updateAgent_ne G (hπ w) hsw1_upd
      change traj t₁ u' = (traj t₁ w).other at hu'_oth
      change traj t₁ w = C₀ at ht₁_w
      rw [ht₁_w] at hu'_oth
      have hu'_ne_r : u' ≠ r := fun h ↦ by
        rw [h, hr_eq t₁ ht₁] at hu'_oth; exact Strategy.ne_other C₀ hu'_oth
      have hu'_ne_z : u' ≠ z := fun h ↦ by
        rw [h, hz_C0] at hu'_oth; exact Strategy.ne_other C₀ hu'_oth
      have hsub : ({r, z, u'} : Set V) ⊆ G.neighborSet w := fun q hq ↦ by
        rcases hq with rfl | rfl | rfl
        · exact hadj_rw.symm
        · exact hadj_wz
        · exact hadj_wu
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair (Ne.symm hu'_ne_z)] at hcard
      · omega
      · simp [hne_rz, hu'_ne_r.symm]
    have hz_t2 : traj t₂ z = C₀.other := by
      by_contra hz_not
      have hz_C0 : traj t₂ z = C₀ := (Strategy.eq_or_eq_other C₀ (traj t₂ z)).resolve_right hz_not
      have hv1_eq : v ⟨1, by omega⟩ = w := B.vert_one (by omega)
      have hv0_eq : v ⟨0, by omega⟩ = r := B.vert_zero (by omega)
      have hv2_eq : v ⟨2, h3⟩ = z := rfl
      let x := traj t₂
      let x' := traj (t₂ + 1)
      have hupd : ∀ q : Fin B.len,
          (x' ∘ v) q = if q = ⟨1, by omega⟩ then C₀ else (x ∘ v) q := by
        intro q
        change traj (t₂ + 1) (v q) = _
        by_cases hq1 : q = ⟨1, by omega⟩
        · subst hq1
          simp only [↓reduceIte]
          rw [hv1_eq]
          have hs := trajectory_succ_eq_other_of_succ_ne G π rule b x₀ hsw2
          change traj (t₂ + 1) w = (traj t₂ w).other at hs
          rw [hs, ht₂_w, Strategy.other_other]
        · simp only [hq1, ↓reduceIte]
          refine trajectory_succ_of_ne G π rule b x₀ t₂ ?_
          rw [hb_t2, ← hv1_eq]
          exact fun h ↦ hq1 (B.injective h)
      have hadj_sw : updateAgent G π rule (v ⟨1, by omega⟩) x ≠ x (v ⟨1, by omega⟩) := by
        rwa [hv1_eq]
      have hne_end0 : b t₂ ≠ v ⟨0, by omega⟩ := by
        rw [hb_t2, hv0_eq]; exact G.ne_of_adj hadj_rw.symm
      have hne_endL : b t₂ ≠ v ⟨B.len - 1, by omega⟩ := by
        rw [hb_t2]
        intro hEq
        have hEq' : v ⟨1, by omega⟩ = v ⟨B.len - 1, by omega⟩ := hv1_eq.trans hEq
        have hv_eq := congrArg Fin.val (B.injective hEq')
        dsimp at hv_eq; omega
      have hno0 : traj (t₂ + 1) (v ⟨0, by omega⟩) = traj t₂ (v ⟨0, by omega⟩) :=
        trajectory_succ_of_ne G π rule b x₀ t₂ hne_end0.symm
      have hnoL : traj (t₂ + 1) (v ⟨B.len - 1, by omega⟩) = traj t₂ (v ⟨B.len - 1, by omega⟩) :=
        trajectory_succ_of_ne G π rule b x₀ t₂ hne_endL.symm
      have hcases := (step_admitsLinearGraph_cases G rule hπ h2 hv (b t₂) x
        (fun h ↦ absurd h hne_end0) (fun h ↦ absurd h hne_endL)).2
      have hx'_eq : step G π rule (b t₂) x = x' := rfl
      rw [hx'_eq] at hcases
      rcases hcases (by
          have hc1 := hnum_const (t₂ + 1) (by omega)
          have hc2 := hnum_const t₂ (by omega)
          exact hc1.trans hc2.symm) with heq_v | ⟨i, _, _, hi_eq, hdiff, _⟩
      · have h0 := congrFun heq_v ⟨1, by omega⟩
        change traj (t₂ + 1) (v ⟨1, by omega⟩) = traj t₂ (v ⟨1, by omega⟩) at h0
        rw [hv1_eq] at h0
        exact hsw2 h0
      · have hi1 : i = ⟨1, by omega⟩ := by
          have hb_eq : v i = v ⟨1, by omega⟩ := hi_eq.symm.trans (hb_t2.trans hv1_eq.symm)
          exact B.injective hb_eq
        have h0 : x (v ⟨0, by omega⟩) = C₀ := by
          change traj t₂ (v ⟨0, by omega⟩) = C₀; rw [hv0_eq]; exact hr_eq t₂ (by omega)
        have h2' : x (v ⟨2, h3⟩) = C₀ := by
          change traj t₂ (v ⟨2, h3⟩) = C₀; rw [hv2_eq]; exact hz_C0
        have hidx0 : (⟨i.val - 1, by omega⟩ : Fin B.len) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [hi1])
        have hidx2 : (⟨i.val + 1, by omega⟩ : Fin B.len) = ⟨2, h3⟩ :=
          Fin.ext (by simp [hi1])
        rw [hidx0, hidx2] at hdiff
        exact hdiff (h0.trans h2'.symm)
    have hu_le : utility G π r (traj t₂) ≤ utility G π r (traj t₁) := by
      rw [utility_le_utility_iff G (hπ r) ((hr_eq t₂ (by omega)).trans (hr_eq t₁ ht₁).symm),
        hr_eq t₂ (by omega), hr_eq t₁ ht₁]
      exact ht₁_max t₂ (by omega)
    have hno := not_tendToSwitch_of_tendToSwitch_deg_le_two G hπ (hz_deg h3) hdeg_w
      hadj_wz.symm hadj_rw.symm (Ne.symm hne_rz) hz_t2 ht₂_w
      ((hr_eq t₂ (by omega)).trans (Strategy.other_other C₀).symm)
      hz_t1 (ht₁_w.trans (Strategy.other_other C₀).symm)
      ((hr_eq t₁ ht₁).trans (Strategy.other_other C₀).symm) hu_le hsw2_upd
    exact hsw1_upd hno

private theorem neighbors_fixed_of_branching_fixed_periodic {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) {π : V → Matrix Strategy Strategy ℝ}
    (rule : V → UpdateRule) (hπ : ∀ w, IsCoordinatingPayoff (π w))
    (b : ℕ → V) (x₀ : V → Strategy) {t₀ T_per : ℕ} (hT_pos : 1 ≤ T_per)
    (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t)
    (hper_x : ∀ t ≥ t₀, trajectory G π rule b x₀ (t + T_per) = trajectory G π rule b x₀ t)
    {r : V}
    (hr_fix : ∀ t ≥ t₀,
      trajectory G π rule b x₀ (t + 1) r = trajectory G π rule b x₀ t r)
    (hbr_ends : ∀ (w : V) (hadj : G.Adj r w),
      let B := branchPath hG hadj
      ((G.neighborSet B.endPt).ncard ≤ 1 ∨
        ∀ t ≥ t₀, trajectory G π rule b x₀ (t + 1) B.endPt = trajectory G π rule b x₀ t B.endPt) ∧
      (∀ h3 : 2 < B.len, (G.neighborSet (B.vert ⟨2, h3⟩)).ncard ≤ 2)) :
    ∀ w, G.Adj r w → ∀ t ≥ t₀,
      trajectory G π rule b x₀ (t + 1) w = trajectory G π rule b x₀ t w := by
  classical
  let traj := trajectory G π rule b x₀
  let C₀ := traj t₀ r
  let cnt : ℕ → ℕ := fun t ↦ neighborStrategyCount G (traj t) r C₀
  have hI_ne : (Finset.Ico t₀ (t₀ + T_per)).Nonempty :=
    ⟨t₀, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨t_max, ht_max_I, hmax⟩ := Finset.exists_max_image (Finset.Ico t₀ (t₀ + T_per)) cnt hI_ne
  have hper_mul : ∀ n : ℕ, ∀ t ≥ t₀,
      b (t + n * T_per) = b t ∧ traj (t + n * T_per) = traj t := by
    intro n; induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      have h1 := ih t ht
      rw [show t + (n + 1) * T_per = (t + n * T_per) + T_per by ring]
      exact ⟨(hper_b _ (by omega)).trans h1.1, (hper_x _ (by omega)).trans h1.2⟩
  have hper_mod : ∀ t ≥ t₀, ∃ t' ∈ Finset.Ico t₀ (t₀ + T_per), traj t' = traj t := by
    intro t ht
    let q := (t - t₀) / T_per
    let r' := (t - t₀) % T_per
    have hq_eq : t₀ + r' + q * T_per = t := by
      have hdiv := Nat.div_add_mod (t - t₀) T_per
      have hmul : q * T_per = T_per * q := Nat.mul_comm q T_per
      dsimp only [q, r'] at hmul ⊢
      omega
    obtain ⟨_, hx_eq⟩ := hper_mul q (t₀ + r') (by omega)
    rw [hq_eq] at hx_eq
    exact ⟨t₀ + r', Finset.mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) _⟩,
      hx_eq.symm⟩
  have hmax_all : ∀ t ≥ t₀, cnt t ≤ cnt t_max := fun t ht ↦ by
    obtain ⟨t', ht'_I, hx_eq⟩ := hper_mod t ht
    simpa [cnt, hx_eq] using hmax t' ht'_I
  have ht_max_ge : t₀ ≤ t_max := (Finset.mem_Ico.mp ht_max_I).1
  have hcnt_const : ∀ t ≥ t_max, cnt t = cnt t_max := by
    suffices hstep : ∀ k : ℕ, cnt (t_max + k) = cnt t_max by
      intro t ht; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; exact hstep k
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      by_contra hne
      let t₁ := t_max + k
      have ht₁_ge : t₀ ≤ t₁ := by omega
      have ht₁_max : ∀ t ≥ t₀, cnt t ≤ cnt t₁ := fun t ht ↦ by
        change cnt t ≤ cnt (t_max + k)
        rw [ih]; exact hmax_all t ht
      have hdiff_cnt : cnt (t₁ + 1) ≠ cnt t₁ := by
        intro hEq; rw [← Nat.add_assoc] at hne; exact hne (hEq.trans ih)
      have hex_w : ∃ w, G.Adj r w ∧ traj t₁ w ≠ traj (t₁ + 1) w := by
        by_contra hno
        push Not at hno
        exact hdiff_cnt (neighborStrategyCount_congr G fun w hw ↦ (hno w hw).symm)
      obtain ⟨w, hadj_rw, hsw1⟩ := hex_w
      have hsw1' : traj (t₁ + 1) w ≠ traj t₁ w := hsw1.symm
      have hb_t1 : b t₁ = w := eq_active_of_succ_ne G π rule b x₀ hsw1'
      have hoth1 : traj (t₁ + 1) w = (traj t₁ w).other :=
        trajectory_succ_eq_other_of_succ_ne G π rule b x₀ hsw1'
      have ht₁_w : traj t₁ w = C₀ := by
        by_contra hnot_C0
        have hw_oth : traj t₁ w = C₀.other := Strategy.ne_iff_eq_other.mp hnot_C0
        have hw_C0' : traj (t₁ + 1) w = C₀ := by rw [hoth1, hw_oth, Strategy.other_other]
        have hcnt_gt : cnt (t₁ + 1) = cnt t₁ + 1 := by
          dsimp [cnt]
          rw [neighborStrategyCount_eq_card_filter, neighborStrategyCount_eq_card_filter]
          have hw_mem : w ∈ G.neighborFinset r := (G.mem_neighborFinset r w).mpr hadj_rw
          have hf : (G.neighborFinset r).filter (fun z ↦ traj (t₁ + 1) z = C₀) =
              insert w ((G.neighborFinset r).filter (fun z ↦ traj t₁ z = C₀)) := by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert]
            by_cases hzw : z = w
            · subst hzw; simp [hw_mem, hw_C0', hw_oth]
            · have hnz : traj (t₁ + 1) z = traj t₁ z :=
                trajectory_succ_of_ne G π rule b x₀ t₁ (hb_t1 ▸ hzw)
              simp only [hzw, false_or, hnz]
          rw [hf, Finset.card_insert_of_notMem (by simp [hw_oth])]
        have := ht₁_max (t₁ + 1) (by omega)
        omega
      obtain ⟨hend_fix, hz_deg⟩ := hbr_ends w hadj_rw
      exact no_switch_w_at_max_cnt_of_periodic rule hπ b x₀ hT_pos hper_b hper_x
        (branchPath hG hadj_rw) hr_fix hend_fix hz_deg ht₁_ge ht₁_max ht₁_w hsw1'
  have hcnt_all : ∀ t ≥ t₀, cnt t = cnt t_max := by
    intro t ht
    obtain ⟨q, hq⟩ : ∃ q, t_max ≤ t + q * T_per := ⟨t_max, by nlinarith⟩
    have h1 := hcnt_const (t + q * T_per) hq
    rw [show cnt (t + q * T_per) = cnt t from by dsimp [cnt]; rw [(hper_mul q t ht).2]] at h1
    exact h1
  intro w hadj_rw t ht
  by_contra hsw
  have hb_t : b t = w := eq_active_of_succ_ne G π rule b x₀ hsw
  have hoth := trajectory_succ_eq_other_of_succ_ne G π rule b x₀ hsw
  rcases Strategy.eq_or_eq_other C₀ (traj t w) with hw_C0 | hw_oth
  · have hcnt_eq : cnt (t + 1) + 1 = cnt t := by
      dsimp [cnt]
      rw [neighborStrategyCount_eq_card_filter, neighborStrategyCount_eq_card_filter]
      have hw_mem : w ∈ G.neighborFinset r := (G.mem_neighborFinset r w).mpr hadj_rw
      have hf : (G.neighborFinset r).filter (fun z ↦ traj t z = C₀) =
          insert w ((G.neighborFinset r).filter (fun z ↦ traj (t + 1) z = C₀)) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hzw : z = w
        · subst hzw
          have hsw' : traj (t + 1) z ≠ C₀ := by
            change traj (t + 1) z = (traj t z).other at hoth
            rw [hoth, hw_C0]; exact Strategy.other_ne _
          simp [hw_mem, hw_C0, hsw']
        · have hnz : traj (t + 1) z = traj t z :=
            trajectory_succ_of_ne G π rule b x₀ t (hb_t ▸ hzw)
          simp only [hzw, false_or, hnz]
      have hnotin : w ∉ (G.neighborFinset r).filter (fun z ↦ traj (t + 1) z = C₀) := by
        simp only [Finset.mem_filter, not_and]
        intro _
        change traj (t + 1) w = (traj t w).other at hoth
        rw [hoth, hw_C0]; exact Strategy.other_ne _
      rw [hf, Finset.card_insert_of_notMem hnotin]
    have h1 := hcnt_all (t + 1) (by omega)
    have h2 := hcnt_all t ht
    omega
  · have hcnt_eq : cnt (t + 1) = cnt t + 1 := by
      dsimp [cnt]
      rw [neighborStrategyCount_eq_card_filter, neighborStrategyCount_eq_card_filter]
      have hw_mem : w ∈ G.neighborFinset r := (G.mem_neighborFinset r w).mpr hadj_rw
      have hw_C0' : traj (t + 1) w = C₀ := by
        change traj (t + 1) w = (traj t w).other at hoth
        rw [hoth, hw_oth, Strategy.other_other]
      have hf : (G.neighborFinset r).filter (fun z ↦ traj (t + 1) z = C₀) =
          insert w ((G.neighborFinset r).filter (fun z ↦ traj t z = C₀)) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hzw : z = w
        · subst hzw; simp [hw_mem, hw_oth, hw_C0']
        · have hnz : traj (t + 1) z = traj t z :=
            trajectory_succ_of_ne G π rule b x₀ t (hb_t ▸ hzw)
          simp only [hzw, false_or, hnz]
      rw [hf, Finset.card_insert_of_notMem (by simp [hw_oth])]
    have h1 := hcnt_all (t + 1) (by omega)
    have h2 := hcnt_all t ht
    omega

private theorem branchPath_tail_eventually_const_of_w_fixed {V : Type*} [Fintype V]
    {G : SimpleGraph V} {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w)) {r w : V} (B : BranchPath G r w)
    (a : ℕ → V) (x₀ : V → Strategy) {T₀ : ℕ}
    (hw_fix : ∀ t ≥ T₀,
      trajectory G π rule a x₀ (t + 1) w = trajectory G π rule a x₀ t w)
    (hend_fix : (G.neighborSet B.endPt).ncard ≤ 1 ∨
      ∀ t ≥ T₀,
        trajectory G π rule a x₀ (t + 1) B.endPt = trajectory G π rule a x₀ t B.endPt)
    (hdeg_all : ∀ i : Fin B.len, 0 < i.val → (G.neighborSet (B.vert i)).ncard ≤ 2) :
    ∃ T ≥ T₀, ∀ t ≥ T, ∀ i : Fin B.len, 0 < i.val →
      trajectory G π rule a x₀ t (B.vert i) = trajectory G π rule a x₀ T (B.vert i) := by
  let traj := trajectory G π rule a x₀
  have h2 := B.two_le_len
  let m := B.len - 1
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  let v : Fin m → V := fun q ↦ B.vert ⟨1 + q.val, by have hq := q.isLt; dsimp [m] at hq; omega⟩
  have hv : AdmitsLinearGraph G v := B.admitsLinearGraph_tail 1 (by omega)
  have hdeg : ∀ q : Fin m, (G.neighborSet (v q)).ncard ≤ 2 := fun q ↦ by
    have hq := q.isLt
    change q.val < B.len - 1 at hq
    exact hdeg_all ⟨1 + q.val,
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hq 1) (Nat.add_sub_of_le (by omega))⟩
      (Nat.add_pos_left Nat.zero_lt_one q.val)
  have hend0 : ∀ hm : 0 < m,
      (if m = 1 then (G.neighborSet (v ⟨0, hm⟩)).ncard = 0
       else (G.neighborSet (v ⟨0, hm⟩)).ncard ≤ 1) ∨
      ∀ t ≥ T₀, traj (t + 1) (v ⟨0, hm⟩) = traj t (v ⟨0, hm⟩) := fun hm ↦ by
    right
    have hv0 : v ⟨0, hm⟩ = w := B.vert_one (by omega)
    rw [hv0]
    exact hw_fix
  have hendLast : ∀ hm : 0 < m,
      (if m = 1 then (G.neighborSet (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard = 0
       else (G.neighborSet (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard ≤ 1) ∨
      ∀ t ≥ T₀, traj (t + 1) (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) =
        traj t (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) := by
    intro hm
    have hvLast : v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = B.endPt := by
      rw [B.endPt_eq]
      refine congrArg B.vert (Fin.ext ?_)
      change 1 + (B.len - 1 - 1) = B.len - 1
      omega
    rw [hvLast]
    by_cases hm_eq : m = 1
    · simp only [hm_eq, ↓reduceIte]
      rcases hend_fix with _ | hfix_end
      · right; intro t ht
        have hw_end : B.endPt = w := by
          have : (⟨B.len - 1, by omega⟩ : Fin B.len) = ⟨1, by omega⟩ := by
            ext; dsimp; dsimp [m] at hm_eq; omega
          rw [B.endPt_eq, this, B.vert_one (by omega)]
        rw [hw_end]; exact hw_fix t ht
      · exact Or.inr hfix_end
    · simp only [hm_eq, ↓reduceIte]; exact hend_fix
  obtain ⟨T, hT_ge, hT_eq⟩ := admitsLinearGraph_eventually_const G rule hπ hv hdeg a x₀
    hend0 hendLast
  refine ⟨T, hT_ge, fun t ht i hi ↦ ?_⟩
  let q : Fin m := ⟨i.val - 1, by dsimp [m]; omega⟩
  have hvi : v q = B.vert i := by
    refine congrArg B.vert (Fin.ext ?_); change 1 + (i.val - 1) = i.val; omega
  rw [← hvi]
  exact congrFun (hT_eq t ht) q

private theorem branchPath_transport_endPt {V : Type*} {G : SimpleGraph V} {r a b : V}
    (h : a = b) (B : BranchPath G r a) : (h ▸ B).endPt = B.endPt := by
  subst h; rfl

private theorem branchPath_transport_penultimate {V : Type*} {G : SimpleGraph V} {r a b : V}
    (h : a = b) (B : BranchPath G r a) : (h ▸ B).penultimate = B.penultimate := by
  subst h; rfl

private theorem false_of_forall_branching_fixed_periodic {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) {π : V → Matrix Strategy Strategy ℝ}
    (rule : V → UpdateRule) (hπ : ∀ w, IsCoordinatingPayoff (π w))
    (b : ℕ → V) (x₀ : V → Strategy) {t₀ T_per : ℕ} (hT_pos : 1 ≤ T_per)
    (hb_pers : IsPersistent b)
    (hper_b : ∀ t ≥ t₀, b (t + T_per) = b t)
    (hper_x : ∀ t ≥ t₀, trajectory G π rule b x₀ (t + T_per) = trajectory G π rule b x₀ t)
    {r₀ : V} (hr₀ : G.IsBranchVertex r₀)
    (hbr_fix : ∀ r : V, G.IsBranchVertex r →
      ∀ t ≥ t₀, trajectory G π rule b x₀ (t + 1) r = trajectory G π rule b x₀ t r)
    (hno_adj_br : ∀ r w : V, G.IsBranchVertex r → ∀ hadj : G.Adj r w,
      ∀ h3 : 2 < (branchPath hG hadj).len,
        (G.neighborSet ((branchPath hG hadj).vert ⟨2, h3⟩)).ncard ≤ 2)
    (hneq : ∀ t : ℕ, ¬ IsEquilibrium G π rule (trajectory G π rule b x₀ t)) :
    False := by
  let traj := trajectory G π rule b x₀
  have hw_fix : ∀ r : V, G.IsBranchVertex r → ∀ w : V, G.Adj r w →
      ∀ t ≥ t₀, traj (t + 1) w = traj t w := by
    intro r hr w hadj
    refine neighbors_fixed_of_branching_fixed_periodic hG rule hπ b x₀ hT_pos hper_b hper_x
      (hbr_fix r hr) (fun w' hadj' ↦ ?_) w hadj
    set B := branchPath hG hadj'
    have h2 := B.two_le_len
    refine ⟨?_, fun h3 ↦ hno_adj_br r w' hr hadj' h3⟩
    rcases B.end_leaf_or_branching (by omega) with hleaf | hbr_end
    · rw [← B.endPt_eq] at hleaf; exact Or.inl (le_of_eq hleaf)
    · rw [← B.endPt_eq] at hbr_end; exact Or.inr (hbr_fix B.endPt hbr_end)
  have hx_ev_const : ∀ x : V, ∃ Tx ≥ t₀, ∀ t ≥ Tx, traj t x = traj Tx x := by
    intro x
    by_cases hx_br : G.IsBranchVertex x
    · refine ⟨t₀, le_rfl, fun t ht ↦ ?_⟩
      exact trajectory_eq_of_no_switch G π rule b x₀ x ht fun s hs _ ↦ hbr_fix x hx_br s hs
    · obtain ⟨r, w, hadj, i, hr_br, hi_eq⟩ := exists_branch_mem_of_not_branching hG hr₀ hx_br
      let B := branchPath hG hadj
      have hB_def : B = branchPath hG hadj := rfl
      have hi_eq' : B.vert i = x := hi_eq
      have h2 := B.two_le_len
      have hadj_rw : G.Adj r w := by
        have ha := B.adj 0 (by omega) (by omega)
        rwa [B.vert_zero (by omega), B.vert_one (by omega)] at ha
      have hw_const : ∀ t ≥ t₀, traj (t + 1) w = traj t w := hw_fix r hr_br w hadj_rw
      by_cases hi0 : i.val = 0
      · have hx_r : x = r := hi_eq'.symm.trans (by
          have hi_0 : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi_0, B.vert_zero (by omega)])
        rw [hx_r]
        refine ⟨t₀, le_rfl, fun t ht ↦ ?_⟩
        exact trajectory_eq_of_no_switch G π rule b x₀ r ht fun s hs _ ↦ hbr_fix r hr_br s hs
      · by_cases hend_br : G.IsBranchVertex B.endPt
        · by_cases hilast : i.val = B.len - 1
          · exfalso; apply hx_br; rw [← hi_eq']
            have hi_last : i = ⟨B.len - 1, by omega⟩ := Fin.ext hilast
            rw [hi_last, ← B.endPt_eq]; exact hend_br
          · by_cases hi1 : i.val = 1
            · have hx_w : x = w := hi_eq'.symm.trans (by
                have hi_1 : i = ⟨1, by omega⟩ := Fin.ext hi1
                rw [hi_1, B.vert_one (by omega)])
              rw [hx_w]
              refine ⟨t₀, le_rfl, fun t ht ↦ ?_⟩
              exact trajectory_eq_of_no_switch G π rule b x₀ w ht fun s hs _ ↦ hw_const s hs
            · have hi_lt' : i.val < B.len := i.isLt
              have h4 : 4 ≤ B.len := by omega
              let m' := B.len - 2
              have hm'2 : 2 ≤ m' := by dsimp [m']; omega
              let v' : Fin m' → V :=
                fun q ↦ B.vert ⟨1 + q.val, by have hq := q.isLt; dsimp [m'] at hq; omega⟩
              have hv' : AdmitsLinearGraph G v' := by
                rw [admitsLinearGraph_iff]
                refine ⟨?_, ?_, ?_⟩
                · intro q₁ q₂ hEq
                  have hv := congrArg Fin.val (B.injective hEq)
                  dsimp at hv; exact Fin.ext (by omega)
                · intro q hq
                  have hq' := q.isLt
                  have ha := B.adj (1 + q.val) (by dsimp [m'] at hq'; omega)
                    (by dsimp [m'] at hq; omega)
                  have hidx' : (⟨1 + q.val + 1, by dsimp [m'] at hq; omega⟩ : Fin B.len) =
                      ⟨1 + (⟨q.val + 1, hq⟩ : Fin m').val, by dsimp [m'] at hq; omega⟩ := by
                    ext; dsimp; omega
                  rwa [hidx'] at ha
                · intro q hq1 hq2
                  have hq' := q.isLt
                  exact B.interior_ncard (1 + q.val) (by dsimp [m'] at hq'; omega)
                    (by omega) (by dsimp [m'] at hq2; omega)
              have hdeg' : ∀ q : Fin m', (G.neighborSet (v' q)).ncard ≤ 2 := fun q ↦ by
                have hq' := q.isLt
                exact le_of_eq (B.interior_ncard (1 + q.val) (by dsimp [m'] at hq'; omega)
                  (by omega) (by dsimp [m'] at hq'; omega))
              have hpen_fix : ∀ t ≥ t₀, traj (t + 1) B.penultimate = traj t B.penultimate :=
                hw_fix B.endPt hend_br B.penultimate B.adj_penultimate_endPt.symm
              have hend0' : ∀ hm : 0 < m',
                  (if m' = 1 then (G.neighborSet (v' ⟨0, hm⟩)).ncard = 0
                   else (G.neighborSet (v' ⟨0, hm⟩)).ncard ≤ 1) ∨
                  ∀ t ≥ t₀, traj (t + 1) (v' ⟨0, hm⟩) = traj t (v' ⟨0, hm⟩) := by
                intro hm; right
                have h0_w : v' ⟨0, hm⟩ = w := B.vert_one (by omega)
                rw [h0_w]; exact hw_const
              have hendLast' : ∀ hm : 0 < m',
                  (if m' = 1 then
                    (G.neighborSet (v' ⟨m' - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard = 0
                   else (G.neighborSet (v' ⟨m' - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard ≤ 1) ∨
                  ∀ t ≥ t₀, traj (t + 1) (v' ⟨m' - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) =
                    traj t (v' ⟨m' - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) := by
                intro hm; right
                have hlast_pen : v' ⟨m' - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = B.penultimate := by
                  rw [B.penultimate_eq]
                  refine congrArg B.vert (Fin.ext ?_)
                  change 1 + (B.len - 2 - 1) = B.len - 2; omega
                rw [hlast_pen]; exact hpen_fix
              obtain ⟨T, hT_ge, hT_eq⟩ := admitsLinearGraph_eventually_const G rule hπ hv' hdeg'
                b x₀ hend0' hendLast'
              refine ⟨T, hT_ge, fun t ht ↦ ?_⟩
              have hi_lt : i.val - 1 < m' := by
                dsimp [m']; omega
              let q : Fin m' := ⟨i.val - 1, hi_lt⟩
              have hvq : v' q = x := by
                have h1 : B.vert ⟨1 + (i.val - 1), by omega⟩ = B.vert i :=
                  congrArg B.vert (Fin.ext (by change 1 + (i.val - 1) = i.val; omega))
                exact h1.trans hi_eq'
              rw [← hvq]; exact congrFun (hT_eq t ht) q
        · obtain ⟨T, hT_ge, hT_eq⟩ := branchPath_tail_eventually_const_of_w_fixed rule hπ B b x₀
            hw_const (Or.inl (branchPath_endPt_ncard_le_one_of_not_branching B hend_br))
            (fun j hj ↦ B.ncard_vert_le_two hend_br j hj)
          refine ⟨T, hT_ge, fun t ht ↦ ?_⟩
          rw [← hi_eq']
          exact hT_eq t ht i (by omega)
  choose fTx hfTx_ge hfTx_eq using hx_ev_const
  let T_all := Finset.univ.sup fTx + t₀
  have hT_all_const : ∀ t ≥ T_all, traj t = traj T_all := by
    intro t ht
    funext x
    have hfx_le : fTx x ≤ T_all := by
      have := Finset.le_sup (f := fTx) (Finset.mem_univ x)
      dsimp only [T_all]; omega
    exact (hfTx_eq x t (le_trans hfx_le ht)).trans (hfTx_eq x T_all hfx_le).symm
  have hper_mul : ∀ n : ℕ, ∀ t ≥ t₀, traj (t + n * T_per) = traj t := by
    intro n; induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      rw [show t + (n + 1) * T_per = (t + n * T_per) + T_per by ring]
      exact (hper_x _ (by omega)).trans (ih t ht)
  have hall_const : ∀ t ≥ t₀, traj t = traj t₀ := by
    intro t ht
    obtain ⟨n, hn⟩ : ∃ n : ℕ, T_all ≤ t + n * T_per := ⟨T_all, by nlinarith⟩
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, T_all ≤ t₀ + n₀ * T_per := ⟨T_all, by nlinarith⟩
    have h1 := hT_all_const (t + n * T_per) hn
    have h2 := hT_all_const (t₀ + n₀ * T_per) hn₀
    rw [hper_mul n t ht] at h1
    rw [hper_mul n₀ t₀ le_rfl] at h2
    exact h1.trans h2.symm
  obtain ⟨Teq, hTeq⟩ := (exists_isEquilibrium_iff_eventually_const G π rule hb_pers x₀).mpr
    ⟨t₀, fun s hs ↦ hall_const s hs⟩
  have hTeq_eq : IsEquilibrium G π rule (traj t₀) := by
    have hs := hall_const (max t₀ Teq) (le_max_left _ _)
    have hst : traj (max t₀ Teq) = traj Teq := hTeq.trajectory_eq (le_max_right _ _)
    change IsEquilibrium G π rule (traj Teq) at hTeq
    rw [← hst, hs] at hTeq
    exact hTeq
  exact hneq t₀ hTeq_eq

/-! ### 2. Lemma `lem_starlike_branchingAgent` and Proposition `prop_starlike` -/

/-- Helper reducing a finite tree with no branch vertices (`∀ v, G.degree v ≤ 2`) to
`prop_equlibrationOfPathStructuredPopulations`. -/
private theorem equilibrates_of_isTree_no_branching {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w))
    (hno : ∀ v : V, ¬ G.IsBranchVertex v) :
    Equilibrates G π rule := by
  classical
  have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
    have h := hno v
    rw [SimpleGraph.isBranchVertex_iff_three_le_degree] at h
    omega
  obtain ⟨e⟩ := hG.nonempty_iso_pathGraph_of_degree_le_two hdeg
  have hπ' : ∀ i : Fin (Fintype.card V), IsCoordinatingPayoff ((π ∘ e.symm) i) := fun _ ↦ hπ _
  have heq := equilibrates_of_iso e.symm
    (prop_equlibrationOfPathStructuredPopulations (Fintype.card V) (rule ∘ e.symm) hπ')
  have hπ_back : (π ∘ e.symm) ∘ e = π := by funext v; simp
  have hrule_back : (rule ∘ e.symm) ∘ e = rule := by funext v; simp
  simpa [Function.comp_assoc, hπ_back, hrule_back] using heq

/-- Lemma `lem_starlike_branchingAgent` (`main.tex:496-498`): a starlike tree equilibrates under
the coordinating best-response and imitation dynamics with an arbitrary persistent activation
sequence, provided that its branching agent switches strategies only finitely many times. -/
theorem lem_starlike_branchingAgent {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hSt : G.IsStarlike) {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w))
    {x₀ : V → Strategy} {a : ℕ → V} (ha : IsPersistent a)
    {T_br : ℕ}
    (hbr_finite : ∀ r : V, G.IsBranchVertex r →
      ∀ t ≥ T_br, trajectory G π rule a x₀ (t + 1) r = trajectory G π rule a x₀ t r) :
    ∃ xEq : V → Strategy, IsEquilibrium G π rule xEq ∧
      ∃ T : ℕ, ∀ t ≥ T, trajectory G π rule a x₀ t = xEq := by
  have hG : G.IsTree := hSt.isTree
  by_cases hex_br : ∃ r₀ : V, G.IsBranchVertex r₀
  · obtain ⟨r₀, hr₀⟩ := hex_br
    by_contra hnot_eq
    have hneq_all : ∀ t : ℕ, ¬ IsEquilibrium G π rule (trajectory G π rule a x₀ t) := by
      intro t heq
      exact hnot_eq ⟨trajectory G π rule a x₀ t, heq, t, fun s hs ↦ heq.trajectory_eq hs⟩
    obtain ⟨b, T_per, t₀, hT_pos, ht₀_ge, hb_prefix, hb_pers, hb_per, hb_neq⟩ :=
      exists_persistent_eventuallyPeriodic_after G π rule ha hneq_all T_br
    have hbr_b : ∀ r : V, G.IsBranchVertex r →
        ∀ t ≥ t₀, trajectory G π rule b x₀ (t + 1) r = trajectory G π rule b x₀ t r := by
      intro r hr t ht
      let q := (t - t₀) / T_per
      let r' := (t - t₀) % T_per
      have hq_eq : t₀ + r' + q * T_per = t := by
        have hdiv := Nat.div_add_mod (t - t₀) T_per
        have hmul : q * T_per = T_per * q := Nat.mul_comm q T_per
        dsimp only [q, r'] at hmul ⊢
        omega
      have hper_mul : ∀ n : ℕ, ∀ s ≥ t₀,
          trajectory G π rule b x₀ (s + n * T_per) = trajectory G π rule b x₀ s := by
        intro n; induction n with
        | zero => intro s _; simp
        | succ n ih =>
          intro s hs
          have h1 := ih s hs
          have hp := (hb_per (s - t₀ + n * T_per)).2
          have hmul : (n + 1) * T_per = n * T_per + T_per := by ring
          have hadd1 : t₀ + (s - t₀ + n * T_per) + T_per = s + (n + 1) * T_per := by omega
          have hadd2 : t₀ + (s - t₀ + n * T_per) = s + n * T_per := by omega
          rw [hadd1, hadd2] at hp
          exact hp.trans h1
      have h1 := hper_mul q (t₀ + r' + 1) (by omega)
      have h2 := hper_mul q (t₀ + r') (by omega)
      rw [show (t₀ + r' + 1) + q * T_per = t + 1 by omega] at h1
      rw [hq_eq] at h2
      rw [h1, h2]
      have hr'_lt : r' < T_per := Nat.mod_lt _ hT_pos
      have hpref1 : trajectory G π rule b x₀ (t₀ + r' + 1) =
          trajectory G π rule a x₀ (t₀ + r' + 1) :=
        trajectory_congr_prefix G π rule x₀ fun k hk ↦ hb_prefix k (by omega)
      have hpref2 : trajectory G π rule b x₀ (t₀ + r') =
          trajectory G π rule a x₀ (t₀ + r') :=
        trajectory_congr_prefix G π rule x₀ fun k hk ↦ hb_prefix k (by omega)
      rw [hpref1, hpref2]
      exact hbr_finite r hr (t₀ + r') (by omega)
    exact false_of_forall_branching_fixed_periodic hG rule hπ b x₀ hT_pos hb_pers
      (fun t ht ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
        exact (hb_per k).1)
      (fun t ht ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
        exact (hb_per k).2)
      hr₀ hbr_b
      (fun r w hr hadj h3 ↦ by
        have hnb : ¬ G.IsBranchVertex ((branchPath hG hadj).vert ⟨2, h3⟩) := by
          intro hbr2
          have h2_eq_r0 := isStarlike_unique_branching hSt hr₀ hbr2
          have h0_eq_r0 := isStarlike_unique_branching hSt hr₀ hr
          have h2 := (branchPath hG hadj).two_le_len
          have hzero : (branchPath hG hadj).vert ⟨0, by omega⟩ = r :=
            (branchPath hG hadj).vert_zero (by omega)
          have hfin := (branchPath hG hadj).injective
            (h2_eq_r0.trans h0_eq_r0.symm |>.trans hzero.symm)
          have hv := congrArg Fin.val hfin; dsimp at hv; omega
        rw [isBranchVertex_iff_two_lt_ncard (Set.toFinite _)] at hnb; omega)
      hb_neq
  · push Not at hex_br
    obtain ⟨T, hT⟩ :=
      ((equilibrates_def G π rule).mp (equilibrates_of_isTree_no_branching hG rule hπ hex_br))
        x₀ a ha
    exact ⟨trajectory G π rule a x₀ T, hT, T, fun t ht ↦ hT.trajectory_eq ht⟩

/-- Proposition `prop_starlike` (`main.tex:510-513`): every starlike tree equilibrates under the
coordinating best-response and imitation dynamics with an arbitrary persistent activation sequence.
-/
theorem prop_starlike {V : Type*} [Fintype V] {G : SimpleGraph V} (hSt : G.IsStarlike)
    {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w)) :
    Equilibrates G π rule := by
  have hG : G.IsTree := hSt.isTree
  by_cases hex_br : ∃ r₀ : V, G.IsBranchVertex r₀
  · obtain ⟨r₀, hr₀⟩ := hex_br
    rw [equilibrates_def]
    intro x₀ a ha
    by_contra hnot_eq
    have hneq_all : ∀ t : ℕ, ¬ IsEquilibrium G π rule (trajectory G π rule a x₀ t) := by
      intro t heq
      exact hnot_eq ⟨t, heq⟩
    obtain ⟨b, hb_pers, hb_ep, hb_neq⟩ := lem_periodic_activation_seq G π rule ha hneq_all
    rw [isEventuallyPeriodic_def] at hb_ep
    obtain ⟨T_per, hT_pos, t₀, hper⟩ := hb_ep
    have hper_b : ∀ t ≥ t₀, b (t + T_per) = b t := fun t ht ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; exact (hper k).1
    have hper_x : ∀ t ≥ t₀, trajectory G π rule b x₀ (t + T_per) = trajectory G π rule b x₀ t :=
      fun t ht ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; exact (hper k).2
    by_cases hsw_r0 : ∃ t ≥ t₀,
        trajectory G π rule b x₀ (t + 1) r₀ ≠ trajectory G π rule b x₀ t r₀
    · have hncard1 : ∀ z, G.Adj r₀ z → (G.neighborSet z).ncard ≤ 2 := fun z hadj ↦ by
        have hnb := isStarlike_not_branching_of_ne hSt hr₀ (G.ne_of_adj hadj).symm
        rw [isBranchVertex_iff_two_lt_ncard (Set.toFinite _)] at hnb; omega
      have hncard2 : ∀ y z, G.Adj r₀ y → G.Adj y z → z ≠ r₀ → (G.neighborSet z).ncard ≤ 2 :=
        fun _ z _ _ hzr ↦ by
          have hnb := isStarlike_not_branching_of_ne hSt hr₀ hzr
          rw [isBranchVertex_iff_two_lt_ncard (Set.toFinite _)] at hnb; omega
      obtain ⟨C⟩ := exists_specialBranchControl hG hπ hT_pos hper_b hper_x
        hncard1 hncard2 hsw_r0
      have h2 := C.B.two_le_len
      have hend_not_br : ¬ G.IsBranchVertex (C.B.vert ⟨C.B.len - 1, by omega⟩) := by
        apply isStarlike_not_branching_of_ne hSt hr₀
        rw [← C.B.endPt_eq]
        exact C.B.endPt_ne_start
      exact contradiction_of_controlled_branch_leaf G hπ rule b x₀ hT_pos hper_b hper_x
        C hend_not_br
    · push Not at hsw_r0
      have hbr_fix : ∀ r : V, G.IsBranchVertex r →
          ∀ t ≥ t₀, trajectory G π rule b x₀ (t + 1) r = trajectory G π rule b x₀ t r := by
        intro r hr t ht
        rw [isStarlike_unique_branching hSt hr₀ hr]
        exact hsw_r0 t ht
      exact false_of_forall_branching_fixed_periodic hG rule hπ b x₀ hT_pos hb_pers
        hper_b hper_x hr₀ hbr_fix
        (fun r w hr hadj h3 ↦ by
          have hr_eq : r = r₀ := isStarlike_unique_branching hSt hr₀ hr
          have hnb : ¬ G.IsBranchVertex ((branchPath hG hadj).vert ⟨2, h3⟩) := by
            apply isStarlike_not_branching_of_ne hSt hr₀
            intro hEq
            have h2 := (branchPath hG hadj).two_le_len
            have hfin := (branchPath hG hadj).injective
              ((hEq.trans hr_eq.symm).trans ((branchPath hG hadj).vert_zero (by omega)).symm)
            have hv := congrArg Fin.val hfin; dsimp at hv; omega
          rw [isBranchVertex_iff_two_lt_ncard (Set.toFinite _)] at hnb; omega)
        hb_neq
  · push Not at hex_br
    exact equilibrates_of_isTree_no_branching hG rule hπ hex_br

/-! ### 3. Theorem `th_sparseThree` (`main.tex:235-237, 640-663`) -/

/-- Theorem `th_sparseThree` (`main.tex:235-237`): every sparse tree equilibrates under the
coordinating best-response and imitation dynamics with an arbitrary persistent activation sequence.
-/
theorem th_sparseThree {V : Type*} [Fintype V] {G : SimpleGraph V} (hSp : IsSparseTree G)
    {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w)) :
    Equilibrates G π rule := by
  classical
  have hG : G.IsTree := ((isSparseTree_def G).mp hSp).1
  by_cases hex_br : ∃ r₀ : V, G.IsBranchVertex r₀
  · obtain ⟨r₀, hr₀⟩ := hex_br
    rw [equilibrates_def]
    intro x₀ a ha
    by_contra hnot_eq
    have hneq_all : ∀ t : ℕ, ¬ IsEquilibrium G π rule (trajectory G π rule a x₀ t) := by
      intro t heq
      exact hnot_eq ⟨t, heq⟩
    obtain ⟨b, hb_pers, hb_ep, hb_neq⟩ := lem_periodic_activation_seq G π rule ha hneq_all
    rw [isEventuallyPeriodic_def] at hb_ep
    obtain ⟨T_per, hT_pos, t₀, hper⟩ := hb_ep
    have hper_b : ∀ t ≥ t₀, b (t + T_per) = b t := fun t ht ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; exact (hper k).1
    have hper_x : ∀ t ≥ t₀, trajectory G π rule b x₀ (t + T_per) = trajectory G π rule b x₀ t :=
      fun t ht ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; exact (hper k).2
    let U : Finset V := Finset.univ.filter fun u ↦
      G.IsBranchVertex u ∧
      ∃ t ≥ t₀, trajectory G π rule b x₀ (t + 1) u ≠ trajectory G π rule b x₀ t u
    by_cases hU_empty : U = ∅
    · have hbr_fix : ∀ r : V, G.IsBranchVertex r →
          ∀ t ≥ t₀, trajectory G π rule b x₀ (t + 1) r = trajectory G π rule b x₀ t r := by
        intro r hr t ht
        by_contra hsw
        have hmem : r ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, t, ht, hsw⟩
        rw [hU_empty] at hmem
        exact Finset.notMem_empty _ hmem
      exact false_of_forall_branching_fixed_periodic hG rule hπ b x₀ hT_pos hb_pers hper_b
        hper_x hr₀ hbr_fix
        (fun r w hr hadj h3 ↦ by
          set B := branchPath hG hadj
          have h2 := B.two_le_len
          have hadj_rw : G.Adj r w := by
            have ha := B.adj 0 (by omega) (by omega)
            rwa [B.vert_zero (by omega), B.vert_one (by omega)] at ha
          have hadj_wz : G.Adj w (B.vert ⟨2, h3⟩) := by
            have ha := B.adj 1 (by omega) h3
            rwa [B.vert_one (by omega)] at ha
          have hne_zr : B.vert ⟨2, h3⟩ ≠ r := fun h ↦ by
            have hv := congrArg Fin.val (B.injective (h.trans (B.vert_zero (by omega)).symm))
            dsimp at hv; omega
          exact hSp.ncard_second_neighbor_le_two hr hadj_rw hadj_wz hne_zr)
        hb_neq
    · have hU_ne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU_empty
      have hU_br : ∀ u ∈ U, G.IsBranchVertex u := fun u hu ↦ (Finset.mem_filter.mp hu).2.1
      have hctrl : ∀ u : V, u ∈ U →
          SpecialBranchControl G π rule b x₀ t₀ T_per u := fun u hu ↦
        Classical.choice (exists_specialBranchControl_of_isSparseTree hSp hπ hT_pos hper_b hper_x
          (hU_br u hu) (Finset.mem_filter.mp hu).2.2)
      have hex_nb : ∀ v : V, ∃ z : V, G.Adj v z := by
        intro v
        have hpos : 0 < (G.neighborSet r₀).ncard := by
          rw [isBranchVertex_iff_two_lt_ncard (Set.toFinite _)] at hr₀; omega
        obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
        by_cases hvr : v = r₀
        · subst hvr; exact ⟨y, hy⟩
        · obtain ⟨p, _⟩ := hG.connected.exists_isPath v r₀
          have hne : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hvr
          exact ⟨p.snd, p.adj_snd hne⟩
      let wFn : V → V := fun v ↦
        if hv : v ∈ U then (hctrl v hv).w else Classical.choose (hex_nb v)
      have hwFn_eq : ∀ v (hv : v ∈ U), (hctrl v hv).w = wFn v := fun v hv ↦ by
        dsimp only [wFn]
        simp only [hv, ↓reduceDIte]
      let BFn : ∀ v : V, BranchPath G v (wFn v) := fun v ↦
        if hv : v ∈ U then
          hwFn_eq v hv ▸ (hctrl v hv).B
        else
          (show Classical.choose (hex_nb v) = wFn v from by
            dsimp only [wFn]
            simp only [hv, ↓reduceDIte]) ▸
            branchPath hG (Classical.choose_spec (hex_nb v))
      have hBFn_endPt : ∀ v (hv : v ∈ U), (BFn v).endPt = (hctrl v hv).B.endPt := fun v hv ↦ by
        dsimp only [BFn]
        simp only [hv, ↓reduceDIte]
        exact branchPath_transport_endPt _ _
      have hBFn_pen : ∀ v (hv : v ∈ U),
          (BFn v).penultimate = (hctrl v hv).B.penultimate := fun v hv ↦ by
        dsimp only [BFn]
        simp only [hv, ↓reduceDIte]
        exact branchPath_transport_penultimate _ _
      rcases exists_branch_endpoint_not_mem_or_golden_branch hG U hU_ne hU_br wFn BFn with
        ⟨u, hu, hend_not⟩ | ⟨u, hu, v, hv, _, he1, _, hp1, _⟩
      · let C := hctrl u hu
        have h2 := C.B.two_le_len
        have hend_eq : (BFn u).endPt = C.B.vert ⟨C.B.len - 1, by omega⟩ :=
          (hBFn_endPt u hu).trans C.B.endPt_eq
        rw [hend_eq] at hend_not
        by_cases hend_br : G.IsBranchVertex (C.B.vert ⟨C.B.len - 1, by omega⟩)
        · have hsettle : ∀ t ≥ t₀,
              trajectory G π rule b x₀ (t + 1) (C.B.vert ⟨C.B.len - 1, by omega⟩) =
                trajectory G π rule b x₀ t (C.B.vert ⟨C.B.len - 1, by omega⟩) := by
            intro t ht
            by_contra hsw
            exact hend_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hend_br, t, ht, hsw⟩)
          exact contradiction_of_controlled_branch_settling G hπ rule b x₀ hT_pos hper_b hper_x
            C hsettle
        · exact contradiction_of_controlled_branch_leaf G hπ rule b x₀ hT_pos hper_b hper_x
            C hend_br
      · let C₀ := hctrl u hu
        let C₁ := hctrl v hv
        have h2 := C₀.B.two_le_len
        have hend0' : C₀.B.vert ⟨C₀.B.len - 1, by omega⟩ = v := by
          rw [← C₀.B.endPt_eq, ← hBFn_endPt u hu]; exact he1
        have hpen0' : C₀.B.vert ⟨C₀.B.len - 2, by omega⟩ = C₁.w := by
          rw [← C₀.B.penultimate_eq, ← hBFn_pen u hu, hwFn_eq v hv]; exact hp1
        exact contradiction_of_golden_branch hSp hπ rule b x₀ hT_pos hper_b hper_x
          (hU_br u hu) (hU_br v hv) C₀ C₁ hend0' hpen0'
  · push Not at hex_br
    exact equilibrates_of_isTree_no_branching hG rule hπ hex_br

/-! ### 4. Concrete non-vacuity instantiations -/

/-- The shared coordinating $2 \times 2$ payoff matrix used in the non-vacuity examples. -/
@[expose] def examplePayoff : Matrix Strategy Strategy ℝ
  | .A, .A => 3
  | .A, .B => 0
  | .B, .A => 1
  | .B, .B => 2

private theorem examplePayoff_coord : IsCoordinatingPayoff examplePayoff := by
  rw [isCoordinatingPayoff_iff]
  dsimp only [examplePayoff]
  norm_num

/-- A concrete 4-vertex star (center `0`, leaves `1, 2, 3`), a starlike sparse tree with a single
branching agent. -/
def exampleSparseTree : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j : Fin 4 ↦ i = 0 ∧ j ≠ 0

private theorem exampleSparseTree_adj_iff (i j : Fin 4) :
    exampleSparseTree.Adj i j ↔ (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) := by
  simp only [exampleSparseTree, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hi⟩)
    · exact ⟨hj.symm, Or.inl ⟨rfl, hj⟩⟩
    · exact ⟨hi, Or.inr ⟨rfl, hi⟩⟩

private theorem exampleSparseTree_isTree : exampleSparseTree.IsTree := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu <;> rcases eq_or_ne v 0 with rfl | hv
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ((exampleSparseTree_adj_iff 0 v).mpr (Or.inl ⟨rfl, hv⟩))
    · exact SimpleGraph.Adj.reachable ((exampleSparseTree_adj_iff u 0).mpr (Or.inr ⟨rfl, hu⟩))
    · exact (SimpleGraph.Adj.reachable
        ((exampleSparseTree_adj_iff u 0).mpr (Or.inr ⟨rfl, hu⟩))).trans
        (SimpleGraph.Adj.reachable ((exampleSparseTree_adj_iff 0 v).mpr (Or.inl ⟨rfl, hv⟩)))
  · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro u v hadj
    rw [exampleSparseTree_adj_iff] at hadj
    rcases hadj with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · intro hreach
      rw [SimpleGraph.Reachable] at hreach
      obtain ⟨p⟩ := hreach
      have hadj_rev : (exampleSparseTree.deleteEdges {s(0, v)}).Adj v p.reverse.snd :=
        p.reverse.adj_snd (SimpleGraph.Walk.not_nil_of_ne hv)
      have h0 : p.reverse.snd = 0 := by
        rcases (exampleSparseTree_adj_iff v p.reverse.snd).mp hadj_rev.1 with ⟨h, _⟩ | ⟨h0, _⟩
        · exact absurd h hv
        · exact h0
      exact hadj_rev.2 (by simp [h0, Sym2.eq_swap, hv])
    · intro hreach
      obtain ⟨p⟩ := hreach
      have hadj_p : (exampleSparseTree.deleteEdges {s(u, 0)}).Adj u p.snd :=
        p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hu)
      have h0 : p.snd = 0 := by
        rcases (exampleSparseTree_adj_iff u p.snd).mp hadj_p.1 with ⟨h, _⟩ | ⟨h0, _⟩
        · exact absurd h hu
        · exact h0
      exact hadj_p.2 (by simp [h0, hu])

theorem exampleSparseTree_isSparseTree : IsSparseTree exampleSparseTree := by
  refine (isSparseTree_def _).mpr ⟨exampleSparseTree_isTree, fun u v huv hu hv ↦ ?_⟩
  exfalso
  have not_br : ∀ x : Fin 4, x ≠ 0 → ¬ exampleSparseTree.IsBranchVertex x := by
    intro x hx hbr
    rw [isBranchVertex_iff_two_lt_ncard (Set.toFinite _)] at hbr
    have hsub : exampleSparseTree.neighborSet x ⊆ {0} := fun y hy ↦ by
      rcases (exampleSparseTree_adj_iff x y).mp hy with ⟨h0, _⟩ | ⟨rfl, _⟩
      · exact absurd h0 hx
      · exact rfl
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton 0)
    rw [Set.ncard_singleton] at hle
    omega
  rcases eq_or_ne u 0 with rfl | hu0
  · exact not_br v huv.symm hv
  · exact not_br u hu0 hu

theorem exampleSparseTree_equilibrates :
    Equilibrates exampleSparseTree (fun _ ↦ examplePayoff)
      (fun i ↦ if i.val % 2 = 0 then .bestResponder else .imitator) :=
  th_sparseThree exampleSparseTree_isSparseTree _ fun _ ↦ examplePayoff_coord

/-- Concrete 8-vertex sparse tree with two distinct branching agents (`1` and `4` at distance `3`)
connected by a 4-vertex bridge `(1, 2, 3, 4)` with leaves `0, 6` at `1` and `5, 7` at `4`. -/
def exampleTwoBranchSparseTree : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun i j : Fin 8 ↦
    (i = 0 ∧ j = 1) ∨ (i = 6 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 4 ∧ j = 7)

private theorem exampleTwoBranchSparseTree_adj_iff (i j : Fin 8) :
    exampleTwoBranchSparseTree.Adj i j ↔
      i ≠ j ∧ (((i = 0 ∧ j = 1) ∨ (i = 6 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 4 ∧ j = 7)) ∨
       ((j = 0 ∧ i = 1) ∨ (j = 6 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨
        (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 4) ∨ (j = 4 ∧ i = 5) ∨ (j = 4 ∧ i = 7))) :=
  SimpleGraph.fromRel_adj _ i j

private def exampleTwoBranchSparseTree_adj_dec (i j : Fin 8) :
    Decidable (exampleTwoBranchSparseTree.Adj i j) :=
  decidable_of_iff _ (exampleTwoBranchSparseTree_adj_iff i j).symm

private theorem exampleTwoBranchSparseTree_isTree : exampleTwoBranchSparseTree.IsTree := by
  let _ : DecidableRel exampleTwoBranchSparseTree.Adj := exampleTwoBranchSparseTree_adj_dec
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    have hreach1 : ∀ w : Fin 8, exampleTwoBranchSparseTree.Reachable w 1 := by
      intro w
      fin_cases w
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Reachable.refl 1
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (by decide : exampleTwoBranchSparseTree.Adj 3 2)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact (SimpleGraph.Adj.reachable (by decide : exampleTwoBranchSparseTree.Adj 4 3)).trans
          ((SimpleGraph.Adj.reachable (by decide : exampleTwoBranchSparseTree.Adj 3 2)).trans
            (SimpleGraph.Adj.reachable (by decide)))
      · exact (SimpleGraph.Adj.reachable (by decide : exampleTwoBranchSparseTree.Adj 5 4)).trans
          ((SimpleGraph.Adj.reachable (by decide : exampleTwoBranchSparseTree.Adj 4 3)).trans
            ((SimpleGraph.Adj.reachable (by decide : exampleTwoBranchSparseTree.Adj 3 2)).trans
              (SimpleGraph.Adj.reachable (by decide))))
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (by decide : exampleTwoBranchSparseTree.Adj 7 4)).trans
          ((SimpleGraph.Adj.reachable (by decide : exampleTwoBranchSparseTree.Adj 4 3)).trans
            ((SimpleGraph.Adj.reachable (by decide : exampleTwoBranchSparseTree.Adj 3 2)).trans
              (SimpleGraph.Adj.reachable (by decide))))
    exact (hreach1 u).trans (hreach1 v).symm
  · rw [← exampleTwoBranchSparseTree.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card]
    decide

theorem exampleTwoBranchSparseTree_isSparseTree : IsSparseTree exampleTwoBranchSparseTree := by
  let _ : DecidableRel exampleTwoBranchSparseTree.Adj := exampleTwoBranchSparseTree_adj_dec
  refine (isSparseTree_def _).mpr ⟨exampleTwoBranchSparseTree_isTree, fun u v huv hu hv ↦ ?_⟩
  have hbr_iff : ∀ x : Fin 8, exampleTwoBranchSparseTree.IsBranchVertex x → x = 1 ∨ x = 4 := by
    intro x hx
    rw [isBranchVertex_iff_two_lt_ncard (Set.toFinite _), ← SimpleGraph.coe_neighborFinset,
      Set.ncard_coe_finset] at hx
    revert x hx
    decide
  have hwalk_not_le2 : exampleTwoBranchSparseTree.dist 1 4 ≤ 2 → False := by
    intro hle
    have hreach : exampleTwoBranchSparseTree.Reachable 1 4 :=
      exampleTwoBranchSparseTree_isTree.connected 1 4
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hplen : p.length ≤ 2 := hp ▸ hle
    have hbad1 : ¬ exampleTwoBranchSparseTree.Adj 1 4 := by decide
    have hbad2 : ∀ q : Fin 8, exampleTwoBranchSparseTree.Adj 1 q →
        ¬ exampleTwoBranchSparseTree.Adj q 4 := by
      decide
    cases p with
    | cons h1b p1 =>
      cases p1 with
      | nil => exact hbad1 h1b
      | cons hbc p2 =>
        cases p2 with
        | nil => exact hbad2 _ h1b hbc
        | cons _ p3 =>
          rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_cons] at hplen
          omega
  rcases hbr_iff u hu with rfl | rfl <;> rcases hbr_iff v hv with rfl | rfl
  · exact absurd rfl huv
  · by_contra hle; exact hwalk_not_le2 (by omega)
  · rw [SimpleGraph.dist_comm]; by_contra hle; exact hwalk_not_le2 (by omega)
  · exact absurd rfl huv

theorem exampleTwoBranchSparseTree_equilibrates :
    Equilibrates exampleTwoBranchSparseTree (fun _ ↦ examplePayoff)
      (fun i ↦ if i.val % 2 = 0 then .bestResponder else .imitator) :=
  th_sparseThree exampleTwoBranchSparseTree_isSparseTree _ fun _ ↦ examplePayoff_coord

end Papers.arxiv_2306_03243
