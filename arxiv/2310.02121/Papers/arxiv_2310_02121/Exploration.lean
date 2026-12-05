module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Crnković, Stefan Ivić, Mila Zovko,
   "Fast algorithm for centralized multi-agent maze exploration", arXiv:2310.02121 (v2),
   https://arxiv.org/abs/2310.02121, DOI: https://doi.org/10.3390/math14193613. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02121.Algorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Deadlock-Free Finite-Time Multi-Agent Maze Exploration and Target Discovery

This module proves that centralized sequential multi-agent exploration driven by the discrete
Neumann HEDAC potential cannot deadlock on any connected orthogonal grid maze—both with and
without the collision-avoidance (AC) waiting rule—and achieves complete maze exploration (or
stationary exit-node discovery) within at most $|V|^2$ discrete time steps, formalizing the
central exploration and non-deadlock guarantees of Bojan Crnković, Stefan Ivić, and Mila Zovko,
*Fast algorithm for centralized multi-agent maze exploration* (`arXiv:2310.02121v2`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_02121.alg1Halted_mono`,
  `Papers.arxiv_2310_02121.alg1Run_eq_of_halted`,
  `Papers.arxiv_2310_02121.alg1Pos_eq_of_halted`,
  `Papers.arxiv_2310_02121.alg1Visited_eq_of_halted`: monotonicity of the termination predicate
  and post-halting stationarity of agent trajectories and visited sets.
- `Papers.arxiv_2310_02121.alg1Visited_strict_growth`: discrete Lyapunov potential-ascent
  progress theorem establishing that from any non-halted step `t`, the controller either halts or
  strictly expands `alg1Visited` within at most `(alg1Visited ... t).card ≤ V.card` steps.
- `Papers.arxiv_2310_02121.alg1Halted_at_card_sq`: worst-case finite-time halting bound at
  step `V.card * V.card` on any connected orthogonal grid maze.
- `Papers.arxiv_2310_02121.alg1Visited_complete_exploration`: complete exploration of `V` and
  exact vanishing of total discovered source when `target = none`.
- `Papers.arxiv_2310_02121.alg1Visited_finds_target`: guaranteed finite-time discovery of any
  designated stationary exit node `exitNode : V` when `target = some exitNode`.
- `Papers.arxiv_2310_02121.alg1_collisionFree_and_complete_exploration`: simultaneous
  collision-free trajectory preservation (`acOn = true`) and complete maze exploration.
- `Papers.arxiv_2310_02121.exists_twoAgent_perfectMaze_collisionFree_exploration`: concrete
  two-agent perfect-maze witness verifying joint satisfiability of all hypotheses and conclusions.

## Source correspondence

- `arXiv:2310.02121v2`:
  - Abstract (guaranteed complete exploration of connected mazes without deadlock or inter-agent
    collisions): `alg1Visited_complete_exploration`, `alg1_collisionFree_and_complete_exploration`.
  - Section 3.2 and Algorithm 1: steepest-ascent non-deadlock across sequential multi-agent steps
    with optional AC waiting, exit-node vs full-exploration halting, and vanishing source sum
    (`alg1Visited_strict_growth`, `alg1Halted_at_card_sq`, `alg1Visited_complete_exploration`,
    `alg1Visited_finds_target`).
  - Section 5 (concluding guarantee of complete connected-maze exploration):
    `alg1Visited_complete_exploration`, `alg1_collisionFree_and_complete_exploration`.
-/

public section

namespace Papers.arxiv_2310_02121

open Combinatorics.Grid

section HaltingStationarity

variable {V : Finset (ℤ × ℤ)} {N : ℕ}

/-- Monotonicity of `alg1Halted` with respect to set inclusion on visited vertex sets. -/
theorem alg1Halted_mono_vis {target : Option V} {Vis₁ Vis₂ : Finset V} (hsub : Vis₁ ⊆ Vis₂)
    (hhalt : alg1Halted target Vis₁) : alg1Halted target Vis₂ := by
  rcases alg1Halted_iff.mp hhalt with huniv | ⟨e, he_mem, he_vis⟩
  · exact alg1Halted_iff.mpr (Or.inl (Finset.eq_univ_of_forall fun v ↦ hsub (huniv ▸
      Finset.mem_univ v)))
  · exact alg1Halted_iff.mpr (Or.inr ⟨e, he_mem, hsub he_vis⟩)

/-- Once `alg1Halted` holds at exploration step `t₁`, it continues to hold at every later step
`t₂ ≥ t₁`. -/
theorem alg1Halted_mono (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (hhalt : alg1Halted target (alg1Visited G α S acOn target z₀ t₁)) :
    alg1Halted target (alg1Visited G α S acOn target z₀ t₂) :=
  alg1Halted_mono_vis (alg1Visited_mono G α S acOn target z₀ ht) hhalt

/-- Once the termination condition `alg1Halted` holds at step `t₁`, the joint exploration
configuration `alg1Run` remains stationary at all subsequent steps `t₂ ≥ t₁`. -/
theorem alg1Run_eq_of_halted (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (hhalt : alg1Halted target (alg1Visited G α S acOn target z₀ t₁)) :
    alg1Run G α S acOn target z₀ t₂ = alg1Run G α S acOn target z₀ t₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    have hhalt_k : alg1Halted target (alg1Run G α S acOn target z₀ (t₁ + k)).2 := by
      rw [← alg1Visited_def]
      exact alg1Halted_mono G α S acOn target z₀ (Nat.le_add_right t₁ k) hhalt
    rw [Nat.add_succ, alg1Run_succ, alg1Step_of_halted G α S acOn target _ hhalt_k,
      ih (Nat.le_add_right t₁ k)]

/-- Once `alg1Halted` holds at step `t₁`, all agent positions freeze for `t₂ ≥ t₁`. -/
theorem alg1Pos_eq_of_halted (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (hhalt : alg1Halted target (alg1Visited G α S acOn target z₀ t₁)) :
    alg1Pos G α S acOn target z₀ t₂ = alg1Pos G α S acOn target z₀ t₁ := by
  rw [alg1Pos_def, alg1Pos_def, alg1Run_eq_of_halted G α S acOn target z₀ ht hhalt]

/-- Once `alg1Halted` holds at step `t₁`, the cumulative visited set freezes for `t₂ ≥ t₁`. -/
theorem alg1Visited_eq_of_halted (G : SimpleGraph V) (α S : ℝ) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (hhalt : alg1Halted target (alg1Visited G α S acOn target z₀ t₁)) :
    alg1Visited G α S acOn target z₀ t₂ = alg1Visited G α S acOn target z₀ t₁ := by
  rw [alg1Visited_def, alg1Visited_def, alg1Run_eq_of_halted G α S acOn target z₀ ht hhalt]

end HaltingStationarity

section LyapunovProgressAndExploration

variable {V : Finset (ℤ × ℤ)} {N : ℕ}

private lemma strictMono_of_lt_succ {m : ℕ} {f : Fin (m + 1) → ℝ}
    (hstep : ∀ i : Fin m, f i.castSucc < f i.succ) : StrictMono f := by
  intro a b hab
  obtain ⟨d, hd_pos, hbd⟩ : ∃ d : ℕ, 0 < d ∧ a.1 + d = b.1 :=
    ⟨b.1 - a.1, Nat.sub_pos_of_lt hab, Nat.add_sub_of_le hab.le⟩
  have haux : ∀ (k : ℕ) (hk : 0 < k) (hk_lt : a.1 + k < m + 1),
      f a < f ⟨a.1 + k, hk_lt⟩ := by
    intro k hk hk_lt
    induction k with
    | zero => exact False.elim (Nat.lt_irrefl 0 hk)
    | succ k ih =>
      let j : Fin m := ⟨a.1 + k, by omega⟩
      have hj_succ : (⟨a.1 + (k + 1), hk_lt⟩ : Fin (m + 1)) = j.succ :=
        Fin.ext (by simp [j, Nat.add_assoc])
      rw [hj_succ]
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · have hj_cast : a = j.castSucc := Fin.ext (by simp [j])
        simpa [hj_cast] using hstep j
      · have hj_cast : (⟨a.1 + k, by omega⟩ : Fin (m + 1)) = j.castSucc := Fin.ext rfl
        exact (ih hk' (by omega)).trans (by simpa [hj_cast] using hstep j)
  have hb_eq : (⟨a.1 + d, hbd.symm ▸ b.2⟩ : Fin (m + 1)) = b := Fin.ext hbd
  exact hb_eq ▸ haux d hd_pos (hbd.symm ▸ b.2)

private lemma card_finset_subtype_le (Vis : Finset V) : Vis.card ≤ V.card :=
  (Finset.card_le_univ Vis).trans_eq (Fintype.card_coe V)

/-- Discrete Lyapunov no-deadlock progress theorem: on any connected orthogonal grid maze `G`
with `0 < N`, `0 < α`, and `0 < S` (regardless of `acOn`), from any non-halted exploration step
`t`, within at most `k ≤ (alg1Visited G α S acOn target z₀ t).card` steps the controller either
satisfies `alg1Halted` or strictly increases the number of visited maze vertices. -/
theorem alg1Visited_strict_growth {G : SimpleGraph V} (hG : IsGridMaze G) (hconn : G.Connected)
    (hN : 0 < N) {α S : ℝ} (hα : 0 < α) (hS : 0 < S) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) (t : ℕ)
    (hnot_halt : ¬ alg1Halted target (alg1Visited G α S acOn target z₀ t)) :
    ∃ k ≤ (alg1Visited G α S acOn target z₀ t).card,
      alg1Halted target (alg1Visited G α S acOn target z₀ (t + k)) ∨
        (alg1Visited G α S acOn target z₀ t).card <
          (alg1Visited G α S acOn target z₀ (t + k)).card := by
  classical
  let Vis : Finset V := alg1Visited G α S acOn target z₀ t
  let m : ℕ := Vis.card
  by_contra! hstall
  have hVis_eq : ∀ τ ≤ m, alg1Visited G α S acOn target z₀ (t + τ) = Vis := fun τ hτ ↦
    (Finset.eq_of_subset_of_card_le
      (alg1Visited_mono G α S acOn target z₀ (Nat.le_add_right t τ)) (hstall τ hτ).2).symm
  have hnot_τ : ∀ τ ≤ m, ¬ alg1Halted target (alg1Visited G α S acOn target z₀ (t + τ)) :=
    fun τ hτ ↦ (hstall τ hτ).1
  have hVis_ne_univ : Vis ≠ Finset.univ := fun huniv ↦
    hnot_halt (alg1Halted_iff.mpr (Or.inl huniv))
  have hVis_nonempty : Vis.Nonempty :=
    ⟨alg1Pos G α S acOn target z₀ t ⟨0, hN⟩,
      alg1Pos_mem_alg1Visited G α S acOn target z₀ t ⟨0, hN⟩⟩
  obtain ⟨_, _, w₀, hw₀_unvis, _, hw₀_disc⟩ :=
    exists_unvisited_mem_discoveredVertices hconn hVis_nonempty hVis_ne_univ
  let u_w₀ : discoveredCoords G Vis := ⟨w₀.1, coe_mem_discoveredCoords.mpr hw₀_disc⟩
  have hsrc_w₀ : 0 < discoveredSource G Vis Vis S u_w₀ :=
    (discoveredSource_pos_iff G Vis Vis hS u_w₀).mpr hw₀_unvis
  have hpos_vis : ∀ τ (hτ : τ ≤ m) (p : Fin N),
      alg1Pos G α S acOn target z₀ (t + τ) p ∈ Vis := fun τ hτ p ↦
    hVis_eq τ hτ ▸ alg1Pos_mem_alg1Visited G α S acOn target z₀ (t + τ) p
  let toDisc : ∀ (v : V), v ∈ discoveredVertices G Vis → discoveredCoords G Vis :=
    fun v hv ↦ ⟨v.1, coe_mem_discoveredCoords.mpr hv⟩
  let A_comp : ∀ τ (hτ : τ ≤ m), Finset (Fin N) := fun τ hτ ↦
    Finset.univ.filter fun p : Fin N ↦
      (discoveredMaze G Vis).Reachable
        (toDisc (alg1Pos G α S acOn target z₀ (t + τ) p)
          (subset_discoveredVertices G Vis (hpos_vis τ hτ p))) u_w₀
  have hA_ne : ∀ τ (hτ : τ ≤ m), (A_comp τ hτ).Nonempty := by
    intro τ hτ
    have hw₀_τ : w₀ ∈ discoveredVertices G (alg1Visited G α S acOn target z₀ (t + τ)) :=
      discoveredVertices_mono G (hVis_eq τ hτ).ge hw₀_disc
    obtain ⟨p, hp⟩ := exists_agent_reachable_discoveredMaze G α S acOn target z₀ (t + τ) hw₀_τ
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p,
      discoveredMaze_reachable_mono (hVis_eq τ hτ).le hp⟩⟩
  let pot : V → ℝ := alg1NodePotential G Vis Vis α S
  let M : ∀ τ (hτ : τ ≤ m), ℝ := fun τ hτ ↦
    (A_comp τ hτ).sup' (hA_ne τ hτ) fun p ↦ pot (alg1Pos G α S acOn target z₀ (t + τ) p)
  have hM_lt : ∀ τ (hτ1 : τ + 1 ≤ m), M τ (Nat.le_of_succ_le hτ1) < M (τ + 1) hτ1 := by
    intro τ hτ1
    have hτ : τ ≤ m := Nat.le_of_succ_le hτ1
    obtain ⟨p_star, hp_mem, hp_sup⟩ := Finset.exists_mem_eq_sup' (hA_ne τ hτ)
      fun p ↦ pot (alg1Pos G α S acOn target z₀ (t + τ) p)
    let pos_τ : Fin N → V := alg1Pos G α S acOn target z₀ (t + τ)
    let v_star : V := pos_τ p_star
    have hv_star_vis : v_star ∈ Vis := hpos_vis τ hτ p_star
    let u_v : discoveredCoords G Vis := toDisc v_star (subset_discoveredVertices G Vis hv_star_vis)
    have hreach_w₀ : (discoveredMaze G Vis).Reachable u_v u_w₀ := (Finset.mem_filter.mp hp_mem).2
    obtain ⟨u_y, hadj_uy, hgt_uy⟩ := exists_adj_hedacSolution_gt_of_reachable
      (isGridMaze_discoveredMaze hG Vis) hα (discoveredSource_nonneg G Vis Vis hS.le)
      (discoveredSource_of_mem G Vis Vis S hv_star_vis) ⟨u_w₀, hreach_w₀, hsrc_w₀⟩
    let y : V := ⟨u_y.1, discoveredCoords_subset G Vis u_y.2⟩
    have hy_disc : y ∈ discoveredVertices G Vis := coe_mem_discoveredCoords.mp u_y.2
    have hadj_vy : G.Adj v_star y := (discoveredMaze_adj G Vis u_v u_y).mp hadj_uy
    have hy_gt : M τ hτ < pot y := by
      have hv_pot : pot v_star = hedacSolution (discoveredMaze G Vis) α
          (discoveredSource G Vis Vis S) u_v := by
        dsimp only [pot]; rw [alg1NodePotential_of_mem G Vis Vis α S u_v.2, alg1Potential_def]
      have hy_pot : pot y = hedacSolution (discoveredMaze G Vis) α
          (discoveredSource G Vis Vis S) u_y := by
        dsimp only [pot]; rw [alg1NodePotential_of_mem G Vis Vis α S u_y.2, alg1Potential_def]
      linarith [hp_sup]
    have hunocc : ∀ j : Fin N, pos_τ j ≠ y := by
      intro j hj_eq
      have hj_uy : toDisc (pos_τ j) (subset_discoveredVertices G Vis (hpos_vis τ hτ j)) = u_y :=
        Subtype.ext (congr_arg (Subtype.val : V → ℤ × ℤ) hj_eq)
      have hj_reach : (discoveredMaze G Vis).Reachable
          (toDisc (pos_τ j) (subset_discoveredVertices G Vis (hpos_vis τ hτ j))) u_w₀ := by
        rw [hj_uy]; exact (SimpleGraph.Adj.reachable hadj_uy.symm).trans hreach_w₀
      have hj_mem : j ∈ A_comp τ hτ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_reach⟩
      have hj_le : pot (pos_τ j) ≤ M τ hτ := Finset.le_sup'
        (fun p ↦ pot (alg1Pos G α S acOn target z₀ (t + τ) p)) hj_mem
      rw [hj_eq] at hj_le
      linarith
    have hrun_τ : alg1Run G α S acOn target z₀ (t + τ) = (pos_τ, Vis) :=
      Prod.ext (alg1Pos_def G α S acOn target z₀ (t + τ)).symm
        ((alg1Visited_def G α S acOn target z₀ (t + τ)).symm.trans (hVis_eq τ hτ))
    have hnot_run : ¬ alg1Halted target (alg1Run G α S acOn target z₀ (t + τ)).2 := by
      rw [← alg1Visited_def]; exact hnot_τ τ hτ
    have hpos_next : alg1Pos G α S acOn target z₀ (t + (τ + 1)) =
        (alg1InnerLoop G Vis α S acOn (pos_τ, Vis)).1 := by
      rw [← Nat.add_assoc, alg1Pos_succ, alg1Step_of_not_halted G α S acOn target _ hnot_run,
        hrun_τ]
    have hloop_vis : (alg1InnerLoop G Vis α S acOn (pos_τ, Vis)).2 = Vis := by
      have h1 : alg1Visited G α S acOn target z₀ (t + (τ + 1)) =
          (alg1InnerLoop G Vis α S acOn (pos_τ, Vis)).2 := by
        rw [← Nat.add_assoc, alg1Visited_succ,
          alg1Step_of_not_halted G α S acOn target _ hnot_run, hrun_τ]
      exact h1.symm.trans (hVis_eq (τ + 1) hτ1)
    obtain ⟨q, hq_reach_from_v, hq_ge⟩ := alg1InnerLoop_exists_agent_at_or_ge G Vis α S acOn
      (hpos_vis τ hτ) hloop_vis p_star hy_disc hadj_vy hunocc
    have hq_pos_eq : (alg1InnerLoop G Vis α S acOn (pos_τ, Vis)).1 q =
        alg1Pos G α S acOn target z₀ (t + (τ + 1)) q := congr_fun hpos_next.symm q
    have hq_sub_eq :
        (⟨((alg1InnerLoop G Vis α S acOn (pos_τ, Vis)).1 q).1,
          coe_mem_discoveredCoords.mpr
            (alg1InnerLoop_pos_mem_discoveredVertices G Vis α S acOn pos_τ Vis
              (fun j ↦ subset_discoveredVertices G Vis (hpos_vis τ hτ j)) q)⟩ :
          discoveredCoords G Vis) =
        toDisc (alg1Pos G α S acOn target z₀ (t + (τ + 1)) q)
          (subset_discoveredVertices G Vis (hpos_vis (τ + 1) hτ1 q)) :=
      Subtype.ext (congr_arg (Subtype.val : V → ℤ × ℤ) hq_pos_eq)
    have hq_mem : q ∈ A_comp (τ + 1) hτ1 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
      rw [← hq_sub_eq]
      exact hq_reach_from_v.symm.trans hreach_w₀
    have hq_le_M1 : pot (alg1Pos G α S acOn target z₀ (t + (τ + 1)) q) ≤ M (τ + 1) hτ1 :=
      Finset.le_sup' (fun p ↦ pot (alg1Pos G α S acOn target z₀ (t + (τ + 1)) p)) hq_mem
    rw [hq_pos_eq] at hq_ge
    linarith
  let f : Fin (m + 1) → ℝ := fun i ↦ M i.1 (Nat.le_of_lt_succ i.2)
  have hf_strict : StrictMono f := strictMono_of_lt_succ fun i ↦ hM_lt i.1 i.2
  have hf_sub : (Finset.univ : Finset (Fin (m + 1))).image f ⊆ Vis.image pot := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    obtain ⟨p, _, hp_eq⟩ := Finset.exists_mem_eq_sup' (hA_ne i.1 (Nat.le_of_lt_succ i.2))
      fun p ↦ pot (alg1Pos G α S acOn target z₀ (t + i.1) p)
    dsimp only [f, M]
    rw [hp_eq]
    exact Finset.mem_image_of_mem pot (hpos_vis i.1 (Nat.le_of_lt_succ i.2) p)
  have hcard1 : ((Finset.univ : Finset (Fin (m + 1))).image f).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_fin]
  have hcard2 : (Vis.image pot).card ≤ m := Finset.card_image_le
  have hle := (Finset.card_le_card hf_sub).trans hcard2
  omega

private lemma exists_halted_within_defect_mul_card {G : SimpleGraph V} (hG : IsGridMaze G)
    (hconn : G.Connected) (hN : 0 < N) {α S : ℝ} (hα : 0 < α) (hS : 0 < S) (acOn : Bool)
    (target : Option V) (z₀ : Fin N → V) :
    ∀ (d t : ℕ), V.card - (alg1Visited G α S acOn target z₀ t).card ≤ d →
      ∃ k ≤ d * V.card, alg1Halted target (alg1Visited G α S acOn target z₀ (t + k))
  | 0, t, hd => by
      have hle := card_finset_subtype_le (alg1Visited G α S acOn target z₀ t)
      have heq_card : (alg1Visited G α S acOn target z₀ t).card = Fintype.card V := by
        rw [Fintype.card_coe]; omega
      exact ⟨0, by simp, alg1Halted_iff.mpr (Or.inl (Finset.eq_univ_of_card _ heq_card))⟩
  | d + 1, t, hd => by
      by_cases hhalt : alg1Halted target (alg1Visited G α S acOn target z₀ t)
      · exact ⟨0, Nat.zero_le _, by simpa using hhalt⟩
      · obtain ⟨k₁, hk₁_le, hstep⟩ :=
          alg1Visited_strict_growth hG hconn hN hα hS acOn target z₀ t hhalt
        have hk₁_V : k₁ ≤ V.card :=
          hk₁_le.trans (card_finset_subtype_le (alg1Visited G α S acOn target z₀ t))
        rcases hstep with hhalt₁ | hgrow
        · exact ⟨k₁, hk₁_V.trans (by rw [Nat.succ_mul]; omega), hhalt₁⟩
        · have hd' : V.card - (alg1Visited G α S acOn target z₀ (t + k₁)).card ≤ d := by
            have hle1 := card_finset_subtype_le (alg1Visited G α S acOn target z₀ (t + k₁))
            omega
          obtain ⟨k₂, hk₂_le, hhalt₂⟩ :=
            exists_halted_within_defect_mul_card hG hconn hN hα hS acOn target z₀ d (t + k₁) hd'
          refine ⟨k₁ + k₂, ?_, by simpa [Nat.add_assoc] using hhalt₂⟩
          rw [Nat.succ_mul]; omega

/-- Worst-case finite-time termination bound: on any connected orthogonal grid maze `G` with at
least one agent (`0 < N`), positive cooling parameter `0 < α`, and positive source scaling
`0 < S`, `alg1Halted` holds by step `V.card * V.card` for every `acOn` and `target`. -/
theorem alg1Halted_at_card_sq {G : SimpleGraph V} (hG : IsGridMaze G) (hconn : G.Connected)
    (hN : 0 < N) {α S : ℝ} (hα : 0 < α) (hS : 0 < S) (acOn : Bool) (target : Option V)
    (z₀ : Fin N → V) :
    alg1Halted target (alg1Visited G α S acOn target z₀ (V.card * V.card)) := by
  obtain ⟨k, hk_le, hhalt⟩ := exists_halted_within_defect_mul_card hG hconn hN hα hS acOn target
    z₀ V.card 0 (Nat.sub_le _ _)
  rw [Nat.zero_add] at hhalt
  exact alg1Halted_mono G α S acOn target z₀ hk_le hhalt

/-- Complete multi-agent maze exploration theorem: on any connected orthogonal grid maze `G` with
`0 < N`, `0 < α`, and `0 < S`, running centralized exploration without an early exit target
(`target = none`) visits every vertex of `V` within `V.card * V.card` steps and drives the total
source over the discovered domain to zero. -/
theorem alg1Visited_complete_exploration {G : SimpleGraph V} (hG : IsGridMaze G)
    (hconn : G.Connected) (hN : 0 < N) {α S : ℝ} (hα : 0 < α) (hS : 0 < S) (acOn : Bool)
    (z₀ : Fin N → V) :
    alg1Visited G α S acOn none z₀ (V.card * V.card) = Finset.univ ∧
      ∑ u : discoveredCoords G (alg1Visited G α S acOn none z₀ (V.card * V.card)),
        discoveredSource G (alg1Visited G α S acOn none z₀ (V.card * V.card))
          (alg1Visited G α S acOn none z₀ (V.card * V.card)) S u = 0 := by
  have huniv : alg1Visited G α S acOn none z₀ (V.card * V.card) = Finset.univ := by
    simpa [alg1Halted_iff] using
      alg1Halted_at_card_sq hG hconn hN hα hS acOn none z₀
  have hne : (alg1Visited G α S acOn none z₀ (V.card * V.card)).Nonempty :=
    ⟨alg1Pos G α S acOn none z₀ (V.card * V.card) ⟨0, hN⟩,
      alg1Pos_mem_alg1Visited G α S acOn none z₀ (V.card * V.card) ⟨0, hN⟩⟩
  exact ⟨huniv, (sum_discoveredSource_eq_zero_iff_eq_univ hconn hne hS).mpr huniv⟩

/-- Stationary target discovery theorem: on any connected orthogonal grid maze `G` with `0 < N`,
`0 < α`, and `0 < S`, running centralized exploration with `target = some exitNode` reaches
`exitNode` within at most `V.card * V.card` discrete time steps. -/
theorem alg1Visited_finds_target {G : SimpleGraph V} (hG : IsGridMaze G) (hconn : G.Connected)
    (hN : 0 < N) {α S : ℝ} (hα : 0 < α) (hS : 0 < S) (acOn : Bool) (z₀ : Fin N → V)
    (exitNode : V) :
    exitNode ∈ alg1Visited G α S acOn (some exitNode) z₀ (V.card * V.card) := by
  rcases alg1Halted_iff.mp
      (alg1Halted_at_card_sq hG hconn hN hα hS acOn (some exitNode) z₀) with huniv | ⟨e, he, hvis⟩
  · exact huniv ▸ Finset.mem_univ exitNode
  · simp only [Option.mem_def, Option.some.injEq] at he
    exact he ▸ hvis

/-- Collision-free complete exploration theorem: when collision avoidance is active
(`acOn = true`) and initial agent positions `z₀` are pairwise distinct (`Function.Injective z₀`),
centralized exploration on any connected orthogonal grid maze simultaneously prevents inter-agent
collisions at every step `t : ℕ` and visits every node of `V` within `V.card * V.card` steps. -/
theorem alg1_collisionFree_and_complete_exploration {G : SimpleGraph V} (hG : IsGridMaze G)
    (hconn : G.Connected) (hN : 0 < N) {α S : ℝ} (hα : 0 < α) (hS : 0 < S)
    {z₀ : Fin N → V} (hinj : Function.Injective z₀) :
    (∀ t : ℕ, Function.Injective (alg1Pos G α S true none z₀ t)) ∧
      alg1Visited G α S true none z₀ (V.card * V.card) = Finset.univ :=
  ⟨alg1Pos_injective_of_acOn G α S none hinj,
    (alg1Visited_complete_exploration hG hconn hN hα hS true z₀).1⟩

end LyapunovProgressAndExploration

section MultiAgentPerfectMazeBenchmark

/-- Two-agent witness on the 3-node L-corridor perfect maze
`V_L = {(0, 0), (1, 0), (1, 1)}`: starting two agents at distinct nodes `(0, 0)` and `(1, 0)`
with `α = 3 / 10`, `S = 1`, and collision avoidance enabled (`acOn = true`),
`G_L = polyominoGraph V_L` is a genuine perfect maze on which agent positions remain
collision-free at all discrete times and every node of `V_L` is visited by step `9`. -/
theorem exists_twoAgent_perfectMaze_collisionFree_exploration :
    let V_L : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (1, 1)}
    let G_L : SimpleGraph V_L := polyominoGraph V_L
    let z₀ : Fin 2 → V_L := fun p ↦
      if p = 0 then ⟨(0, 0), by decide⟩ else ⟨(1, 0), by decide⟩
    IsPerfectMaze G_L ∧ Function.Injective z₀ ∧
      (∀ t : ℕ, Function.Injective (alg1Pos G_L (3 / 10) 1 true none z₀ t)) ∧
      alg1Visited G_L (3 / 10) 1 true none z₀ 9 = Finset.univ := by
  intro V_L G_L z₀
  have hpoly2 : IsPolyomino ({(1, 0), (0, 0)} : Finset (ℤ × ℤ)) :=
    (isPolyomino_singleton (0, 0)).insert_of_adj (Finset.mem_singleton_self (0, 0)) (by decide)
  have hpoly3 : IsPolyomino ({(1, 1), (1, 0), (0, 0)} : Finset (ℤ × ℤ)) :=
    hpoly2.insert_of_adj (by decide : (1, 0) ∈ ({(1, 0), (0, 0)} : Finset (ℤ × ℤ))) (by decide)
  have hconn : G_L.Connected := by
    change (polyominoGraph V_L).Connected
    rw [show V_L = {(1, 1), (1, 0), (0, 0)} by decide]
    exact hpoly3.connected
  have htree : G_L.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    exact ⟨hconn, by decide⟩
  have hperf : IsPerfectMaze G_L :=
    (isPerfectMaze_def G_L).mpr ⟨isGridMaze_polyominoGraph V_L, htree⟩
  have hinj : Function.Injective z₀ := by decide
  have hexp := alg1_collisionFree_and_complete_exploration hperf.isGridMaze hconn
    (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 3 / 10) zero_lt_one hinj
  have hcard : V_L.card * V_L.card = 9 := by decide
  exact ⟨hperf, hinj, hexp.1, by simpa [hcard] using hexp.2⟩

end MultiAgentPerfectMazeBenchmark

end Papers.arxiv_2310_02121
