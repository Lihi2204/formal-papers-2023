module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16832.CompeteLoop

import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lazy Walk-Advance Spread Automaton & Stage 3 High-Probability Guarantee

This module defines the `distW`-optimal walk, the coarse-cluster center lookup, and the lazy
table-revelation walk-advance automaton for `Compete(S)`, and proves that Stage 3's i.i.d. fine
scale-slot sequence guarantees timely walk completion w.h.p.:

* `optWalkOf`: designated `distW`-optimal simple path `G.Walk u y` under the coarse vertex weights.
* `coarseCenterOpt`, `fineStepGoodAt`: coarse cluster membership and fine-scale goodness predicates.
* `WalkSimState`, `walkSimNextQuery`, `walkSimTrans`: the lazy table-revelation automaton tracking
  walk progress along `optWalkOf x₀ y` using coarse-cluster fine sequences and background steps,
  with a budget freeze guard at `target + p.TBase / 2`.
* `SeqSpreadGood` & `seqSpreadGood_whp`: via `pmf_pi_lazy_eval_eq`, `weightedSpread_tail_le`, and
  `scaleWeight_drift_le_one`, proves that Stage 3's i.i.d. `rawSeq` satisfies `SeqSpreadGood` with
  failure probability at most `n ^ (-(c + 5))`.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section OptimalWalkAndHelpers

/-- Coarse vertex weight function induced by a `PrecompClusterings` configuration `cl`. -/
noncomputable def precompWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (p : CompeteParams)
    (cl : V → PrecompClusterings p) (v : V) : ℝ :=
  p.vertexWeight G (precompMIS cl) (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) v

theorem precompWeight_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (p : CompeteParams)
    (cl : V → PrecompClusterings p) :
    precompWeight G p cl =
      p.vertexWeight G (precompMIS cl) (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) := by
  rfl

theorem precompWeight_ge_C1 {V : Type*} [Fintype V] (G : SimpleGraph V) (p : CompeteParams)
    (cl : V → PrecompClusterings p) (v : V) :
    p.C1 ≤ precompWeight G p cl v := by
  classical
  dsimp only [precompWeight]
  rw [CompeteParams.vertexWeight_eq]
  split_ifs
  · exact le_rfl
  · rw [CompeteParams.CBg_eq]
    have hnn : (0 : ℝ) ≤ ((p.TBgWin + p.TStepMax : ℕ) : ℝ) / (p.rBg : ℝ) := by positivity
    linarith

theorem precompWeight_le_CBg {V : Type*} [Fintype V] (G : SimpleGraph V) (p : CompeteParams)
    (cl : V → PrecompClusterings p) (v : V) :
    precompWeight G p cl v ≤ p.CBg := by
  classical
  dsimp only [precompWeight]
  rw [CompeteParams.vertexWeight_eq]
  split_ifs
  · rw [CompeteParams.CBg_eq]
    have hnn : (0 : ℝ) ≤ ((p.TBgWin + p.TStepMax : ℕ) : ℝ) / (p.rBg : ℝ) := by positivity
    linarith
  · exact le_rfl

theorem precompWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (p : CompeteParams)
    (cl : V → PrecompClusterings p) (v : V) :
    0 ≤ precompWeight G p cl v := by
  have h1 : 0 ≤ p.C1 := by rw [CompeteParams.C1_eq]; positivity
  exact h1.trans (precompWeight_ge_C1 G p cl v)

/-- Designated `distW`-optimal simple path from `u` to `y` under `precompWeight G p cl`. -/
noncomputable def optWalkOf {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (p : CompeteParams) (cl : V → PrecompClusterings p) (u y : V) : G.Walk u y :=
  (exists_distW_path hconn (precompWeight_nonneg G p cl) u y).choose

theorem optWalkOf_isPath {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (p : CompeteParams) (cl : V → PrecompClusterings p) (u y : V) :
    (optWalkOf G hconn p cl u y).IsPath :=
  (exists_distW_path hconn (precompWeight_nonneg G p cl) u y).choose_spec.1

theorem optWalkOf_weight_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (p : CompeteParams) (cl : V → PrecompClusterings p) (u y : V) :
    walkWeight (precompWeight G p cl) (optWalkOf G hconn p cl u y) =
      distW G (precompWeight G p cl) u y :=
  (exists_distW_path hconn (precompWeight_nonneg G p cl) u y).choose_spec.2.1

theorem optWalkOf_length_lt_card {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (p : CompeteParams) (cl : V → PrecompClusterings p) (u y : V) :
    (optWalkOf G hconn p cl u y).length < Fintype.card V := by
  have hpath := optWalkOf_isPath G hconn p cl u y
  have hlen : (optWalkOf G hconn p cl u y).support.length ≤ Fintype.card V :=
    hpath.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support] at hlen
  omega

/-- Along any walk `w`, graph distance between vertices at indices `a ≤ b ≤ w.length` is at most
`b - a`. -/
theorem walk_dist_getVert_le_sub {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u y : V} (w : G.Walk u y) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    G.dist (w.getVert a) (w.getVert b) ≤ b - a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp [SimpleGraph.dist_self]
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; simp [SimpleGraph.dist_self]
    · have hprev := ih (by omega) (by omega)
      have hadj : G.Adj (w.getVert b) (w.getVert (b + 1)) :=
        SimpleGraph.Walk.adj_getVert_succ w (by omega)
      have h1 : G.dist (w.getVert b) (w.getVert (b + 1)) ≤ 1 :=
        SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      have htri : G.dist (w.getVert a) (w.getVert (b + 1)) ≤
          G.dist (w.getVert a) (w.getVert b) + G.dist (w.getVert b) (w.getVert (b + 1)) :=
        hconn.dist_triangle
      omega

/-- Unique coarse cluster center containing `v` whenever `v` has an `RInner`-gap in `cl`. -/
noncomputable def coarseCenterOpt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) (v : V) : Option V := by
  classical
  exact if HasClusterGap G (precompMIS cl)
      (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) v p.RInner then
    if hex : ∃ w : precompMIS cl, (cl w.1).coarseSched.cluster.interiorLvl = some 0 ∧
        ∀ u, G.dist v u ≤ p.RInner →
          (cl u).coarseSched.cluster.centerId = (cl w.1).coarseSched.cluster.selfId ∧
          (cl u).coarseSched.cluster.isBoundary = false ∧
          (cl u).coarseSched.cluster.interiorLvl = some (G.dist u w.1) then
      some hex.choose.1
    else none
  else none

theorem coarseCenterOpt_eq_some_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : CompeteParams} {cl : V → PrecompClusterings p}
    (hcl : ClusteringsGood G p cl) (v : V) :
    (∃ w_c, coarseCenterOpt G p cl v = some w_c) ↔
      HasClusterGap G (precompMIS cl)
        (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) v p.RInner := by
  classical
  constructor
  · rintro ⟨w_c, hw⟩
    unfold coarseCenterOpt at hw
    by_cases hgap : HasClusterGap G (precompMIS cl)
        (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) v p.RInner
    · exact hgap
    · simp [hgap] at hw
  · intro hgap
    have hex := hcl.coarse_part.hasGap_interior v p.RInner hgap
    refine ⟨hex.choose.1, ?_⟩
    unfold coarseCenterOpt
    simp [hgap, hex]

theorem coarseCenterOpt_spec {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : CompeteParams} {cl : V → PrecompClusterings p} {v w_c : V}
    (hw : coarseCenterOpt G p cl v = some w_c) :
    HasClusterGap G (precompMIS cl)
      (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) v p.RInner ∧
    (cl w_c).coarseSched.cluster.interiorLvl = some 0 ∧
    ∀ u, G.dist v u ≤ p.RInner →
      (cl u).coarseSched.cluster.centerId = (cl w_c).coarseSched.cluster.selfId ∧
      (cl u).coarseSched.cluster.isBoundary = false ∧
      (cl u).coarseSched.cluster.interiorLvl = some (G.dist u w_c) := by
  classical
  unfold coarseCenterOpt at hw
  split_ifs at hw with hgap hex
  have hweq : hex.choose.1 = w_c := Option.some.inj hw
  subst hweq
  exact ⟨hgap, hex.choose_spec.1, hex.choose_spec.2⟩

theorem coarseCenterOpt_same_of_dist_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : CompeteParams} {cl : V → PrecompClusterings p}
    (hcl : ClusteringsGood G p cl) {v v' w_c w_c' : V}
    (hv : coarseCenterOpt G p cl v = some w_c)
    (hv' : coarseCenterOpt G p cl v' = some w_c')
    (hdist : G.dist v v' ≤ p.RInner) :
    w_c' = w_c := by
  have h1 := ((coarseCenterOpt_spec hv).2.2 v' hdist).1
  have h2 := ((coarseCenterOpt_spec hv').2.2 v' (by simp)).1
  exact hcl.coarse_part.ids_injective (h2.symm.trans h1)

/-- Whether fine clustering `(j, k)` is good at vertex `v` (`HasClusterGap` at radius `rFine j`
and every winning center of `v` is at distance `≤ 100000 * lamAlpha * 2 ^ j`). -/
@[expose] def fineStepGoodAt {V : Type*} [Fintype V] (G : SimpleGraph V) (p : CompeteParams)
    (cl : V → PrecompClusterings p) (v : V) (jk : scaleRange p.D × Fin p.K_fine) : Prop :=
  HasClusterGap G (precompMIS cl)
    (fun w ↦ ((cl w.1).fineSched jk.1 jk.2).cluster.shift.1) v (CompeteParams.rFine jk.1.1) ∧
  ∀ w : precompMIS cl,
    IsClusterWinner G (precompMIS cl) v
      (fun u ↦ (((cl u.1).fineSched jk.1 jk.2).cluster.shift.1 : ℝ)) w →
    (G.dist v w.1 : ℝ) ≤ 100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ jk.1.1

/-- Under `LargeDiamRegime`, `p.rBg ≥ 1`, `rFine j ≥ 1`, `rFine j ≤ p.RInner`,
`2 * p.tFine j ≤ 1410000 * lamAlpha * 2 ^ j`, `2 ^ p.jMin ≤ p.tFine j`, `1000 ≤ 2 ^ j`,
`j ≤ p.jMax`, and `1 ≤ p.lamAlpha`. -/
theorem largeDiam_fine_bg_step_bounds {n D α c sBound : ℕ}
    (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    1 ≤ p.rBg ∧
    (∀ j ∈ scaleRange p.D, 1 ≤ CompeteParams.rFine j) ∧
    (∀ j ∈ scaleRange p.D, CompeteParams.rFine j ≤ p.RInner) ∧
    (∀ j ∈ scaleRange p.D,
      ((2 * p.tFine j : ℕ) : ℝ) ≤ 1410000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j) ∧
    (∀ j ∈ scaleRange p.D, 2 ^ p.jMin ≤ p.tFine j) ∧
    (∀ j ∈ scaleRange p.D, 1000 ≤ 2 ^ j) ∧
    (∀ j ∈ scaleRange p.D, j ≤ p.jMax) ∧
    1 ≤ p.lamAlpha := by
  intro p
  have hD1024 := largeDiam_D_ge_1024 h
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hpD_eq : p.D = D := mkCompeteParams_D n D α c sBound
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
  have hR_pos : 0 < p.R := by rw [mkCompeteParams_R]; positivity
  have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hD001 : (10 ^ 12 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    have h2 : (36 * 10 ^ 6 : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by nlinarith only [hu6000]
    have h4 : (10 ^ 12 : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by
      have : (uBase n c : ℝ) ^ 4 = (uBase n c : ℝ) ^ 2 * (uBase n c : ℝ) ^ 2 := by ring
      nlinarith only [this, h2]
    exact h4.trans hu4
  have hlam1 : 1 ≤ p.lamAlpha := by rw [mkCompeteParams_lamAlpha]; exact le_max_left 1 _
  have hrBg1 : 1 ≤ p.rBg := by
    rw [CompeteParams.rBg_eq, mkCompeteParams_Dp1]
    have h1 : (1000 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (0.01 : ℝ) ≤ 0.1)
      linarith only [hD001, this]
    have h2 : 1000 ≤ Nat.ceil ((D : ℝ) ^ (0.1 : ℝ)) := by
      exact_mod_cast h1.trans (Nat.le_ceil _)
    omega
  have hpow_ge : ∀ j ∈ scaleRange p.D, 1000 ≤ 2 ^ j := fun j hj ↦ by
    rw [hpD_eq] at hj
    have h1 := (mem_scaleRange_pow_two_bounds h hj).1
    exact_mod_cast (by linarith only [hD001, h1] : (1000 : ℝ) ≤ (2 : ℝ) ^ j)
  have hj_le_max : ∀ j ∈ scaleRange p.D, j ≤ p.jMax := fun j hj ↦ by
    rw [hpD_eq] at hj
    rw [mkCompeteParams_jMax]
    exact (Nat.le_floor_iff (by
      have := largeDiam_logb2_D_ge_4000 h; linarith)).mpr (mem_scaleRange_iff.mp hj).2.2
  have hjMin_le : ∀ j ∈ scaleRange p.D, p.jMin ≤ j := fun j hj ↦ by
    rw [hpD_eq] at hj
    rw [mkCompeteParams_jMin]
    exact Nat.ceil_le.mpr (mem_scaleRange_iff.mp hj).2.1
  have hrFine1 : ∀ j ∈ scaleRange p.D, 1 ≤ CompeteParams.rFine j := fun j hj ↦ by
    rw [CompeteParams.rFine_eq]
    have := hpow_ge j hj
    omega
  have hrFine_le : ∀ j ∈ scaleRange p.D, CompeteParams.rFine j ≤ p.RInner := fun j hj ↦ by
    rw [CompeteParams.rFine_eq, CompeteParams.RInner_eq, CompeteParams.LMax_eq]
    have h1 : 2 ^ j / 20 ≤ 2 ^ j := Nat.div_le_self _ _
    have h2 : 2 ^ j ≤ 2 ^ p.jMax := Nat.pow_le_pow_right (by norm_num) (hj_le_max j hj)
    have h3 : 2 ^ p.jMax ≤ p.ℓFine p.jMax := by
      rw [CompeteParams.ℓFine_eq]
      have : 1 ≤ 100002 * p.lamAlpha := by nlinarith
      exact Nat.le_mul_of_pos_left _ (by omega)
    have h4 : p.ℓFine p.jMax ≤ max (p.ℓFine p.jMax) (p.TBg + 1) := le_max_left _ _
    omega
  have h2tFine : ∀ j ∈ scaleRange p.D,
      ((2 * p.tFine j : ℕ) : ℝ) ≤ 1410000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j := fun j hj ↦ by
    have hub := icpRounds_le (L := p.L) (R := p.R) (ℓ := p.ℓFine j) (by omega) (by omega)
    have ht_le : (p.tFine j : ℝ) ≤ 6 * (p.ℓFine j : ℝ) + (48 * p.R * p.L ^ 2 : ℝ) := by
      rw [CompeteParams.tFine_eq]; exact_mod_cast hub
    have h48 := largeDiam_48RL_le (α := α) h
    have h2j_ge : (D : ℝ) ^ (0.01 : ℝ) ≤ (2 : ℝ) ^ j := by
      rw [hpD_eq] at hj; exact (mem_scaleRange_pow_two_bounds h hj).1
    have hlamR : (1 : ℝ) ≤ (p.lamAlpha : ℝ) := by exact_mod_cast hlam1
    have h48_le : (48 * p.R * p.L ^ 2 : ℝ) ≤ (p.lamAlpha : ℝ) * (2 : ℝ) ^ j := by
      have h1 : (48 * p.R * p.L ^ 2 : ℝ) ≤ (2 : ℝ) ^ j := h48.trans h2j_ge
      nlinarith only [h1, hlamR, show (0 : ℝ) ≤ (2 : ℝ) ^ j by positivity]
    have hℓdef : (p.ℓFine j : ℝ) = 100002 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j := by
      rw [CompeteParams.ℓFine_eq]; push_cast; rfl
    push_cast
    have hnn : (0 : ℝ) ≤ (p.lamAlpha : ℝ) * (2 : ℝ) ^ j := by positivity
    nlinarith only [ht_le, h48_le, hℓdef, hnn]
  have htFine_ge : ∀ j ∈ scaleRange p.D, 2 ^ p.jMin ≤ p.tFine j := fun j hj ↦ by
    have h1 : 2 ^ p.jMin ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (hjMin_le j hj)
    have h2 : 2 ^ j ≤ p.ℓFine j := by
      rw [CompeteParams.ℓFine_eq]
      have : 1 ≤ 100002 * p.lamAlpha := by nlinarith
      exact Nat.le_mul_of_pos_left _ (by omega)
    have h3 : p.ℓFine j ≤ p.tFine j := by
      rw [CompeteParams.tFine_eq, icpRounds_eq, icpPhaseRounds_eq, icpNumBlocks_eq]
      set M := p.R * p.L
      set a := p.ℓFine j / M
      set b := (p.ℓFine j + p.L * icpGap p.L p.R) / M
      have hRLpos : 0 < M := Nat.mul_pos hR_pos (by omega : 0 < p.L)
      have hdiv1 : p.ℓFine j < M * (a + 1) := Nat.lt_mul_div_succ (p.ℓFine j) hRLpos
      have hdiv2 : a ≤ b := Nat.div_le_div_right (Nat.le_add_right _ _)
      have hmul1 : M * (a + 1) ≤ (b + 2) * (2 * M) := by nlinarith only [hdiv2, hRLpos]
      omega
    exact h1.trans (h2.trans h3)
  exact ⟨hrBg1, hrFine1, hrFine_le, h2tFine, htFine_ge, hpow_ge, hj_le_max, hlam1⟩

/-- Under `LargeDiamRegime`, `p.TBgWin + p.TStepMax ≤ p.TBase / 2` and
`exp (-p.theta * (p.TBase / 2)) ≤ n ^ (-(p.cIn + 10))`. -/
theorem largeDiam_half_TBase_bounds {n D α c sBound : ℕ}
    (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    ((p.TBgWin + p.TStepMax : ℕ) : ℝ) ≤ p.TBase / 2 ∧
    Real.exp (-p.theta * (p.TBase / 2)) ≤ (n : ℝ) ^ (-((p.cIn : ℝ) + 10)) := by
  intro p
  have hDpos : (0 : ℝ) < (D : ℝ) := by have := largeDiam_D_ge_1024 h; positivity
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    have := largeDiam_D_ge_1024 h; exact_mod_cast (by omega : 1 ≤ D)
  have hpD_eq : p.D = D := mkCompeteParams_D n D α c sBound
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hpcIn_eq : p.cIn = c + 12 := mkCompeteParams_cIn n D α c sBound
  have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
  have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
  have hu5 : (uBase n c : ℝ) ^ 5 ≤ (D : ℝ) ^ (0.0125 : ℝ) := by
    simpa [show (5 : ℝ) / 400 = (0.0125 : ℝ) by norm_num] using uBase_pow_le_rpow h 5
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hu_sq : (36 * 10 ^ 6 : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by nlinarith only [hu6000]
  have hu_4 : (10 ^ 12 : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by
    have : (uBase n c : ℝ) ^ 4 = (uBase n c : ℝ) ^ 2 * (uBase n c : ℝ) ^ 2 := by ring
    nlinarith only [this, hu_sq]
  have hD001 : (10 ^ 12 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := hu_4.trans hu4
  -- Part 1: `p.TBgWin + p.TStepMax ≤ 15 * D ^ 0.105 ≤ D ^ 0.125 / 2 = p.TBase / 2`:
  have ⟨hStep14, _, hTBgWin_le⟩ := largeDiam_TStepMax_TBgWin_le (α := α) h
  have hpart1 : ((p.TBgWin + p.TStepMax : ℕ) : ℝ) ≤ p.TBase / 2 := by
    rw [CompeteParams.TBase_eq, hpD_eq]
    have hsum : ((p.TBgWin + p.TStepMax : ℕ) : ℝ) ≤ 15 * (D : ℝ) ^ (0.105 : ℝ) := by
      push_cast; linarith
    have hmul : (D : ℝ) ^ (0.105 : ℝ) * (D : ℝ) ^ (0.02 : ℝ) = (D : ℝ) ^ (0.125 : ℝ) := by
      rw [← Real.rpow_add hDpos]; norm_num
    have h30 : (30 : ℝ) ≤ (D : ℝ) ^ (0.02 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (0.01 : ℝ) ≤ 0.02)
      linarith only [hD001, this]
    nlinarith only [hsum, hmul, h30, Real.rpow_pos_of_pos hDpos (0.105 : ℝ)]
  -- Part 2: `exp (-p.theta * (p.TBase / 2)) ≤ n ^ (-(p.cIn + 10))`:
  have hpart2 : Real.exp (-p.theta * (p.TBase / 2)) ≤ (n : ℝ) ^ (-((p.cIn : ℝ) + 10)) := by
    have hL_u : 200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
      rw [hpcIn_eq, hpL_eq, uBase_eq]; push_cast; ring
    have hjMax_le : (2 : ℝ) ^ p.jMax ≤ (D : ℝ) ^ (0.1 : ℝ) := pow_two_jMax_le_rpow h
    have hlam_le_L : (p.lamAlpha : ℝ) ≤ (p.L : ℝ) := by
      exact_mod_cast lamAlpha_le_L (α := α) h
    have hLu : (p.L : ℝ) ≤ (uBase n c : ℝ) := by
      have : (1 : ℝ) ≤ 200 * ((p.cIn : ℝ) + 3) := by linarith [Nat.cast_nonneg (α := ℝ) p.cIn]
      nlinarith only [hL_u, this, Nat.cast_nonneg (α := ℝ) p.L]
    have hden_le : 1000 * p.C1 * (2 : ℝ) ^ p.jMax ≤ (D : ℝ) ^ (0.1125 : ℝ) := by
      rw [CompeteParams.C1_eq]
      have h1 : 1000 * ((10 ^ 8 : ℝ) * (p.lamAlpha : ℝ)) ≤ (uBase n c : ℝ) ^ 5 := by
        have h4 : (10 ^ 11 : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by linarith only [hu_4]
        have h5 : (10 ^ 11 : ℝ) * (uBase n c : ℝ) ≤ (uBase n c : ℝ) ^ 5 := by
          have : (uBase n c : ℝ) ^ 5 = (uBase n c : ℝ) ^ 4 * (uBase n c : ℝ) := by ring
          rw [this]; nlinarith only [h4, hu6000]
        nlinarith only [hlam_le_L, hLu, h5]
      have hmul : (D : ℝ) ^ (0.0125 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) = (D : ℝ) ^ (0.1125 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      calc 1000 * ((10 ^ 8 : ℝ) * (p.lamAlpha : ℝ)) * (2 : ℝ) ^ p.jMax
          ≤ (D : ℝ) ^ (0.0125 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) :=
            mul_le_mul (h1.trans hu5) hjMax_le (by positivity) (by positivity)
        _ = (D : ℝ) ^ (0.1125 : ℝ) := hmul
    have hden_pos : 0 < 1000 * p.C1 * (2 : ℝ) ^ p.jMax := by
      have hlam_pos : (0 : ℝ) < (p.lamAlpha : ℝ) := by
        rw [mkCompeteParams_lamAlpha]
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      rw [CompeteParams.C1_eq]; positivity
    have hprod_ge : ((p.cIn : ℝ) + 10) * (p.L : ℝ) ≤ p.theta * (p.TBase / 2) := by
      rw [CompeteParams.theta_eq, CompeteParams.TBase_eq, hpD_eq]
      rw [show 1 / (1000 * p.C1 * (2 : ℝ) ^ p.jMax) * ((D : ℝ) ^ (0.125 : ℝ) / 2) =
          (D : ℝ) ^ (0.125 : ℝ) / (2 * (1000 * p.C1 * (2 : ℝ) ^ p.jMax)) by ring,
        le_div_iff₀ (by positivity)]
      have hmul : (D : ℝ) ^ (0.0125 : ℝ) * (D : ℝ) ^ (0.1125 : ℝ) = (D : ℝ) ^ (0.125 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h1 : 2 * (((p.cIn : ℝ) + 10) * (p.L : ℝ)) ≤ (D : ℝ) ^ (0.0125 : ℝ) := by
        have h2 : ((p.cIn : ℝ) + 10) * (p.L : ℝ) ≤ (uBase n c : ℝ) := by
          have : (2 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hL_ge2
          nlinarith only [hL_u, this, Nat.cast_nonneg (α := ℝ) p.cIn]
        have h3 : 2 * (uBase n c : ℝ) ≤ (uBase n c : ℝ) ^ 5 := by
          have : (uBase n c : ℝ) ^ 5 = (uBase n c : ℝ) * (uBase n c : ℝ) ^ 4 := by ring
          nlinarith only [this, hu_4, hu6000]
        linarith only [h2, h3, hu5]
      calc ((p.cIn : ℝ) + 10) * (p.L : ℝ) * (2 * (1000 * p.C1 * (2 : ℝ) ^ p.jMax))
          = (2 * (((p.cIn : ℝ) + 10) * (p.L : ℝ))) * (1000 * p.C1 * (2 : ℝ) ^ p.jMax) := by ring
        _ ≤ (D : ℝ) ^ (0.0125 : ℝ) * (D : ℝ) ^ (0.1125 : ℝ) :=
            mul_le_mul h1 hden_le (le_of_lt hden_pos) (by positivity)
        _ = (D : ℝ) ^ (0.125 : ℝ) := hmul
    have hexp_le : Real.exp (-p.theta * (p.TBase / 2)) ≤
        Real.exp (-((p.cIn : ℝ) + 10) * (p.L : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [hpL_eq] at hexp_le
    exact hexp_le.trans (exp_neg_mul_L_le_rpow h.hn (k := (p.cIn : ℝ) + 10) (by positivity))
  exact ⟨hpart1, hpart2⟩

end OptimalWalkAndHelpers

section LazyWalkAutomaton

/-- State of the lazy walk-advance automaton along a fixed walk `walk` starting from `(i₀, t₀)`. -/
structure WalkSimState (V : Type*) (p : CompeteParams) where
  /-- Current walk vertex index (unclamped; completion means `walk.length ≤ idx`). -/
  idx : ℕ
  /-- Actual round clock in `competeLoopProtocol` (`≥ t₀`). -/
  realClk : ℕ
  /-- Billed supermartingale clock (starts at `0`; tracks elapsed time up to `TStepMax` slack). -/
  billedClk : ℝ
  /-- Whether alignment slack has been paid (`true` means `realClk ≤ t₀ + billedClk`). -/
  needsAlign : Bool
  /-- Number of fine-sequence entries revealed so far for each coarse center `w_c`. -/
  coarseIdx : V → ℕ
  /-- Cumulative round clock `2 * mainStepStart` of revealed fine steps for each `w_c`. -/
  coarseClk : V → ℕ
  /-- Set of already-queried `(w_c, q)` slots (`visited = {(w, q) | q.1 < coarseIdx w}`). -/
  visited : Finset (V × Fin p.QSeq)

/-- Initial automaton state for starting index `i₀` and starting round `t₀`. -/
@[expose] def walkSimInit {V : Type*} (p : CompeteParams) (i₀ t₀ : ℕ) : WalkSimState V p where
  idx := i₀
  realClk := t₀
  billedClk := 0
  needsAlign := true
  coarseIdx := fun _ ↦ 0
  coarseClk := fun _ ↦ 0
  visited := ∅

/-- Next-slot query function for the lazy walk-advance automaton along `walk`, freezing once
either `walk.length ≤ s.idx` or `freezeBudget ≤ s.billedClk`. -/
@[expose] noncomputable def walkSimNextQuery {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y)
    (freezeBudget : ℝ) (s : WalkSimState V p) : Option (V × Fin p.QSeq) := by
  classical
  exact if walk.length ≤ s.idx ∨ freezeBudget ≤ s.billedClk then none
  else
    match coarseCenterOpt G p cl (walk.getVert s.idx) with
    | none => none
    | some w_c =>
      if hq : s.coarseIdx w_c < p.QSeq then some (w_c, ⟨s.coarseIdx w_c, hq⟩)
      else none

/-- Transition function for the lazy walk-advance automaton along `walk`, freezing once either
`walk.length ≤ s.idx` or `freezeBudget ≤ s.billedClk`. -/
@[expose] noncomputable def walkSimTrans {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y)
    (freezeBudget : ℝ) (s : WalkSimState V p)
    (oval : Option (scaleRange p.D × Fin p.K_fine)) : WalkSimState V p := by
  classical
  exact if walk.length ≤ s.idx ∨ freezeBudget ≤ s.billedClk then s
  else
    let v := walk.getVert s.idx
    match coarseCenterOpt G p cl v with
    | none =>
      { s with
        idx := s.idx + p.rBg
        realClk := s.realClk + p.TBgWin
        billedClk := s.billedClk + ((p.TBgWin + p.TStepMax : ℕ) : ℝ)
        needsAlign := true }
    | some w_c =>
      if hq : s.coarseIdx w_c < p.QSeq then
        match oval with
        | none => s
        | some jk =>
          let stepLen := 2 * p.tFine jk.1.1
          let qFin : Fin p.QSeq := ⟨s.coarseIdx w_c, hq⟩
          let cIdx' := Function.update s.coarseIdx w_c (s.coarseIdx w_c + 1)
          let cClk' := Function.update s.coarseClk w_c (s.coarseClk w_c + stepLen)
          let vis' := insert (w_c, qFin) s.visited
          if s.coarseClk w_c < s.realClk then
            if s.coarseClk w_c + stepLen < s.realClk then
              { s with coarseIdx := cIdx', coarseClk := cClk', visited := vis', needsAlign := true }
            else
              { s with
                realClk := s.coarseClk w_c + stepLen
                coarseIdx := cIdx'
                coarseClk := cClk'
                visited := vis'
                needsAlign := false }
          else
            let idx' :=
              if fineStepGoodAt G p cl v jk then s.idx + CompeteParams.rFine jk.1.1 else s.idx
            { s with
              idx := idx'
              realClk := s.realClk + stepLen
              billedClk := s.billedClk + (stepLen : ℝ)
              coarseIdx := cIdx'
              coarseClk := cClk'
              visited := vis'
              needsAlign := false }
      else
        { s with idx := walk.length }

/-- Total number of automaton steps `Q_sim := n * p.QSeq + n + 1` guaranteed to terminate every
walk of length `< n`. -/
@[expose] noncomputable def walkSimSteps (n : ℕ) (p : CompeteParams) : ℕ :=
  n * p.QSeq + n + 1

/-- Unclamped extended vertex weight along `walk` (`precompWeight` on `< walk.length`, `p.CBg`
past `walk.length`). -/
@[expose] noncomputable def walkExtWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y)
    (k : ℕ) : ℝ :=
  if k < walk.length then precompWeight G p cl (walk.getVert k) else p.CBg

/-- Progress coordinate `pos` of `s : WalkSimState V p` relative to starting index `i₀`. -/
@[expose] noncomputable def walkSimPos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y) (i₀ : ℕ)
    (s : WalkSimState V p) : ℝ :=
  ∑ k ∈ Finset.Ico i₀ s.idx, walkExtWeight G p cl walk k

theorem walkSimInit_idx {V : Type*} (p : CompeteParams) (i₀ t₀ : ℕ) :
    (walkSimInit (V := V) p i₀ t₀).idx = i₀ := rfl

theorem walkSimInit_realClk {V : Type*} (p : CompeteParams) (i₀ t₀ : ℕ) :
    (walkSimInit (V := V) p i₀ t₀).realClk = t₀ := rfl

theorem walkSimInit_billedClk {V : Type*} (p : CompeteParams) (i₀ t₀ : ℕ) :
    (walkSimInit (V := V) p i₀ t₀).billedClk = 0 := rfl

theorem walkSimInit_needsAlign {V : Type*} (p : CompeteParams) (i₀ t₀ : ℕ) :
    (walkSimInit (V := V) p i₀ t₀).needsAlign = true := rfl

theorem walkSimInit_coarseIdx {V : Type*} (p : CompeteParams) (i₀ t₀ : ℕ) (w : V) :
    (walkSimInit (V := V) p i₀ t₀).coarseIdx w = 0 := rfl

theorem walkSimInit_coarseClk {V : Type*} (p : CompeteParams) (i₀ t₀ : ℕ) (w : V) :
    (walkSimInit (V := V) p i₀ t₀).coarseClk w = 0 := rfl

theorem walkSimInit_visited {V : Type*} (p : CompeteParams) (i₀ t₀ : ℕ) :
    (walkSimInit (V := V) p i₀ t₀).visited = ∅ := rfl

theorem walkSimNextQuery_of_stop {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y)
    (freezeBudget : ℝ) (s : WalkSimState V p)
    (hstop : walk.length ≤ s.idx ∨ freezeBudget ≤ s.billedClk) :
    walkSimNextQuery G p cl walk freezeBudget s = none := by
  classical
  simp [walkSimNextQuery, hstop]

theorem walkSimNextQuery_of_none {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y)
    (freezeBudget : ℝ) (s : WalkSimState V p)
    (hstop : ¬ (walk.length ≤ s.idx ∨ freezeBudget ≤ s.billedClk))
    (hcc : coarseCenterOpt G p cl (walk.getVert s.idx) = none) :
    walkSimNextQuery G p cl walk freezeBudget s = none := by
  classical
  simp [walkSimNextQuery, hstop, hcc]

theorem walkSimNextQuery_of_some_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y)
    (freezeBudget : ℝ) (s : WalkSimState V p)
    (hstop : ¬ (walk.length ≤ s.idx ∨ freezeBudget ≤ s.billedClk)) {w_c : V}
    (hcc : coarseCenterOpt G p cl (walk.getVert s.idx) = some w_c)
    (hq : s.coarseIdx w_c < p.QSeq) :
    walkSimNextQuery G p cl walk freezeBudget s = some (w_c, ⟨s.coarseIdx w_c, hq⟩) := by
  classical
  simp [walkSimNextQuery, hstop, hcc, hq]

theorem walkSimNextQuery_of_some_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y)
    (freezeBudget : ℝ) (s : WalkSimState V p)
    (hstop : ¬ (walk.length ≤ s.idx ∨ freezeBudget ≤ s.billedClk)) {w_c : V}
    (hcc : coarseCenterOpt G p cl (walk.getVert s.idx) = some w_c)
    (hq : ¬ s.coarseIdx w_c < p.QSeq) :
    walkSimNextQuery G p cl walk freezeBudget s = none := by
  classical
  simp [walkSimNextQuery, hstop, hcc, hq]

theorem walkSimTrans_of_stop {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y)
    (freezeBudget : ℝ) (s : WalkSimState V p)
    (oval : Option (scaleRange p.D × Fin p.K_fine))
    (hstop : walk.length ≤ s.idx ∨ freezeBudget ≤ s.billedClk) :
    walkSimTrans G p cl walk freezeBudget s oval = s := by
  classical
  simp [walkSimTrans, hstop]

theorem walkSimTrans_of_none {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y)
    (freezeBudget : ℝ) (s : WalkSimState V p)
    (oval : Option (scaleRange p.D × Fin p.K_fine))
    (hstop : ¬ (walk.length ≤ s.idx ∨ freezeBudget ≤ s.billedClk))
    (hcc : coarseCenterOpt G p cl (walk.getVert s.idx) = none) :
    walkSimTrans G p cl walk freezeBudget s oval =
      { s with
        idx := s.idx + p.rBg
        realClk := s.realClk + p.TBgWin
        billedClk := s.billedClk + ((p.TBgWin + p.TStepMax : ℕ) : ℝ)
        needsAlign := true } := by
  classical
  simp [walkSimTrans, hstop, hcc]

theorem walkSimTrans_of_some_lt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y)
    (freezeBudget : ℝ) (s : WalkSimState V p) (jk : scaleRange p.D × Fin p.K_fine)
    (hstop : ¬ (walk.length ≤ s.idx ∨ freezeBudget ≤ s.billedClk)) {w_c : V}
    (hcc : coarseCenterOpt G p cl (walk.getVert s.idx) = some w_c)
    (hq : s.coarseIdx w_c < p.QSeq) :
    walkSimTrans G p cl walk freezeBudget s (some jk) =
      let stepLen := 2 * p.tFine jk.1.1
      let qFin : Fin p.QSeq := ⟨s.coarseIdx w_c, hq⟩
      let cIdx' := Function.update s.coarseIdx w_c (s.coarseIdx w_c + 1)
      let cClk' := Function.update s.coarseClk w_c (s.coarseClk w_c + stepLen)
      let vis' := insert (w_c, qFin) s.visited
      if s.coarseClk w_c < s.realClk then
        if s.coarseClk w_c + stepLen < s.realClk then
          { s with coarseIdx := cIdx', coarseClk := cClk', visited := vis', needsAlign := true }
        else
          { s with
            realClk := s.coarseClk w_c + stepLen
            coarseIdx := cIdx'
            coarseClk := cClk'
            visited := vis'
            needsAlign := false }
      else
        let idx' := by
          classical
          exact if fineStepGoodAt G p cl (walk.getVert s.idx) jk then
            s.idx + CompeteParams.rFine jk.1.1
          else s.idx
        { s with
          idx := idx'
          realClk := s.realClk + stepLen
          billedClk := s.billedClk + (stepLen : ℝ)
          coarseIdx := cIdx'
          coarseClk := cClk'
          visited := vis'
          needsAlign := false } := by
  classical
  simp [walkSimTrans, hstop, hcc, hq]

theorem walkSimTrans_of_some_ge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : CompeteParams) (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y)
    (freezeBudget : ℝ) (s : WalkSimState V p)
    (oval : Option (scaleRange p.D × Fin p.K_fine))
    (hstop : ¬ (walk.length ≤ s.idx ∨ freezeBudget ≤ s.billedClk)) {w_c : V}
    (hcc : coarseCenterOpt G p cl (walk.getVert s.idx) = some w_c)
    (hq : ¬ s.coarseIdx w_c < p.QSeq) :
    walkSimTrans G p cl walk freezeBudget s oval = { s with idx := walk.length } := by
  classical
  simp [walkSimTrans, hstop, hcc, hq]

theorem walkExtWeight_ge_C1 {V : Type*} [Fintype V] (G : SimpleGraph V) (p : CompeteParams)
    (cl : V → PrecompClusterings p) {x₀ y : V} (walk : G.Walk x₀ y) (k : ℕ) :
    p.C1 ≤ walkExtWeight G p cl walk k := by
  unfold walkExtWeight
  split_ifs
  · exact precompWeight_ge_C1 G p cl _
  · rw [CompeteParams.CBg_eq]
    have : (0 : ℝ) ≤ ((p.TBgWin + p.TStepMax : ℕ) : ℝ) / (p.rBg : ℝ) := by positivity
    linarith

theorem distW_eq_sum_walkExtWeight {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (p : CompeteParams) (cl : V → PrecompClusterings p)
    {x₀ y : V} (i₀ : ℕ) (hi₀ : i₀ ≤ (optWalkOf G hconn p cl x₀ y).length) :
    distW G (precompWeight G p cl) ((optWalkOf G hconn p cl x₀ y).getVert i₀) y =
      ∑ k ∈ Finset.Ico i₀ (optWalkOf G hconn p cl x₀ y).length,
        walkExtWeight G p cl (optWalkOf G hconn p cl x₀ y) k := by
  let walk := optWalkOf G hconn p cl x₀ y
  have hsp := (walkWeight_split_optimal hconn (precompWeight_nonneg G p cl) walk
    (optWalkOf_weight_eq G hconn p cl x₀ y) i₀ hi₀).2
  rw [hsp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < (optWalkOf G hconn p cl x₀ y).length := (Finset.mem_Ico.mp hk).2
  simp [walkExtWeight, walk, hklt]

/-- Along an optimal weighted walk, `walkSimPos` stays strictly below `distW` whenever
`i₀ ≤ s.idx < walk.length` and `0 < p.C1`. -/
theorem walkSimPos_lt_distW_of_idx_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (p : CompeteParams) (cl : V → PrecompClusterings p)
    {x₀ y : V} (i₀ : ℕ) (hi₀ : i₀ ≤ (optWalkOf G hconn p cl x₀ y).length)
    (hC1_pos : 0 < p.C1) (s : WalkSimState V p)
    (his : i₀ ≤ s.idx) (hlt : s.idx < (optWalkOf G hconn p cl x₀ y).length) :
    walkSimPos G p cl (optWalkOf G hconn p cl x₀ y) i₀ s <
      distW G (precompWeight G p cl) ((optWalkOf G hconn p cl x₀ y).getVert i₀) y := by
  let walk := optWalkOf G hconn p cl x₀ y
  rw [distW_eq_sum_walkExtWeight hconn p cl i₀ hi₀]
  dsimp only [walkSimPos]
  have hsplit := Finset.sum_Ico_consecutive (walkExtWeight G p cl walk) his (le_of_lt hlt)
  have hmem : s.idx ∈ Finset.Ico s.idx walk.length := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
  have hrem : p.C1 ≤ ∑ k ∈ Finset.Ico s.idx walk.length, walkExtWeight G p cl walk k :=
    (walkExtWeight_ge_C1 G p cl walk s.idx).trans
      (Finset.single_le_sum
        (fun k _ ↦ le_trans (le_of_lt hC1_pos) (walkExtWeight_ge_C1 G p cl walk k)) hmem)
  linarith

/-- Good Stage-3 sequence predicate `SeqSpreadGood`: for every `(x₀, y)`, starting index `i₀ ≤ len`,
and starting round `t₀ ≤ p.TLoop`, running the budget-frozen query automaton for `walkSimSteps n p`
steps on `rawSeq` does NOT end short of `walk.length` with `billedClk ≥ target + p.TBase / 2`. -/
@[expose] def SeqSpreadGood {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hconn : G.Connected)
    (p : CompeteParams) (cl : V → PrecompClusterings p)
    (rawSeq : V → Fin p.QSeq → scaleRange p.D × Fin p.K_fine) : Prop :=
  ∀ (x₀ y : V) (i₀ : ℕ), i₀ ≤ (optWalkOf G hconn p cl x₀ y).length →
    ∀ (t₀ : ℕ), t₀ ≤ p.TLoop →
      let walk := optWalkOf G hconn p cl x₀ y
      let target := distW G (precompWeight G p cl) (walk.getVert i₀) y
      let budget := target + p.TBase / 2
      let sEnd := detQueryRun (walkSimNextQuery G p cl walk budget)
        (walkSimTrans G p cl walk budget)
        (fun slot : V × Fin p.QSeq ↦ rawSeq slot.1 slot.2)
        (walkSimSteps (Fintype.card V) p) (walkSimInit p i₀ t₀)
      ¬ (walkSimPos G p cl walk i₀ sEnd < target ∧ budget ≤ sEnd.billedClk)

/-- Helper: `PMF.pi` over `V × Fin p.QSeq` pushes forward to the nested `PMF.pi` of Stage 3. -/
private theorem pmf_pi_prod_map_curry {V : Type*} [Fintype V] {Q : ℕ} {Val : Type*} [Finite Val]
    (P : PMF Val) :
    (Cslib.Probability.PMF.pi fun _ : V × Fin Q ↦ P).map (fun tbl v q ↦ tbl (v, q)) =
      Cslib.Probability.PMF.pi fun _ : V ↦ Cslib.Probability.PMF.pi fun _ : Fin Q ↦ P := by
  classical
  let e : (V × Fin Q → Val) ≃ (V → Fin Q → Val) := Equiv.curry V (Fin Q) Val
  ext f
  rw [PMF.map_apply, tsum_eq_single (e.symm f)]
  · have hfeq : f = fun v q ↦ e.symm f (v, q) := by funext v q; rfl
    rw [ite_eq_left hfeq, Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply]
    simp_rw [Cslib.Probability.PMF.pi_apply]
    rw [Fintype.prod_prod_type]
    rfl
  · intro tbl hne
    have hfne : f ≠ fun v q ↦ tbl (v, q) := fun heq ↦ hne (by
      funext ⟨v, q⟩; exact (congrFun (congrFun heq v) q).symm)
    exact ite_eq_right hfne

private lemma pmf_map_tsum_mul {α β : Type*} (P : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    ∑' b, (P.map f) b * g b = ∑' a, P a * g (f a) := by
  classical
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single (f a)]
  · simp
  · intro b hb; simp [hb]

/-- **Stage 3 Sequence Spread High-Probability Theorem (`seqSpreadGood_whp`)**:
Conditioned on ANY `ClusteringsGood G p cl`, the i.i.d. Stage 3 sequence `rawSeq` satisfies
`SeqSpreadGood` with failure probability at most `n ^ (-(c + 5))`. -/
theorem seqSpreadGood_whp {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound)
    (hcardV : Fintype.card V = n) (hD : G.diam = D) (hα : G.indepNum ≤ α)
    (hS : (scaleRange (mkCompeteParams n D α c sBound).D).Nonempty)
    (hKf : 0 < (mkCompeteParams n D α c sBound).K_fine)
    {cl : V → PrecompClusterings (mkCompeteParams n D α c sBound)}
    (hcl : ClusteringsGood G (mkCompeteParams n D α c sBound) cl) :
    let p := mkCompeteParams n D α c sBound
    ((Cslib.Probability.PMF.pi fun _ : V ↦
        Cslib.Probability.PMF.pi fun _ : Fin p.QSeq ↦ fineStepPMF p hS hKf).toOuterMeasure
      {rawSeq | ¬ SeqSpreadGood G hconn p cl rawSeq}).toReal ≤
      (n : ℝ) ^ (-((c : ℝ) + 5)) := by
  classical
  intro p
  have hn := h.hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hD1024 := largeDiam_D_ge_1024 h
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hD_le
  have hpD_eq : p.D = D := mkCompeteParams_D n D α c sBound
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hpcIn_eq : p.cIn = c + 12 := mkCompeteParams_cIn n D α c sBound
  have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
  have ⟨hrBg1, _, _, h2tFine, _, hpow_ge, hj_le_max, hlam1⟩ :=
    largeDiam_fine_bg_step_bounds (α := α) h
  have hC1_pos : 0 < p.C1 := by
    rw [CompeteParams.C1_eq]
    have : (0 : ℝ) < (p.lamAlpha : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hlam1
    positivity
  have hθ_pos : 0 < p.theta := by
    rw [CompeteParams.theta_eq]; positivity
  have hCBg_ge_C1 : p.C1 ≤ p.CBg := by
    rw [CompeteParams.CBg_eq]
    have : (0 : ℝ) ≤ ((p.TBgWin + p.TStepMax : ℕ) : ℝ) / (p.rBg : ℝ) := by positivity
    linarith
  have hwalkExt_ge_C1 : ∀ {x₀ y : V} (walk : G.Walk x₀ y) (k : ℕ),
      p.C1 ≤ walkExtWeight G p cl walk k := fun walk k ↦ walkExtWeight_ge_C1 G p cl walk k
  let μFlat := Cslib.Probability.PMF.pi fun _ : V × Fin p.QSeq ↦ fineStepPMF p hS hKf
  rw [← pmf_pi_prod_map_curry (V := V) (Q := p.QSeq) (fineStepPMF p hS hKf),
    PMF.toOuterMeasure_map_apply]
  -- Bound failure probability for a single fixed tuple `(x₀, y, i₀, t₀)`:
  have hsingle : ∀ (x₀ y : V) (i₀ : ℕ) (hi₀ : i₀ ≤ (optWalkOf G hconn p cl x₀ y).length)
      (t₀ : ℕ),
      let walk := optWalkOf G hconn p cl x₀ y
      let target := distW G (precompWeight G p cl) (walk.getVert i₀) y
      let budget := target + p.TBase / 2
      (μFlat.toOuterMeasure
        {tbl | let sEnd := detQueryRun (walkSimNextQuery G p cl walk budget)
                 (walkSimTrans G p cl walk budget)
                 tbl (walkSimSteps (Fintype.card V) p) (walkSimInit p i₀ t₀)
               walkSimPos G p cl walk i₀ sEnd < target ∧
               budget ≤ sEnd.billedClk}).toReal ≤
        (n : ℝ) ^ (-((p.cIn : ℝ) + 10)) := by
    intro x₀ y i₀ hi₀ t₀ walk target budget
    let nq := walkSimNextQuery G p cl walk budget
    let tr := walkSimTrans G p cl walk budget
    let s₀ : WalkSimState V p := walkSimInit p i₀ t₀
    let pos := walkSimPos G p cl walk i₀
    let clk : WalkSimState V p → ℝ := fun s ↦ s.billedClk
    have htarget_eq : target = ∑ k ∈ Finset.Ico i₀ walk.length, walkExtWeight G p cl walk k :=
      distW_eq_sum_walkExtWeight hconn p cl i₀ hi₀
    have hge_of_len : ∀ s : WalkSimState V p, walk.length ≤ s.idx → target ≤ pos s := by
      intro s hs
      rw [htarget_eq]
      dsimp only [pos, walkSimPos]
      have hsub : Finset.Ico i₀ walk.length ⊆ Finset.Ico i₀ s.idx :=
        Finset.Ico_subset_Ico_right hs
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        le_trans (le_of_lt hC1_pos) (hwalkExt_ge_C1 walk k)
    have hlt_len_of_pos : ∀ s : WalkSimState V p, pos s < target → s.idx < walk.length := by
      intro s hlt
      by_contra hge
      push Not at hge
      exact not_le_of_gt hlt (hge_of_len s hge)
    -- Reachable subtype invariant `VisInv` includes both `i₀ ≤ s.idx` and `visited`:
    let VisInv (s : WalkSimState V p) : Prop :=
      i₀ ≤ s.idx ∧ ∀ (w : V) (q : Fin p.QSeq), (w, q) ∈ s.visited ↔ q.1 < s.coarseIdx w
    let σ := {s : WalkSimState V p // VisInv s}
    have hvis0 : VisInv s₀ := ⟨le_rfl, fun w q ↦ by simp [s₀, walkSimInit]⟩
    have hvis_step : ∀ (s : WalkSimState V p), VisInv s →
        ∀ oval : Option (scaleRange p.D × Fin p.K_fine),
          (nq s = none → oval = none) →
          (∀ slot, nq s = some slot → oval.isSome) →
          VisInv (tr s oval) := by
      intro s hs oval hno hso
      dsimp only [tr, walkSimTrans]
      by_cases hstop : walk.length ≤ s.idx ∨ budget ≤ s.billedClk
      · simp only [hstop, ↓reduceIte]; exact hs
      · simp only [hstop, ↓reduceIte]
        cases hcc : coarseCenterOpt G p cl (walk.getVert s.idx) with
        | none => exact ⟨le_trans hs.1 (Nat.le_add_right _ _), hs.2⟩
        | some w_c =>
          dsimp only
          by_cases hq : s.coarseIdx w_c < p.QSeq
          · simp only [hq, ↓reduceDIte]
            have hnq : nq s = some (w_c, ⟨s.coarseIdx w_c, hq⟩) := by
              simp [nq, walkSimNextQuery, hstop, hcc, hq]
            cases oval with
            | none => have := hso _ hnq; simp at this
            | some jk =>
              dsimp only
              have hvis_ins : ∀ w q', (w, q') ∈ insert (w_c, (⟨s.coarseIdx w_c, hq⟩ : Fin p.QSeq))
                  s.visited ↔
                  q'.1 < Function.update s.coarseIdx w_c (s.coarseIdx w_c + 1) w := fun w q' ↦ by
                simp only [Finset.mem_insert, Prod.mk.injEq, hs.2 w q', Function.update_apply]
                by_cases hww : w = w_c
                · subst hww
                  simp only [true_and, ↓reduceIte]
                  constructor
                  · rintro (hEq | hlt)
                    · have hval : q'.1 = s.coarseIdx w := congrArg Fin.val hEq
                      omega
                    · omega
                  · intro hlt
                    by_cases heq : q'.1 = s.coarseIdx w
                    · left; exact Fin.ext heq
                    · right; omega
                · simp [hww]
              by_cases hcatch : s.coarseClk w_c < s.realClk
              · simp only [hcatch, ↓reduceIte]
                by_cases hstill : s.coarseClk w_c + 2 * p.tFine jk.1.1 < s.realClk
                · simp only [hstill, ↓reduceIte]; exact ⟨hs.1, hvis_ins⟩
                · simp only [hstill, ↓reduceIte]; exact ⟨hs.1, hvis_ins⟩
              · simp only [hcatch, ↓reduceIte]
                refine ⟨?_, hvis_ins⟩
                dsimp only
                split_ifs
                · exact le_trans hs.1 (Nat.le_add_right _ _)
                · exact hs.1
          · simp only [hq, ↓reduceDIte]; exact ⟨hi₀, hs.2⟩
    let nq' : σ → Option (V × Fin p.QSeq) := fun s ↦ nq s.1
    let tr' : σ → Option (scaleRange p.D × Fin p.K_fine) → σ := fun s oval ↦
      if hok : (nq s.1 = none → oval = none) ∧ (∀ slot, nq s.1 = some slot → oval.isSome) then
        ⟨tr s.1 oval, hvis_step s.1 s.2 oval hok.1 hok.2⟩
      else s
    have htr'_eq : ∀ (s : σ) (oval : Option (scaleRange p.D × Fin p.K_fine))
        (h1 : nq s.1 = none → oval = none)
        (h2 : ∀ slot, nq s.1 = some slot → oval.isSome),
        tr' s oval = ⟨tr s.1 oval, hvis_step s.1 s.2 oval h1 h2⟩ := fun s oval h1 h2 ↦ by
      dsimp only [tr']
      exact dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)
    have hdet_eq : ∀ (tbl : V × Fin p.QSeq → scaleRange p.D × Fin p.K_fine) (m : ℕ) (s : σ),
        (detQueryRun nq' tr' tbl m s).1 = detQueryRun nq tr tbl m s.1 := by
      intro tbl m
      induction m with
      | zero => intro s; rw [detQueryRun_zero, detQueryRun_zero]
      | succ m ih =>
        intro s
        rw [detQueryRun_succ, detQueryRun_succ]
        dsimp only [nq']
        cases hq : nq s.1 with
        | none =>
          dsimp only
          have htr := htr'_eq s none (fun _ ↦ rfl) (fun _ h ↦ by rw [hq] at h; cases h)
          rw [htr, ih]
        | some slot =>
          dsimp only
          have htr := htr'_eq s (some (tbl slot)) (fun h ↦ by rw [hq] at h; cases h)
            (fun _ _ ↦ rfl)
          rw [htr, ih]
    let dfltJK : scaleRange p.D × Fin p.K_fine := (⟨hS.choose, hS.choose_spec⟩, ⟨0, hKf⟩)
    have hlazy : μFlat.map (fun tbl ↦
          detQueryRun nq' tr' tbl (walkSimSteps (Fintype.card V) p) ⟨s₀, hvis0⟩) =
        iterBind (lazyQueryKern (fineStepPMF p hS hKf) nq' tr')
          (walkSimSteps (Fintype.card V) p) ⟨s₀, hvis0⟩ := by
      refine pmf_pi_lazy_eval_eq (fineStepPMF p hS hKf) dfltJK nq' tr' (fun s ↦ s.1.visited)
        (fun s slot hq ↦ by
          dsimp only [nq', nq, walkSimNextQuery] at hq
          by_cases hstop : walk.length ≤ s.1.idx ∨ budget ≤ s.1.billedClk
          · simp [hstop] at hq
          · simp only [hstop, ↓reduceIte] at hq
            cases hcc : coarseCenterOpt G p cl (walk.getVert s.1.idx) with
            | none => simp [hcc] at hq
            | some w_c =>
              simp only [hcc] at hq
              by_cases hlt : s.1.coarseIdx w_c < p.QSeq
              · simp only [hlt, ↓reduceDIte] at hq
                have hseq : (w_c, ⟨s.1.coarseIdx w_c, hlt⟩) = slot := Option.some.inj hq
                subst hseq
                intro hmem
                have hlt' := (s.2.2 w_c ⟨s.1.coarseIdx w_c, hlt⟩).mp hmem
                dsimp only at hlt'
                omega
              · simp [hlt] at hq)
        (fun s slot v hq ↦ by
          have hq1 : nq s.1 = some slot := hq
          have htr : (tr' s (some v)).1 = tr s.1 (some v) :=
            congrArg Subtype.val (htr'_eq s (some v) (fun h ↦ by rw [hq1] at h; cases h)
              (fun _ _ ↦ rfl))
          rw [htr]
          dsimp only [nq', nq, walkSimNextQuery] at hq
          dsimp only [tr, walkSimTrans]
          by_cases hstop : walk.length ≤ s.1.idx ∨ budget ≤ s.1.billedClk
          · simp [hstop] at hq
          · simp only [hstop, ↓reduceIte] at hq ⊢
            cases hcc : coarseCenterOpt G p cl (walk.getVert s.1.idx) with
            | none => simp [hcc] at hq
            | some w_c =>
              simp only [hcc] at hq ⊢
              by_cases hlt : s.1.coarseIdx w_c < p.QSeq
              · simp only [hlt, ↓reduceDIte] at hq ⊢
                have hseq : (w_c, ⟨s.1.coarseIdx w_c, hlt⟩) = slot := Option.some.inj hq
                subst hseq
                split_ifs <;> rfl
              · simp [hlt] at hq)
        (fun s hq ↦ by
          have hq1 : nq s.1 = none := hq
          have htr : (tr' s none).1 = tr s.1 none :=
            congrArg Subtype.val (htr'_eq s none (fun _ ↦ rfl)
              (fun _ h ↦ by rw [hq1] at h; cases h))
          rw [htr]
          dsimp only [nq', nq, walkSimNextQuery] at hq
          dsimp only [tr, walkSimTrans]
          by_cases hstop : walk.length ≤ s.1.idx ∨ budget ≤ s.1.billedClk
          · simp [hstop]
          · simp only [hstop, ↓reduceIte] at hq ⊢
            cases hcc : coarseCenterOpt G p cl (walk.getVert s.1.idx) with
            | none => rfl
            | some w_c =>
              simp only [hcc] at hq
              by_cases hlt : s.1.coarseIdx w_c < p.QSeq
              · simp [hlt] at hq
              · simp [hlt])
        (walkSimSteps (Fintype.card V) p) ⟨s₀, hvis0⟩ rfl
    -- Apply `weightedSpread_tail_le` with `T_base := p.TBase / 2`:
    have htail := weightedSpread_tail_le
      (lazyQueryKern (fineStepPMF p hS hKf) nq' tr')
      (fun s : σ ↦ pos s.1) (fun s : σ ↦ clk s.1)
      (θ := p.theta) (target := target) (T_base := p.TBase / 2) hθ_pos
      (fun a hdone b hb ↦ by
        have ha_len : walk.length ≤ a.1.idx := by
          by_contra hlt; push Not at hlt
          have hpos_lt : pos a.1 < target := by
            rw [htarget_eq]; dsimp only [pos, walkSimPos]
            have hsplit := Finset.sum_Ico_consecutive (walkExtWeight G p cl walk) a.2.1
              (le_of_lt hlt)
            have hrem : p.C1 ≤ ∑ k ∈ Finset.Ico a.1.idx walk.length,
                walkExtWeight G p cl walk k := by
              have hmem : a.1.idx ∈ Finset.Ico a.1.idx walk.length :=
                Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
              exact (hwalkExt_ge_C1 walk a.1.idx).trans
                (Finset.single_le_sum (fun k _ ↦ le_trans (le_of_lt hC1_pos)
                  (hwalkExt_ge_C1 walk k)) hmem)
            linarith
          exact not_le_of_gt hpos_lt hdone
        have hstop : walk.length ≤ a.1.idx ∨ budget ≤ a.1.billedClk := Or.inl ha_len
        have hnq1 : nq a.1 = none := by simp [nq, walkSimNextQuery, hstop]
        have hnq : nq' a = none := hnq1
        have htr : tr' a none = a := by
          apply Subtype.ext
          rw [congrArg Subtype.val (htr'_eq a none (fun _ ↦ rfl)
            (fun _ h ↦ by rw [hnq1] at h; cases h))]
          simp [tr, walkSimTrans, hstop]
        rw [lazyQueryKern_none _ _ _ hnq, htr, PMF.mem_support_pure_iff] at hb
        subst hb
        exact ⟨hdone, rfl⟩)
      (fun a hlt ↦ by
        have ha_lt : a.1.idx < walk.length := hlt_len_of_pos a.1 hlt
        by_cases hfrz : budget ≤ a.1.billedClk
        · -- Frozen by budget guard: `Δpos = 0`, `Δclk = 0`, `exp 0 = 1`!
          have hstop : walk.length ≤ a.1.idx ∨ budget ≤ a.1.billedClk := Or.inr hfrz
          have hnq1 : nq a.1 = none := by simp [nq, walkSimNextQuery, hstop]
          have hnq : nq' a = none := hnq1
          have htr : tr' a none = a := by
            apply Subtype.ext
            rw [congrArg Subtype.val (htr'_eq a none (fun _ ↦ rfl)
              (fun _ h ↦ by rw [hnq1] at h; cases h))]
            simp [tr, walkSimTrans, hstop]
          rw [lazyQueryKern_none _ _ _ hnq, htr]
          rw [tsum_eq_single a]
          · simp
          · intro b hb; simp [PMF.pure_apply, hb]
        · have hnot_stop : ¬ (walk.length ≤ a.1.idx ∨ budget ≤ a.1.billedClk) := by
            rintro (h1 | h2)
            · exact not_le_of_gt ha_lt h1
            · exact hfrz h2
          let v := walk.getVert a.1.idx
          cases hcc : coarseCenterOpt G p cl v with
          | none =>
            -- Case 1: deterministic background step!
            have hnq1 : nq a.1 = none := by simp [nq, walkSimNextQuery, hnot_stop, v, hcc]
            have hnq : nq' a = none := hnq1
            have htr1 : (tr' a none).1 = tr a.1 none :=
              congrArg Subtype.val (htr'_eq a none (fun _ ↦ rfl)
                (fun _ h ↦ by rw [hnq1] at h; cases h))
            have hnot_gap : ¬ HasClusterGap G (precompMIS cl)
                (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) v p.RInner := by
              intro hg
              rcases (coarseCenterOpt_eq_some_iff hcl v).mpr hg with ⟨wc, hwc⟩
              rw [hcc] at hwc; cases hwc
            have hwt_bg : ∀ k ∈ Finset.Ico a.1.idx (a.1.idx + p.rBg),
                walkExtWeight G p cl walk k = p.CBg := by
              intro k hk
              rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
              unfold walkExtWeight
              split_ifs with hklen
              · dsimp only [precompWeight]
                rw [CompeteParams.vertexWeight_eq]
                have hno_out : ¬ HasClusterGap G (precompMIS cl)
                    (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) (walk.getVert k) p.ROuter := by
                  intro hout
                  have hd : G.dist v (walk.getVert k) ≤ p.rBg :=
                    (walk_dist_getVert_le_sub hconn walk hk1 (le_of_lt hklen)).trans (by omega)
                  have hout' : HasClusterGap G (precompMIS cl)
                      (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) (walk.getVert k)
                      (p.RInner + p.rBg) := by
                    rwa [← CompeteParams.ROuter_eq]
                  exact hnot_gap (hasClusterGap_of_dist_le hconn hd hout')
                simp [hno_out]
              · rfl
            have hΔpos : ((p.TBgWin + p.TStepMax : ℕ) : ℝ) ≤ pos (tr' a none).1 - pos a.1 := by
              rw [htr1]
              have hidx' : (tr a.1 none).idx = a.1.idx + p.rBg := by
                simp [tr, walkSimTrans, hnot_stop, v, hcc]
              dsimp only [pos, walkSimPos]
              rw [hidx', ← Finset.sum_Ico_consecutive (walkExtWeight G p cl walk) a.2.1
                (Nat.le_add_right _ _)]
              have hsum_bg : ∑ k ∈ Finset.Ico a.1.idx (a.1.idx + p.rBg),
                  walkExtWeight G p cl walk k = (p.rBg : ℝ) * p.CBg := by
                rw [Finset.sum_congr rfl hwt_bg, Finset.sum_const, Nat.card_Ico,
                  Nat.add_sub_cancel_left, nsmul_eq_mul]
              have hrBg_pos : (0 : ℝ) < (p.rBg : ℝ) := by
                exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hrBg1
              have hmul_bg : ((p.TBgWin + p.TStepMax : ℕ) : ℝ) ≤ (p.rBg : ℝ) * p.CBg := by
                rw [CompeteParams.CBg_eq, mul_add, mul_div_cancel₀ _ (ne_of_gt hrBg_pos)]
                have : 0 ≤ (p.rBg : ℝ) * p.C1 := by positivity
                linarith
              linarith
            have hΔclk : clk (tr' a none).1 - clk a.1 = ((p.TBgWin + p.TStepMax : ℕ) : ℝ) := by
              rw [htr1]; dsimp only [clk, tr, walkSimTrans]
              simp only [hnot_stop, ↓reduceIte, v, hcc]; ring
            rw [lazyQueryKern_none _ _ _ hnq]
            rw [tsum_eq_single (tr' a none)]
            · rw [PMF.pure_apply_self, one_mul, hΔclk, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith))
            · intro b hb; simp [PMF.pure_apply, hb]
          | some w_c =>
            by_cases hq : a.1.coarseIdx w_c < p.QSeq
            · have hnq1 : nq a.1 = some (w_c, ⟨a.1.coarseIdx w_c, hq⟩) := by
                simp [nq, walkSimNextQuery, hnot_stop, v, hcc, hq]
              have hnq : nq' a = some (w_c, ⟨a.1.coarseIdx w_c, hq⟩) := hnq1
              have htr_val : ∀ jk, (tr' a (some jk)).1 = tr a.1 (some jk) := fun jk ↦
                congrArg Subtype.val (htr'_eq a (some jk) (fun h ↦ by rw [hnq1] at h; cases h)
                  (fun _ _ ↦ rfl))
              rw [lazyQueryKern_some _ _ _ hnq, pmf_map_tsum_mul]
              by_cases hcatch : a.1.coarseClk w_c < a.1.realClk
              · -- Subcase 2A: catch-up step (`Δpos = 0`, `Δclk = 0` -> `exp 0 = 1`)!
                have hpt : ∀ jk, fineStepPMF p hS hKf jk *
                    ENNReal.ofReal (Real.exp (-p.theta *
                      ((pos (tr' a (some jk)).1 - pos a.1) -
                        (clk (tr' a (some jk)).1 - clk a.1)))) =
                    fineStepPMF p hS hKf jk := fun jk ↦ by
                  rw [htr_val jk]
                  have hsame : (tr a.1 (some jk)).idx = a.1.idx ∧
                      (tr a.1 (some jk)).billedClk = a.1.billedClk := by
                    dsimp only [tr, walkSimTrans]
                    simp only [hnot_stop, ↓reduceIte, v, hcc, hq, ↓reduceDIte, hcatch]
                    split_ifs <;> exact ⟨rfl, rfl⟩
                  have hp0 : pos (tr a.1 (some jk)) = pos a.1 := by
                    dsimp only [pos, walkSimPos]; rw [hsame.1]
                  have hc0 : clk (tr a.1 (some jk)) = clk a.1 := hsame.2
                  rw [hp0, hc0, sub_self, sub_self, sub_self, mul_zero, Real.exp_zero,
                    ENNReal.ofReal_one, mul_one]
                simp_rw [hpt, (fineStepPMF p hS hKf).tsum_coe, le_rfl]
              · -- Subcase 2B: aligned fine step -> `scaleWeight_drift_le_one`!
                let Gv := fineGoodScales G (precompMIS cl) p v
                let Kgood : ℕ → Finset (Fin p.K_fine) := fun j ↦
                  if hj : j ∈ scaleRange p.D then
                    Finset.univ.filter fun k : Fin p.K_fine ↦ fineStepGoodAt G p cl v (⟨j, hj⟩, k)
                  else ∅
                have hGS : Gv ⊆ scaleRange p.D := fineGoodScales_subset G (precompMIS cl) p v
                have hGcard : 0.77 * ((scaleRange p.D).card : ℝ) ≤ (Gv.card : ℝ) := by
                  rw [hpD_eq]
                  exact fineGoodScales_card_ge hconn hcl.mis_maximal h hcardV hD hα v
                have hKgood : ∀ j ∈ Gv, (p.K_fine : ℝ) / 2 ≤ ((Kgood j).card : ℝ) := fun j hj ↦ by
                  have hjS : j ∈ scaleRange p.D := hGS hj
                  have hfp := hcl.fine_pool v ⟨j, hjS⟩ hj
                  simp only [Kgood, hjS, ↓reduceDIte]
                  convert hfp using 2
                  congr 1; ext k
                  rw [Finset.mem_filter, Finset.mem_filter]
                  simp only [Finset.mem_univ, true_and, fineStepGoodAt]
                  exact Iff.rfl
                let Δpos_fn : scaleRange p.D × Fin p.K_fine → ℝ := fun jk ↦
                  pos (tr' a (some jk)).1 - pos a.1
                let Δclk_fn : scaleRange p.D → ℝ := fun j ↦ ((2 * p.tFine j.1 : ℕ) : ℝ)
                have hclk_eq : ∀ jk : scaleRange p.D × Fin p.K_fine,
                    clk (tr' a (some jk)).1 - clk a.1 = Δclk_fn jk.1 := fun jk ↦ by
                  rw [htr_val jk]; dsimp only [clk, Δclk_fn, tr, walkSimTrans]
                  simp only [hnot_stop, ↓reduceIte, v, hcc, hq, ↓reduceDIte, hcatch]
                  push_cast; ring
                have hpos_lb : ∀ jk : scaleRange p.D × Fin p.K_fine,
                    (if jk.1.1 ∈ Gv ∧ jk.2 ∈ Kgood jk.1.1 then
                      (10 ^ 8 : ℝ) * (p.lamAlpha : ℝ) * ((2 ^ jk.1.1 / 20 : ℕ) : ℝ) else 0) ≤
                    Δpos_fn jk := by
                  intro jk
                  dsimp only [Δpos_fn]
                  rw [htr_val jk]
                  have hidx_eq : (tr a.1 (some jk)).idx =
                      if fineStepGoodAt G p cl v jk then
                        a.1.idx + CompeteParams.rFine jk.1.1 else a.1.idx := by
                    dsimp only [tr, walkSimTrans]
                    simp only [hnot_stop, ↓reduceIte, v, hcc, hq, ↓reduceDIte, hcatch]
                  by_cases hgood : jk.1.1 ∈ Gv ∧ jk.2 ∈ Kgood jk.1.1
                  · simp only [hgood.1, hgood.2, and_self, ↓reduceIte]
                    have hfok : fineStepGoodAt G p cl v jk := by
                      have hmem := hgood.2
                      simp only [Kgood, jk.1.2, ↓reduceDIte, Finset.mem_filter] at hmem
                      exact hmem.2
                    dsimp only [pos, walkSimPos]
                    rw [hidx_eq, show (if fineStepGoodAt G p cl v jk then
                        a.1.idx + CompeteParams.rFine jk.1.1 else a.1.idx) =
                        a.1.idx + CompeteParams.rFine jk.1.1 by simp only [hfok, ↓reduceIte],
                      ← Finset.sum_Ico_consecutive (walkExtWeight G p cl walk) a.2.1
                        (Nat.le_add_right _ _)]
                    have hlb : ∑ _k ∈ Finset.Ico a.1.idx (a.1.idx + CompeteParams.rFine jk.1.1),
                          p.C1 ≤
                        ∑ k ∈ Finset.Ico a.1.idx (a.1.idx + CompeteParams.rFine jk.1.1),
                          walkExtWeight G p cl walk k :=
                      Finset.sum_le_sum fun k _ ↦ hwalkExt_ge_C1 walk k
                    rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul,
                      CompeteParams.C1_eq] at hlb
                    have hrF : CompeteParams.rFine jk.1.1 = 2 ^ jk.1.1 / 20 :=
                      CompeteParams.rFine_eq jk.1.1
                    rw [hrF] at hlb ⊢
                    linarith
                  · simp only [hgood, ↓reduceIte]
                    have hle_idx : a.1.idx ≤ (tr a.1 (some jk)).idx := by
                      rw [hidx_eq]; split_ifs <;> omega
                    dsimp only [pos, walkSimPos]
                    have hsub := Finset.Ico_subset_Ico_right (a := i₀) hle_idx
                    have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
                      le_trans (le_of_lt hC1_pos) (hwalkExt_ge_C1 walk k)
                    linarith
                have hdrift := scaleWeight_drift_le_one hS hGS hlam1 hKf hj_le_max hpow_ge
                  hGcard Kgood hKgood Δclk_fn (fun j ↦ by dsimp [Δclk_fn]; positivity)
                  (fun j ↦ h2tFine j.1 j.2) Δpos_fn hpos_lb
                have hθ_eq : p.theta = 1 / (1000 * ((10 ^ 8 : ℝ) * (p.lamAlpha : ℝ)) *
                    (2 : ℝ) ^ p.jMax) := by
                  rw [CompeteParams.theta_eq, CompeteParams.C1_eq]
                rw [hθ_eq, fineStepPMF_eq]
                simpa only [hclk_eq] using hdrift
            · -- Overflow guard `a.1.coarseIdx w_c ≥ p.QSeq`: deterministic jump to `walk.length`!
              have hnq1 : nq a.1 = none := by simp [nq, walkSimNextQuery, hnot_stop, v, hcc, hq]
              have hnq : nq' a = none := hnq1
              have htr1 : (tr' a none).1 = tr a.1 none :=
                congrArg Subtype.val (htr'_eq a none (fun _ ↦ rfl)
                  (fun _ h ↦ by rw [hnq1] at h; cases h))
              have hpos_ge : pos a.1 ≤ pos (tr' a none).1 := by
                rw [htr1]
                have hidx' : (tr a.1 none).idx = walk.length := by
                  simp [tr, walkSimTrans, hnot_stop, v, hcc, hq]
                dsimp only [pos, walkSimPos]; rw [hidx']
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.Ico_subset_Ico_right (le_of_lt ha_lt))
                  fun k _ _ ↦ le_trans (le_of_lt hC1_pos) (hwalkExt_ge_C1 walk k)
              have hclk_eq : clk (tr' a none).1 = clk a.1 := by
                rw [htr1]; simp [clk, tr, walkSimTrans, hnot_stop, v, hcc, hq]
              rw [lazyQueryKern_none _ _ _ hnq]
              rw [tsum_eq_single (tr' a none)]
              · rw [PMF.pure_apply_self, one_mul, hclk_eq, sub_self, sub_zero,
                  ← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith))
              · intro b hb; simp [PMF.pure_apply, hb])
      (walkSimSteps (Fintype.card V) p) ⟨s₀, hvis0⟩
      (by simp [pos, walkSimPos, s₀, walkSimInit]) rfl
    have hpre :
        {tbl : V × Fin p.QSeq → scaleRange p.D × Fin p.K_fine |
          let sEnd := detQueryRun nq tr tbl (walkSimSteps (Fintype.card V) p) s₀
          pos sEnd < target ∧ budget ≤ sEnd.billedClk} =
        (fun tbl ↦ detQueryRun nq' tr' tbl (walkSimSteps (Fintype.card V) p) ⟨s₀, hvis0⟩) ⁻¹'
          {s : σ | pos s.1 < target ∧ target + p.TBase / 2 ≤ clk s.1} := by
      ext tbl
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hdet_eq tbl _ ⟨s₀, hvis0⟩, clk, budget]
    change (μFlat.toOuterMeasure
        {tbl : V × Fin p.QSeq → scaleRange p.D × Fin p.K_fine |
          let sEnd := detQueryRun nq tr tbl (walkSimSteps (Fintype.card V) p) s₀
          pos sEnd < target ∧ budget ≤ sEnd.billedClk}).toReal ≤ _
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hlazy]
    exact htail.trans (largeDiam_half_TBase_bounds (α := α) h).2
  -- Union bound over all `(x₀, y, i₀, t₀) ∈ V × V × Fin n × Fin (p.TLoop + 1)`:
  let Tuple := V × V × Fin n × Fin (p.TLoop + 1)
  let BadTup (tup : Tuple) : Set (V × Fin p.QSeq → scaleRange p.D × Fin p.K_fine) :=
    let x₀ := tup.1; let y := tup.2.1; let i₀ := tup.2.2.1.1; let t₀ := tup.2.2.2.1
    let walk := optWalkOf G hconn p cl x₀ y
    let target := distW G (precompWeight G p cl) (walk.getVert i₀) y
    let budget := target + p.TBase / 2
    {tbl | i₀ ≤ walk.length ∧
      let sEnd := detQueryRun (walkSimNextQuery G p cl walk budget)
        (walkSimTrans G p cl walk budget)
        tbl (walkSimSteps (Fintype.card V) p) (walkSimInit p i₀ t₀)
      walkSimPos G p cl walk i₀ sEnd < target ∧ budget ≤ sEnd.billedClk}
  have hsub_all : (fun tbl v q ↦ tbl (v, q)) ⁻¹' {rawSeq | ¬ SeqSpreadGood G hconn p cl rawSeq} ⊆
      ⋃ tup ∈ (Finset.univ : Finset Tuple), BadTup tup := by
    intro tbl hnot
    by_contra hno
    simp only [Set.mem_iUnion, Finset.mem_univ, not_exists] at hno
    apply hnot
    intro x₀ y i₀ hi₀ t₀ ht₀
    dsimp only
    intro hbad
    have hi₀_lt : i₀ < n := hcardV ▸ lt_of_le_of_lt hi₀ (optWalkOf_length_lt_card G hconn p cl x₀ y)
    exact hno (x₀, y, ⟨i₀, hi₀_lt⟩, ⟨t₀, Nat.lt_succ_of_le ht₀⟩) trivial ⟨hi₀, hbad⟩
  have htup_le : ∀ tup : Tuple,
      (μFlat.toOuterMeasure (BadTup tup)).toReal ≤ (n : ℝ) ^ (-((p.cIn : ℝ) + 10)) := by
    rintro ⟨x₀, y, ⟨i₀, _⟩, ⟨t₀, _⟩⟩
    dsimp only [BadTup]
    by_cases hi₀ : i₀ ≤ (optWalkOf G hconn p cl x₀ y).length
    · let walk := optWalkOf G hconn p cl x₀ y
      let target := distW G (precompWeight G p cl) (walk.getVert i₀) y
      let budget := target + p.TBase / 2
      have hsub1 :
          {tbl : V × Fin p.QSeq → scaleRange p.D × Fin p.K_fine |
            i₀ ≤ walk.length ∧
            let sEnd := detQueryRun (walkSimNextQuery G p cl walk budget)
              (walkSimTrans G p cl walk budget)
              tbl (walkSimSteps (Fintype.card V) p) (walkSimInit p i₀ t₀)
            walkSimPos G p cl walk i₀ sEnd < target ∧ budget ≤ sEnd.billedClk} ⊆
          {tbl |
            let sEnd := detQueryRun (walkSimNextQuery G p cl walk budget)
              (walkSimTrans G p cl walk budget)
              tbl (walkSimSteps (Fintype.card V) p) (walkSimInit p i₀ t₀)
            walkSimPos G p cl walk i₀ sEnd < target ∧ budget ≤ sEnd.billedClk} :=
        fun _ hc ↦ hc.2
      exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μFlat _)
        (MeasureTheory.OuterMeasure.mono μFlat.toOuterMeasure hsub1)).trans
        (hsingle x₀ y i₀ hi₀ t₀)
    · have hemp : {tbl : V × Fin p.QSeq → scaleRange p.D × Fin p.K_fine |
          i₀ ≤ (optWalkOf G hconn p cl x₀ y).length ∧
          let walk := optWalkOf G hconn p cl x₀ y
          let target := distW G (precompWeight G p cl) (walk.getVert i₀) y
          let budget := target + p.TBase / 2
          let sEnd := detQueryRun (walkSimNextQuery G p cl walk budget)
            (walkSimTrans G p cl walk budget)
            tbl (walkSimSteps (Fintype.card V) p) (walkSimInit p i₀ t₀)
          walkSimPos G p cl walk i₀ sEnd < target ∧ budget ≤ sEnd.billedClk} = ∅ := by
        ext tbl; simp [hi₀]
      rw [hemp]; simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]; positivity
  -- Bound `|Tuple| = n ^ 3 * (p.TLoop + 1) ≤ n ^ 6`:
  have hTLoop_le : (p.TLoop + 1 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
    have hlam : (p.lamAlpha : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast lamAlpha_le_L (α := α) h
    have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
      simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
    have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
    have hD001 : (10 ^ 12 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by
      have h2 : (36 * 10 ^ 6 : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by nlinarith only [hu6000]
      have h4 : (10 ^ 12 : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by
        have : (uBase n c : ℝ) ^ 4 = (uBase n c : ℝ) ^ 2 * (uBase n c : ℝ) ^ 2 := by ring
        nlinarith only [this, h2]
      exact h4.trans hu4
    have hL_le_D01 : (p.L : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by
      have hLu : (p.L : ℝ) ≤ (uBase n c : ℝ) := by
        rw [hpL_eq, uBase_eq]; push_cast
        nlinarith only [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n + 2), Nat.cast_nonneg (α := ℝ) c]
      exact hLu.trans ((le_self_pow₀ (by linarith only [hu6000]) (by omega)).trans hu4)
    have hC1_le : p.C1 + 1 ≤ (D : ℝ) ^ (0.02 : ℝ) := by
      rw [CompeteParams.C1_eq]
      have hmul : (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.01 : ℝ) = (D : ℝ) ^ (0.02 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h108 : (10 ^ 8 : ℝ) * (p.lamAlpha : ℝ) + 1 ≤ (10 ^ 12 : ℝ) * (p.L : ℝ) := by
        have hpL2 : (2 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hL_ge2
        nlinarith only [hlam, hpL2]
      exact h108.trans ((mul_le_mul hD001 hL_le_D01 (by positivity) (by positivity)).trans
        (le_of_eq hmul))
    have hsB : (sBound : ℝ) ≤ (D : ℝ) ^ (0.92 : ℝ) := by
      have hs100 : (sBound : ℝ) ^ (100 : ℕ) ≤ (D : ℝ) ^ (92 : ℕ) := by exact_mod_cast h.hsBound
      have hrp := Real.rpow_le_rpow (by positivity) hs100 (by norm_num : (0 : ℝ) ≤ 1 / 100)
      rw [← Real.rpow_natCast (sBound : ℝ) 100, ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_natCast (D : ℝ) 92, ← Real.rpow_mul (le_of_lt hDpos)] at hrp
      have h1 : ((100 : ℕ) : ℝ) * (1 / 100 : ℝ) = 1 := by norm_num
      have h2 : ((92 : ℕ) : ℝ) * (1 / 100 : ℝ) = (0.92 : ℝ) := by norm_num
      rwa [h1, Real.rpow_one, h2] at hrp
    have hΔ := (largeDiam_CBg_ΔPipe_ROuter_le (α := α) h).2.1
    have hTH_lt : (p.THalf : ℝ) <
        ((p.C1 + 1) * (D : ℝ) + (sBound : ℝ) * p.ΔPipe) / 2 + 3 := by
      rw [CompeteParams.THalf_eq, hpD_eq, mkCompeteParams_sBound]
      push_cast
      have hΔn : 0 ≤ p.ΔPipe := by
        rw [CompeteParams.ΔPipe_eq, CompeteParams.TBase_eq, CompeteParams.CBg_eq,
          CompeteParams.C1_eq]; positivity
      linarith [Nat.ceil_lt_add_one (by positivity :
        0 ≤ ((p.C1 + 1) * (D : ℝ) + (sBound : ℝ) * p.ΔPipe) / 2)]
    have ht1 : (p.C1 + 1) * (D : ℝ) ≤ (D : ℝ) ^ (2 : ℕ) / 2 := by
      have hmul : (D : ℝ) ^ (0.02 : ℝ) * (D : ℝ) = (D : ℝ) ^ (1.02 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (D : ℝ)]
        rw [← Real.rpow_add hDpos]; norm_num
      have hle : (p.C1 + 1) * (D : ℝ) ≤ (D : ℝ) ^ (1.02 : ℝ) :=
        (mul_le_mul_of_nonneg_right hC1_le (by positivity)).trans (le_of_eq hmul)
      have hsq : (D : ℝ) ^ (1.02 : ℝ) * (D : ℝ) ^ (0.98 : ℝ) = (D : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_add hDpos, show (1.02 : ℝ) + 0.98 = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have h2 : (2 : ℝ) ≤ (D : ℝ) ^ (0.98 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (0.01 : ℝ) ≤ 0.98)
        linarith only [hD001, this]
      nlinarith only [hle, hsq, h2, Real.rpow_pos_of_pos hDpos (1.02 : ℝ)]
    have ht2 : (sBound : ℝ) * p.ΔPipe ≤ (D : ℝ) ^ (2 : ℕ) / 2 := by
      have hmul : (D : ℝ) ^ (0.92 : ℝ) * (2 * (D : ℝ) ^ (0.125 : ℝ)) =
          2 * (D : ℝ) ^ (1.045 : ℝ) := by
        have : (D : ℝ) ^ (0.92 : ℝ) * (D : ℝ) ^ (0.125 : ℝ) = (D : ℝ) ^ (1.045 : ℝ) := by
          rw [← Real.rpow_add hDpos]; norm_num
        linarith
      have hΔn : 0 ≤ p.ΔPipe := by
        rw [CompeteParams.ΔPipe_eq, CompeteParams.TBase_eq, CompeteParams.CBg_eq,
          CompeteParams.C1_eq]; positivity
      have hle : (sBound : ℝ) * p.ΔPipe ≤ 2 * (D : ℝ) ^ (1.045 : ℝ) :=
        (mul_le_mul hsB hΔ hΔn (by positivity)).trans (le_of_eq hmul)
      have hsq : (D : ℝ) ^ (1.045 : ℝ) * (D : ℝ) ^ (0.955 : ℝ) = (D : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_add hDpos, show (1.045 : ℝ) + 0.955 = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have h4 : (4 : ℝ) ≤ (D : ℝ) ^ (0.955 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (0.01 : ℝ) ≤ 0.955)
        linarith only [hD001, this]
      nlinarith only [hle, hsq, h4, Real.rpow_pos_of_pos hDpos (1.045 : ℝ)]
    have hD2_ge : (100 : ℝ) ≤ (D : ℝ) ^ (2 : ℕ) := by
      have : (1024 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1024
      nlinarith only [this]
    have hTH_le : (p.THalf : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      have hDsq : (D : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hD_le_n 2
      linarith only [hTH_lt, ht1, ht2, hD2_ge, hDsq]
    rw [CompeteParams.TLoop_eq]; push_cast
    have hn10 : (10 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (by norm_num : 10 ≤ 1024) (le_trans hD1024 h.hD_le)
    have hn2_ge : (100 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith only [hn10]
    have hn3 : (n : ℝ) ^ (3 : ℕ) = (n : ℝ) * (n : ℝ) ^ (2 : ℕ) := by ring
    nlinarith only [hTH_le, hn10, hn2_ge, hn3]
  have hne_i : ∀ tup : Tuple, μFlat.toOuterMeasure (BadTup tup) ≠ ⊤ := fun _ ↦
    Cslib.Probability.PMF.toOuterMeasure_ne_top μFlat _
  have hsum_ne : (∑ tup : Tuple, μFlat.toOuterMeasure (BadTup tup)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun tup _ ↦ hne_i tup
  have hcard_tup : ((Fintype.card Tuple : ℕ) : ℝ) ≤ (n : ℝ) ^ (6 : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, hcardV, Fintype.card_fin,
      Fintype.card_fin, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by positivity
    nlinarith only [hTLoop_le, hnn,
      show (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((p.TLoop : ℝ) + 1))) =
        (n : ℝ) ^ (3 : ℕ) * ((p.TLoop : ℝ) + 1) by ring,
      show (n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (3 : ℕ) = (n : ℝ) ^ (6 : ℕ) by ring]
  calc (μFlat.toOuterMeasure ((fun tbl v q ↦ tbl (v, q)) ⁻¹'
          {rawSeq | ¬ SeqSpreadGood G hconn p cl rawSeq})).toReal
      ≤ (μFlat.toOuterMeasure (⋃ tup ∈ (Finset.univ : Finset Tuple), BadTup tup)).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μFlat _)
          (MeasureTheory.OuterMeasure.mono μFlat.toOuterMeasure hsub_all)
    _ ≤ (∑ tup : Tuple, μFlat.toOuterMeasure (BadTup tup)).toReal :=
        ENNReal.toReal_mono hsum_ne (MeasureTheory.measure_biUnion_finset_le _ _)
    _ = ∑ tup : Tuple, (μFlat.toOuterMeasure (BadTup tup)).toReal :=
        ENNReal.toReal_sum fun tup _ ↦ hne_i tup
    _ ≤ ∑ _tup : Tuple, (n : ℝ) ^ (-((p.cIn : ℝ) + 10)) :=
        Finset.sum_le_sum fun tup _ ↦ htup_le tup
    _ = ((Fintype.card Tuple : ℕ) : ℝ) * (n : ℝ) ^ (-((p.cIn : ℝ) + 10)) := by simp [nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ (6 : ℝ) * (n : ℝ) ^ (-((p.cIn : ℝ) + 10)) :=
        mul_le_mul_of_nonneg_right hcard_tup (by positivity)
    _ = (n : ℝ) ^ ((6 : ℝ) + -((p.cIn : ℝ) + 10)) := (Real.rpow_add hn_pos _ _).symm
    _ ≤ (n : ℝ) ^ (-((c : ℝ) + 5)) := by
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        rw [hpcIn_eq]; push_cast; linarith

end LazyWalkAutomaton

end Papers.arxiv_2303_16832
