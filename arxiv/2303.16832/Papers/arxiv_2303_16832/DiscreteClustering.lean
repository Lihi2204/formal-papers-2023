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

public import Papers.arxiv_2303_16832.Clustering
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Truncated-Geometric Clustering and Interior Shortest-Path Closure

This module provides the discrete finite-alphabet counterpart of `Clustering.lean` used by the
distributed radio network algorithms in `DistributedPartition.lean`, `FastSchedule.lean`, and
`Compete.lean`:

* `geomTruncPMF` & `geomShiftTruncPMF`: independent truncated geometric shifts on `Fin (T + 1)`
  with survival parameter `e^{-β}`, compatible with finite coin alphabets in `RadioProtocol`.
* `expected_geomClusterDist_le`: discrete **Lemma `lem:edist`** showing expected cluster
  distance `≤ 2 e^β S_β + D |M| e^{-β (T - D)}`.
* `thm_cprop_geom`: discrete **Theorem `thm:cprop`** showing that at least a `0.77` fraction of
  scales `j ∈ scaleRange D` yield expected discrete cluster distance `O((log_D α) / β)`.
* `HasClusterGap`, `interior_ball_closure`, and `geomShiftTrunc_hasGap_prob_ge`: the memoryless
  margin-gap lower bound and shortest-path interior closure property guaranteeing exact
  inter-cluster isolation for `Intra-Cluster Propagation`.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset MeasureTheory Set
open scoped ENNReal

section DiscreteGeomPartitionAndClosure

/-- Truncated geometric distribution on `Fin (T + 1)` with parameter `1 - e^{-β}`:
for `k < T`, mass `(1 - e^{-β}) e^{-β k}`; at the cap `k = T`, tail mass `e^{-β T}`. -/
noncomputable def geomTruncPMF (β : ℝ) (T : ℕ) : PMF (Fin (T + 1)) :=
  PMF.ofFintype
    (fun k : Fin (T + 1) ↦
      let q := min (Real.exp (-β)) 1
      if k.1 < T then ENNReal.ofReal ((1 - q) * q ^ k.1) else ENNReal.ofReal (q ^ T))
    (by
      let q := min (Real.exp (-β)) 1
      have hq0 : 0 ≤ q := le_min (le_of_lt (Real.exp_pos _)) zero_le_one
      have hq1 : q ≤ 1 := min_le_right _ _
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (by linarith) (pow_nonneg hq0 _)),
        ← ENNReal.ofReal_add
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith) (pow_nonneg hq0 _))
          (pow_nonneg hq0 T)]
      have htele : (∑ i : Fin T, (1 - q) * q ^ i.1) + q ^ T = 1 := by
        have h : ∀ n : ℕ, (∑ i ∈ Finset.range n, (1 - q) * q ^ i) + q ^ n = 1 := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ (1 - q) * q ^ i)]
        exact h T
      rw [htele, ENNReal.ofReal_one])

theorem geomTruncPMF_apply_lt {β : ℝ} (hβ : 0 < β) (T : ℕ) {k : Fin (T + 1)} (hk : k.1 < T) :
    geomTruncPMF β T k = ENNReal.ofReal ((1 - Real.exp (-β)) * (Real.exp (-β)) ^ k.1) := by
  have hq : min (Real.exp (-β)) 1 = Real.exp (-β) :=
    min_eq_left (Real.exp_le_one_iff.mpr (by linarith))
  simp [geomTruncPMF, PMF.ofFintype_apply, hk, hq]

theorem geomTruncPMF_apply_last {β : ℝ} (hβ : 0 < β) (T : ℕ) :
    geomTruncPMF β T (Fin.last T) = ENNReal.ofReal ((Real.exp (-β)) ^ T) := by
  have hq : min (Real.exp (-β)) 1 = Real.exp (-β) :=
    min_eq_left (Real.exp_le_one_iff.mpr (by linarith))
  simp [geomTruncPMF, PMF.ofFintype_apply, hq]

/-- Exact survival probability of `geomTruncPMF β T`: for every `a ≤ T`,
`ℙ(k ≥ a) = (exp (-β)) ^ a`. -/
theorem geomTruncPMF_ge_toReal {β : ℝ} (hβ : 0 < β) (T a : ℕ) (ha : a ≤ T) :
    ((geomTruncPMF β T).toOuterMeasure {k : Fin (T + 1) | a ≤ k.1}).toReal =
      (Real.exp (-β)) ^ a := by
  classical
  let q := Real.exp (-β)
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsum : (∑ k : Fin (T + 1), if k ∈ {k : Fin (T + 1) | a ≤ k.1} then
      (geomTruncPMF β T k).toReal else 0) =
      (∑ i ∈ Finset.Ico a T, (1 - q) * q ^ i) + q ^ T := by
    rw [Fin.sum_univ_castSucc]
    have hlast : Fin.last T ∈ {k : Fin (T + 1) | a ≤ k.1} := by simp [ha]
    rw [ite_eq_left hlast, geomTruncPMF_apply_last hβ T, ENNReal.toReal_ofReal (pow_nonneg hq0 T)]
    congr 1
    have hcongr : (∑ i : Fin T, if i.castSucc ∈ {k : Fin (T + 1) | a ≤ k.1} then
        (geomTruncPMF β T i.castSucc).toReal else 0) =
        ∑ i : Fin T, if a ≤ i.1 then (1 - q) * q ^ i.1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : a ≤ i.1
      · have hm : i.castSucc ∈ {k : Fin (T + 1) | a ≤ k.1} := hi
        rw [ite_eq_left hm, ite_eq_left hi, geomTruncPMF_apply_lt hβ T i.2,
          ENNReal.toReal_ofReal (mul_nonneg (by linarith) (pow_nonneg hq0 _))]
        simp only [Fin.val_castSucc]; rfl
      · have hnm : i.castSucc ∉ {k : Fin (T + 1) | a ≤ k.1} := hi
        rw [ite_eq_right fun h ↦ (hnm h).elim, ite_eq_right fun h ↦ (hi h).elim]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun i ↦ if a ≤ i then (1 - q) * q ^ i else 0),
      ← Finset.sum_filter]
    congr 1
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  have htele : ∀ n : ℕ, a ≤ n → (∑ i ∈ Finset.Ico a n, (1 - q) * q ^ i) + q ^ n = q ^ a := by
    intro n
    induction n with
    | zero =>
      intro h0; have : a = 0 := by omega
      subst this; simp
    | succ n ih =>
      intro hle
      by_cases heq : a = n + 1
      · subst heq; simp
      · have han : a ≤ n := by omega
        rw [Finset.sum_Ico_succ_top han, pow_succ]
        linarith [ih han]
  exact (Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl).trans (hsum.trans (htele T ha))

/-- Exact CDF of `geomTruncPMF β T`: for `a < T`, `ℙ(k ≤ a) = 1 - (exp (-β)) ^ (a + 1)`. -/
theorem geomTruncPMF_le_toReal {β : ℝ} (hβ : 0 < β) (T a : ℕ) (ha : a < T) :
    ((geomTruncPMF β T).toOuterMeasure {k : Fin (T + 1) | k.1 ≤ a}).toReal =
      1 - (Real.exp (-β)) ^ (a + 1) := by
  have hcompl : ({k : Fin (T + 1) | k.1 ≤ a})ᶜ = {k : Fin (T + 1) | a + 1 ≤ k.1} := by
    ext k; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; omega
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (geomTruncPMF β T) {k : Fin (T + 1) | k.1 ≤ a}
  rw [hcompl, geomTruncPMF_ge_toReal hβ T (a + 1) (by omega)] at hadd
  linarith

/-- Product distribution of independent truncated geometric shifts on `M`. -/
noncomputable def geomShiftTruncPMF {V : Type*} (M : Finset V) (β : ℝ) (T : ℕ) :
    PMF (M → Fin (T + 1)) :=
  Cslib.Probability.PMF.pi fun _ : M ↦ geomTruncPMF β T

theorem geomShiftTruncPMF_eq_pi {V : Type*} (M : Finset V) (β : ℝ) (T : ℕ) :
    geomShiftTruncPMF M β T = Cslib.Probability.PMF.pi (fun _ : M ↦ geomTruncPMF β T) := by
  rw [geomShiftTruncPMF]

/-- Splitting a finite product PMF `pi (fun _ : M ↦ p)` into one coordinate `u : M` and the
remaining coordinates `{w : M // w ≠ u}`. -/
theorem pi_split_coord_sum {M α : Type*} [Fintype M] [DecidableEq M] [Fintype α]
    (p : M → PMF α) (u : M) (f : (M → α) → ℝ) :
    (∑ g : M → α, (Cslib.Probability.PMF.pi p g).toReal * f g) =
      ∑ r : {w : M // w ≠ u} → α,
        (Cslib.Probability.PMF.pi (fun w : {w : M // w ≠ u} ↦ p w.1) r).toReal *
          ∑ x : α, (p u x).toReal * f (fun w ↦ if h : w = u then x else r ⟨w, h⟩) := by
  let e : (M → α) ≃ α × ({w : M // w ≠ u} → α) :=
    { toFun := fun g ↦ (g u, fun w ↦ g w.1)
      invFun := fun z w ↦ if h : w = u then z.1 else z.2 ⟨w, h⟩
      left_inv := fun g ↦ by funext w; by_cases h : w = u <;> simp [h]
      right_inv := fun ⟨x, r⟩ ↦ by
        ext
        · simp
        · rename_i w; simp [w.2] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpi : (Cslib.Probability.PMF.pi p (e.symm (x, r))).toReal =
      (Cslib.Probability.PMF.pi (fun w : {w : M // w ≠ u} ↦ p w.1) r).toReal * (p u x).toReal := by
    simp only [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), mul_comm]
    congr 1
    · refine Finset.prod_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, rfl⟩)
        (fun w hw ↦ by simp [e, (Finset.mem_erase.mp hw).1])
    · simp [e]
  rw [hpi, mul_assoc]
  rfl

/-- Discrete geometric cluster distance for a shift vector `g : M → Fin (T + 1)`. -/
noncomputable def geomClusterMaxDist {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (T : ℕ) (v : V) (g : M → Fin (T + 1)) : ℝ :=
  clusterMaxDist G M v (fun u ↦ (g u : ℝ))

theorem geomClusterMaxDist_nonneg {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (T : ℕ) (v : V) (g : M → Fin (T + 1)) :
    0 ≤ geomClusterMaxDist G M T v g :=
  clusterMaxDist_nonneg G M v (fun u ↦ (g u : ℝ))

theorem dist_le_geomClusterMaxDist_of_isClusterWinner {V : Type*} (G : SimpleGraph V)
    (M : Finset V) (T : ℕ) (v : V) (g : M → Fin (T + 1)) {u : M}
    (hu : IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u) :
    (G.dist v u.1 : ℝ) ≤ geomClusterMaxDist G M T v g :=
  dist_le_clusterMaxDist_of_isClusterWinner G M v (fun w ↦ (g w : ℝ)) hu

theorem geomClusterMaxDist_le_sum_ite {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (T : ℕ) (v : V) (g : M → Fin (T + 1)) :
    geomClusterMaxDist G M T v g ≤
      ∑ u : M, by classical
        exact if IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u then (G.dist v u.1 : ℝ) else 0 := by
  rw [geomClusterMaxDist]
  exact clusterMaxDist_le_sum_ite G M v (fun w ↦ (g w : ℝ))

/-- Integral comparison helper for discrete geometric Lemma `lem:edist`: for `0 < q < 1` and
`c ≥ 0`, `∑ t ∈ range N, (1 - q) * q ^ t * exp (-(c * q ^ t)) ≤ if c ≤ 1 then 1 else 1 / c`. -/
theorem sum_geom_exp_neg_le {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc0 : 0 ≤ c) (N : ℕ) :
    (∑ t ∈ Finset.range N, (1 - q) * q ^ t * Real.exp (-(c * q ^ t))) ≤
      if c ≤ 1 then 1 else 1 / c := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-(c * s))) := by fun_prop
  have hterm : ∀ t : ℕ,
      (1 - q) * q ^ t * Real.exp (-(c * q ^ t)) ≤
        ∫ s in (q ^ (t + 1))..(q ^ t), Real.exp (-(c * s)) := fun t ↦ by
    have hlo : q ^ (t + 1) ≤ q ^ t := by
      rw [pow_succ]; nlinarith [pow_nonneg (le_of_lt hq0) t]
    have hconst : (1 - q) * q ^ t * Real.exp (-(c * q ^ t)) =
        ∫ _s in (q ^ (t + 1))..(q ^ t), Real.exp (-(c * q ^ t)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, pow_succ]
      ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on hlo intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun s hs ↦ ?_
    exact Real.exp_le_exp.mpr (by nlinarith [hs.2])
  have hsum_int :
      (∑ t ∈ Finset.range N, ∫ s in (q ^ (t + 1))..(q ^ t), Real.exp (-(c * s))) =
      ∫ s in (q ^ N)..(1 : ℝ), Real.exp (-(c * s)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have h01 : ∫ s in (q ^ N)..(1 : ℝ), Real.exp (-(c * s)) ≤
      ∫ s in (0 : ℝ)..(1 : ℝ), Real.exp (-(c * s)) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (q ^ N))
      (hcont.intervalIntegrable (μ := volume) (q ^ N) (1 : ℝ))).symm
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..(q ^ N), Real.exp (-(c * s)) :=
      intervalIntegral.integral_nonneg (pow_nonneg (le_of_lt hq0) N) fun _ _ ↦
        le_of_lt (Real.exp_pos _)
    linarith
  have hbound : ∫ s in (0 : ℝ)..(1 : ℝ), Real.exp (-(c * s)) ≤ if c ≤ 1 then 1 else 1 / c := by
    by_cases hc1 : c ≤ 1
    · rw [ite_eq_left hc1]
      calc ∫ s in (0 : ℝ)..(1 : ℝ), Real.exp (-(c * s))
          ≤ ∫ _s in (0 : ℝ)..(1 : ℝ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on zero_le_one
              (hcont.intervalIntegrable _ _) intervalIntegrable_const fun s hs ↦
              Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        _ = 1 := by simp
    · rw [ite_eq_right hc1]
      have hcpos : 0 < c := by linarith
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ -(1 / c) * Real.exp (-(c * t))) (Real.exp (-(c * s))) s :=
        fun s _ ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ -(c * t)) (-c) s := by
            convert (hasDerivAt_id s).const_mul (-c) using 1
            · funext t; simp [neg_mul]
            · ring
          have h2 := ((Real.hasDerivAt_exp (-(c * s))).comp s h1).const_mul (-(1 / c))
          convert h2 using 1
          · funext t; rfl
          · field_simp [ne_of_gt hcpos]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable _ _)
      rw [hftc]
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
      have hexp_pos : 0 < Real.exp (-c) := Real.exp_pos _
      have hdiv_pos : 0 < (1 / c : ℝ) := by positivity
      nlinarith
  exact (Finset.sum_le_sum fun t _ ↦ hterm t).trans ((le_of_eq hsum_int).trans (h01.trans hbound))

/-- **Discrete Truncated-Geometric Lemma `lem:edist`**: under independent truncated geometric
shifts `geomShiftTruncPMF M β T` (for any `β > 0` and `G.diam ≤ T`), the expected distance from
`v` to its cluster center (even under worst-case tie-breaking) is at most
`2 * exp β * S_β + D * |M| * exp (-β * (T - D))`. -/
theorem expected_geomClusterDist_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {M : Finset V} (hM : M.Nonempty) {β : ℝ} (hβ : 0 < β)
    (T : ℕ) (hTD : G.diam ≤ T) (v : V) :
    (by classical
      exact ∑ g : M → Fin (T + 1),
        (geomShiftTruncPMF M β T g).toReal * geomClusterMaxDist G M T v g) ≤
      2 * Real.exp β * clusterS G M β v +
        (G.diam : ℝ) * (M.card : ℝ) * Real.exp (-β * ((T - G.diam : ℕ) : ℝ)) := by
  classical
  let q : ℝ := Real.exp (-β)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨u₀_val, hu₀M, hu₀_min⟩ := M.exists_min_image (fun w ↦ G.dist v w) hM
  let m : ℕ := G.dist v u₀_val
  let u₀ : M := ⟨u₀_val, hu₀M⟩
  have hm_le : ∀ w : M, m ≤ G.dist v w.1 := fun w ↦ hu₀_min w.1 w.2
  have hwin_u : ∀ u : M,
      ((geomShiftTruncPMF M β T).toOuterMeasure
        {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u}).toReal ≤
      2 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v +
        Real.exp (-β * ((T - G.diam : ℕ) : ℝ)) := by
    intro u
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    unfold geomShiftTruncPMF
    rw [pi_split_coord_sum (fun _ : M ↦ geomTruncPMF β T) u]
    have hswap :
        (∑ r : {w : M // w ≠ u} → Fin (T + 1),
          (Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦ geomTruncPMF β T) r).toReal *
          ∑ x : Fin (T + 1), (geomTruncPMF β T x).toReal *
            (if (fun w ↦ if h : w = u then x else r ⟨w, h⟩) ∈
                {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u} then (1 : ℝ) else 0)) =
        ∑ x : Fin (T + 1), (geomTruncPMF β T x).toReal *
          ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦ geomTruncPMF β T)).toOuterMeasure
            {r | ∀ w : {w : M // w ≠ u},
              (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}).toReal := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hiff : (fun w ↦ if h : w = u then x else r ⟨w, h⟩) ∈
          {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u} ↔
          r ∈ {r | ∀ w : {w : M // w ≠ u},
            (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)} := by
        simp only [Set.mem_ofPred_eq, isClusterWinner_iff]
        constructor
        · intro h w; simpa [w.2] using h w.1
        · intro h w
          by_cases hwu : w = u
          · subst hwu; simp
          · simpa [hwu] using h ⟨w, hwu⟩
      by_cases hc : r ∈ {r | ∀ w : {w : M // w ≠ u},
          (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; ring
      · rw [ite_eq_right fun h ↦ hc (hiff.mp h), ite_eq_right fun h ↦ hc h]; ring
    rw [hswap]
    let termX (x : Fin (T + 1)) : ℝ :=
      (geomTruncPMF β T x).toReal *
        ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦ geomTruncPMF β T)).toOuterMeasure
          {r | ∀ w : {w : M // w ≠ u},
            (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}).toReal
    have hsplit : (∑ x : Fin (T + 1), termX x) =
        (∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ x.1 < T - G.diam), termX x) +
        (∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ ¬ x.1 < T - G.diam), termX x) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (T + 1) ↦ x.1 < T - G.diam)
        termX).symm
    change (∑ x : Fin (T + 1), termX x) ≤ _
    rw [hsplit]
    dsimp only [termX]
    have htail_le :
        (∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ ¬ x.1 < T - G.diam),
          (geomTruncPMF β T x).toReal *
            ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦ geomTruncPMF β T)).toOuterMeasure
              {r | ∀ w : {w : M // w ≠ u},
                (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}).toReal) ≤
        Real.exp (-β * ((T - G.diam : ℕ) : ℝ)) := by
      have h1 : ∀ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ ¬ x.1 < T - G.diam),
          (geomTruncPMF β T x).toReal *
            ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦ geomTruncPMF β T)).toOuterMeasure
              _).toReal ≤ (geomTruncPMF β T x).toReal := fun x _ ↦ by
        have hle1 : ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠
          u} ↦ geomTruncPMF β T)).toOuterMeasure
            {r | ∀ w : {w : M // w ≠ u},
              (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}).toReal ≤ 1 :=
          (ENNReal.toReal_mono ENNReal.one_ne_top
            (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one
        nlinarith [ENNReal.toReal_nonneg (a := geomTruncPMF β T x)]
      have hge := geomTruncPMF_ge_toReal hβ T (T - G.diam) (Nat.sub_le T G.diam)
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hge
      have heq_sum :
          (∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ ¬ x.1 < T - G.diam),
            (geomTruncPMF β T x).toReal) =
          ∑ x : Fin (T + 1), if x ∈ {k : Fin (T + 1) | T - G.diam ≤ k.1} then
            (geomTruncPMF β T x).toReal else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hiff : ¬ x.1 < T - G.diam ↔ x ∈ {k : Fin (T + 1) | T - G.diam ≤ k.1} := by
          simp only [Set.mem_ofPred_eq]; omega
        by_cases hc : ¬ x.1 < T - G.diam
        · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
        · rw [ite_eq_right fun h ↦ hc h, ite_eq_right fun h ↦ hc (hiff.mpr h)]
      have hpow_eq : (Real.exp (-β)) ^ (T - G.diam) = Real.exp (-β * ((T - G.diam : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ ¬ x.1 < T - G.diam),
              (geomTruncPMF β T x).toReal := Finset.sum_le_sum h1
        _ = (Real.exp (-β)) ^ (T - G.diam) :=
            heq_sum.trans ((Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl).trans hge)
        _ = Real.exp (-β * ((T - G.diam : ℕ) : ℝ)) := hpow_eq
    let μ_rest : ℝ := ∑ w : {w : M // w ≠ u}, q ^ (G.dist v w.1.1 - m)
    have hμ_nn : 0 ≤ μ_rest := Finset.sum_nonneg fun _ _ ↦ pow_nonneg (le_of_lt hq0) _
    have hmain_le :
        (∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ x.1 < T - G.diam),
          (geomTruncPMF β T x).toReal *
            ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦ geomTruncPMF β T)).toOuterMeasure
              {r | ∀ w : {w : M // w ≠ u},
                (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}).toReal) ≤
        2 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v := by
      have hbox : ∀ x : Fin (T + 1), x.1 < T - G.diam →
          ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠ u} ↦ geomTruncPMF β T)).toOuterMeasure
            {r | ∀ w : {w : M // w ≠ u},
              (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}).toReal ≤
          if G.dist v u.1 - m ≤ x.1 then
            Real.exp (-(q * μ_rest * q ^ (x.1 - (G.dist v u.1 - m))))
          else 0 := by
        intro x hx
        by_cases hge : G.dist v u.1 - m ≤ x.1
        · rw [ite_eq_left hge]
          let bnd (w : {w : M // w ≠ u}) : ℕ := x.1 + G.dist v w.1.1 - G.dist v u.1
          have hbnd_lt : ∀ w : {w : M // w ≠ u}, bnd w < T := fun w ↦ by
            have hd : G.dist v w.1.1 ≤ G.diam := dist_le_diam_of_connected hconn v w.1.1
            dsimp [bnd]; omega
          have hbox_eq :
              ((Cslib.Probability.PMF.pi (fun _ : {w : M // w ≠
                u} ↦ geomTruncPMF β T)).toOuterMeasure
                {r | ∀ w : {w : M // w ≠ u},
                  (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}).toReal =
              ∏ w : {w : M // w ≠ u},
                ((geomTruncPMF β T).toOuterMeasure {k : Fin (T + 1) | k.1 ≤ bnd w}).toReal := by
            rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            have h1 : ∀ w : {w : M // w ≠ u},
                ((geomTruncPMF β T).toOuterMeasure {k : Fin (T + 1) | k.1 ≤ bnd w}).toReal =
                ∑ k : Fin (T + 1), if k.1 ≤ bnd w then (geomTruncPMF β T k).toReal else 0 :=
              fun w ↦ by
                rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl
            simp_rw [h1]
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hiff : (r ∈ {r | ∀ w : {w : M // w ≠ u},
                (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)}) ↔
                (∀ w : {w : M // w ≠ u}, (r w).1 ≤ bnd w) := by
              simp only [Set.mem_ofPred_eq]
              refine forall_congr' fun w ↦ ?_
              have hm1 := hm_le w.1
              have hge1 : G.dist v u.1 ≤ x.1 + G.dist v w.1.1 := by omega
              dsimp [bnd]
              constructor
              · intro h
                have : (r w).1 + G.dist v u.1 ≤ x.1 + G.dist v w.1.1 := by
                  exact_mod_cast (by linarith : ((r w).1 : ℝ) + (G.dist v u.1 : ℝ) ≤
                    (x.1 : ℝ) + (G.dist v w.1.1 : ℝ))
                omega
              · intro h
                have : ((r w).1 : ℝ) + (G.dist v u.1 : ℝ) ≤ (x.1 : ℝ) + (G.dist v w.1.1 : ℝ) := by
                  exact_mod_cast (by omega : (r w).1 + G.dist v u.1 ≤ x.1 + G.dist v w.1.1)
                linarith
            by_cases hc : ∀ w : {w : M // w ≠ u}, (r w).1 ≤ bnd w
            · rw [ite_eq_left (hiff.mpr hc), Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
              refine Finset.prod_congr rfl fun w _ ↦ ?_
              rw [ite_eq_left (hc w)]
            · rw [ite_eq_right fun h ↦ hc (hiff.mp h)]
              symm
              rw [Finset.prod_eq_zero_iff]
              push Not at hc
              rcases hc with ⟨w, hw⟩
              exact ⟨w, Finset.mem_univ w, ite_eq_right fun h ↦ (not_le.mpr hw h).elim⟩
          rw [hbox_eq]
          have hfac : ∀ w : {w : M // w ≠ u},
              ((geomTruncPMF β T).toOuterMeasure {k : Fin (T + 1) | k.1 ≤ bnd w}).toReal =
              1 - q * q ^ (G.dist v w.1.1 - m) * q ^ (x.1 - (G.dist v u.1 - m)) := fun w ↦ by
            rw [geomTruncPMF_le_toReal hβ T (bnd w) (hbnd_lt w)]
            congr 1
            have hm1 := hm_le w.1
            have hm2 := hm_le u
            have hexp : bnd w + 1 = 1 + (G.dist v w.1.1 - m) + (x.1 - (G.dist v u.1 - m)) := by
              dsimp [bnd]; omega
            rw [hexp, pow_add, pow_add, pow_one]
          simp_rw [hfac]
          have hprod := prod_one_sub_le_exp_neg_sum (Finset.univ : Finset {w : M // w ≠ u})
            (fun w ↦ q * q ^ (G.dist v w.1.1 - m) * q ^ (x.1 - (G.dist v u.1 - m)))
            (fun w _ ↦ by
              have h1 : q * q ^ (G.dist v w.1.1 - m) ≤ 1 * 1 :=
                mul_le_mul (le_of_lt hq1) (pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1))
                  (pow_nonneg (le_of_lt hq0) _) zero_le_one
              have h2 : q * q ^ (G.dist v w.1.1 - m) * q ^ (x.1 - (G.dist v u.1 - m)) ≤ 1 * 1 :=
                mul_le_mul (by linarith) (pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1))
                  (pow_nonneg (le_of_lt hq0) _) zero_le_one
              linarith)
          have hsum_eq :
              (∑ w : {w : M // w ≠ u},
                q * q ^ (G.dist v w.1.1 - m) * q ^ (x.1 - (G.dist v u.1 - m))) =
              q * μ_rest * q ^ (x.1 - (G.dist v u.1 - m)) := by
            dsimp [μ_rest]
            rw [Finset.mul_sum, Finset.sum_mul]
          rwa [hsum_eq] at hprod
        · rw [ite_eq_right hge]
          have hu_ne : u ≠ u₀ := by
            intro h; subst h; simp [m, u₀] at hge
          have hemp : {r : {w : M // w ≠ u} → Fin (T + 1) | ∀ w : {w : M // w ≠ u},
              (G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (G.dist v w.1.1 : ℝ) - (r w : ℝ)} = ∅ := by
            ext r
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
            refine ⟨⟨u₀, fun h ↦ hu_ne h.symm⟩, ?_⟩
            have hlt : x.1 + m < G.dist v u.1 := by omega
            have hltR : (x.1 : ℝ) + (m : ℝ) < (G.dist v u.1 : ℝ) := by exact_mod_cast hlt
            have hr0 : (0 : ℝ) ≤ ((r ⟨u₀, fun h ↦ hu_ne h.symm⟩).1 : ℝ) := by positivity
            change ¬ ((G.dist v u.1 : ℝ) - (x.1 : ℝ) ≤ (m : ℝ) -
              ((r ⟨u₀, fun h ↦ hu_ne h.symm⟩).1 : ℝ))
            linarith
          rw [hemp]
          simp
      let d_off : ℕ := G.dist v u.1 - m
      let f_term (t : ℕ) : ℝ :=
        q ^ d_off * ((1 - q) * q ^ t * Real.exp (-(q * μ_rest * q ^ t)))
      have hf_nn : ∀ t : ℕ, 0 ≤ f_term t := fun t ↦ by
        dsimp [f_term]
        exact mul_nonneg (pow_nonneg (le_of_lt hq0) _)
          (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (le_of_lt hq0) _))
            (le_of_lt (Real.exp_pos _)))
      have hsum1 :
          (∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ x.1 < T - G.diam),
            termX x) ≤
          q ^ d_off * ∑ t ∈ Finset.range (T - G.diam),
            (1 - q) * q ^ t * Real.exp (-(q * μ_rest * q ^ t)) := by
        have hstep1 :
            (∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ x.1 < T - G.diam),
              termX x) ≤
            ∑ x ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ x.1 < T - G.diam),
              if d_off ≤ x.1 then f_term (x.1 - d_off) else 0 := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          dsimp only [termX]
          have hxlt : x.1 < T - G.diam := (Finset.mem_filter.mp hx).2
          have hxT : x.1 < T := by omega
          have hpmf_x : (geomTruncPMF β T x).toReal = (1 - q) * q ^ x.1 := by
            rw [geomTruncPMF_apply_lt hβ T hxT,
              ENNReal.toReal_ofReal (mul_nonneg (by linarith) (pow_nonneg (le_of_lt hq0) _))]
          have hbx := hbox x hxlt
          by_cases hge : d_off ≤ x.1
          · rw [ite_eq_left hge] at hbx ⊢
            rw [hpmf_x]
            have hpow : q ^ x.1 = q ^ d_off * q ^ (x.1 - d_off) := by
              rw [← pow_add, show d_off + (x.1 - d_off) = x.1 by omega]
            calc (1 - q) * q ^ x.1 * _
                ≤ (1 - q) * q ^ x.1 * Real.exp (-(q * μ_rest * q ^ (x.1 - d_off))) :=
                  mul_le_mul_of_nonneg_left hbx (by positivity)
              _ = f_term (x.1 - d_off) := by dsimp [f_term]; rw [hpow]; ring
          · rw [ite_eq_right hge] at hbx ⊢
            have hnn : 0 ≤ (geomTruncPMF β T x).toReal := ENNReal.toReal_nonneg
            nlinarith
        refine hstep1.trans ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        let S' := ((Finset.univ : Finset (Fin (T + 1))).filter (fun x ↦ x.1 < T - G.diam)).filter
          (fun x ↦ d_off ≤ x.1)
        have hinj : Set.InjOn (fun x : Fin (T + 1) ↦ x.1 - d_off) (S' : Set (Fin (T + 1))) := by
          intro x₁ hx₁ x₂ hx₂ hEq
          dsimp only at hEq
          have h1 : d_off ≤ x₁.1 := (Finset.mem_filter.mp hx₁).2
          have h2 : d_off ≤ x₂.1 := (Finset.mem_filter.mp hx₂).2
          exact Fin.ext (by omega)
        have hsub_rng : S'.image (fun x : Fin (T +
          1) ↦ x.1 - d_off) ⊆ Finset.range (T - G.diam) := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
          have hlt : x.1 < T - G.diam := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          exact Finset.mem_range.mpr (by omega)
        calc ∑ x ∈ S', f_term (x.1 - d_off)
            = ∑ t ∈ S'.image (fun x : Fin (T + 1) ↦ x.1 - d_off), f_term t :=
              (Finset.sum_image fun x₁ hx₁ x₂ hx₂ h ↦ hinj hx₁ hx₂ h).symm
          _ ≤ ∑ t ∈ Finset.range (T - G.diam), f_term t :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun t _ _ ↦ hf_nn t
      have hgeom_le := sum_geom_exp_neg_le hq0 hq1 (mul_nonneg (le_of_lt hq0) hμ_nn) (T - G.diam)
      let B' : ℝ := Real.exp (β * (m : ℝ)) * clusterB G M β v
      have hB'_eq : B' = q ^ d_off + μ_rest := by
        dsimp [B', μ_rest, d_off, q]
        rw [clusterB_eq_sum hconn, Finset.mul_sum]
        have hsumM : ∑ w ∈ M, Real.exp (β * (m : ℝ)) * Real.exp (-(G.dist v w : ℝ) * β) =
            ∑ w : M, (Real.exp (-β)) ^ (G.dist v w.1 - m) := by
          rw [← Finset.sum_attach M]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          congr 1
          have hwm : m ≤ G.dist v w.1 := hm_le w
          rw [Nat.cast_sub hwm]
          ring
        rw [hsumM, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        congr 1
        refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      have hB'_pos : 0 < B' := mul_pos (Real.exp_pos _) (clusterB_pos hconn hM β v)
      have hqdoff_le1 : q ^ d_off ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
      have hq_inv : q⁻¹ = Real.exp β := by dsimp [q]; rw [Real.exp_neg, inv_inv]
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp β := Real.one_le_exp (le_of_lt hβ)
      have hcmp :
          (if q * μ_rest ≤ 1 then (1 : ℝ) else 1 / (q * μ_rest)) ≤ 2 * Real.exp β / B' := by
        by_cases hqμ : q * μ_rest ≤ 1
        · rw [ite_eq_left hqμ, le_div_iff₀ hB'_pos]
          have hμ_le : μ_rest ≤ Real.exp β := by
            have := (le_div_iff₀ hq0).mpr (by linarith : μ_rest * q ≤ 1)
            rwa [one_div, hq_inv] at this
          linarith
        · rw [ite_eq_right hqμ]
          have hqμ_gt : 1 < q * μ_rest := not_le.mp hqμ
          have hμ_gt : 1 < μ_rest := by nlinarith
          have hμ_pos : 0 < μ_rest := by linarith
          have hB'_le : B' ≤ 2 * μ_rest := by linarith
          have hlhs : 1 / (q * μ_rest) = Real.exp β / μ_rest := by
            rw [one_div, mul_inv, hq_inv, div_eq_mul_inv]
          rw [hlhs, div_le_div_iff₀ hμ_pos hB'_pos]
          nlinarith [Real.exp_pos β]
      have hratio :
          q ^ d_off * (2 * Real.exp β / B') =
            2 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v := by
        dsimp [B', d_off, q]
        have hqpow : (Real.exp (-β)) ^ (G.dist v u.1 - m) =
            Real.exp (β * (m : ℝ)) * Real.exp (-(G.dist v u.1 : ℝ) * β) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          rw [Nat.cast_sub (hm_le u)]
          ring
        rw [hqpow]
        have hexp_ne : Real.exp (β * (m : ℝ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
        have hB_ne : clusterB G M β v ≠ 0 := ne_of_gt (clusterB_pos hconn hM β v)
        field_simp [hexp_ne, hB_ne]
      calc _ ≤ q ^ d_off * ∑ t ∈ Finset.range (T - G.diam),
              (1 - q) * q ^ t * Real.exp (-(q * μ_rest * q ^ t)) := hsum1
        _ ≤ q ^ d_off * (if q * μ_rest ≤ 1 then 1 else 1 / (q * μ_rest)) :=
            mul_le_mul_of_nonneg_left hgeom_le (pow_nonneg (le_of_lt hq0) _)
        _ ≤ q ^ d_off * (2 * Real.exp β / B') :=
            mul_le_mul_of_nonneg_left hcmp (pow_nonneg (le_of_lt hq0) _)
        _ = 2 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v := hratio
    linarith
  have hpt : ∀ g : M → Fin (T + 1), geomClusterMaxDist G M T v g ≤
      ∑ u : M, if IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u then (G.dist v u.1 : ℝ) else 0 :=
    fun g ↦ clusterMaxDist_le_sum_ite G M v (fun w ↦ (g w : ℝ))
  calc ∑ g : M → Fin (T + 1), (geomShiftTruncPMF M β T g).toReal * geomClusterMaxDist G M T v g
      ≤ ∑ g : M → Fin (T + 1), (geomShiftTruncPMF M β T g).toReal *
          ∑ u : M, if IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u then (G.dist v u.1 : ℝ) else 0 :=
        Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (hpt g) ENNReal.toReal_nonneg
    _ = ∑ u : M, (G.dist v u.1 : ℝ) *
          ((geomShiftTruncPMF M β T).toOuterMeasure
            {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u}).toReal := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        by_cases hw : IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u
        · have hm : g ∈ {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u} := hw
          rw [ite_eq_left hw, ite_eq_left hm]; ring
        · have hnm : g ∉ {g | IsClusterWinner G M v (fun w ↦ (g w : ℝ)) u} := hw
          rw [ite_eq_right fun h ↦ hw h, ite_eq_right fun h ↦ hnm h]; ring
    _ ≤ ∑ u : M, (G.dist v u.1 : ℝ) *
          (2 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v +
            Real.exp (-β * ((T - G.diam : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hwin_u u) (by positivity)
    _ = (∑ u : M, (G.dist v u.1 : ℝ) *
          (2 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v)) +
        (∑ u : M, (G.dist v u.1 : ℝ) * Real.exp (-β * ((T - G.diam : ℕ) : ℝ))) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ 2 * Real.exp β * clusterS G M β v +
        (G.diam : ℝ) * (M.card : ℝ) * Real.exp (-β * ((T - G.diam : ℕ) : ℝ)) := by
        have h1 : (∑ u : M, (G.dist v u.1 : ℝ) *
            (2 * Real.exp β * Real.exp (-(G.dist v u.1 : ℝ) * β) / clusterB G M β v)) =
            2 * Real.exp β * clusterS G M β v := by
          rw [clusterS_eq_div, clusterT_eq_sum hconn, ← Finset.sum_attach M, mul_div_assoc',
            Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ ↦ by ring
        have h2 : (∑ u : M, (G.dist v u.1 : ℝ) * Real.exp (-β * ((T - G.diam : ℕ) : ℝ))) ≤
            (G.diam : ℝ) * (M.card : ℝ) * Real.exp (-β * ((T - G.diam : ℕ) : ℝ)) := by
          calc ∑ u : M, (G.dist v u.1 : ℝ) * Real.exp (-β * ((T - G.diam : ℕ) : ℝ))
              ≤ ∑ _u : M, (G.diam : ℝ) * Real.exp (-β * ((T - G.diam : ℕ) : ℝ)) :=
                Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right
                  (by exact_mod_cast dist_le_diam_of_connected hconn v u.1) (by positivity)
            _ = (M.card : ℝ) * ((G.diam : ℝ) * Real.exp (-β * ((T - G.diam : ℕ) : ℝ))) := by
                simp [nsmul_eq_mul]
            _ = (G.diam : ℝ) * (M.card : ℝ) * Real.exp (-β * ((T - G.diam : ℕ) : ℝ)) := by ring
        linarith

/-- **Discrete Truncated-Geometric Theorem `thm:cprop`**: for any truncation schedule `T : ℕ → ℕ`
with `G.diam ≤ T j` and tail error `D |M| exp (-2^{-j} (T j - D)) ≤ 1` on `scaleRange G.diam`,
at least a `0.77` fraction of scales `j ∈ scaleRange G.diam` satisfy
`𝔼[geomClusterMaxDist G M (T j) v] ≤ 12306 * (log_D α) / 2^{-j}`. -/
theorem thm_cprop_geom {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hD : 1024 ≤ G.diam) {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V))
    (T : ℕ → ℕ)
    (hTD : ∀ j ∈ scaleRange G.diam, G.diam ≤ T j)
    (htail : ∀ j ∈ scaleRange G.diam,
      (G.diam : ℝ) * (M.card : ℝ) *
        Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) * ((T j - G.diam : ℕ) : ℝ)) ≤ 1)
    (v : V) :
    (0.77 : ℝ) ≤
      ((by classical
        exact (scaleRange G.diam).filter fun j : ℕ ↦
          (∑ g : M → Fin (T j + 1),
            (geomShiftTruncPMF M ((2 : ℝ) ^ (-(j : ℝ))) (T j) g).toReal *
              geomClusterMaxDist G M (T j) v g) ≤
            12306 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) /
              ((2 : ℝ) ^ (-(j : ℝ))) : Finset ℕ).card : ℝ) /
        ((scaleRange G.diam).card : ℝ) := by
  classical
  have : Nonempty V := hconn.nonempty
  have hMne : M.Nonempty := nonempty_of_maximal_isIndepSet hM
  have h4α := two_lt_four_mul_logb_indepNum hconn (by omega)
  have hbase := good_scale_clusterS_fraction hconn hD hMne v G.indepNum
    (misBallCount_zero_pos_of_maximal_isIndepSet hM v) hM.1.card_le_indepNum h4α
  have hsub :
      (scaleRange G.diam).filter (fun j : ℕ ↦ clusterS G M ((2 : ℝ) ^ (-(j : ℝ))) v ≤
        3076 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / ((2 : ℝ) ^ (-(j : ℝ)))) ⊆
      (scaleRange G.diam).filter fun j : ℕ ↦
        (∑ g : M → Fin (T j + 1),
          (geomShiftTruncPMF M ((2 : ℝ) ^ (-(j : ℝ))) (T j) g).toReal *
            geomClusterMaxDist G M (T j) v g) ≤
          12306 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjS, hS⟩
    refine Finset.mem_filter.mpr ⟨hjS, ?_⟩
    let β : ℝ := (2 : ℝ) ^ (-(j : ℝ))
    have hβ : 0 < β := by positivity
    have hj_pos : 1 ≤ j := by
      have hjlo : (0.01 : ℝ) * Real.logb 2 (G.diam : ℝ) ≤ (j : ℝ) := (mem_scaleRange_iff.mp hjS).2.1
      have hlog10 : (10 : ℝ) ≤ Real.logb 2 (G.diam : ℝ) := by
        have h1 : (2 : ℝ) ^ (10 : ℕ) ≤ (G.diam : ℝ) := by norm_num; exact_mod_cast hD
        have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h2
        push_cast at h2; linarith
      have hj0 : (0 : ℝ) < (j : ℝ) := by linarith
      have : 0 < j := by exact_mod_cast hj0
      omega
    have hβ_le_half : β ≤ 1 / 2 := by
      dsimp [β]
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      refine inv_anti₀ (by norm_num) ?_
      exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hj_pos)
    have hexp_le2 : Real.exp β ≤ 2 := by
      have h1 : Real.exp β ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hβ_le_half
      have h2 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have he3 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hE := expected_geomClusterDist_le hconn hMne hβ (T j) (hTD j hjS) v
    have hT_err := htail j hjS
    have hS_nn := clusterS_nonneg hconn hMne β v
    have h1_le : (1 : ℝ) ≤ 2 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β := by
      have h2_le : (1 : ℝ) ≤ 2 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) := by linarith
      have hβ1 : β ≤ 1 := by linarith
      rw [le_div_iff₀ hβ]
      linarith
    have h4S : 2 * Real.exp β * clusterS G M β v ≤ 4 * clusterS G M β v := by nlinarith
    have h4S' : 4 * clusterS G M β v ≤
        12304 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β := by
      have : 4 * (3076 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β) =
          12304 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β := by ring
      linarith
    have hsum_le :
        12304 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β +
          2 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β =
        12306 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / β := by ring
    dsimp [β] at hE hT_err h4S h4S' h1_le hsum_le
    linarith
  have hcard :
      (((scaleRange G.diam).filter (fun j : ℕ ↦ clusterS G M ((2 : ℝ) ^ (-(j : ℝ))) v ≤
        3076 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / ((2 : ℝ) ^ (-(j : ℝ))))).card : ℝ) ≤
      (((scaleRange G.diam).filter fun j : ℕ ↦
        (∑ g : M → Fin (T j + 1),
          (geomShiftTruncPMF M ((2 : ℝ) ^ (-(j : ℝ))) (T j) g).toReal *
            geomClusterMaxDist G M (T j) v g) ≤
          12306 * Real.logb (G.diam : ℝ) (G.indepNum : ℝ) / ((2 : ℝ) ^ (-(j : ℝ)))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hbase.trans (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _))

/-- Margin-gap event at vertex `v` with radius `r`: some center `w ∈ M` beats every other
center `w' ∈ M` by strictly more than `2 * r + 2` in `g w - dist(v, w)`. -/
def HasClusterGap {V : Type*} (G : SimpleGraph V) (M : Finset V) (g : M → ℕ)
    (v : V) (r : ℕ) : Prop :=
  ∃ w : M, ∀ w' : M, w' ≠ w →
    (g w' : ℤ) - (G.dist v w'.1 : ℤ) + (2 * (r : ℤ) + 2) < (g w : ℤ) - (G.dist v w.1 : ℤ)

theorem hasClusterGap_iff {V : Type*} (G : SimpleGraph V) (M : Finset V) (g : M → ℕ)
    (v : V) (r : ℕ) :
    HasClusterGap G M g v r ↔
      ∃ w : M, ∀ w' : M, w' ≠ w →
        (g w' : ℤ) - (G.dist v w'.1 : ℤ) + (2 * (r : ℤ) + 2) < (g w : ℤ) - (G.dist v w.1 : ℤ) := by
  rw [HasClusterGap]

/-- **Interior Shortest-Path Closure Theorem**: if `w ∈ M` wins at `v` with margin strictly
greater than `2 * r + 2`, then for EVERY node `u` within distance `r` of `v`, EVERY node `x` on
ANY shortest path from `u` to `w`, and EVERY node `y` within distance `1` of `x` (i.e. `x` and
all its neighbors!), `w` is the **STRICT UNIQUE MAXIMIZER** of `g w' - dist(y, w')` over `M`. -/
theorem interior_ball_closure {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (M : Finset V) (g : M → ℕ) {v : V} {r : ℕ} {w : M}
    (hgap : ∀ w' : M, w' ≠ w →
      (g w' : ℤ) - (G.dist v w'.1 : ℤ) + (2 * (r : ℤ) + 2) < (g w : ℤ) - (G.dist v w.1 : ℤ))
    {u x y : V} (hvu : G.dist v u ≤ r) (hsp : G.dist u x + G.dist x w.1 = G.dist u w.1)
    (hxy : G.dist x y ≤ 1) :
    ∀ w' : M, w' ≠ w →
      (g w' : ℤ) - (G.dist y w'.1 : ℤ) < (g w : ℤ) - (G.dist y w.1 : ℤ) := by
  intro w' hne
  have h1 : G.dist y w.1 ≤ G.dist y x + G.dist x w.1 := hconn.dist_triangle
  have h2 : G.dist u w'.1 ≤ G.dist u x + G.dist x w'.1 := hconn.dist_triangle
  have h3 : G.dist x w'.1 ≤ G.dist x y + G.dist y w'.1 := hconn.dist_triangle
  have h4 : G.dist u w.1 ≤ G.dist u v + G.dist v w.1 := hconn.dist_triangle
  have h5 : G.dist v w'.1 ≤ G.dist v u + G.dist u w'.1 := hconn.dist_triangle
  have hsym_uv : G.dist u v = G.dist v u := G.dist_comm
  have hsym_yx : G.dist y x = G.dist x y := G.dist_comm
  have hg := hgap w' hne
  omega

/-- Shared memoryless margin-gap lower bound parameterized by a shift ceiling `Kcap ≤ T`. -/
private theorem geomShiftTrunc_hasGap_prob_ge_aux {V : Type*} {G : SimpleGraph V}
    {M : Finset V} (hM : M.Nonempty) {β : ℝ} (hβ : 0 < β) (T r Kcap : ℕ) (hKcap : Kcap ≤ T)
    (v : V)
    (hbound : ∀ u : M, G.dist v u.1 + Kcap + 1 + (2 * r + 3) ≤ T ∨
      ∃ w : M, G.dist v w.1 + Kcap ≤ G.dist v u.1) :
    Real.exp (-β * ((2 * r + 3 : ℕ) : ℝ)) -
        (M.card : ℝ) * Real.exp (-β * (Kcap : ℝ)) ≤
      ((geomShiftTruncPMF M β T).toOuterMeasure
        {g | HasClusterGap G M (fun w ↦ (g w).1) v r}).toReal := by
  classical
  let q : ℝ := Real.exp (-β)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let eqv := Fintype.equivFin M
  let P := geomShiftTruncPMF M β T
  let S_small : Set (M → Fin (T + 1)) := {g | ∀ w : M, (g w).1 < Kcap}
  let A (u : M) : Set (M → Fin (T + 1)) :=
    {g | ∀ w : M, w ≠ u →
      ((g w).1 : ℤ) - (G.dist v w.1 : ℤ) < ((g u).1 : ℤ) - (G.dist v u.1 : ℤ) ∨
      (((g w).1 : ℤ) - (G.dist v w.1 : ℤ) = ((g u).1 : ℤ) - (G.dist v u.1 : ℤ) ∧
        eqv u < eqv w)}
  let B (u : M) : Set (M → Fin (T + 1)) :=
    {g | ∀ w : M, w ≠ u →
      ((g w).1 : ℤ) - (G.dist v w.1 : ℤ) + (2 * (r : ℤ) + 2) <
        ((g u).1 : ℤ) - (G.dist v u.1 : ℤ)}
  have hB_disj : (Set.univ : Set M).PairwiseDisjoint B := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro g h1 h2
    have a1 := h1 u₂ hne.symm
    have a2 := h2 u₁ hne
    omega
  have hB_sub : (⋃ u ∈ (Finset.univ : Finset M), B u) ⊆
      {g | HasClusterGap G M (fun w ↦ (g w).1) v r} := by
    intro g hg
    simp only [Set.mem_iUnion₂, Finset.mem_univ, B, Set.mem_ofPred_eq] at hg
    rcases hg with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  have hA_cov : ∀ g : M → Fin (T + 1), ∃ u : M, g ∈ A u := by
    intro g
    have : Nonempty M := hM.to_subtype
    obtain ⟨u_max, _, hmax⟩ := (Finset.univ : Finset M).exists_max_image
      (fun w ↦ ((g w).1 : ℤ) - (G.dist v w.1 : ℤ)) Finset.univ_nonempty
    let maxVal : ℤ := ((g u_max).1 : ℤ) - (G.dist v u_max.1 : ℤ)
    let winners := (Finset.univ : Finset M).filter
      (fun w ↦ ((g w).1 : ℤ) - (G.dist v w.1 : ℤ) = maxVal)
    have hwin_ne : winners.Nonempty := ⟨u_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨u, huW, humin⟩ := winners.exists_min_image (fun w ↦ (eqv w).1) hwin_ne
    have hu_eq : ((g u).1 : ℤ) - (G.dist v u.1 : ℤ) = maxVal := (Finset.mem_filter.mp huW).2
    refine ⟨u, fun w hwu ↦ ?_⟩
    have hle : ((g w).1 : ℤ) - (G.dist v w.1 : ℤ) ≤ maxVal := hmax w (Finset.mem_univ w)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (by linarith)
    · right
      refine ⟨by linarith, ?_⟩
      have hwW : w ∈ winners := Finset.mem_filter.mpr ⟨Finset.mem_univ w, heq⟩
      have hle_eqv : (eqv u).1 ≤ (eqv w).1 := humin w hwW
      have hne_eqv : eqv u ≠ eqv w := fun h ↦ hwu (eqv.injective h).symm
      exact lt_of_le_of_ne (Fin.le_def.mpr hle_eqv) hne_eqv
  have hAB : ∀ u : M,
      q ^ (2 * r + 3) * (P.toOuterMeasure (A u ∩ S_small)).toReal ≤
        (P.toOuterMeasure (B u)).toReal := by
    intro u
    rcases hbound u with hu_near | ⟨w_beat, hw_beat⟩
    · rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
        Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      change q ^ (2 * r + 3) *
          (∑ g : M → Fin (T + 1),
            (Cslib.Probability.PMF.pi (fun _ : M ↦ geomTruncPMF β T) g).toReal *
            if g ∈ A u ∩ S_small then (1 : ℝ) else 0) ≤
        ∑ g : M → Fin (T + 1),
          (Cslib.Probability.PMF.pi (fun _ : M ↦ geomTruncPMF β T) g).toReal *
          if g ∈ B u then (1 : ℝ) else 0
      rw [pi_split_coord_sum (fun _ : M ↦ geomTruncPMF β T) u,
        pi_split_coord_sum (fun _ : M ↦ geomTruncPMF β T) u, Finset.mul_sum]
      refine Finset.sum_le_sum fun rvec _ ↦ ?_
      rw [← mul_assoc, mul_comm (q ^ (2 * r + 3)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hsmall : ∀ w : {w : M // w ≠ u}, (rvec w).1 < Kcap
      · let t0 : ℕ := (Finset.univ : Finset {w : M // w ≠ u}).sup fun w ↦
          (rvec w).1 + G.dist v u.1 + (if eqv w.1 < eqv u then 1 else 0) - G.dist v w.1.1
        have ht0_le : t0 + (2 * r + 3) ≤ T := by
          have ht0_bnd : t0 ≤ Kcap + G.dist v u.1 + 1 := Finset.sup_le fun w _ ↦ by
            have hw := hsmall w
            split_ifs <;> omega
          omega
        have hA_sub :
            (∑ x : Fin (T + 1), (geomTruncPMF β T x).toReal *
              if (fun w ↦ if h : w = u then x else rvec ⟨w, h⟩) ∈ A u ∩ S_small then
                (1 : ℝ) else 0) ≤
            ((geomTruncPMF β T).toOuterMeasure {x : Fin (T + 1) | t0 ≤ x.1}).toReal := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hmem : (fun w ↦ if h : w = u then x else rvec ⟨w, h⟩) ∈ A u ∩ S_small
          · have hx_ge : t0 ≤ x.1 := Finset.sup_le fun w _ ↦ by
              have hw := hmem.1 w.1 w.2
              simp only [w.2, ↓reduceDIte, Subtype.eta] at hw
              rcases hw with hlt | ⟨heq, hord⟩
              · split_ifs <;> omega
              · have hnot : ¬ (eqv w.1 < eqv u) := not_lt.mpr (le_of_lt hord)
                simp only [hnot, ↓reduceIte]; omega
            rw [ite_eq_left hmem, ite_eq_left (show x ∈ {x : Fin (T + 1) | t0 ≤ x.1} from hx_ge)]
          · rw [ite_eq_right fun h ↦ hmem h]; split_ifs <;> norm_num
        have hB_ge :
            ((geomTruncPMF β T).toOuterMeasure {x : Fin (T + 1) | t0 + (2 * r + 3) ≤ x.1}).toReal ≤
            (∑ x : Fin (T + 1), (geomTruncPMF β T x).toReal *
              if (fun w ↦ if h : w = u then x else rvec ⟨w, h⟩) ∈ B u then (1 : ℝ) else 0) := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hge : x ∈ {x : Fin (T + 1) | t0 + (2 * r + 3) ≤ x.1}
          · have hBmem : (fun w ↦ if h : w = u then x else rvec ⟨w, h⟩) ∈ B u := by
              intro w hwu
              simp only [hwu, ↓reduceDIte]
              have hle_t0 : (rvec ⟨w, hwu⟩).1 + G.dist v u.1 +
                  (if eqv w < eqv u then 1 else 0) - G.dist v w.1 ≤ t0 :=
                Finset.le_sup (f := fun w' : {w : M // w ≠ u} ↦
                  (rvec w').1 + G.dist v u.1 + (if eqv w'.1 < eqv u then 1 else 0) -
                    G.dist v w'.1.1) (Finset.mem_univ (⟨w, hwu⟩ : {w : M // w ≠ u}))
              have hxge : t0 + (2 * r + 3) ≤ x.1 := hge
              omega
            rw [ite_eq_left hge, ite_eq_left hBmem]
          · rw [ite_eq_right fun h ↦ hge h]; split_ifs <;> norm_num
        have hsurv1 := geomTruncPMF_ge_toReal hβ T t0 (by omega)
        have hsurv2 := geomTruncPMF_ge_toReal hβ T (t0 + (2 * r + 3)) ht0_le
        have hpow_eq : q ^ (2 * r + 3) * q ^ t0 = q ^ (t0 + (2 * r + 3)) := by
          rw [← pow_add, add_comm]
        calc q ^ (2 * r + 3) * _
            ≤ q ^ (2 * r + 3) * q ^ t0 :=
              mul_le_mul_of_nonneg_left (hA_sub.trans (le_of_eq hsurv1))
                (pow_nonneg (le_of_lt hq0) _)
          _ = q ^ (t0 + (2 * r + 3)) := hpow_eq
          _ = ((geomTruncPMF β T).toOuterMeasure
                {x : Fin (T + 1) | t0 + (2 * r + 3) ≤ x.1}).toReal :=
              hsurv2.symm
          _ ≤ _ := hB_ge
      · have hzero :
            (∑ x : Fin (T + 1), (geomTruncPMF β T x).toReal *
              if (fun w ↦ if h : w = u then x else rvec ⟨w, h⟩) ∈ A u ∩ S_small then
                (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hnm : (fun w ↦ if h : w = u then x else rvec ⟨w, h⟩) ∉ A u ∩ S_small := fun h ↦
            hsmall fun w ↦ by simpa [w.2] using h.2 w.1
          rw [ite_eq_right fun h ↦ hnm h, mul_zero]
        rw [hzero, mul_zero]
        exact Finset.sum_nonneg fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    · have hemp : A u ∩ S_small = ∅ := by
        ext g
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hAu hSm
        have hgu : (g u).1 < Kcap := hSm u
        have hne : w_beat ≠ u := by intro hEq; subst hEq; omega
        rcases hAu w_beat hne with hlt | ⟨heq, _⟩ <;> omega
      rw [hemp]
      simp [ENNReal.toReal_nonneg]
  have hsmall_ge : 1 - (M.card : ℝ) * q ^ Kcap ≤ (P.toOuterMeasure S_small).toReal := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P S_small
    have hcompl_sub : S_smallᶜ ⊆
        ⋃ w ∈ (Finset.univ : Finset M), {g : M → Fin (T + 1) | Kcap ≤ (g w).1} := by
      intro g hg
      simp only [Set.mem_compl_iff, S_small, Set.mem_ofPred_eq, not_forall] at hg
      rcases hg with ⟨w, hw⟩
      simp only [Set.mem_iUnion₂, Finset.mem_univ, Set.mem_ofPred_eq]
      exact ⟨w, trivial, by omega⟩
    have hmono : (P.toOuterMeasure S_smallᶜ).toReal ≤
        (P.toOuterMeasure (⋃ w ∈ (Finset.univ : Finset M),
          {g : M → Fin (T + 1) | Kcap ≤ (g w).1})).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hcompl_sub)
    have hunion := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P Finset.univ
      (fun w : M ↦ {g : M → Fin (T + 1) | Kcap ≤ (g w).1})
    have hmarg : ∀ w : M,
        (P.toOuterMeasure {g : M → Fin (T + 1) | Kcap ≤ (g w).1}).toReal = q ^ Kcap := fun w ↦ by
      have hm : P.map (fun g ↦ g w) = geomTruncPMF β T :=
        Cslib.Probability.PMF.pi_map_eval _ w
      have hEq : P.toOuterMeasure {g : M → Fin (T + 1) | Kcap ≤ (g w).1} =
          (geomTruncPMF β T).toOuterMeasure {k : Fin (T + 1) | Kcap ≤ k.1} := by
        rw [← hm, PMF.toOuterMeasure_map_apply]; rfl
      rw [hEq]
      exact geomTruncPMF_ge_toReal hβ T Kcap hKcap
    have hsum_le : (P.toOuterMeasure S_smallᶜ).toReal ≤ (M.card : ℝ) * q ^ Kcap := by
      calc (P.toOuterMeasure S_smallᶜ).toReal
          ≤ ∑ w : M, (P.toOuterMeasure {g | Kcap ≤ (g w).1}).toReal := hmono.trans hunion
        _ = ∑ _w : M, q ^ Kcap := Finset.sum_congr rfl fun w _ ↦ hmarg w
        _ = (M.card : ℝ) * q ^ Kcap := by simp [nsmul_eq_mul]
    linarith
  have hcov_S : S_small ⊆ ⋃ u ∈ (Finset.univ : Finset M), (A u ∩ S_small) := by
    intro g hg
    rcases hA_cov g with ⟨u, hu⟩
    simp only [Set.mem_iUnion₂, Finset.mem_univ]
    exact ⟨u, trivial, hu, hg⟩
  have hS_le_sum : (P.toOuterMeasure S_small).toReal ≤
      ∑ u : M, (P.toOuterMeasure (A u ∩ S_small)).toReal := by
    have h1 : (P.toOuterMeasure S_small).toReal ≤
        (P.toOuterMeasure (⋃ u ∈ (Finset.univ : Finset M), (A u ∩ S_small))).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hcov_S)
    exact h1.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P Finset.univ _)
  have hsumB_le : (∑ u : M, (P.toOuterMeasure (B u)).toReal) ≤
      (P.toOuterMeasure {g | HasClusterGap G M (fun w ↦ (g w).1) v r}).toReal := by
    have hdisj_eq : P.toOuterMeasure (⋃ u ∈ (Finset.univ : Finset M), B u) =
        ∑ u : M, P.toOuterMeasure (B u) :=
      Cslib.Probability.PMF.toOuterMeasure_biUnion_finset P Finset.univ (by
        intro u₁ _ u₂ _ hne; exact hB_disj (Set.mem_univ u₁) (Set.mem_univ u₂) hne)
    have htoReal : (∑ u : M, (P.toOuterMeasure (B u)).toReal) =
        (P.toOuterMeasure (⋃ u ∈ (Finset.univ : Finset M), B u)).toReal := by
      rw [hdisj_eq, ENNReal.toReal_sum fun u _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _]
    rw [htoReal]
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hB_sub)
  have hqpow_le1 : q ^ (2 * r + 3) ≤ 1 := pow_le_one₀ (le_of_lt hq0) hq1
  have hpow1 : q ^ (2 * r + 3) = Real.exp (-β * ((2 * r + 3 : ℕ) : ℝ)) := by
    dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hpow2 : q ^ Kcap = Real.exp (-β * (Kcap : ℝ)) := by
    dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hchain : q ^ (2 * r + 3) * (1 - (M.card : ℝ) * q ^ Kcap) ≤
      (P.toOuterMeasure {g | HasClusterGap G M (fun w ↦ (g w).1) v r}).toReal := by
    calc q ^ (2 * r + 3) * (1 - (M.card : ℝ) * q ^ Kcap)
        ≤ q ^ (2 * r + 3) * (P.toOuterMeasure S_small).toReal :=
          mul_le_mul_of_nonneg_left hsmall_ge (pow_nonneg (le_of_lt hq0) _)
      _ ≤ q ^ (2 * r + 3) * ∑ u : M, (P.toOuterMeasure (A u ∩ S_small)).toReal :=
          mul_le_mul_of_nonneg_left hS_le_sum (pow_nonneg (le_of_lt hq0) _)
      _ = ∑ u : M, q ^ (2 * r + 3) * (P.toOuterMeasure (A u ∩ S_small)).toReal := Finset.mul_sum ..
      _ ≤ ∑ u : M, (P.toOuterMeasure (B u)).toReal := Finset.sum_le_sum fun u _ ↦ hAB u
      _ ≤ (P.toOuterMeasure {g | HasClusterGap G M (fun w ↦ (g w).1) v r}).toReal := hsumB_le
  have hnn_err : 0 ≤ (M.card : ℝ) * q ^ Kcap :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hq0) _)
  rw [← hpow1, ← hpow2]
  nlinarith

/-- **Memoryless Margin-Gap Probability Lower Bound**: under independent truncated geometric
shifts `geomShiftTruncPMF M β T` (`β > 0`, `M` nonempty, `G.diam + 2 * r + 4 ≤ T`),
`ℙ(HasClusterGap G M g v r) ≥
  exp (-β * (2 * r + 3)) - |M| * exp (-β * (T - G.diam - 2 * r - 4))`. -/
theorem geomShiftTrunc_hasGap_prob_ge {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {M : Finset V} (hM : M.Nonempty) {β : ℝ} (hβ : 0 < β)
    (T r : ℕ) (hT : G.diam + 2 * r + 4 ≤ T) (v : V) :
    Real.exp (-β * ((2 * r + 3 : ℕ) : ℝ)) -
        (M.card : ℝ) * Real.exp (-β * ((T - G.diam - 2 * r - 4 : ℕ) : ℝ)) ≤
      ((geomShiftTruncPMF M β T).toOuterMeasure
        {g | HasClusterGap G M (fun w ↦ (g w).1) v r}).toReal :=
  geomShiftTrunc_hasGap_prob_ge_aux hM hβ T r (T - G.diam - 2 * r - 4) (by omega) v fun u ↦
    Or.inl (by have := dist_le_diam_of_connected hconn v u.1; omega)

/-- Helper: every vertex `v` lies within graph distance `1` of some element of any maximal
independent set `M`. -/
theorem exists_mem_mis_dist_le_one {V : Type*} {G : SimpleGraph V} {M : Finset V}
    (hM : Maximal G.IsIndepSet (M : Set V)) (v : V) :
    ∃ u : M, G.dist v u.1 ≤ 1 := by
  by_cases hv : v ∈ M
  · exact ⟨⟨v, hv⟩, by simp⟩
  · have hnot : ¬ G.IsIndepSet (insert v (M : Set V)) := fun hind ↦
      hv (hM.2 hind (Set.subset_insert v _) (Set.mem_insert v _))
    have hex : ∃ u ∈ M, G.Adj v u := by
      by_contra hno; push Not at hno; apply hnot
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hxM <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyM
      · exact (hxy rfl).elim
      · exact hno y hyM
      · exact fun hadj ↦ hno x hxM hadj.symm
      · exact hM.1 hxM hyM hxy
    rcases hex with ⟨u, huM, hvu⟩
    exact ⟨⟨u, huM⟩, by rw [G.dist_eq_one_iff_adj.mpr hvu]⟩

/-- **Diameter-Independent MIS Margin-Gap Probability Lower Bound**: when `M` is a maximal
independent set, truncation horizon `T ≥ 2 * r + 6` suffices (independent of `G.diam`), yielding
`ℙ(HasClusterGap G M g v r) ≥
  exp (-β * (2 * r + 3)) - |M| * exp (-β * ((T - (2 * r + 6)) / 2))`. -/
theorem geomShiftTrunc_hasGap_prob_ge_of_mis {V : Type*} {G : SimpleGraph V}
    {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V)) {β : ℝ} (hβ : 0 < β)
    (T r : ℕ) (hT : 2 * r + 6 ≤ T) (v : V) :
    Real.exp (-β * ((2 * r + 3 : ℕ) : ℝ)) -
        (M.card : ℝ) * Real.exp (-β * (((T - (2 * r + 6)) / 2 : ℕ) : ℝ)) ≤
      ((geomShiftTruncPMF M β T).toOuterMeasure
        {g | HasClusterGap G M (fun w ↦ (g w).1) v r}).toReal := by
  have : Nonempty V := ⟨v⟩
  rcases exists_mem_mis_dist_le_one hM v with ⟨u₀, hu₀⟩
  let Kcap : ℕ := (T - (2 * r + 6)) / 2
  refine geomShiftTrunc_hasGap_prob_ge_aux (nonempty_of_maximal_isIndepSet hM)
    hβ T r Kcap (by dsimp [Kcap]; omega) v fun u ↦ ?_
  by_cases hnear : G.dist v u.1 ≤ Kcap + 1
  · left; dsimp [Kcap] at hnear ⊢; omega
  · right; exact ⟨u₀, by omega⟩

end DiscreteGeomPartitionAndClosure

end Papers.arxiv_2303_16832
