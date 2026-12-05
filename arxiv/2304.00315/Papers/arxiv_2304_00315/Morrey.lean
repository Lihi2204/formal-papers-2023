module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton P Bueno, Aldo H S Medeiros, "On
   the limiting problems for two eigenvalue systems and variations", arXiv:2304.00315,
   https://arxiv.org/abs/2304.00315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00315.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Fractional Morrey Inequality, Compactness, and Lower Semicontinuity

Core fractional Sobolev–Hölder analysis for H. Bueno and A. H. S. Medeiros, *On the limiting
problems for two eigenvalue systems and variations* (`arXiv:2304.00315`), proved under standard
Lean axioms.

## Main results

- Basic algebraic properties of `gagliardo` and `gagliardoReal` (`gagliardo_pow_eq_lintegral`,
  `gagliardo_abs_le`, `gagliardo_smul`, `gagliardo_add_le`, `memW0sp_of_isC01_subset`,
  `exists_pos_memW0sp_at`).
- Fractional Morrey inequality with explicit dyadic-ball constant and uniform bound for large `p`
  (`morreyConst`, `morrey_inequality`, `morrey_inequality_uniform`).
- Arzelà–Ascoli uniform subsequence extraction and lower semicontinuity
  (`exists_uniform_subseq_of_gagliardo_bdd`, `gagliardo_le_liminf_of_tendsto`,
  `holderSeminorm_le_liminf_gagliardo`).
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ} {Ω : Set (Rn N)}

/-! ### Shared Private Helpers -/

private theorem volume_ball_rn (x : Rn N) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ N) * volume (ball (0 : Rn N) 1) := by
  simpa [finrank_euclideanSpace_fin] using
    Measure.addHaar_ball_of_pos (volume : Measure (Rn N)) x hr

private theorem volume_real_ball_one_pos : 0 < volume.real (ball (0 : Rn N) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

private theorem volume_real_ball_rn (x : Rn N) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ N * volume.real (ball (0 : Rn N) 1) := by
  rw [measureReal_def, volume_ball_rn x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le N), measureReal_def]

private theorem volume_real_ball_pos (x : Rn N) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) := by
  rw [volume_real_ball_rn x hr]; exact mul_pos (pow_pos hr N) volume_real_ball_one_pos

private theorem tendsto_const_mul_rpow_one_div {α : Type*} {l : Filter α} {p : α → ℝ}
    (hp : Tendsto p l atTop) {c A : ℝ} (hA : 0 < A) :
    Tendsto (fun n ↦ c * A ^ ((1 : ℝ) / p n)) l (𝓝 c) := by
  have h2 : Tendsto (fun n ↦ A ^ ((1 : ℝ) / p n)) l (𝓝 (A ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hA.ne').tendsto.comp (tendsto_const_nhds.div_atTop hp)
  simpa only [Real.rpow_zero, mul_one] using h2.const_mul c

private theorem compl_nonempty_of_isBounded [NeZero N] (hΩb : Bornology.IsBounded Ω) :
    Ωᶜ.Nonempty := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : Rn N)
  refine ⟨(max R 0 + 1) • EuclideanSpace.single ⟨0, hNpos⟩ 1, fun hmem ↦ ?_⟩
  have h1 := mem_closedBall.mp (hR hmem)
  simp [norm_smul, abs_of_pos (by positivity : 0 < max R 0 + 1)] at h1
  linarith [le_max_left R 0]

private theorem holderWith_of_abs_le {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ) {u : Rn N → ℝ}
    (h : ∀ x y : Rn N, |u x - u y| ≤ C * ‖x - y‖ ^ σ) :
    HolderWith C.toNNReal σ.toNNReal u := fun x y ↦ by
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (NNReal.coe_nonneg _), Real.coe_toNNReal σ hσ,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h x y)

private theorem holderSeminorm_bound {σ : ℝ} (hσ : 0 ≤ σ) {u : Rn N → ℝ}
    (hu : MemHolder σ.toNNReal u) (x y : Rn N) :
    |u x - u y| ≤ holderSeminorm σ u * ‖x - y‖ ^ σ := by
  have h := hu.holderWith x y
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (NNReal.coe_nonneg _),
    Real.coe_toNNReal σ hσ, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at h
  rw [holderSeminorm_apply]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _)
    (Real.rpow_nonneg (norm_nonneg _) _))).mp h

private theorem ball_prod_dist_bounds {x₀ y₀ : Rn N} {δ : ℝ} (hδ : δ ≤ ‖x₀ - y₀‖ / 4)
    {x y : Rn N} (hx : x ∈ ball x₀ δ) (hy : y ∈ ball y₀ δ) :
    ‖x₀ - y₀‖ / 2 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ ‖x₀ - y₀‖ + 2 * δ := by
  rw [mem_ball, dist_eq_norm] at hx hy
  constructor
  · have h1 : ‖x₀ - y₀‖ ≤ ‖x₀ - x‖ + ‖x - y‖ + ‖y - y₀‖ := by
      calc ‖x₀ - y₀‖ = ‖(x₀ - x) + (x - y) + (y - y₀)‖ := by abel_nf
        _ ≤ ‖(x₀ - x) + (x - y)‖ + ‖y - y₀‖ := norm_add_le _ _
        _ ≤ ‖x₀ - x‖ + ‖x - y‖ + ‖y - y₀‖ := add_le_add_left (norm_add_le _ _) _
    rw [norm_sub_rev x₀ x] at h1; linarith
  · calc ‖x - y‖ = ‖(x - x₀) + (x₀ - y₀) - (y - y₀)‖ := by abel_nf
      _ ≤ ‖(x - x₀) + (x₀ - y₀)‖ + ‖y - y₀‖ := norm_sub_le _ _
      _ ≤ ‖x - x₀‖ + ‖x₀ - y₀‖ + ‖y - y₀‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ ‖x₀ - y₀‖ + 2 * δ := by linarith

private theorem setLIntegral_shift (x : Rn N) (S : Set (Rn N)) (hS : MeasurableSet S)
    (f : Rn N → ℝ≥0∞) :
    ∫⁻ y in (fun y ↦ y - x) ⁻¹' S, f (y - x) = ∫⁻ h in S, f h := by
  have hpre : MeasurableSet ((fun y : Rn N ↦ y - x) ⁻¹' S) :=
    hS.preimage (measurable_id.sub_const x)
  rw [← lintegral_indicator hpre, ← lintegral_indicator hS, ← lintegral_add_right_eq_self _ x]
  exact lintegral_congr fun h ↦ by by_cases hh : h ∈ S <;> simp [hh]

private theorem exists_dyadic_gt (t : ℝ) : ∃ k : ℕ, t < (2 : ℝ) ^ (k + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt t
  have hpow : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le.trans' (Nat.le_succ k)
  exact ⟨k, hk.trans_le hpow⟩

private theorem tsum_ofReal_geom {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) :
    ∑' k : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ (-α)) ^ k) * volume (ball (0 : Rn N) 1) =
      ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-α))) * volume (ball (0 : Rn N) 1) := by
  have hlt1 : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hge0 : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg zero_le_two _
  simp_rw [ENNReal.ofReal_mul hC, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hge0 k)
    (summable_geometric_of_lt_one hge0 hlt1), tsum_geometric_of_lt_one hge0 hlt1,
    ← ENNReal.ofReal_mul hC, div_eq_mul_inv]

private theorem lintegral_outer_radial_le {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) :
    ∫⁻ h in (ball (0 : Rn N) ρ)ᶜ, ‖h‖ₑ ^ (-((N : ℝ) + α)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ N / (1 - (2 : ℝ) ^ (-α)) * ρ ^ (-α)) *
        volume (ball (0 : Rn N) 1) := by
  let A : ℕ → Set (Rn N) := fun k ↦ {h | (2 : ℝ) ^ k * ρ ≤ ‖h‖ ∧ ‖h‖ < (2 : ℝ) ^ (k + 1) * ρ}
  have hcov : (ball (0 : Rn N) ρ)ᶜ ⊆ ⋃ k : ℕ, A k := fun h hh ↦ by
    simp only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hh
    have h2 := exists_dyadic_gt (‖h‖ / ρ)
    have hk_ge : (2 : ℝ) ^ Nat.find h2 ≤ ‖h‖ / ρ := by
      rcases Nat.eq_zero_or_pos (Nat.find h2) with h0 | hpos
      · rw [h0]; simpa using (one_le_div hρ).mpr hh
      · have hlt := Nat.find_min h2 (Nat.pred_lt hpos.ne')
        rw [Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos] at hlt; exact not_lt.mp hlt
    exact mem_iUnion.mpr ⟨Nat.find h2, (le_div_iff₀ hρ).mp hk_ge,
      (div_lt_iff₀ hρ).mp (Nat.find_spec h2)⟩
  have hstep : ∀ k : ℕ, ∫⁻ h in A k, ‖h‖ₑ ^ (-((N : ℝ) + α)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ N * ρ ^ (-α) * ((2 : ℝ) ^ (-α)) ^ k) *
        volume (ball (0 : Rn N) 1) := fun k ↦ by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k * ρ := by positivity
    have hmeasA : MeasurableSet (A k) :=
      (measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_lt continuous_norm.measurable measurable_const)
    have halg : ((2 : ℝ) ^ k * ρ) ^ (-((N : ℝ) + α)) * ((2 : ℝ) ^ (k + 1) * ρ) ^ N =
        (2 : ℝ) ^ N * ρ ^ (-α) * ((2 : ℝ) ^ (-α)) ^ k := by
      rw [Real.mul_rpow (by positivity) hρ.le, mul_pow, pow_succ, mul_pow,
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ρ N, ← Real.rpow_natCast ((2 : ℝ) ^ (k : ℝ)) N,
        ← Real.rpow_mul zero_le_two]
      have h2sum : (2 : ℝ) ^ ((k : ℝ) * -((N : ℝ) + α)) * (2 : ℝ) ^ ((k : ℝ) * (N : ℝ)) =
          (2 : ℝ) ^ (-α * (k : ℝ)) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring
      have hρsum : ρ ^ (-((N : ℝ) + α)) * ρ ^ (N : ℝ) = ρ ^ (-α) := by
        rw [← Real.rpow_add hρ]; congr 1; ring
      linear_combination (2 : ℝ) ^ N * ρ ^ (-α) * h2sum +
        (2 : ℝ) ^ N * ((2 : ℝ) ^ ((k : ℝ) * -((N : ℝ) + α)) * (2 : ℝ) ^ ((k : ℝ) * (N : ℝ))) * hρsum
    calc ∫⁻ h in A k, ‖h‖ₑ ^ (-((N : ℝ) + α))
        ≤ ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-((N : ℝ) + α))) * volume (A k) :=
          (setLIntegral_mono' hmeasA fun h hh ↦ by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (h2k.trans_le hh.1)]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos h2k hh.1
              (by linarith))).trans_eq (setLIntegral_const _ _)
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k * ρ) ^ (-((N : ℝ) + α))) *
            volume (ball (0 : Rn N) ((2 : ℝ) ^ (k + 1) * ρ)) := by
          gcongr; exact fun h hh ↦ by simpa [mem_ball, dist_zero_right] using hh.2
      _ = _ := by
          rw [volume_ball_rn 0 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1) * ρ),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), halg]
  calc ∫⁻ h in (ball (0 : Rn N) ρ)ᶜ, ‖h‖ₑ ^ (-((N : ℝ) + α))
      ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ N * ρ ^ (-α) * ((2 : ℝ) ^ (-α)) ^ k) *
          volume (ball (0 : Rn N) 1) :=
        ((lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)).trans (tsum_le_tsum hstep)
    _ = _ := by rw [tsum_ofReal_geom (by positivity) hα]; congr 2; ring

/-- Radial exterior tail bound for `‖y - x‖ ^ (-(N + α))` outside `ball x ρ`. -/
theorem lintegral_outer_shift {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (x : Rn N) :
    ∫⁻ y in (ball x ρ)ᶜ, ‖y - x‖ₑ ^ (-((N : ℝ) + α)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ N / (1 - (2 : ℝ) ^ (-α)) * ρ ^ (-α)) *
        volume (ball (0 : Rn N) 1) := by
  rw [show (ball x ρ)ᶜ = (fun y ↦ y - x) ⁻¹' (ball (0 : Rn N) ρ)ᶜ by
    ext y; simp [mem_ball, dist_eq_norm]]
  rw [setLIntegral_shift x (ball (0 : Rn N) ρ)ᶜ measurableSet_ball.compl
    (fun h ↦ ‖h‖ₑ ^ (-((N : ℝ) + α)))]
  exact lintegral_outer_radial_le hα hρ

private theorem lintegral_inner_radial_lt_top [NeZero N] {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) :
    ∫⁻ h in ball (0 : Rn N) ρ, ‖h‖ₑ ^ α / ‖h‖ₑ ^ (N : ℝ) < ⊤ := by
  let A : ℕ → Set (Rn N) := fun k ↦
    {h | ((2 : ℝ) ^ (k + 1))⁻¹ * ρ ≤ ‖h‖ ∧ ‖h‖ < ((2 : ℝ) ^ k)⁻¹ * ρ}
  have hzero : volume ({(0 : Rn N)} : Set (Rn N)) = 0 := by
    have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have : Nontrivial (Rn N) := ⟨⟨0, EuclideanSpace.single ⟨0, hpos⟩ 1, fun h ↦ by
      have h0 := congrArg (fun v : Rn N ↦ v.ofLp ⟨0, hpos⟩) h; simp at h0⟩⟩
    exact measure_singleton (0 : Rn N)
  have hcov : ball (0 : Rn N) ρ \ {(0 : Rn N)} ⊆ ⋃ k : ℕ, A k := fun h ⟨hh, hne⟩ ↦ by
    simp only [mem_ball, dist_zero_right] at hh
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr (mem_singleton_iff.not.mp hne)
    have h2 : ∃ k : ℕ, ρ / ‖h‖ ≤ (2 : ℝ) ^ (k + 1) := by
      obtain ⟨k, hk⟩ := exists_dyadic_gt (ρ / ‖h‖); exact ⟨k, hk.le⟩
    have hk_gt : (2 : ℝ) ^ Nat.find h2 < ρ / ‖h‖ := by
      rcases Nat.eq_zero_or_pos (Nat.find h2) with h0 | hpos'
      · rw [h0]; simpa using (one_lt_div hpos).mpr hh
      · have hlt := Nat.find_min h2 (Nat.pred_lt hpos'.ne')
        rw [Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos'] at hlt; exact not_le.mp hlt
    exact mem_iUnion.mpr ⟨Nat.find h2, (inv_mul_le_iff₀ (by positivity)).mpr
        (by linarith [(div_le_iff₀ hpos).mp (Nat.find_spec h2)]),
      (lt_inv_mul_iff₀ (by positivity)).mpr (by linarith [(lt_div_iff₀ hpos).mp hk_gt])⟩
  have hstep : ∀ k : ℕ, ∫⁻ h in A k, ‖h‖ₑ ^ α / ‖h‖ₑ ^ (N : ℝ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ N * ρ ^ α * ((2 : ℝ) ^ (-α)) ^ k) *
        volume (ball (0 : Rn N) 1) := fun k ↦ by
    have hrk : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ * ρ := by positivity
    have hrk1 : (0 : ℝ) < ((2 : ℝ) ^ (k + 1))⁻¹ * ρ := by positivity
    have hmeasA : MeasurableSet (A k) :=
      (measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_lt continuous_norm.measurable measurable_const)
    have halg : (((2 : ℝ) ^ k)⁻¹ * ρ) ^ α / (((2 : ℝ) ^ (k + 1))⁻¹ * ρ) ^ (N : ℝ) *
        (((2 : ℝ) ^ k)⁻¹ * ρ) ^ N = (2 : ℝ) ^ N * ρ ^ α * ((2 : ℝ) ^ (-α)) ^ k := by
      have hnum : (((2 : ℝ) ^ k)⁻¹ * ρ) ^ α = ((2 : ℝ) ^ (-α)) ^ k * ρ ^ α := by
        rw [Real.mul_rpow (by positivity) hρ.le, Real.inv_rpow (by positivity),
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k, ← Real.rpow_mul zero_le_two]
        congr 2; ring
      have hden : (((2 : ℝ) ^ k)⁻¹ * ρ) ^ N / (((2 : ℝ) ^ (k + 1))⁻¹ * ρ) ^ (N : ℝ) =
          (2 : ℝ) ^ N := by
        rw [Real.rpow_natCast, ← div_pow]; congr 1
        rw [mul_div_mul_right _ _ hρ.ne', inv_div_inv, pow_succ,
          mul_div_cancel_left₀ _ (by positivity)]
      calc (((2 : ℝ) ^ k)⁻¹ * ρ) ^ α / (((2 : ℝ) ^ (k + 1))⁻¹ * ρ) ^ (N : ℝ) *
            (((2 : ℝ) ^ k)⁻¹ * ρ) ^ N
          = (((2 : ℝ) ^ k)⁻¹ * ρ) ^ N / (((2 : ℝ) ^ (k + 1))⁻¹ * ρ) ^ (N : ℝ) *
              (((2 : ℝ) ^ k)⁻¹ * ρ) ^ α := by ring
        _ = (2 : ℝ) ^ N * ρ ^ α * ((2 : ℝ) ^ (-α)) ^ k := by rw [hden, hnum]; ring
    calc ∫⁻ h in A k, ‖h‖ₑ ^ α / ‖h‖ₑ ^ (N : ℝ)
        ≤ ENNReal.ofReal ((((2 : ℝ) ^ k)⁻¹ * ρ) ^ α / (((2 : ℝ) ^ (k + 1))⁻¹ * ρ) ^ (N : ℝ)) *
            volume (A k) := (setLIntegral_mono' hmeasA fun h hh ↦ by
              have hpos : 0 < ‖h‖ := hrk1.trans_le hh.1
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos,
                ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos _)]
              exact ENNReal.ofReal_le_ofReal (div_le_div₀ (by positivity)
                (Real.rpow_le_rpow hpos.le hh.2.le hα.le) (by positivity)
                (Real.rpow_le_rpow hrk1.le hh.1 (Nat.cast_nonneg N)))).trans_eq
            (setLIntegral_const _ _)
      _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ k)⁻¹ * ρ) ^ α / (((2 : ℝ) ^ (k + 1))⁻¹ * ρ) ^ (N : ℝ)) *
            volume (ball (0 : Rn N) (((2 : ℝ) ^ k)⁻¹ * ρ)) := by
          gcongr; exact fun h hh ↦ by simpa [mem_ball, dist_zero_right] using hh.2
      _ = _ := by
          rw [volume_ball_rn 0 hrk, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), halg]
  calc ∫⁻ h in ball (0 : Rn N) ρ, ‖h‖ₑ ^ α / ‖h‖ₑ ^ (N : ℝ)
      = ∫⁻ h in ball (0 : Rn N) ρ \ {(0 : Rn N)}, ‖h‖ₑ ^ α / ‖h‖ₑ ^ (N : ℝ) :=
        (setLIntegral_congr
          (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hzero))).symm
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ N * ρ ^ α * ((2 : ℝ) ^ (-α)) ^ k) *
          volume (ball (0 : Rn N) 1) :=
        ((lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)).trans (tsum_le_tsum hstep)
    _ < ⊤ := by
        rw [tsum_ofReal_geom (by positivity) hα]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-! ### Section 1: Basic Gagliardo Seminorm API -/

/-- The real-valued Gagliardo seminorm is nonnegative. -/
theorem gagliardoReal_nonneg (r p : ℝ) (u : Rn N → ℝ) : 0 ≤ gagliardoReal r p u := by
  rw [gagliardoReal_apply]; exact ENNReal.toReal_nonneg

private theorem gagliardo_enorm_rpow_eq {r p : ℝ} (hp : 0 < p) (u : Rn N → ℝ) (z : Rn N × Rn N) :
    ‖MeasureTheory.gagliardoDiffQuotient N r p u z‖ₑ ^ p =
      ‖u z.1 - u z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p) := by
  rw [MeasureTheory.gagliardoDiffQuotient_apply]
  by_cases h : z.1 = z.2
  · simp [h, ENNReal.zero_rpow_of_pos hp]
  · have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
      ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos _),
      ENNReal.div_rpow_of_nonneg _ _ hp.le, ← Real.eNorm_eq_ofReal_abs]
    congr 1
    rw [← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ hp.ne']

/-- The $p$-th power of `gagliardo r p u` equals the double Lebesgue integral of the
Gagliardo difference quotient. -/
theorem gagliardo_pow_eq_lintegral {r p : ℝ} (hp : 0 < p) (u : Rn N → ℝ) :
    gagliardo r p u ^ p =
      ∫⁻ z : Rn N × Rn N,
        ‖u z.1 - u z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p) ∂(volume.prod volume) := by
  rw [gagliardo_apply, MeasureTheory.gagliardoSeminorm_apply, Measure.restrict_univ,
    eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  exact lintegral_congr (gagliardo_enorm_rpow_eq hp u)

/-- Taking absolute values does not increase the Gagliardo seminorm. -/
theorem gagliardo_abs_le {r p : ℝ} (hp : 0 < p) (u : Rn N → ℝ) :
    gagliardo r p (fun x ↦ |u x|) ≤ gagliardo r p u := by
  rw [gagliardo_apply, gagliardo_apply, MeasureTheory.gagliardoSeminorm_apply,
    MeasureTheory.gagliardoSeminorm_apply, Measure.restrict_univ]
  refine eLpNorm'_mono_ae hp.le (Eventually.of_forall fun z ↦ ?_)
  simp only [MeasureTheory.gagliardoDiffQuotient_apply, Real.norm_eq_abs, abs_div]
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub (u z.1) (u z.2)) (abs_nonneg _)

/-- Real-valued version of `gagliardo_abs_le`. -/
theorem gagliardoReal_abs_le {r p : ℝ} (hp : 0 < p) {u : Rn N → ℝ} (hu : gagliardo r p u ≠ ⊤) :
    gagliardoReal r p (fun x ↦ |u x|) ≤ gagliardoReal r p u := by
  rw [gagliardoReal_apply, gagliardoReal_apply]
  exact ENNReal.toReal_mono hu (gagliardo_abs_le hp u)

/-- Positive homogeneity of the Gagliardo seminorm. -/
theorem gagliardo_smul {r p : ℝ} (hp : 0 < p) (c : ℝ) (u : Rn N → ℝ) :
    gagliardo r p (fun x ↦ c * u x) = ENNReal.ofReal |c| * gagliardo r p u := by
  rw [gagliardo_apply, gagliardo_apply, MeasureTheory.gagliardoSeminorm_apply,
    MeasureTheory.gagliardoSeminorm_apply, Measure.restrict_univ]
  have heq : MeasureTheory.gagliardoDiffQuotient N r p (fun x ↦ c * u x) =
      c • MeasureTheory.gagliardoDiffQuotient N r p u := by
    ext z; simp only [MeasureTheory.gagliardoDiffQuotient_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, eLpNorm'_const_smul c hp, Real.eNorm_eq_ofReal_abs]

/-- Real-valued positive homogeneity of the Gagliardo seminorm. -/
theorem gagliardoReal_smul {r p : ℝ} (hp : 0 < p) (c : ℝ) (u : Rn N → ℝ) :
    gagliardoReal r p (fun x ↦ c * u x) = |c| * gagliardoReal r p u := by
  rw [gagliardoReal_apply, gagliardoReal_apply, gagliardo_smul hp c u, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Subadditivity (Minkowski inequality) for the Gagliardo seminorm when `1 ≤ p`. -/
theorem gagliardo_add_le {r p : ℝ} (hp : 1 ≤ p) {u v : Rn N → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    gagliardo r p (u + v) ≤ gagliardo r p u + gagliardo r p v := by
  rw [gagliardo_apply, gagliardo_apply, gagliardo_apply, MeasureTheory.gagliardoSeminorm_apply,
    MeasureTheory.gagliardoSeminorm_apply, MeasureTheory.gagliardoSeminorm_apply,
    Measure.restrict_univ]
  have heq : MeasureTheory.gagliardoDiffQuotient N r p (u + v) =
      MeasureTheory.gagliardoDiffQuotient N r p u +
        MeasureTheory.gagliardoDiffQuotient N r p v := by
    ext z; simp only [MeasureTheory.gagliardoDiffQuotient_apply, Pi.add_apply]; ring
  have hmeas : ∀ w : Rn N → ℝ, Continuous w →
      AEStronglyMeasurable (MeasureTheory.gagliardoDiffQuotient N r p w) (volume.prod volume) := by
    intro w hw; rw [MeasureTheory.gagliardoDiffQuotient_def]
    exact (((hw.measurable.comp measurable_fst).sub (hw.measurable.comp measurable_snd)).div
      (((measurable_fst.sub measurable_snd).norm).pow_const _)).aestronglyMeasurable
  rw [heq]; exact eLpNorm'_add_le (hmeas u hu) (hmeas v hv) hp

/-- Every $C_0^1(\mathbb{R}^N)$ function supported in a bounded set $\Omega$ belongs to
$W_0^{r,p}(\Omega)$ for $0 < r < 1$ and $1 \le p$. -/
theorem memW0sp_of_isC01_subset (_hΩb : Bornology.IsBounded Ω) {r p : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hp : 1 ≤ p) {u : Rn N → ℝ}
    (hu : IsC01 u) (hsupp : ∀ x, x ∉ Ω → u x = 0) :
    MemW0sp Ω r p u := by
  rw [isC01_iff] at hu
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [memW0sp_iff, memC0_iff]
  refine ⟨⟨hu.1.continuous, hsupp⟩, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hzero : gagliardo r p u ^ p = 0 := by
      rw [gagliardo_pow_eq_lintegral hp0]
      exact (lintegral_congr fun z ↦ by
        rw [Subsingleton.elim z.1 z.2, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp0,
          ENNReal.zero_div]).trans lintegral_zero
    intro htop; rw [htop, ENNReal.top_rpow_of_pos hp0] at hzero; exact ENNReal.top_ne_zero hzero
  · have : NeZero N := ⟨hN.ne'⟩
    have hK_meas : MeasurableSet (tsupport u) := hu.2.isClosed.measurableSet
    obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖fderiv ℝ u x‖ ≤ L := by
      obtain ⟨C, hC⟩ := hu.2.exists_bound_of_continuousOn
        (hu.1.continuous_fderiv one_ne_zero).continuousOn
      refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
      by_cases hx : x ∈ tsupport u
      · exact (hC x hx).trans (le_max_left _ _)
      · have hev : u =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
          Filter.Eventually.mono ((isClosed_tsupport u).isOpen_compl.mem_nhds hx)
            fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right _ _
    have hLip : ∀ x y : Rn N, |u x - u y| ≤ L * ‖x - y‖ := fun x y ↦ by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hu.1.differentiable one_ne_zero z) (fun z _ ↦ hL z)
        convex_univ (mem_univ y) (mem_univ x)
    obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |u x| ≤ B := by
      obtain ⟨C, hC⟩ := hu.2.exists_bound_of_continuousOn hu.1.continuous.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
      by_cases hx : x ∈ tsupport u
      · rw [← Real.norm_eq_abs]; exact (hC x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
    have hpow_lt : gagliardo r p u ^ p < ⊤ := by
      rw [gagliardo_pow_eq_lintegral hp0]
      let f : Rn N × Rn N → ℝ≥0∞ := fun z ↦
        ‖u z.1 - u z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p)
      have hf_meas : Measurable f :=
        ((((hu.1.continuous.measurable.comp measurable_fst).sub
          (hu.1.continuous.measurable.comp measurable_snd)).eNorm).pow_const p).div
          (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
      let C_row : ℝ≥0∞ :=
        ENNReal.ofReal (L ^ p) *
          (∫⁻ h in ball (0 : Rn N) 1, ‖h‖ₑ ^ ((1 - r) * p) / ‖h‖ₑ ^ (N : ℝ)) +
        ENNReal.ofReal ((2 * B) ^ p) *
          (ENNReal.ofReal ((2 : ℝ) ^ N / (1 - (2 : ℝ) ^ (-(r * p))) * (1 : ℝ) ^ (-(r * p))) *
            volume (ball (0 : Rn N) 1))
      have hCrow_lt : C_row < ⊤ := ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lintegral_inner_radial_lt_top (mul_pos (sub_pos.mpr hr1) hp0) one_pos),
         ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)⟩
      have hrow : ∀ x : Rn N, ∫⁻ y : Rn N, f (x, y) ≤ C_row := fun x ↦ by
        rw [← lintegral_add_compl (fun y ↦ f (x, y)) (measurableSet_ball (x := x) (ε := 1))]
        refine add_le_add ?_ ?_
        · have hsub1 : ∫⁻ y in ball x 1, f (x, y) ≤ ∫⁻ y in ball x 1,
              ENNReal.ofReal (L ^ p) * (‖y - x‖ₑ ^ ((1 - r) * p) / ‖y - x‖ₑ ^ (N : ℝ)) :=
            setLIntegral_mono' measurableSet_ball fun y _ ↦ by
              by_cases hyx : x = y
              · simp [f, hyx, ENNReal.zero_rpow_of_pos hp0]
              · have hne0 : ‖y - x‖ₑ ≠ 0 := by simp [sub_eq_zero, Ne.symm hyx]
                have hrp : ‖u x - u y‖ₑ ^ p ≤ ENNReal.ofReal (L ^ p) * ‖y - x‖ₑ ^ p := by
                  rw [← ENNReal.ofReal_rpow_of_nonneg hL0 hp0.le,
                    ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
                  refine ENNReal.rpow_le_rpow ?_ hp0.le
                  rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm, ← ENNReal.ofReal_mul hL0,
                    norm_sub_rev]
                  exact ENNReal.ofReal_le_ofReal (hLip x y)
                have hdiv : ‖y - x‖ₑ ^ p / ‖y - x‖ₑ ^ ((N : ℝ) + r * p) =
                    ‖y - x‖ₑ ^ ((1 - r) * p) / ‖y - x‖ₑ ^ (N : ℝ) := by
                  rw [ENNReal.rpow_add _ _ hne0 eNorm_ne_top, ENNReal.div_eq_inv_mul,
                    ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne0)
                      eNorm_ne_top).ne') (Or.inl (ENNReal.rpow_ne_top_of_nonneg
                      (Nat.cast_nonneg N) eNorm_ne_top)),
                    mul_comm (‖y - x‖ₑ ^ (N : ℝ))⁻¹, mul_assoc, ← ENNReal.rpow_neg,
                    mul_comm (‖y - x‖ₑ ^ (-(r * p))), mul_assoc,
                    ← ENNReal.rpow_add _ _ hne0 eNorm_ne_top, ENNReal.div_eq_inv_mul]
                  congr 2; ring
                calc f (x, y) = ‖u x - u y‖ₑ ^ p / ‖y - x‖ₑ ^ ((N : ℝ) + r * p) := by
                      simp only [f]; rw [← neg_sub y x, eNorm_neg]
                  _ ≤ ENNReal.ofReal (L ^ p) * ‖y - x‖ₑ ^ p / ‖y - x‖ₑ ^ ((N : ℝ) + r * p) := by
                      gcongr
                  _ = _ := by rw [mul_div_assoc, hdiv]
          refine (hsub1.trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans_eq ?_
          congr 1
          rw [show ball x 1 = (fun y ↦ y - x) ⁻¹' ball (0 : Rn N) 1 by
            ext y; simp [mem_ball, dist_eq_norm]]
          exact setLIntegral_shift x (ball (0 : Rn N) 1) measurableSet_ball
            (fun h ↦ ‖h‖ₑ ^ ((1 - r) * p) / ‖h‖ₑ ^ (N : ℝ))
        · calc ∫⁻ y in (ball x 1)ᶜ, f (x, y)
              ≤ ∫⁻ y in (ball x 1)ᶜ,
                  ENNReal.ofReal ((2 * B) ^ p) * ‖y - x‖ₑ ^ (-((N : ℝ) + r * p)) :=
                setLIntegral_mono' measurableSet_ball.compl fun y _ ↦ by
                  have hle : ‖u x - u y‖ₑ ^ p ≤ ENNReal.ofReal ((2 * B) ^ p) := by
                    rw [Real.eNorm_eq_ofReal_abs,
                      ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg zero_le_two hB0) hp0.le]
                    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
                      ((abs_sub _ _).trans (by linarith [hB x, hB y]))) hp0.le
                  simp only [f]
                  rw [← neg_sub y x, eNorm_neg, ENNReal.div_eq_inv_mul, mul_comm, ENNReal.rpow_neg]
                  gcongr
            _ ≤ _ := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                gcongr; exact lintegral_outer_shift (mul_pos hr0 hp0) one_pos x
      have hI1 : ∫⁻ z, (tsupport u ×ˢ univ).indicator f z ∂(volume.prod volume) ≤
          volume (tsupport u) * C_row := by
        rw [lintegral_indicator (hK_meas.prod MeasurableSet.univ), ← Measure.prod_restrict,
          Measure.restrict_univ, lintegral_prod _ hf_meas.aemeasurable]
        exact (setLIntegral_mono' hK_meas fun x _ ↦ hrow x).trans_eq
          ((setLIntegral_const _ _).trans (mul_comm _ _))
      have hI2 : ∫⁻ z, (univ ×ˢ tsupport u).indicator f z ∂(volume.prod volume) ≤
          volume (tsupport u) * C_row := by
        rw [lintegral_indicator (MeasurableSet.univ.prod hK_meas), ← Measure.prod_restrict,
          Measure.restrict_univ, lintegral_prod_symm _ hf_meas.aemeasurable]
        refine (setLIntegral_congr_fun hK_meas fun y _ ↦ lintegral_congr fun x ↦ by
          simp only [f]; rw [← neg_sub (u y) (u x), eNorm_neg, ← neg_sub y x, eNorm_neg]).trans_le
          ((setLIntegral_mono' hK_meas fun y _ ↦ hrow y).trans_eq
            ((setLIntegral_const _ _).trans (mul_comm _ _)))
      calc ∫⁻ z, f z ∂(volume.prod volume)
          ≤ (∫⁻ z, (tsupport u ×ˢ univ).indicator f z ∂(volume.prod volume)) +
              (∫⁻ z, (univ ×ˢ tsupport u).indicator f z ∂(volume.prod volume)) := by
            rw [← lintegral_add_left (hf_meas.indicator (hK_meas.prod MeasurableSet.univ))]
            refine lintegral_mono fun ⟨x, y⟩ ↦ ?_
            by_cases hx : x ∈ tsupport u <;> by_cases hy : y ∈ tsupport u <;>
              simp [f, hx, hy, image_eq_zero_of_notMem_tsupport, ENNReal.zero_rpow_of_pos hp0]
        _ ≤ volume (tsupport u) * C_row + volume (tsupport u) * C_row := add_le_add hI1 hI2
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hu.2.measure_lt_top hCrow_lt,
            ENNReal.mul_lt_top hu.2.measure_lt_top hCrow_lt⟩
    intro htop; rw [htop, ENNReal.top_rpow_of_pos hp0] at hpow_lt; exact lt_irrefl ⊤ hpow_lt

/-- Existence of a nonnegative function in $W_0^{r,p}(\Omega)$ strictly positive at a given
interior point $x_0 \in \Omega$, constructed via `ContDiffBump`. -/
theorem exists_pos_memW0sp_at (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {r p : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hp : 1 ≤ p) {x₀ : Rn N} (hx₀ : x₀ ∈ Ω) :
    ∃ u : Rn N → ℝ, MemW0sp Ω r p u ∧ (∀ x, 0 ≤ u x) ∧ 0 < u x₀ := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩo x₀ hx₀
  let φ : ContDiffBump x₀ := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  refine ⟨φ, ?_, fun _ ↦ φ.nonneg, ?_⟩
  · refine memW0sp_of_isC01_subset hΩb hr0 hr1 hp
      ((isC01_iff _).mpr ⟨φ.contDiff (n := 1), φ.hasCompactSupport⟩) fun x hx ↦ ?_
    by_contra hne
    have hmem : x ∈ Function.support φ := hne
    rw [φ.support_eq] at hmem; exact hx (hball hmem)
  · rw [φ.one_of_mem_closedBall (mem_closedBall_self (half_pos hρ).le)]; exact zero_lt_one

/-! ### Section 2: Fractional Morrey's Inequality with Uniform Constant -/

/-- Explicit dyadic-ball constant in the fractional Morrey inequality. -/
noncomputable def morreyConst (N : ℕ) (s p : ℝ) : ℝ :=
  2 * ((2 : ℝ) ^ (2 * N) / (volume.real (ball (0 : Rn N) 1)) ^ 2) ^ (1 / p) *
      ((2 : ℝ) ^ s / (1 - (2 : ℝ) ^ (-(s - (N : ℝ) / p)))) +
    ((3 : ℝ) ^ N / (volume.real (ball (0 : Rn N) 1)) ^ 2) ^ (1 / p) * (3 : ℝ) ^ s

theorem morreyConst_def (N : ℕ) (s p : ℝ) :
    morreyConst N s p =
      2 * ((2 : ℝ) ^ (2 * N) / (volume.real (ball (0 : Rn N) 1)) ^ 2) ^ (1 / p) *
          ((2 : ℝ) ^ s / (1 - (2 : ℝ) ^ (-(s - (N : ℝ) / p)))) +
        ((3 : ℝ) ^ N / (volume.real (ball (0 : Rn N) 1)) ^ 2) ^ (1 / p) * (3 : ℝ) ^ s := by
  rfl

private theorem morreyConst_pos [NeZero N] {s p : ℝ} (hs0 : 0 < s) (hp : (N : ℝ) / s < p) :
    0 < morreyConst N s p := by
  rw [morreyConst_def]
  have hp0 : 0 < p := (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) hs0).trans hp
  have hα : 0 < s - (N : ℝ) / p := by
    rw [sub_pos, div_lt_iff₀ hp0]; exact ((div_lt_iff₀ hs0).mp hp).trans_eq (mul_comm _ _)
  have h1 : 0 < 1 - (2 : ℝ) ^ (-(s - (N : ℝ) / p)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα))
  have hV : 0 < volume.real (ball (0 : Rn N) 1) := volume_real_ball_one_pos
  positivity

private noncomputable def ballAvg (u : Rn N → ℝ) (z : Rn N) (r : ℝ) : ℝ :=
  (volume.real (ball z r))⁻¹ * ∫ w in ball z r, u w

private theorem ballAvg_diff_le [NeZero N] {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : (N : ℝ) / s < p) {u : Rn N → ℝ} (huc : Continuous u) (hug : gagliardo s p u ≠ ⊤)
    {z₁ z₂ : Rn N} {r₁ r₂ D : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : 0 < D)
    (hdist : ∀ a ∈ ball z₁ r₁, ∀ b ∈ ball z₂ r₂, ‖a - b‖ ≤ D) :
    |ballAvg u z₁ r₁ - ballAvg u z₂ r₂| ≤
      (volume.real (ball z₁ r₁) * volume.real (ball z₂ r₂)) ^ (-(1 / p)) *
        D ^ (((N : ℝ) + s * p) / p) * gagliardoReal s p u := by
  have hp1 : 1 < p := by
    have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))
    exact ((one_lt_div hs0).mpr (hs1.trans_le h1)).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let B₁ := ball z₁ r₁; let B₂ := ball z₂ r₂
  have hV₁ : 0 < volume.real B₁ := volume_real_ball_pos z₁ hr₁
  have hV₂ : 0 < volume.real B₂ := volume_real_ball_pos z₂ hr₂
  have hint₁ : IntegrableOn u B₁ volume :=
    (huc.continuousOn.integrableOn_compact (isCompact_closedBall z₁ r₁)).mono_set
      ball_subset_closedBall
  have hint₂ : IntegrableOn u B₂ volume :=
    (huc.continuousOn.integrableOn_compact (isCompact_closedBall z₂ r₂)).mono_set
      ball_subset_closedBall
  have hdiff_eq : ballAvg u z₁ r₁ - ballAvg u z₂ r₂ =
      (volume.real B₁ * volume.real B₂)⁻¹ * ∫ a in B₁, ∫ b in B₂, (u a - u b) := by
    have hinner : ∀ a, ∫ b in B₂, (u a - u b) = volume.real B₂ * u a - ∫ b in B₂, u b := fun a ↦ by
      rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hint₂,
        setIntegral_const, smul_eq_mul]
    simp_rw [hinner]
    rw [integral_sub (hint₁.const_mul _) (integrableOn_const measure_ball_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul, ballAvg, ballAvg]
    dsimp only [B₁, B₂] at hV₁ hV₂ ⊢; field_simp [hV₁.ne', hV₂.ne']
  have habs_int : |ballAvg u z₁ r₁ - ballAvg u z₂ r₂| ≤
      (volume.real B₁ * volume.real B₂)⁻¹ *
        (∫⁻ z in B₁ ×ˢ B₂, ‖u z.1 - u z.2‖ₑ ∂(volume.prod volume)).toReal := by
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_pos hV₁ hV₂).le)]; gcongr
    have hprod_int : IntegrableOn (fun z : Rn N × Rn N ↦ |u z.1 - u z.2|) (B₁ ×ˢ B₂)
        (volume.prod volume) :=
      ((((huc.comp continuous_fst).sub (huc.comp continuous_snd)).abs.continuousOn
        ).integrableOn_compact ((isCompact_closedBall z₁ r₁).prod
        (isCompact_closedBall z₂ r₂))).mono_set
        (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
    have h1 : |∫ a in B₁, ∫ b in B₂, (u a - u b)| ≤
        ∫ z in B₁ ×ˢ B₂, |u z.1 - u z.2| ∂(volume.prod volume) := by
      rw [← Measure.prod_restrict, integral_prod _ (by rwa [Measure.prod_restrict])]
      calc |∫ a in B₁, ∫ b in B₂, (u a - u b)|
          ≤ ∫ a in B₁, |∫ b in B₂, (u a - u b)| := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun a ↦ ∫ b in B₂, (u a - u b))
        _ ≤ ∫ a in B₁, ∫ b in B₂, |u a - u b| := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_ball fun a _ ↦
              by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun b ↦ u a - u b)
            · rw [show (fun a ↦ |∫ b in B₂, (u a - u b)|) =
                  fun a ↦ |volume.real B₂ * u a - ∫ b in B₂, u b| from funext fun a ↦ by
                rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hint₂,
                  setIntegral_const, smul_eq_mul]]
              exact ((((continuous_const.mul huc).sub continuous_const).abs.continuousOn
                ).integrableOn_compact (isCompact_closedBall z₁ r₁)).mono_set ball_subset_closedBall
            · rw [IntegrableOn, ← Measure.prod_restrict] at hprod_int
              exact hprod_int.integral_prod_left
    refine h1.trans_eq ?_
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hprod_int.aestronglyMeasurable]
    congr 1
    exact setLIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun z _ ↦
      (Real.eNorm_eq_ofReal_abs _).symm
  let μB := (volume.prod volume).restrict (B₁ ×ˢ B₂)
  have hpt : ∀ z ∈ B₁ ×ˢ B₂, ‖u z.1 - u z.2‖ₑ ≤
      ‖MeasureTheory.gagliardoDiffQuotient N s p u z‖ₑ *
        ENNReal.ofReal (D ^ (((N : ℝ) + s * p) / p)) := fun z hz ↦ by
    by_cases heq : z.1 = z.2
    · simp [heq]
    · have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      rw [MeasureTheory.gagliardoDiffQuotient_apply, Real.eNorm_eq_ofReal_abs,
        Real.eNorm_eq_ofReal_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hpos.le (hdist z.1 hz.1 z.2 hz.2) (by positivity)) (abs_nonneg _)
  have hmeas_g : AEMeasurable (fun z : Rn N × Rn N ↦
      ‖MeasureTheory.gagliardoDiffQuotient N s p u z‖ₑ) μB := by
    rw [show (fun z : Rn N × Rn N ↦ ‖MeasureTheory.gagliardoDiffQuotient N s p u z‖ₑ) =
        fun z ↦ ‖(u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (((N : ℝ) + s * p) / p)‖ₑ from
      funext fun z ↦ by rw [MeasureTheory.gagliardoDiffQuotient_apply]]
    exact ((((huc.measurable.comp measurable_fst).sub (huc.measurable.comp measurable_snd)).div
      (((measurable_fst.sub measurable_snd).norm).pow_const _)).eNorm).aemeasurable
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr ⟨hp1, by
    field_simp [(sub_pos.mpr hp1).ne']; ring⟩
  have hholder : ∫⁻ z in B₁ ×ˢ B₂, ‖u z.1 - u z.2‖ₑ ∂(volume.prod volume) ≤
      gagliardo s p u * (volume B₁ * volume B₂) ^ (1 - 1 / p) *
        ENNReal.ofReal (D ^ (((N : ℝ) + s * p) / p)) := by
    calc ∫⁻ z in B₁ ×ˢ B₂, ‖u z.1 - u z.2‖ₑ ∂(volume.prod volume)
        ≤ (∫⁻ z, ‖MeasureTheory.gagliardoDiffQuotient N s p u z‖ₑ * (1 : ℝ≥0∞) ∂μB) *
            ENNReal.ofReal (D ^ (((N : ℝ) + s * p) / p)) := by
          simp_rw [mul_one]; rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_mono' (measurableSet_ball.prod measurableSet_ball) hpt
      _ ≤ ((∫⁻ z, ‖MeasureTheory.gagliardoDiffQuotient N s p u z‖ₑ ^ p ∂μB) ^ (1 / p) *
            (∫⁻ _ : Rn N × Rn N, (1 : ℝ≥0∞) ^ (p / (p - 1)) ∂μB) ^ (1 / (p / (p - 1)))) *
            ENNReal.ofReal (D ^ (((N : ℝ) + s * p) / p)) := by
          gcongr; exact ENNReal.lintegral_mul_le_Lp_mul_Lq μB hpq hmeas_g aemeasurable_const
      _ ≤ gagliardo s p u * (volume B₁ * volume B₂) ^ (1 - 1 / p) *
            ENNReal.ofReal (D ^ (((N : ℝ) + s * p) / p)) := by
          gcongr
          · rw [gagliardo_apply, MeasureTheory.gagliardoSeminorm_apply, Measure.restrict_univ,
              eLpNorm'_eq_lintegral_eNorm]
            exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
          · simp only [ENNReal.one_rpow, lintegral_const, one_mul, μB, Measure.restrict_apply_univ,
              Measure.prod_prod]
            rw [show 1 / (p / (p - 1)) = 1 - 1 / p by field_simp [hp0.ne', (sub_pos.mpr hp1).ne']]
  have htoReal : (∫⁻ z in B₁ ×ˢ B₂, ‖u z.1 - u z.2‖ₑ ∂(volume.prod volume)).toReal ≤
      gagliardoReal s p u * (volume.real B₁ * volume.real B₂) ^ (1 - 1 / p) *
        D ^ (((N : ℝ) + s * p) / p) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hug
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hp1.le hp0.le))
        (ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne)))
      ENNReal.ofReal_ne_top) hholder
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hD.le _), ← gagliardoReal_apply] at h
  have hpow : (volume.real B₁ * volume.real B₂)⁻¹ *
      (volume.real B₁ * volume.real B₂) ^ (1 - 1 / p) =
      (volume.real B₁ * volume.real B₂) ^ (-(1 / p)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add (mul_pos hV₁ hV₂)]; congr 1; ring
  calc |ballAvg u z₁ r₁ - ballAvg u z₂ r₂|
      ≤ (volume.real B₁ * volume.real B₂)⁻¹ *
          (gagliardoReal s p u * (volume.real B₁ * volume.real B₂) ^ (1 - 1 / p) *
            D ^ (((N : ℝ) + s * p) / p)) :=
        habs_int.trans (mul_le_mul_of_nonneg_left htoReal (by positivity))
    _ = _ := by linear_combination D ^ (((N : ℝ) + s * p) / p) * gagliardoReal s p u * hpow

private theorem ballAvg_tendsto_self {u : Rn N → ℝ} (huc : Continuous u) (z : Rn N)
    {d : ℝ} (hd : 0 < d) :
    Tendsto (fun k : ℕ ↦ ballAvg u z (((2 : ℝ) ^ k)⁻¹ * d)) atTop (𝓝 (u z)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp huc.continuousAt (ε / 2) (half_pos hε)
  have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹ * d) atTop (𝓝 0) := by
    simpa [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num)).mul_const d
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  refine ⟨K, fun k hk ↦ ?_⟩
  let r := ((2 : ℝ) ^ k)⁻¹ * d
  have hr : 0 < r := by positivity
  have hrlt : r < δ := by have := hK k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos hr] at this
  have hVr : 0 < volume.real (ball z r) := volume_real_ball_pos z hr
  have hint : IntegrableOn u (ball z r) volume :=
    (huc.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have hsub : ballAvg u z r - u z =
      (volume.real (ball z r))⁻¹ * ∫ w in ball z r, (u w - u z) := by
    rw [integral_sub hint (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
      smul_eq_mul, ballAvg]; field_simp [hVr.ne']
  rw [Real.dist_eq, hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hVr.le)]
  have hle : |∫ w in ball z r, (u w - u z)| ≤ (ε / 2) * volume.real (ball z r) := by
    calc |∫ w in ball z r, (u w - u z)|
        ≤ ∫ w in ball z r, |u w - u z| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun w ↦ u w - u z)
      _ ≤ ∫ _ in ball z r, (ε / 2) :=
          setIntegral_mono_on (hint.sub (integrableOn_const measure_ball_lt_top.ne)).abs
            (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun w hw ↦ by
            simpa [Real.dist_eq] using (hcont ((mem_ball.mp hw).trans hrlt)).le
      _ = (ε / 2) * volume.real (ball z r) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc (volume.real (ball z r))⁻¹ * |∫ w in ball z r, (u w - u z)|
      ≤ (volume.real (ball z r))⁻¹ * ((ε / 2) * volume.real (ball z r)) := by gcongr
    _ = ε / 2 := by field_simp [hVr.ne']
    _ < ε := half_lt_self hε

/-- Fractional Morrey inequality with explicit dyadic-ball constant. -/
theorem morrey_inequality [NeZero N] {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : (N : ℝ) / s < p) {u : Rn N → ℝ} (huc : Continuous u) (hug : gagliardo s p u ≠ ⊤)
    (x y : Rn N) :
    |u x - u y| ≤ morreyConst N s p * gagliardoReal s p u * ‖x - y‖ ^ (s - (N : ℝ) / p) := by
  have hp0 : 0 < p :=
    (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) hs0).trans hp
  have hα : 0 < s - (N : ℝ) / p := by
    rw [sub_pos, div_lt_iff₀ hp0]; exact ((div_lt_iff₀ hs0).mp hp).trans_eq (mul_comm _ _)
  by_cases hxy : x = y
  · rw [hxy, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (morreyConst_pos hs0 hp).le (gagliardoReal_nonneg s p u))
      (Real.rpow_nonneg (norm_nonneg _) _)
  · set d := ‖x - y‖ with hd_def
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set V₁ := volume.real (ball (0 : Rn N) 1)
    have hV₁ : 0 < V₁ := volume_real_ball_one_pos
    have hrad_pow : ∀ {r : ℝ}, 0 < r →
        (r ^ (2 * N)) ^ (-(1 / p)) * r ^ (((N : ℝ) + s * p) / p) = r ^ (s - (N : ℝ) / p) := by
      intro r hr
      rw [← Real.rpow_natCast r (2 * N), ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 1; push_cast; field_simp [hp0.ne']; ring
    have hdyad : ∀ (z : Rn N) (r : ℝ), 0 < r →
        |ballAvg u z r - ballAvg u z (r / 2)| ≤
          ((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ s * gagliardoReal s p u *
            r ^ (s - (N : ℝ) / p) := fun z r hr ↦ by
      refine (ballAvg_diff_le hs0 hs1 hp huc hug hr (half_pos hr) (mul_pos zero_lt_two hr)
        (z₁ := z) (z₂ := z) fun a ha b hb ↦ by
          rw [mem_ball, dist_eq_norm] at ha hb
          calc ‖a - b‖ = ‖(a - z) - (b - z)‖ := by abel_nf
            _ ≤ ‖a - z‖ + ‖b - z‖ := norm_sub_le _ _
            _ ≤ 2 * r := by linarith).trans_eq ?_
      rw [volume_real_ball_rn z hr, volume_real_ball_rn z (half_pos hr)]
      have hvol : r ^ N * V₁ * ((r / 2) ^ N * V₁) = r ^ (2 * N) * (V₁ ^ 2 / (2 : ℝ) ^ N) := by
        rw [div_pow, pow_mul]; ring
      have h1 : (V₁ ^ 2 / (2 : ℝ) ^ N) ^ (-(1 / p)) = ((2 : ℝ) ^ N / V₁ ^ 2) ^ (1 / p) := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      have h2 : ((2 : ℝ) ^ N / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ (((N : ℝ) + s * p) / p) =
          ((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ s := by
        rw [show (2 : ℝ) ^ (((N : ℝ) + s * p) / p) = ((2 : ℝ) ^ N) ^ (1 / p) * (2 : ℝ) ^ s by
          rw [add_div, mul_div_cancel_right₀ _ hp0.ne', Real.rpow_add zero_lt_two,
            ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul zero_le_two, mul_one_div],
          ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), div_mul_eq_mul_div,
          ← pow_add, two_mul]
      rw [hvol, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) hr.le, h1]
      linear_combination gagliardoReal s p u * r ^ (s - (N : ℝ) / p) * h2 +
        ((2 : ℝ) ^ N / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ (((N : ℝ) + s * p) / p) *
          gagliardoReal s p u * hrad_pow hr
    have htele : ∀ z : Rn N,
        |u z - ballAvg u z d| ≤
          ((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p) *
            ((2 : ℝ) ^ s / (1 - (2 : ℝ) ^ (-(s - (N : ℝ) / p)))) *
            gagliardoReal s p u * d ^ (s - (N : ℝ) / p) := fun z ↦ by
      let q : ℝ := (2 : ℝ) ^ (-(s - (N : ℝ) / p))
      have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_two _
      have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
      refine le_of_tendsto (((ballAvg_tendsto_self huc z hd).sub tendsto_const_nhds).abs)
        (Eventually.of_forall fun n ↦ ?_)
      let a : ℕ → ℝ := fun k ↦ ballAvg u z (((2 : ℝ) ^ k)⁻¹ * d)
      change |a n - ballAvg u z d| ≤ _
      rw [show ballAvg u z d = a 0 by simp [a], (Finset.sum_range_sub a n).symm]
      calc |∑ k ∈ Finset.range n, (a (k + 1) - a k)|
          ≤ ∑ k ∈ Finset.range n, |a (k + 1) - a k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ s *
              gagliardoReal s p u * d ^ (s - (N : ℝ) / p) * q ^ k :=
            Finset.sum_le_sum fun k _ ↦ by
              have hstep := hdyad z (((2 : ℝ) ^ k)⁻¹ * d) (by positivity)
              rw [abs_sub_comm] at hstep
              have hrnext : ((2 : ℝ) ^ (k + 1))⁻¹ * d = (((2 : ℝ) ^ k)⁻¹ * d) / 2 := by
                rw [pow_succ, mul_inv]; ring
              change |a (k + 1) - a k| ≤ _; simp only [a, hrnext]
              refine hstep.trans_eq ?_
              rw [Real.mul_rpow (by positivity) hd.le, Real.inv_rpow (by positivity),
                ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
                ← Real.rpow_neg zero_le_two]
              have hqk : (2 : ℝ) ^ (-((k : ℝ) * (s - (N : ℝ) / p))) = q ^ k := by
                simp only [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ _) k, ← Real.rpow_mul zero_le_two]
                congr 1; ring
              rw [hqk]; ring
        _ = ((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ s * gagliardoReal s p u *
              d ^ (s - (N : ℝ) / p) * ∑ k ∈ Finset.range n, q ^ k := (Finset.mul_sum ..).symm
        _ ≤ ((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p) * (2 : ℝ) ^ s * gagliardoReal s p u *
              d ^ (s - (N : ℝ) / p) * (1 - q)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (mul_nonneg (by positivity) (gagliardoReal_nonneg s p u)) (by positivity))
            rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
            exact (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0 n))
              (sub_pos.mpr hq1).le).trans_eq (one_div _)
        _ = _ := by rw [div_eq_mul_inv]; ring
    have hmid : |ballAvg u x d - ballAvg u y d| ≤
        ((3 : ℝ) ^ N / V₁ ^ 2) ^ (1 / p) * (3 : ℝ) ^ s * gagliardoReal s p u *
          d ^ (s - (N : ℝ) / p) := by
      refine (ballAvg_diff_le hs0 hs1 hp huc hug hd hd (mul_pos (by norm_num : (0 : ℝ) < 3) hd)
        (z₁ := x) (z₂ := y) fun a ha b hb ↦ by
          rw [mem_ball, dist_eq_norm] at ha hb
          calc ‖a - b‖ = ‖(a - x) + (x - y) - (b - y)‖ := by abel_nf
            _ ≤ ‖(a - x) + (x - y)‖ + ‖b - y‖ := norm_sub_le _ _
            _ ≤ ‖a - x‖ + ‖x - y‖ + ‖b - y‖ := add_le_add_left (norm_add_le _ _) _
            _ ≤ 3 * d := by rw [← hd_def]; linarith).trans_eq ?_
      rw [volume_real_ball_rn x hd, volume_real_ball_rn y hd]
      have hvol : d ^ N * V₁ * (d ^ N * V₁) = d ^ (2 * N) * V₁ ^ 2 := by rw [pow_mul]; ring
      have h1 : (V₁ ^ 2) ^ (-(1 / p)) * (3 : ℝ) ^ (((N : ℝ) + s * p) / p) =
          ((3 : ℝ) ^ N / V₁ ^ 2) ^ (1 / p) * (3 : ℝ) ^ s := by
        rw [show (3 : ℝ) ^ (((N : ℝ) + s * p) / p) = ((3 : ℝ) ^ N) ^ (1 / p) * (3 : ℝ) ^ s by
          rw [add_div, mul_div_cancel_right₀ _ hp0.ne', Real.rpow_add (by norm_num),
            ← Real.rpow_natCast (3 : ℝ) N, ← Real.rpow_mul (by norm_num), mul_one_div],
          ← mul_assoc, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity), inv_mul_eq_div]
      rw [hvol, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hd.le]
      linear_combination gagliardoReal s p u * d ^ (s - (N : ℝ) / p) * h1 +
        (V₁ ^ 2) ^ (-(1 / p)) * (3 : ℝ) ^ (((N : ℝ) + s * p) / p) *
          gagliardoReal s p u * hrad_pow hd
    calc |u x - u y|
        = |(u x - ballAvg u x d) + (ballAvg u x d - ballAvg u y d) - (u y - ballAvg u y d)| := by
          ring_nf
      _ ≤ |u x - ballAvg u x d| + |ballAvg u x d - ballAvg u y d| + |u y - ballAvg u y d| :=
          (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ morreyConst N s p * gagliardoReal s p u * d ^ (s - (N : ℝ) / p) := by
          rw [morreyConst_def]; linarith [htele x, htele y, hmid]

/-- Uniform Morrey inequality for all $p \ge p_0 > N/s$ with a constant independent of $p$. -/
theorem morrey_inequality_uniform [NeZero N] {s p₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp₀ : (N : ℝ) / s < p₀) :
    ∃ C > 0, ∀ p ≥ p₀, ∀ u : Rn N → ℝ, Continuous u → gagliardo s p u ≠ ⊤ →
      ∀ x y : Rn N,
        |u x - u y| ≤ C * gagliardoReal s p u * ‖x - y‖ ^ (s - (N : ℝ) / p) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hp₀0 : 0 < p₀ := (div_pos hNpos hs0).trans hp₀
  have hα₀ : 0 < s - (N : ℝ) / p₀ := by
    rw [sub_pos, div_lt_iff₀ hp₀0]; exact ((div_lt_iff₀ hs0).mp hp₀).trans_eq (mul_comm _ _)
  set V₁ := volume.real (ball (0 : Rn N) 1)
  have hV₁ : 0 < V₁ := volume_real_ball_one_pos
  have h1 : 0 < 1 - (2 : ℝ) ^ (-(s - (N : ℝ) / p₀)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα₀))
  have hrpow_le : ∀ {A p : ℝ}, 0 < A → p₀ ≤ p → A ^ (1 / p) ≤ max 1 (A ^ (1 / p₀)) := by
    intro A p hA hp; have hp_pos : 0 < p := hp₀0.trans_le hp
    rcases le_total A 1 with hle | hge
    · exact (Real.rpow_le_one hA.le hle (by positivity)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hge
        (one_div_le_one_div_of_le hp₀0 hp)).trans (le_max_right _ _)
  refine ⟨2 * max 1 (((2 : ℝ) ^ (2 * N) / V₁ ^ 2) ^ (1 / p₀)) *
      ((2 : ℝ) ^ s / (1 - (2 : ℝ) ^ (-(s - (N : ℝ) / p₀)))) +
      max 1 (((3 : ℝ) ^ N / V₁ ^ 2) ^ (1 / p₀)) * (3 : ℝ) ^ s,
    by positivity, fun p hp u huc hug x y ↦ ?_⟩
  refine (morrey_inequality hs0 hs1 (hp₀.trans_le hp) huc hug x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (gagliardoReal_nonneg s p u))
      (Real.rpow_nonneg (norm_nonneg _) _))
  rw [morreyConst_def]
  have hden : 1 - (2 : ℝ) ^ (-(s - (N : ℝ) / p₀)) ≤ 1 - (2 : ℝ) ^ (-(s - (N : ℝ) / p)) :=
    sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le one_le_two
      (neg_le_neg (sub_le_sub_left (div_le_div_of_nonneg_left hNpos.le hp₀0 hp) s))) 1
  have h1pos : 0 < 1 - (2 : ℝ) ^ (-(s - (N : ℝ) / p)) := h1.trans_le hden
  exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (hrpow_le (by positivity) hp) zero_le_two)
      (div_le_div_of_nonneg_left (by positivity) h1 hden) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right (hrpow_le (by positivity) hp) (by positivity))

/-! ### Section 3: Arzelà–Ascoli Compactness and Lower Semicontinuity -/

/-- Uniformly convergent subsequence from a bounded sequence in $W_0^{s, p_n}(\Omega)$ with
$p_n \ge p_0 > N/s$, via fractional Morrey's inequality and Arzelà–Ascoli. -/
theorem exists_uniform_subseq_of_gagliardo_bdd [NeZero N] (hΩb : Bornology.IsBounded Ω)
    {s p₀ M : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp₀ : (N : ℝ) / s < p₀)
    {pseq : ℕ → ℝ} (hpseq : ∀ n, p₀ ≤ pseq n)
    {u : ℕ → Rn N → ℝ} (hu : ∀ n, MemW0sp Ω s (pseq n) (u n))
    (hM : ∀ n, gagliardoReal s (pseq n) (u n) ≤ M) :
    ∃ (uInf : Rn N → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ MemC0 Ω uInf ∧
      MemHolder (s - (N : ℝ) / p₀).toNNReal uInf ∧
      Tendsto (fun k ↦ sSup (Set.range fun x ↦ |u (φ k) x - uInf x|)) atTop (𝓝 0) := by
  have hu' : ∀ n, (Continuous (u n) ∧ ∀ x, x ∉ Ω → u n x = 0) ∧ gagliardo s (pseq n) (u n) ≠ ⊤ :=
    fun n ↦ by simpa only [memW0sp_iff, memC0_iff] using hu n
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hp₀0 : 0 < p₀ := (div_pos (Nat.cast_pos.mpr hNpos) hs0).trans hp₀
  set α₀ : ℝ := s - (N : ℝ) / p₀
  have hα₀ : 0 < α₀ := by
    rw [sub_pos, div_lt_iff₀ hp₀0]; exact ((div_lt_iff₀ hs0).mp hp₀).trans_eq (mul_comm _ _)
  obtain ⟨C, hC, hmor⟩ := morrey_inequality_uniform (N := N) hs0 hs1 hp₀
  obtain ⟨R₀, hR₀⟩ := hΩb.subset_closedBall (0 : Rn N)
  let R : ℝ := max R₀ 1 + 1
  have hΩ_ball : Ω ⊆ ball (0 : Rn N) R := fun x hx ↦ by
    have := mem_closedBall.mp (hR₀ hx); rw [mem_ball]; linarith [le_max_left R₀ 1]
  let K : Set (Rn N) := closedBall (0 : Rn N) (R + 1)
  have hΩ_K : Ω ⊆ K := fun x hx ↦ by have := mem_ball.mp (hΩ_ball hx); rw [mem_closedBall]; linarith
  let y₀ : Rn N := (R + 1) • EuclideanSpace.single ⟨0, hNpos⟩ 1
  have hy₀_norm : ‖y₀‖ = R + 1 := by
    simp [y₀, norm_smul, abs_of_pos (by linarith [le_max_right R₀ 1] : 0 < R + 1)]
  have hy₀_notΩ : y₀ ∉ Ω := fun h ↦ by
    have := mem_ball.mp (hΩ_ball h); rw [dist_zero_right, hy₀_norm] at this; linarith
  let M' : ℝ := max M 0; let D : ℝ := 2 * (R + 1)
  have hD1 : 1 ≤ D := by linarith [le_max_right R₀ 1]
  let C' : ℝ := C * M' * D ^ ((N : ℝ) / p₀); let L₀ : ℝ := C' * D ^ α₀
  have hC' : 0 ≤ C' := by have : 0 ≤ M' := le_max_right _ _; positivity
  have hL₀ : 0 ≤ L₀ := by positivity
  have hholdK : ∀ n, ∀ x ∈ K, ∀ y ∈ K, |u n x - u n y| ≤ C' * ‖x - y‖ ^ α₀ := fun n x hx y hy ↦ by
    have h1 := hmor (pseq n) (hpseq n) (u n) (hu' n).1.1 (hu' n).2 x y
    have hpn0 : 0 < pseq n := hp₀0.trans_le (hpseq n)
    have hdist : ‖x - y‖ ≤ D := by
      simp only [K, mem_closedBall, dist_zero_right] at hx hy
      exact (norm_sub_le x y).trans (by linarith)
    have hexp_ge : 0 ≤ s - (N : ℝ) / pseq n - α₀ := by
      have := div_le_div_of_nonneg_left (Nat.cast_nonneg N) hp₀0 (hpseq n); linarith
    have hexp_le : s - (N : ℝ) / pseq n - α₀ ≤ (N : ℝ) / p₀ := by
      have : 0 ≤ (N : ℝ) / pseq n := by positivity
      linarith
    have hrpow : ‖x - y‖ ^ (s - (N : ℝ) / pseq n) ≤ D ^ ((N : ℝ) / p₀) * ‖x - y‖ ^ α₀ := by
      by_cases hxy : ‖x - y‖ = 0
      · rw [hxy, Real.zero_rpow (by linarith), Real.zero_rpow hα₀.ne', mul_zero]
      · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
        rw [show s - (N : ℝ) / pseq n = (s - (N : ℝ) / pseq n - α₀) + α₀ by ring,
          Real.rpow_add hpos]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow hpos.le hdist hexp_ge).trans
          (Real.rpow_le_rpow_of_exponent_le hD1 hexp_le)) (by positivity)
    calc |u n x - u n y|
        ≤ C * M' * (D ^ ((N : ℝ) / p₀) * ‖x - y‖ ^ α₀) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left ((hM n).trans (le_max_left _ _)) hC.le)
            hrpow (by positivity) (by have : 0 ≤ M' := le_max_right _ _; positivity))
      _ = C' * ‖x - y‖ ^ α₀ := by ring
  have hbdd : ∀ n x, |u n x| ≤ L₀ := fun n x ↦ by
    by_cases hx : x ∈ Ω
    · have hxy : ‖x - y₀‖ ≤ D := by
        have hxK := mem_closedBall.mp (hΩ_K hx); rw [dist_zero_right] at hxK
        exact (norm_sub_le _ _).trans (by linarith [hy₀_norm])
      calc |u n x| = |u n x - u n y₀| := by rw [(hu' n).1.2 y₀ hy₀_notΩ, sub_zero]
        _ ≤ C' * ‖x - y₀‖ ^ α₀ := hholdK n x (hΩ_K hx) y₀
            (by simp [K, mem_closedBall, dist_zero_right, hy₀_norm])
        _ ≤ L₀ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxy hα₀.le) hC'
    · rw [(hu' n).1.2 x hx, abs_zero]; exact hL₀
  have hhold_all : ∀ n x y, |u n x - u n y| ≤ L₀ * ‖x - y‖ ^ α₀ := by
    have haux : ∀ n x y, x ∈ Ω → y ∉ K → |u n x - u n y| ≤ L₀ * ‖x - y‖ ^ α₀ := fun n x y hx hy ↦ by
      have hxR : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hΩ_ball hx
      have hyR : R + 1 < ‖y‖ := by simpa [K, mem_closedBall, dist_zero_right] using hy
      have hge1 : 1 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
      rw [(hu' n).1.2 y (fun h ↦ hy (hΩ_K h)), sub_zero]
      exact (hbdd n x).trans (le_mul_of_one_le_right hL₀ (Real.one_le_rpow hge1 hα₀.le))
    intro n x y
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · exact (hholdK n x hx y hy).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC' (Real.one_le_rpow hD1 hα₀.le)) (by positivity))
    · by_cases hxΩ : x ∈ Ω
      · exact haux n x y hxΩ hy
      · rw [(hu' n).1.2 x hxΩ, (hu' n).1.2 y (fun h ↦ hy (hΩ_K h)), sub_self, abs_zero]; positivity
    · by_cases hyΩ : y ∈ Ω
      · rw [abs_sub_comm, norm_sub_rev]; exact haux n y x hyΩ hx
      · rw [(hu' n).1.2 x (fun h ↦ hx (hΩ_K h)), (hu' n).1.2 y hyΩ, sub_self, abs_zero]; positivity
    · rw [(hu' n).1.2 x (fun h ↦ hx (hΩ_K h)), (hu' n).1.2 y (fun h ↦ hy (hΩ_K h)),
        sub_self, abs_zero]; positivity
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Rn N) (R + 1))
  let f : ℕ → BoundedContinuousFunction K ℝ := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K ↦ u n x.1, (hu' n).1.1.comp continuous_subtype_val⟩
  have hA_cpt : IsCompact (closure (Set.range f)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-L₀) L₀) isCompact_Icc (Set.range f)
      (by rintro _ x ⟨n, rfl⟩; exact abs_le.mp (hbdd n x.1)) fun x ↦ ?_
    rw [Metric.equicontinuousAt_iff_pair]; intro ε hε
    let δ : ℝ := (ε / (L₀ + 1)) ^ (1 / α₀)
    have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by linarith)) _
    refine ⟨ball x (δ / 2), ball_mem_nhds x (half_pos hδ), fun y hy z hz ⟨_, n, rfl⟩ ↦ ?_⟩
    have hdist : dist y z < δ :=
      (dist_triangle_right y z x).trans_lt (by rw [mem_ball] at hy hz; linarith)
    have h3 : δ ^ α₀ = ε / (L₀ + 1) := by
      rw [← Real.rpow_mul (div_nonneg hε.le (by linarith)), one_div_mul_cancel hα₀.ne',
        Real.rpow_one]
    rw [Real.dist_eq]
    calc |u n y.1 - u n z.1|
        ≤ L₀ * dist y z ^ α₀ := by simpa [Subtype.dist_eq, dist_eq_norm] using hhold_all n y.1 z.1
      _ ≤ L₀ * (ε / (L₀ + 1)) := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hdist.le hα₀.le) hL₀
      _ < (L₀ + 1) * (ε / (L₀ + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one L₀) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ := hA_cpt.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  classical
  let uInf : Rn N → ℝ := fun x ↦ if hx : x ∈ K then g ⟨x, hx⟩ else 0
  have hpt_lim : ∀ x, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (uInf x)) := fun x ↦ by
    by_cases hx : x ∈ K
    · simp only [uInf, hx, ↓reduceDIte]
      exact (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_lim).tendsto_at ⟨x, hx⟩
    · simp only [uInf, hx, ↓reduceDIte]
      rw [show (fun k ↦ u (φ k) x) = fun _ ↦ (0 : ℝ) from
        funext fun k ↦ (hu' (φ k)).1.2 x (fun h ↦ hx (hΩ_K h))]
      exact tendsto_const_nhds
  have huInf_hw : HolderWith L₀.toNNReal α₀.toNNReal uInf :=
    holderWith_of_abs_le hL₀ hα₀.le fun x y ↦
      le_of_tendsto (((hpt_lim x).sub (hpt_lim y)).abs)
        (Eventually.of_forall fun k ↦ hhold_all (φ k) x y)
  have hbound_k : ∀ k x, |u (φ k) x - uInf x| ≤ dist (f (φ k)) g := fun k x ↦ by
    by_cases hx : x ∈ K
    · simp only [uInf, hx, ↓reduceDIte]
      simpa [f, Real.dist_eq] using
        BoundedContinuousFunction.dist_coe_le_dist (f := f (φ k)) (g := g) ⟨x, hx⟩
    · simp only [uInf, hx, ↓reduceDIte, (hu' (φ k)).1.2 x (fun h ↦ hx (hΩ_K h)), sub_self, abs_zero]
      exact dist_nonneg
  refine ⟨uInf, φ, hφ_mono, (memC0_iff _ _).mpr ⟨huInf_hw.continuous
    (by rw [Real.toNNReal_pos]; exact hα₀), fun x hx ↦ ?_⟩, huInf_hw.memHolder, ?_⟩
  · have h0 := hpt_lim x
    rw [show (fun k ↦ u (φ k) x) = fun _ ↦ (0 : ℝ) from funext fun k ↦ (hu' (φ k)).1.2 x hx] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  · exact squeeze_zero
      (fun k ↦ le_csSup_of_le ⟨dist (f (φ k)) g, by rintro _ ⟨x, rfl⟩; exact hbound_k k x⟩
        ⟨0, rfl⟩ (abs_nonneg _))
      (fun k ↦ csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hbound_k k x))
      (tendsto_iff_dist_tendsto_zero.mp hφ_lim)

/-- Fatou lower semicontinuity of the Gagliardo seminorm under pointwise convergence. -/
theorem gagliardo_le_liminf_of_tendsto {r p : ℝ} (hp : 0 < p) {u : ℕ → Rn N → ℝ} {u₀ : Rn N → ℝ}
    (hum : ∀ n, AEMeasurable (u n) volume)
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x))) :
    gagliardo r p u₀ ≤ liminf (fun n ↦ gagliardo r p (u n)) atTop := by
  obtain ⟨g, hg_lim, hg_top⟩ := exists_seq_tendsto_liminf
    (f := atTop) (u := fun n ↦ gagliardo r p (u n))
  let f : ℕ → Rn N × Rn N → ℝ≥0∞ := fun k z ↦
    ‖u (g k) z.1 - u (g k) z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p)
  let f₀ : Rn N × Rn N → ℝ≥0∞ := fun z ↦
    ‖u₀ z.1 - u₀ z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p)
  have hmeas : ∀ k, AEMeasurable (f k) (volume.prod volume) := fun k ↦
    ((((hum (g k)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      ((hum (g k)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).eNorm.pow_const
        p).div ((measurable_fst.sub measurable_snd).eNorm.pow_const _).aemeasurable
  have hf_lim : ∀ z : Rn N × Rn N, Tendsto (fun k ↦ f k z) atTop (𝓝 (f₀ z)) := fun z ↦ by
    by_cases hxy : z.1 = z.2
    · simp only [f, f₀, hxy, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp, ENNReal.zero_div]
      exact tendsto_const_nhds
    · have hne0 : ‖z.1 - z.2‖ₑ ≠ 0 := by simp [sub_eq_zero, hxy]
      have hden0 : ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p) ≠ 0 :=
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne0) eNorm_ne_top).ne'
      exact ENNReal.Tendsto.div_const ((ENNReal.continuous_rpow_const.tendsto _).comp
        ((((hlim z.1).comp hg_top).sub ((hlim z.2).comp hg_top)).eNorm)) (Or.inr hden0)
  have hpow_lim : Tendsto (fun k ↦ gagliardo r p (u (g k)) ^ p) atTop
      (𝓝 ((liminf (fun n ↦ gagliardo r p (u n)) atTop) ^ p)) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp hg_lim
  refine (ENNReal.rpow_le_rpow_iff hp).mp ?_
  rw [gagliardo_pow_eq_lintegral hp, ← hpow_lim.liminf_eq]; simp_rw [gagliardo_pow_eq_lintegral hp]
  exact (lintegral_congr fun z ↦ (hf_lim z).liminf_eq.symm).trans_le (lintegral_liminf_le' hmeas)


end

end Papers.arxiv_2304_00315
