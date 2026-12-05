module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "Liminf
   approximation sets for abstract rationals", arXiv:2309.13338,
   https://arxiv.org/abs/2309.13338, DOI: https://doi.org/10.1007/s00209-025-03841-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Papers.arxiv_2309_13338.MainTheorems

import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# $p$-adic Weighted Liminf Diophantine Approximation

Formalization of Section 2.2 of Hussain--Ward (arXiv:2309.13338): normalized Haar measure on
`ℤ_[p]`, open-ball Ahlfors `(1, p)`-regularity of `ℤ_[p]`, the $p$-adic abstract rational sets
`padicRatSet p k`, an ultrametric nesting lemma removing any extra seed hypothesis, and the exact
Hausdorff dimension formulas for `padicLiminfApproxSet` (Theorem 2.4),
`weightedPadicLiminfApproxSet` (Theorem 2.5), and their eventual counterparts.

## Main declarations

- **Normalized Haar measure and Ahlfors regularity on `ℤ_[p]`**:
  `Papers.arxiv_2309_13338.padicHaarMeasure`,
  `Papers.arxiv_2309_13338.padicHaarMeasure_univ`,
  `Papers.arxiv_2309_13338.padicHaarMeasure_span_pow`,
  `Papers.arxiv_2309_13338.padicHaarMeasure_ball_eq_of_bounds`,
  `Papers.arxiv_2309_13338.padicHaarMeasure_ball`,
  `Papers.arxiv_2309_13338.isOpenBallAhlforsRegularWith_padicHaarMeasure`.
- **$p$-adic abstract rationals**: `Papers.arxiv_2309_13338.padicRatSet`,
  `Papers.arxiv_2309_13338.isUnit_padicPow_sub_one`,
  `Papers.arxiv_2309_13338.isWeakMaximalSeparatedSet_padicRatSet`,
  `Papers.arxiv_2309_13338.isWeakAbstractRationalSystem_padicRatSet`, and the negative witness
  `Papers.arxiv_2309_13338.not_isMaximalSeparatedSet_padicRatSet_two_one`.
- **Liminf approximation sets and ultrametric nesting**:
  `Papers.arxiv_2309_13338.weightedPadicLiminfApproxSet`,
  `Papers.arxiv_2309_13338.eventuallyWeightedPadicLiminfApproxSet`,
  `Papers.arxiv_2309_13338.padicLiminfApproxSet`,
  `Papers.arxiv_2309_13338.eventuallyPadicLiminfApproxSet`,
  `Papers.arxiv_2309_13338.cumLogRatio_padicPow_eq`,
  `Papers.arxiv_2309_13338.forall_seed_of_ultrametric_nested_step`,
  `Papers.arxiv_2309_13338.forall_seed_padicRatSet`.
- **Main Hausdorff dimension theorems (Theorems 2.4 & 2.5)**:
  `Papers.arxiv_2309_13338.dimH_weightedPadicLiminfApproxSet_eq_liminfDimFormula`,
  `Papers.arxiv_2309_13338.dimH_weightedPadicLiminfApproxSet_eq`,
  `Papers.arxiv_2309_13338.dimH_padicLiminfApproxSet_eq`,
  `Papers.arxiv_2309_13338.dimH_eventuallyWeightedPadicLiminfApproxSet_eq`,
  `Papers.arxiv_2309_13338.dimH_eventuallyPadicLiminfApproxSet_eq`,
  `Papers.arxiv_2309_13338.dimH_weightedPadicLiminfApproxSet_eq_of_tendsto`,
  `Papers.arxiv_2309_13338.dimH_padicLiminfApproxSet_eq_of_tendsto`.

## Source correspondence

- `liminf_approximation.tex`: Section 2.2 (lines 388--447),
  Theorem 2.4 (lines 417--426), and Theorem 2.5 (lines 438--447).

## Formalization Notes and formalization notes

- `padicRatSet p k` satisfies weak maximal `(p ^ (-k : ℤ))`-separation
  (`IsWeakMaximalSeparatedSet`, i.e., `dist q x ≤ (p : ℝ) ^ (-(k : ℤ))`), whereas strict
  maximality (`< (p : ℝ) ^ (-(k : ℤ))`) fails because open balls of radius `p ^ (-k)` in `ℤ_[p]`
  equal closed balls of radius `p ^ (-(k + 1))` and cover only `1 / p` of `ℤ_[p]` (witnessed by
  `not_isMaximalSeparatedSet_padicRatSet_two_one` at `p = 2, k = 1, x = 3`).
- In Theorem 2.5 (lines 443--446), the source writes `h_S > τ_i + 1 > 0` instead of
  `h_S > τ_i > 1`, and in Theorems 2.4--2.5 writes `liminf` instead of `limsup` for `α_S`.
  We prove the sharp formulas with `1 < τ_i < h_S` and
  `Filter.limsup (fun j ↦ (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)) Filter.atTop`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_13338

private lemma padicInt_dist_eq {p : ℕ} [Fact (Nat.Prime p)] (x y : ℤ_[p]) :
    dist x y = dist (x : ℚ_[p]) (y : ℚ_[p]) := by
  rw [dist_eq_norm, ← PadicInt.norm_coe, PadicInt.coe_sub, dist_eq_norm]

/-! ### Normalized Haar Measure and Ahlfors Regularity on `ℤ_[p]` -/

section PadicHaar

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The normalized additive Haar measure on `ℤ_[p]` giving `ℤ_[p]` total measure `1`. -/
noncomputable def padicHaarMeasure [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] : Measure ℤ_[p] :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p])

theorem padicHaarMeasure_def [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    padicHaarMeasure p =
      Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p]) := by rfl

/-- The normalized Haar measure gives `ℤ_[p]` total measure `1`. -/
theorem padicHaarMeasure_univ [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    padicHaarMeasure p Set.univ = 1 := by
  rw [padicHaarMeasure_def, ← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.addHaarMeasure_self

private lemma padicHaarMeasure_isAddLeftInvariant [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    (padicHaarMeasure p).IsAddLeftInvariant := by
  rw [padicHaarMeasure_def]
  infer_instance

private lemma closedBall_zero_pow_eq_span_pow (m : ℕ) :
    Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(m : ℤ))) =
      (Ideal.span {(p : ℤ_[p]) ^ m} : Set ℤ_[p]) := by
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right, SetLike.mem_coe,
    PadicInt.norm_le_pow_iff_mem_span_pow]

/-- The normalized Haar measure of the open-closed subgroup `(p ^ m) ℤ_[p]` is `p ^ (-m)`. -/
theorem padicHaarMeasure_span_pow [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] (m : ℕ) :
    padicHaarMeasure p (Ideal.span {(p : ℤ_[p]) ^ m} : Set ℤ_[p]) =
      ENNReal.ofReal ((p : ℝ) ^ (-(m : ℤ))) := by
  have hp_prime : Nat.Prime p := Fact.out
  let I : Set ℤ_[p] := (Ideal.span {(p : ℤ_[p]) ^ m} : Set ℤ_[p])
  have hI_eq : I = Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-(m : ℤ))) :=
    (closedBall_zero_pow_eq_span_pow p m).symm
  have hI_meas : MeasurableSet I := hI_eq ▸ Metric.isClosed_closedBall.measurableSet
  let C : Fin (p ^ m) → Set ℤ_[p] := fun r ↦ (fun y ↦ -((r.1 : ℕ) : ℤ_[p]) + y) ⁻¹' I
  have hC_meas : ∀ r : Fin (p ^ m), MeasurableSet (C r) := fun r ↦
    hI_meas.preimage (measurable_const_add _)
  have hC_disj : Pairwise fun r₁ r₂ ↦ Disjoint (C r₁) (C r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    simp only [C, Set.mem_preimage, SetLike.mem_coe, neg_add_eq_sub, I] at hy₁ hy₂
    have hmod := PadicInt.zmod_congr_of_sub_mem_span m y r₁.1 r₂.1 hy₁ hy₂
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt r₁.isLt,
      Nat.mod_eq_of_lt r₂.isLt] at hmod
    exact hne (Fin.ext hmod)
  have hC_cov : (⋃ r : Fin (p ^ m), C r) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    refine Set.mem_iUnion.mpr ⟨⟨y.appr m, y.appr_lt m⟩, ?_⟩
    simpa only [C, Set.mem_preimage, SetLike.mem_coe, neg_add_eq_sub, I] using
      PadicInt.appr_spec m y
  have : (padicHaarMeasure p).IsAddLeftInvariant := padicHaarMeasure_isAddLeftInvariant p
  have hC_meas_eq : ∀ r : Fin (p ^ m), padicHaarMeasure p (C r) = padicHaarMeasure p I :=
    fun r ↦ measure_preimage_add (padicHaarMeasure p) (-((r.1 : ℕ) : ℤ_[p])) I
  have hsum : ((p ^ m : ℕ) : ℝ≥0∞) * padicHaarMeasure p I = 1 := by
    calc ((p ^ m : ℕ) : ℝ≥0∞) * padicHaarMeasure p I
        = ∑ _r : Fin (p ^ m), padicHaarMeasure p I := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ r : Fin (p ^ m), padicHaarMeasure p (C r) :=
          Finset.sum_congr rfl fun r _ ↦ (hC_meas_eq r).symm
      _ = padicHaarMeasure p (⋃ r : Fin (p ^ m), C r) := by
          rw [measure_iUnion hC_disj hC_meas, tsum_fintype]
      _ = padicHaarMeasure p Set.univ := by rw [hC_cov]
      _ = 1 := padicHaarMeasure_univ p
  have hp_ne : ((p ^ m : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero m hp_prime.ne_zero)
  have hp_top : ((p ^ m : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hI_inv : padicHaarMeasure p I = ((p ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← one_mul (padicHaarMeasure p I), ← ENNReal.inv_mul_cancel hp_ne hp_top, mul_assoc,
      hsum, mul_one]
  rw [hI_inv, zpow_neg, zpow_natCast,
    ENNReal.ofReal_inv_of_pos (pow_pos (Nat.cast_pos.mpr hp_prime.pos) m),
    ← Nat.cast_pow, ENNReal.ofReal_natCast]

private lemma ball_eq_preimage_span_pow (x : ℤ_[p]) {r : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hlo : (p : ℝ) ^ (-(m : ℤ)) < r) (hhi : r ≤ (p : ℝ) ^ (-((m - 1 : ℕ) : ℤ))) :
    Metric.ball x r =
      (fun y ↦ -x + y) ⁻¹' (Ideal.span {(p : ℤ_[p]) ^ m} : Set ℤ_[p]) := by
  ext y
  rw [Metric.mem_ball, dist_eq_norm, Set.mem_preimage, SetLike.mem_coe,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, neg_add_eq_sub]
  refine ⟨fun hlt ↦ ?_, fun hle ↦ hle.trans_lt hlo⟩
  have hlt' : ‖y - x‖ < (p : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) := hlt.trans_le hhi
  rw [PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one] at hlt'
  have hexp : (-((m - 1 : ℕ) : ℤ)) - 1 = -(m : ℤ) := by omega
  rwa [hexp] at hlt'

/-- Exact Haar measure of an open ball `Metric.ball x r` with
`p ^ (-m) < r ≤ p ^ (-(m - 1))` (`1 ≤ m`). -/
theorem padicHaarMeasure_ball_eq_of_bounds [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (x : ℤ_[p]) {r : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hlo : (p : ℝ) ^ (-(m : ℤ)) < r) (hhi : r ≤ (p : ℝ) ^ (-((m - 1 : ℕ) : ℤ))) :
    padicHaarMeasure p (Metric.ball x r) = ENNReal.ofReal ((p : ℝ) ^ (-(m : ℤ))) := by
  have : (padicHaarMeasure p).IsAddLeftInvariant := padicHaarMeasure_isAddLeftInvariant p
  rw [ball_eq_preimage_span_pow p x hm hlo hhi,
    measure_preimage_add (padicHaarMeasure p) (-x) _, padicHaarMeasure_span_pow p m]

/-- Two-sided Ahlfors `(1, p)`-regularity bounds for `padicHaarMeasure p` on open balls
`Metric.ball x r` with `0 < r < 1`. -/
theorem padicHaarMeasure_ball [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (x : ℤ_[p]) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal ((p : ℝ)⁻¹ * r) ≤ padicHaarMeasure p (Metric.ball x r) ∧
      padicHaarMeasure p (Metric.ball x r) ≤ ENNReal.ofReal ((p : ℝ) * r) := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hex := PadicInt.exists_pow_neg_lt p hr0
  set m : ℕ := Nat.find hex
  have hlo : (p : ℝ) ^ (-(m : ℤ)) < r := Nat.find_spec hex
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, Nat.cast_zero, neg_zero, zpow_zero] at hlo
    linarith
  have hhi : r ≤ (p : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) := by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex (by omega : m - 1 < m) hlt
  have heq := padicHaarMeasure_ball_eq_of_bounds p x hm hlo hhi
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
  have hpow_step : (p : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) = (p : ℝ) * (p : ℝ) ^ (-(m : ℤ)) := by
    have hexp : (-((m - 1 : ℕ) : ℤ)) = 1 + (-(m : ℤ)) := by omega
    rw [hexp, zpow_add₀ hp_pos.ne', zpow_one]
  have hlow_real : (p : ℝ)⁻¹ * r ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    rw [hpow_step] at hhi
    have h1 := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hp_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul] at h1
  have hup_real : (p : ℝ) ^ (-(m : ℤ)) ≤ (p : ℝ) * r :=
    hlo.le.trans (le_mul_of_one_le_left hr0.le hp_ge)
  rw [heq]
  exact ⟨ENNReal.ofReal_le_ofReal hlow_real, ENNReal.ofReal_le_ofReal hup_real⟩

/-- The normalized Haar measure on `ℤ_[p]` is open-ball Ahlfors `(1, p)`-regular up to scale `1`. -/
theorem isOpenBallAhlforsRegularWith_padicHaarMeasure
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    IsOpenBallAhlforsRegularWith (padicHaarMeasure p) 1 (p : ℝ) 1 := by
  have hp_prime : Nat.Prime p := Fact.out
  rw [isOpenBallAhlforsRegularWith_iff]
  refine ⟨zero_le_one, by exact_mod_cast hp_prime.one_lt.le, zero_lt_one,
    fun x r hr0 hr1 ↦ ?_⟩
  rw [Real.rpow_one]
  exact padicHaarMeasure_ball p x hr0 hr1

end PadicHaar

/-! ### `p`-adic Abstract Rational Sets -/

section PadicRationals

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The level-`k` $p$-adic abstract rational set `{a / (p^k - 1) : 1 ≤ a ≤ p^k}` inside `ℤ_[p]`. -/
noncomputable def padicRatSet (k : ℕ) : Set ℤ_[p] :=
  {z : ℤ_[p] | ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ k ∧
    (z : ℚ_[p]) = (a : ℚ_[p]) / ((p ^ k - 1 : ℕ) : ℚ_[p])}

theorem padicRatSet_def (k : ℕ) :
    padicRatSet p k = {z : ℤ_[p] | ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ k ∧
      (z : ℚ_[p]) = (a : ℚ_[p]) / ((p ^ k - 1 : ℕ) : ℚ_[p])} := by rfl

@[simp, grind =]
theorem mem_padicRatSet_iff {k : ℕ} {z : ℤ_[p]} :
    z ∈ padicRatSet p k ↔ ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ k ∧
      (z : ℚ_[p]) = (a : ℚ_[p]) / ((p ^ k - 1 : ℕ) : ℚ_[p]) := by
  rw [padicRatSet_def]; rfl

/-- For `1 ≤ k`, `((p ^ k - 1 : ℕ) : ℤ_[p])` is a unit in `ℤ_[p]`. -/
theorem isUnit_padicPow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    IsUnit (((p ^ k - 1 : ℕ) : ℤ_[p])) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
  have hle : 1 ≤ p ^ k := Nat.one_le_pow k p hp_prime.pos
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, hp_prime.coprime_iff_not_dvd]
  intro h
  have h1 := Nat.dvd_sub hdvd h
  rw [Nat.sub_sub_self hle] at h1
  exact hp_prime.not_dvd_one h1

private lemma norm_padicPow_sub_one_eq_one {k : ℕ} (hk : 1 ≤ k) :
    ‖((p ^ k - 1 : ℕ) : ℤ_[p])‖ = 1 :=
  PadicInt.isUnit_iff.mp (isUnit_padicPow_sub_one p hk)

private lemma coe_mul_inv_padicPow_sub_one {k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    (((a : ℤ_[p]) * ((p ^ k - 1 : ℕ) : ℤ_[p]).inv : ℤ_[p]) : ℚ_[p]) =
      (a : ℚ_[p]) / ((p ^ k - 1 : ℕ) : ℚ_[p]) := by
  have hnorm : ‖((p ^ k - 1 : ℕ) : ℤ_[p])‖ = 1 := norm_padicPow_sub_one_eq_one p hk
  have hcoe_ne : ((p ^ k - 1 : ℕ) : ℚ_[p]) ≠ 0 := by
    rw [← norm_ne_zero_iff, ← PadicInt.coe_natCast, PadicInt.norm_coe]
    exact hnorm.symm ▸ one_ne_zero
  refine eq_div_of_mul_eq hcoe_ne ?_
  have hinv_one : ((p ^ k - 1 : ℕ) : ℤ_[p]).inv * ((p ^ k - 1 : ℕ) : ℤ_[p]) = 1 :=
    PadicInt.inv_mul hnorm
  have hinv : ((a : ℤ_[p]) * ((p ^ k - 1 : ℕ) : ℤ_[p]).inv) *
      ((p ^ k - 1 : ℕ) : ℤ_[p]) = (a : ℤ_[p]) := by
    rw [mul_assoc, hinv_one, mul_one]
  have hq := congrArg (fun t : ℤ_[p] ↦ (t : ℚ_[p])) hinv
  simpa only [PadicInt.coe_mul, PadicInt.coe_natCast] using hq

/-- For `1 ≤ k`, `padicRatSet p k` agrees with `{a * (p ^ k - 1)⁻¹ : 1 ≤ a ≤ p ^ k}` using
`PadicInt.inv`. -/
theorem mem_padicRatSet_iff_inv {k : ℕ} (hk : 1 ≤ k) {z : ℤ_[p]} :
    z ∈ padicRatSet p k ↔ ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ k ∧
      z = (a : ℤ_[p]) * ((p ^ k - 1 : ℕ) : ℤ_[p]).inv := by
  rw [mem_padicRatSet_iff]
  refine ⟨fun ⟨a, ha₁, ha₂, hz⟩ ↦
      ⟨a, ha₁, ha₂, PadicInt.ext (hz.trans (coe_mul_inv_padicPow_sub_one p hk a).symm)⟩,
    fun ⟨a, ha₁, ha₂, hz⟩ ↦
      ⟨a, ha₁, ha₂, by rw [hz, coe_mul_inv_padicPow_sub_one p hk a]⟩⟩

/-- For `1 ≤ k`, `padicRatSet p k` is weakly maximal `p ^ (-k)`-separated in `ℤ_[p]`. -/
theorem isWeakMaximalSeparatedSet_padicRatSet {k : ℕ} (hk : 1 ≤ k) :
    IsWeakMaximalSeparatedSet ((p : ℝ) ^ (-(k : ℤ))) (padicRatSet p k) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hnorm_u : ‖((p ^ k - 1 : ℕ) : ℤ_[p])‖ = 1 := norm_padicPow_sub_one_eq_one p hk
  have hnorm_uQ : ‖((p ^ k - 1 : ℕ) : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_natCast, PadicInt.norm_coe]; exact hnorm_u
  refine ⟨?_, ?_⟩
  · rintro z₁ hz₁_mem z₂ hz₂_mem hne
    obtain ⟨a₁, ha₁_ge, ha₁_le, hz₁⟩ := (mem_padicRatSet_iff p).mp hz₁_mem
    obtain ⟨a₂, ha₂_ge, ha₂_le, hz₂⟩ := (mem_padicRatSet_iff p).mp hz₂_mem
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (PadicInt.ext (by rw [hz₁, hz₂, h]))
    have hd_ne : (a₁ : ℤ) - (a₂ : ℤ) ≠ 0 := by omega
    have hd_abs : ((a₁ : ℤ) - (a₂ : ℤ)).natAbs < p ^ k := by omega
    have hnot_dvd : ¬ (p ^ k : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) := fun hdvd ↦ by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
      rw [← Nat.cast_pow, Int.natAbs_natCast] at h1
      exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hd_ne) h1) (not_le_of_gt hd_abs)
    have hnorm_lt : (p : ℝ) ^ (-(k : ℤ)) < ‖(((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℤ_[p])‖ := by
      by_contra hle
      push Not at hle
      exact hnot_dvd ((PadicInt.norm_int_le_pow_iff_dvd).mp hle)
    have hdist_eq :
        dist z₁ z₂ = ‖(((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℤ_[p])‖ := by
      rw [padicInt_dist_eq, dist_eq_norm, hz₁, hz₂, ← sub_div, norm_div, hnorm_uQ, div_one]
      have hsub : (a₁ : ℚ_[p]) - (a₂ : ℚ_[p]) = (((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℚ_[p]) := by
        push_cast; ring
      rw [hsub, ← PadicInt.coe_intCast, PadicInt.norm_coe]
    rw [hdist_eq]
    exact hnorm_lt.le
  · intro x
    let u : ℤ_[p] := x * ((p ^ k - 1 : ℕ) : ℤ_[p])
    let a : ℕ := if u.appr k = 0 then p ^ k else u.appr k
    have ha_ge : 1 ≤ a := by
      dsimp only [a]
      split_ifs with h
      · exact Nat.one_le_pow k p hp_prime.pos
      · omega
    have ha_le : a ≤ p ^ k := by
      dsimp only [a]
      split_ifs with h
      · exact le_rfl
      · exact (u.appr_lt k).le
    let q : ℤ_[p] := (a : ℤ_[p]) * ((p ^ k - 1 : ℕ) : ℤ_[p]).inv
    have hq_mem : q ∈ padicRatSet p k :=
      (mem_padicRatSet_iff_inv p hk).mpr ⟨a, ha_ge, ha_le, rfl⟩
    have hspan : (a : ℤ_[p]) - u ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
      dsimp only [a]
      split_ifs with h
      · have happr : u - ((0 : ℕ) : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
          simpa only [h] using PadicInt.appr_spec k u
        rw [Nat.cast_zero, sub_zero] at happr
        have hpk : ((p ^ k : ℕ) : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
          rw [Nat.cast_pow]
          exact Ideal.subset_span (Set.mem_singleton _)
        exact Ideal.sub_mem _ hpk happr
      · rw [← neg_sub u (u.appr k : ℤ_[p])]
        exact Submodule.neg_mem _ (PadicInt.appr_spec k u)
    have hnorm_diff : ‖(a : ℤ_[p]) - u‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr hspan
    have hinv_one : ((p ^ k - 1 : ℕ) : ℤ_[p]).inv * ((p ^ k - 1 : ℕ) : ℤ_[p]) = 1 :=
      PadicInt.inv_mul hnorm_u
    have hq_sub : (q - x) * ((p ^ k - 1 : ℕ) : ℤ_[p]) = (a : ℤ_[p]) - u := by
      dsimp only [q, u]
      rw [sub_mul, mul_assoc, hinv_one, mul_one]
    refine ⟨q, hq_mem, ?_⟩
    rw [dist_eq_norm, ← mul_one ‖q - x‖, ← hnorm_u, ← norm_mul, hq_sub]
    exact hnorm_diff

/-- Inverse-power phrasing of `isWeakMaximalSeparatedSet_padicRatSet`. -/
theorem isWeakMaximalSeparatedSet_padicRatSet_inv {k : ℕ} (hk : 1 ≤ k) :
    IsWeakMaximalSeparatedSet (((p : ℝ) ^ k)⁻¹) (padicRatSet p k) := by
  have hpow : ((p : ℝ) ^ k)⁻¹ = (p : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
  rw [hpow]
  exact isWeakMaximalSeparatedSet_padicRatSet p hk

/-- The family `k ↦ padicRatSet p k` over `ℕ+` forms a weak abstract rational system with weight
`β k = (p : ℝ) ^ (k : ℕ)`. -/
theorem isWeakAbstractRationalSystem_padicRatSet :
    IsWeakAbstractRationalSystem (fun k : ℕ+ ↦ (p : ℝ) ^ (k : ℕ))
      (fun k : ℕ+ ↦ padicRatSet p k) :=
  ⟨fun k ↦ pow_pos (Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos) k,
    fun k ↦ isWeakMaximalSeparatedSet_padicRatSet_inv p k.pos⟩

/-- Negative witness: `padicRatSet 2 1 = {1, 2}` fails strict maximal `(1 / 2)`-separation at
`x = 3 ∈ ℤ_[2]`. -/
theorem not_isMaximalSeparatedSet_padicRatSet_two_one :
    ¬ IsMaximalSeparatedSet ((2 : ℝ) ^ (-(1 : ℤ))) (padicRatSet 2 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hmax
  obtain ⟨q, hq, hdist⟩ := hmax.2 (3 : ℤ_[2])
  obtain ⟨a, ha₁, ha₂, hq_eq⟩ := (mem_padicRatSet_iff 2).mp hq
  rw [pow_one] at ha₂
  have hq_nat : q = (a : ℤ_[2]) := PadicInt.ext (by simp [hq_eq])
  rw [hq_nat, dist_eq_norm] at hdist
  have ha_cases : a = 1 ∨ a = 2 := by omega
  rcases ha_cases with rfl | rfl
  · have h13 : ((1 : ℕ) : ℤ_[2]) - (3 : ℤ_[2]) = ((-2 : ℤ) : ℤ_[2]) := by push_cast; ring
    rw [h13, PadicInt.norm_intCast_eq_padic_norm] at hdist
    have hnorm2 : ‖((-2 : ℤ) : ℚ_[2])‖ = (2 : ℝ) ^ (-(1 : ℤ)) := by
      have : ((-2 : ℤ) : ℚ_[2]) = -((2 : ℕ) : ℚ_[2]) := by push_cast; ring
      rw [this, norm_neg, ← PadicInt.coe_natCast, PadicInt.norm_coe, PadicInt.norm_p]
      norm_num
    linarith
  · have h23 : ((2 : ℕ) : ℤ_[2]) - (3 : ℤ_[2]) = ((-1 : ℤ) : ℤ_[2]) := by push_cast; ring
    rw [h23, PadicInt.norm_intCast_eq_padic_norm] at hdist
    have hnorm1 : ‖((-1 : ℤ) : ℚ_[2])‖ = 1 := by simp
    rw [hnorm1] at hdist
    norm_num at hdist

end PadicRationals

/-! ### `p`-adic Liminf Approximation Sets and Ultrametric Nesting -/

section PadicLiminfSets

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- Weighted $p$-adic liminf approximation set `𝒲_{ℤ_p^ι}^S(τ)` on `ι → ℤ_[p]`. -/
noncomputable def weightedPadicLiminfApproxSet {ι : Type*} (S : ℕ → ℕ) (τ : ι → ℝ) :
    Set (ι → ℤ_[p]) :=
  {x | ∀ j : ℕ, ∀ i : ι, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
    dist (x i : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
      ((p : ℝ) ^ S j) ^ (-τ i)}

theorem weightedPadicLiminfApproxSet_def {ι : Type*} (S : ℕ → ℕ) (τ : ι → ℝ) :
    weightedPadicLiminfApproxSet p S τ =
      {x | ∀ j : ℕ, ∀ i : ι, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
        dist (x i : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
          ((p : ℝ) ^ S j) ^ (-τ i)} := by rfl

@[simp, grind =]
theorem mem_weightedPadicLiminfApproxSet_iff {ι : Type*} {S : ℕ → ℕ} {τ : ι → ℝ}
    {x : ι → ℤ_[p]} :
    x ∈ weightedPadicLiminfApproxSet p S τ ↔
      ∀ j : ℕ, ∀ i : ι, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
        dist (x i : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
          ((p : ℝ) ^ S j) ^ (-τ i) := by
  rw [weightedPadicLiminfApproxSet_def]; rfl

/-- Eventual weighted $p$-adic liminf approximation set `\widehat{𝒲}_{ℤ_p^ι}^S(τ)`. -/
noncomputable def eventuallyWeightedPadicLiminfApproxSet {ι : Type*} (S : ℕ → ℕ) (τ : ι → ℝ) :
    Set (ι → ℤ_[p]) :=
  {x | ∀ᶠ j in Filter.atTop, ∀ i : ι, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
    dist (x i : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
      ((p : ℝ) ^ S j) ^ (-τ i)}

theorem eventuallyWeightedPadicLiminfApproxSet_def {ι : Type*} (S : ℕ → ℕ) (τ : ι → ℝ) :
    eventuallyWeightedPadicLiminfApproxSet p S τ =
      {x | ∀ᶠ j in Filter.atTop, ∀ i : ι, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
        dist (x i : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
          ((p : ℝ) ^ S j) ^ (-τ i)} := by rfl

@[simp, grind =]
theorem mem_eventuallyWeightedPadicLiminfApproxSet_iff {ι : Type*} {S : ℕ → ℕ} {τ : ι → ℝ}
    {x : ι → ℤ_[p]} :
    x ∈ eventuallyWeightedPadicLiminfApproxSet p S τ ↔
      ∀ᶠ j in Filter.atTop, ∀ i : ι, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
        dist (x i : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
          ((p : ℝ) ^ S j) ^ (-τ i) := by
  rw [eventuallyWeightedPadicLiminfApproxSet_def]; rfl

/-- One-dimensional $p$-adic liminf approximation set `𝒲_{ℤ_p}^S(τ)`. -/
noncomputable def padicLiminfApproxSet (S : ℕ → ℕ) (τ : ℝ) : Set ℤ_[p] :=
  {x : ℤ_[p] | ∀ j : ℕ, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
    dist (x : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
      ((p : ℝ) ^ S j) ^ (-τ)}

theorem padicLiminfApproxSet_def (S : ℕ → ℕ) (τ : ℝ) :
    padicLiminfApproxSet p S τ =
      {x : ℤ_[p] | ∀ j : ℕ, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
        dist (x : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
          ((p : ℝ) ^ S j) ^ (-τ)} := by rfl

@[simp, grind =]
theorem mem_padicLiminfApproxSet_iff {S : ℕ → ℕ} {τ : ℝ} {x : ℤ_[p]} :
    x ∈ padicLiminfApproxSet p S τ ↔
      ∀ j : ℕ, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
        dist (x : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
          ((p : ℝ) ^ S j) ^ (-τ) := by
  rw [padicLiminfApproxSet_def]; rfl

/-- One-dimensional eventual $p$-adic liminf approximation set `\widehat{𝒲}_{ℤ_p}^S(τ)`. -/
noncomputable def eventuallyPadicLiminfApproxSet (S : ℕ → ℕ) (τ : ℝ) : Set ℤ_[p] :=
  {x : ℤ_[p] | ∀ᶠ j in Filter.atTop, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
    dist (x : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
      ((p : ℝ) ^ S j) ^ (-τ)}

theorem eventuallyPadicLiminfApproxSet_def (S : ℕ → ℕ) (τ : ℝ) :
    eventuallyPadicLiminfApproxSet p S τ =
      {x : ℤ_[p] | ∀ᶠ j in Filter.atTop, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
        dist (x : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
          ((p : ℝ) ^ S j) ^ (-τ)} := by rfl

@[simp, grind =]
theorem mem_eventuallyPadicLiminfApproxSet_iff {S : ℕ → ℕ} {τ : ℝ} {x : ℤ_[p]} :
    x ∈ eventuallyPadicLiminfApproxSet p S τ ↔
      ∀ᶠ j in Filter.atTop, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ S j ∧
        dist (x : ℚ_[p]) ((a : ℚ_[p]) / ((p ^ S j - 1 : ℕ) : ℚ_[p])) <
          ((p : ℝ) ^ S j) ^ (-τ) := by
  rw [eventuallyPadicLiminfApproxSet_def]; rfl

/-- Identification of `weightedPadicLiminfApproxSet p S τ` with the abstract `liminfApproxSet`
over `𝒩 = ℕ+` when `∀ j, 1 ≤ S j`. -/
theorem weightedPadicLiminfApproxSet_eq_liminfApproxSet {ι : Type*} {S : ℕ → ℕ}
    (hS : ∀ j, 1 ≤ S j) (τ : ι → ℝ) :
    weightedPadicLiminfApproxSet p S τ =
      liminfApproxSet (fun k : ℕ+ ↦ (p : ℝ) ^ (k : ℕ)) (fun _ k ↦ padicRatSet p k)
        (fun j ↦ (S j).toPNat') τ := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [mem_weightedPadicLiminfApproxSet_iff] at hx
    rw [mem_liminfApproxSet_iff]
    intro j
    rw [mem_prodLayer_iff]
    intro i
    rw [mem_coordLayer_iff]
    obtain ⟨a, ha₁, ha₂, hdist⟩ := hx j i
    have hcoe : ((S j).toPNat' : ℕ) = S j := by
      have := hS j; rw [Nat.toPNat'_coe]; split_ifs <;> omega
    let q : ℤ_[p] := (a : ℤ_[p]) * ((p ^ S j - 1 : ℕ) : ℤ_[p]).inv
    refine ⟨q, ?_, ?_⟩
    · rw [hcoe]
      exact (mem_padicRatSet_iff_inv p (hS j)).mpr ⟨a, ha₁, ha₂, rfl⟩
    · rw [hcoe, padicInt_dist_eq, coe_mul_inv_padicPow_sub_one p (hS j) a]
      exact hdist
  · rw [mem_liminfApproxSet_iff] at hx
    rw [mem_weightedPadicLiminfApproxSet_iff]
    intro j i
    obtain ⟨q, hq_mem, hdist⟩ := mem_coordLayer_iff.mp ((mem_prodLayer_iff.mp (hx j)) i)
    have hcoe : ((S j).toPNat' : ℕ) = S j := by
      have := hS j; rw [Nat.toPNat'_coe]; split_ifs <;> omega
    change q ∈ padicRatSet p ((S j).toPNat' : ℕ) at hq_mem
    change dist (x i) q < ((p : ℝ) ^ ((S j).toPNat' : ℕ)) ^ (-τ i) at hdist
    rw [hcoe, mem_padicRatSet_iff] at hq_mem
    rw [hcoe, padicInt_dist_eq] at hdist
    obtain ⟨a, ha₁, ha₂, hq⟩ := hq_mem
    exact ⟨a, ha₁, ha₂, hq ▸ hdist⟩

/-- Identification of `eventuallyWeightedPadicLiminfApproxSet p S τ` with
`eventuallyLiminfApproxSet` when `∀ᶠ j in atTop, 1 ≤ S j`. -/
theorem eventuallyWeightedPadicLiminfApproxSet_eq_eventuallyLiminfApproxSet {ι : Type*}
    {S : ℕ → ℕ} (hS : ∀ᶠ j in atTop, 1 ≤ S j) (τ : ι → ℝ) :
    eventuallyWeightedPadicLiminfApproxSet p S τ =
      eventuallyLiminfApproxSet (fun k : ℕ+ ↦ (p : ℝ) ^ (k : ℕ)) (fun _ k ↦ padicRatSet p k)
        (fun j ↦ (S j).toPNat') τ := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [mem_eventuallyWeightedPadicLiminfApproxSet_iff] at hx
    rw [mem_eventuallyLiminfApproxSet_iff]
    filter_upwards [hx, hS] with j hj hj1
    refine mem_prodLayer_iff.mpr fun i ↦ ?_
    obtain ⟨a, ha₁, ha₂, hdist⟩ := hj i
    have hcoe : ((S j).toPNat' : ℕ) = S j := by
      have := hj1; rw [Nat.toPNat'_coe]; split_ifs <;> omega
    let q : ℤ_[p] := (a : ℤ_[p]) * ((p ^ S j - 1 : ℕ) : ℤ_[p]).inv
    have hq_mem : q ∈ padicRatSet p ((S j).toPNat' : ℕ) := by
      rw [hcoe]
      exact (mem_padicRatSet_iff_inv p hj1).mpr ⟨a, ha₁, ha₂, rfl⟩
    refine mem_coordLayer_iff.mpr ⟨q, hq_mem, ?_⟩
    rw [hcoe, padicInt_dist_eq, coe_mul_inv_padicPow_sub_one p hj1 a]
    exact hdist
  · rw [mem_eventuallyLiminfApproxSet_iff] at hx
    rw [mem_eventuallyWeightedPadicLiminfApproxSet_iff]
    filter_upwards [hx, hS] with j hj hj1 i
    obtain ⟨q, hq_mem, hdist⟩ := mem_coordLayer_iff.mp ((mem_prodLayer_iff.mp hj) i)
    have hcoe : ((S j).toPNat' : ℕ) = S j := by
      have := hj1; rw [Nat.toPNat'_coe]; split_ifs <;> omega
    change q ∈ padicRatSet p ((S j).toPNat' : ℕ) at hq_mem
    change dist (x i) q < ((p : ℝ) ^ ((S j).toPNat' : ℕ)) ^ (-τ i) at hdist
    rw [hcoe, mem_padicRatSet_iff] at hq_mem
    rw [hcoe, padicInt_dist_eq] at hdist
    obtain ⟨a, ha₁, ha₂, hq⟩ := hq_mem
    exact ⟨a, ha₁, ha₂, hq ▸ hdist⟩

/-- The constant-function embedding `ℤ_[p] → (Unit → ℤ_[p])` identifies `dimH` of 1D and
`Unit`-indexed $p$-adic liminf approximation sets. -/
theorem dimH_padicLiminfApproxSet_eq_dimH_weighted (S : ℕ → ℕ) (τ : ℝ) :
    dimH (padicLiminfApproxSet p S τ) =
      dimH (weightedPadicLiminfApproxSet p S (fun _ : Unit ↦ τ)) := by
  let e : ℤ_[p] → (Unit → ℤ_[p]) := fun x _ ↦ x
  have he_iso : Isometry e := Isometry.of_dist_eq fun x y ↦ by
    refine le_antisymm ?_ ?_
    · rw [dist_pi_le_iff dist_nonneg]; intro _; exact le_rfl
    · exact dist_le_pi_dist (e x) (e y) ()
  have him : e '' padicLiminfApproxSet p S τ =
      weightedPadicLiminfApproxSet p S (fun _ : Unit ↦ τ) := by
    ext f
    refine ⟨?_, fun hf ↦ ⟨f (), fun j ↦ hf j (), funext fun _ ↦ rfl⟩⟩
    rintro ⟨x, hx, rfl⟩ j _
    exact hx j
  rw [← him, he_iso.dimH_image]

/-- Eventual counterpart of `dimH_padicLiminfApproxSet_eq_dimH_weighted`. -/
theorem dimH_eventuallyPadicLiminfApproxSet_eq_dimH_eventuallyWeighted (S : ℕ → ℕ) (τ : ℝ) :
    dimH (eventuallyPadicLiminfApproxSet p S τ) =
      dimH (eventuallyWeightedPadicLiminfApproxSet p S (fun _ : Unit ↦ τ)) := by
  let e : ℤ_[p] → (Unit → ℤ_[p]) := fun x _ ↦ x
  have he_iso : Isometry e := Isometry.of_dist_eq fun x y ↦ by
    refine le_antisymm ?_ ?_
    · rw [dist_pi_le_iff dist_nonneg]; intro _; exact le_rfl
    · exact dist_le_pi_dist (e x) (e y) ()
  have him : e '' eventuallyPadicLiminfApproxSet p S τ =
      eventuallyWeightedPadicLiminfApproxSet p S (fun _ : Unit ↦ τ) := by
    ext f
    refine ⟨?_, fun hf ↦ ⟨f (), hf.mono fun _ hj ↦ hj (), funext fun _ ↦ rfl⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact hx.mono fun _ hj _ ↦ hj
  rw [← him, he_iso.dimH_image]

/-- For `b j = (p : ℝ) ^ (S j)`, `growthRatio b j = (S (j + 1) : ℝ) / (S j : ℝ)`. -/
theorem growthRatio_padicPow_eq (S : ℕ → ℕ) (j : ℕ) :
    growthRatio (fun m ↦ (p : ℝ) ^ (S m)) j = (S (j + 1) : ℝ) / (S j : ℝ) := by
  have hlogp : Real.log (p : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)).ne'
  rw [growthRatio_def, Real.log_pow, Real.log_pow, mul_div_mul_right _ _ hlogp]

/-- Exact formula for `cumLogRatio (fun m ↦ (p : ℝ) ^ (S m)) j` as
`(∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)`. -/
theorem cumLogRatio_padicPow_eq (S : ℕ → ℕ) (j : ℕ) :
    cumLogRatio (fun m ↦ (p : ℝ) ^ (S m)) j = (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ) := by
  have hlogp : Real.log (p : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)).ne'
  rw [cumLogRatio_def, Real.log_pow]
  have hnum : ∑ i ∈ Finset.range j, Real.log ((p : ℝ) ^ (S i)) =
      (∑ i ∈ Finset.range j, (S i : ℝ)) * Real.log (p : ℝ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Real.log_pow (p : ℝ) (S i)
  rw [hnum, mul_div_mul_right _ _ hlogp]

/-- `Filter.limsup` of `cumLogRatio (fun m ↦ (p : ℝ) ^ (S m))` equals `Filter.limsup` of
`(∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)`. -/
theorem limsup_cumLogRatio_padicPow_eq (S : ℕ → ℕ) :
    Filter.limsup (cumLogRatio (fun m ↦ (p : ℝ) ^ (S m))) atTop =
      Filter.limsup (fun j ↦ (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)) atTop := by
  congr 1
  ext j
  exact cumLogRatio_padicPow_eq p S j

/-- **Ultrametric Nesting Lemma**: in products of ultrametric spaces, `κ`-covering together with
`max (κ * (β (S (j + 1)))⁻¹) ((β (S (j + 1))) ^ (-τ i)) < (β (S j)) ^ (-τ i)` constructs a
nested seed rectangle at every level `j₁ : ℕ` with zero extra initial-layer hypothesis. -/
theorem forall_seed_of_ultrametric_nested_step {ι' 𝒩' : Type*} {F' : ι' → Type*}
    [∀ i, MetricSpace (F' i)] [∀ i, IsUltrametricDist (F' i)] [∀ i, Nonempty (F' i)]
    {β : 𝒩' → ℝ} {P : ∀ i, 𝒩' → Set (F' i)} {S : ℕ → 𝒩'} {τ : ι' → ℝ} {κ : ℝ}
    (hP_cov : ∀ j i, ∀ x : F' i, ∃ p₀ ∈ P i (S j), dist p₀ x ≤ κ * (β (S j))⁻¹)
    (hnested : ∀ j i,
      max (κ * (β (S (j + 1)))⁻¹) ((β (S (j + 1))) ^ (-τ i)) < (β (S j)) ^ (-τ i)) :
    ∀ j₁ : ℕ, ∃ p₀ : ∀ i, F' i, (∀ i, p₀ i ∈ P i (S j₁)) ∧
      Set.univ.pi (fun i ↦ Metric.ball (p₀ i) ((β (S j₁)) ^ (-τ i))) ⊆
        ⋂ j ∈ Finset.range j₁, prodLayer β P (S j) τ := by
  intro j₁
  induction j₁ with
  | zero =>
    choose p₀ hp₀ using fun i ↦
      let ⟨q, hq, _⟩ := hP_cov 0 i (Classical.arbitrary (F' i)); (⟨q, hq⟩ : ∃ q, q ∈ P i (S 0))
    exact ⟨p₀, hp₀, by simp⟩
  | succ j₁ ih =>
    obtain ⟨p₀, hp₀, hpre⟩ := ih
    choose p' hp' hp'dist using fun i ↦ hP_cov (j₁ + 1) i (p₀ i)
    refine ⟨p', hp', fun x hx ↦ Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    have hx_prev : x ∈ Set.univ.pi fun i ↦ Metric.ball (p₀ i) ((β (S j₁)) ^ (-τ i)) :=
      fun i _ ↦ Metric.mem_ball.mpr (by
        have h1 : dist (x i) (p' i) < (β (S (j₁ + 1))) ^ (-τ i) :=
          Metric.mem_ball.mp (hx i (Set.mem_univ i))
        have h2 : dist (p' i) (p₀ i) ≤ κ * (β (S (j₁ + 1)))⁻¹ := hp'dist i
        have hmax : max (dist (x i) (p' i)) (dist (p' i) (p₀ i)) ≤
            max (κ * (β (S (j₁ + 1)))⁻¹) ((β (S (j₁ + 1))) ^ (-τ i)) :=
          max_le (h1.le.trans (le_max_right _ _)) (h2.trans (le_max_left _ _))
        exact (IsUltrametricDist.dist_triangle_max (x i) (p' i) (p₀ i)).trans_lt
          (hmax.trans_lt (hnested j₁ i)))
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
    · exact (Set.mem_iInter₂.mp (hpre hx_prev)) j (Finset.mem_range.mpr hlt)
    · exact mem_prodLayer_iff.mpr fun i ↦
        mem_coordLayer_iff.mpr ⟨p₀ i, hp₀ i, Metric.mem_ball.mp (hx_prev i (Set.mem_univ i))⟩

private lemma seq_pos_and_strictMono_of_ratio_ge {S : ℕ → ℕ} {h_S : ℝ}
    (hS₀ : 1 ≤ S 0) (hh : 1 < h_S) (hgrow : ∀ j, h_S ≤ (S (j + 1) : ℝ) / (S j : ℝ)) :
    ∀ j, 1 ≤ S j ∧ S j < S (j + 1) := by
  have hge : ∀ j, 1 ≤ S j := by
    intro j
    induction j with
    | zero => exact hS₀
    | succ j ih =>
      have hSj_pos : (0 : ℝ) < (S j : ℝ) := Nat.cast_pos.mpr ih
      have hdiv : 1 < (S (j + 1) : ℝ) / (S j : ℝ) := hh.trans_le (hgrow j)
      have hlt : (S j : ℝ) < (S (j + 1) : ℝ) := (one_lt_div hSj_pos).mp hdiv
      have hnat : S j < S (j + 1) := Nat.cast_lt.mp hlt
      omega
  refine fun j ↦ ⟨hge j, ?_⟩
  have hSj_pos : (0 : ℝ) < (S j : ℝ) := Nat.cast_pos.mpr (hge j)
  exact Nat.cast_lt.mp ((one_lt_div hSj_pos).mp (hh.trans_le (hgrow j)))

/-- Ultrametric seed-rectangle property for `padicRatSet` under `1 ≤ S 0` and
`∀ j i, 1 < τ i ∧ τ i < (S (j + 1) : ℝ) / (S j : ℝ)`. -/
theorem forall_seed_padicRatSet {ι : Type*} {S : ℕ → ℕ} {τ : ι → ℝ}
    (hS : ∀ j, 1 ≤ S j) (hτ_gt : ∀ i, 1 < τ i)
    (hτ_ratio : ∀ j i, τ i < (S (j + 1) : ℝ) / (S j : ℝ)) :
    ∀ j₁ : ℕ, ∃ p₀ : ι → ℤ_[p], (∀ i, p₀ i ∈ padicRatSet p (S j₁)) ∧
      Set.univ.pi (fun i ↦ Metric.ball (p₀ i) (((p : ℝ) ^ (S j₁)) ^ (-τ i))) ⊆
        ⋂ j ∈ Finset.range j₁,
          prodLayer (fun k : ℕ+ ↦ (p : ℝ) ^ (k : ℕ)) (fun _ k ↦ padicRatSet p k)
            ((S j).toPNat') τ := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
  have hcoe : ∀ m, ((S m).toPNat' : ℕ) = S m := fun m ↦ by
    have := hS m; rw [Nat.toPNat'_coe]; split_ifs <;> omega
  intro j₁
  have hseed := forall_seed_of_ultrametric_nested_step
    (β := fun k : ℕ+ ↦ (p : ℝ) ^ (k : ℕ))
    (P := fun _ k ↦ padicRatSet p k)
    (S := fun m ↦ (S m).toPNat')
    (κ := 1)
    (fun j i x ↦ by
      obtain ⟨q, hq, hd⟩ := (isWeakMaximalSeparatedSet_padicRatSet_inv p (hS j)).2 x
      refine ⟨q, ?_, ?_⟩
      · rwa [hcoe j]
      · change dist q x ≤ 1 * ((p : ℝ) ^ ((S j).toPNat' : ℕ))⁻¹
        rw [hcoe j]
        simpa only [one_mul, dist_comm] using hd)
    (fun j i ↦ by
      rw [hcoe j, hcoe (j + 1)]
      have hp_pow_gt : 1 < (p : ℝ) ^ S (j + 1) :=
        one_lt_pow₀ hp_gt (Nat.pos_iff_ne_zero.mp (hS (j + 1)))
      have hrpow_lt_inv : ((p : ℝ) ^ S (j + 1)) ^ (-τ i) < ((p : ℝ) ^ S (j + 1))⁻¹ := by
        calc ((p : ℝ) ^ S (j + 1)) ^ (-τ i)
            < ((p : ℝ) ^ S (j + 1)) ^ (-1 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt hp_pow_gt (by linarith [hτ_gt i])
          _ = ((p : ℝ) ^ S (j + 1))⁻¹ := Real.rpow_neg_one _
      have hmax_le :
          max (1 * ((p : ℝ) ^ S (j + 1))⁻¹) (((p : ℝ) ^ S (j + 1)) ^ (-τ i)) ≤
            ((p : ℝ) ^ S (j + 1))⁻¹ := by
        rw [one_mul]
        exact max_le le_rfl hrpow_lt_inv.le
      refine hmax_le.trans_lt ?_
      have hSj_pos : (0 : ℝ) < (S j : ℝ) := Nat.cast_pos.mpr (hS j)
      have hexp_lt : (S j : ℝ) * τ i < (S (j + 1) : ℝ) := by
        rw [mul_comm]
        exact (lt_div_iff₀ hSj_pos).mp (hτ_ratio j i)
      have hpow_lt : ((p : ℝ) ^ S j) ^ τ i < (p : ℝ) ^ S (j + 1) := by
        calc ((p : ℝ) ^ S j) ^ τ i
            = ((p : ℝ) ^ (S j : ℝ)) ^ τ i := by rw [Real.rpow_natCast]
          _ = (p : ℝ) ^ ((S j : ℝ) * τ i) := (Real.rpow_mul hp_pos.le _ _).symm
          _ < (p : ℝ) ^ (S (j + 1) : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp_gt hexp_lt
          _ = (p : ℝ) ^ S (j + 1) := Real.rpow_natCast _ _
      have hpow_pos : 0 < ((p : ℝ) ^ S j) ^ τ i :=
        Real.rpow_pos_of_pos (pow_pos hp_pos _) _
      rw [Real.rpow_neg (pow_pos hp_pos _).le]
      exact inv_strictAnti₀ hpow_pos hpow_lt)
    j₁
  obtain ⟨p₀, hp₀, hsub⟩ := hseed
  refine ⟨p₀, fun i ↦ ?_, ?_⟩
  · have h := hp₀ i
    change p₀ i ∈ padicRatSet p ((S j₁).toPNat' : ℕ) at h
    rwa [hcoe j₁] at h
  · simpa only [hcoe j₁] using hsub

end PadicLiminfSets

/-! ### Exact Hausdorff Dimension Theorems for `p`-adic Weighted Approximation -/

section PadicDimensionTheorems

variable (p : ℕ) [Fact (Nat.Prime p)]

private lemma liminfDimFormula_one_eq_ciInf {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ : ι → ℝ) (α : ℝ) :
    liminfDimFormula (fun _ : ι ↦ (1 : ℝ)) τ α =
      ⨅ k : ι, (1 / τ k) * ((Fintype.card ι : ℝ) - α * ∑ i, (τ i - 1) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ τ i ≤ τ k), (τ k - τ i)) := by
  have hterm : ∀ k : ι,
      liminfDimTerm (fun _ : ι ↦ (1 : ℝ)) τ α k =
        (1 / τ k) * ((Fintype.card ι : ℝ) - α * ∑ i, (τ i - 1) +
          ∑ i ∈ Finset.univ.filter (fun i ↦ τ i ≤ τ k), (τ k - τ i)) := fun k ↦ by
    rw [liminfDimTerm_def]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [liminfDimFormula_def]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (liminfDimTerm (fun _ : ι ↦ (1 : ℝ)) τ α) =
      ⨅ k : ι, liminfDimTerm (fun _ : ι ↦ (1 : ℝ)) τ α k := by
    refine le_antisymm ?_ ?_
    · exact le_ciInf fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)
    · rw [Finset.le_inf'_iff]
      intro k _
      exact ciInf_le (Set.finite_range _).bddBelow k
  rw [hinf]
  exact iInf_congr hterm

/-- Exact Hausdorff dimension of `weightedPadicLiminfApproxSet p S τ` in terms of
`liminfDimFormula`. -/
theorem dimH_weightedPadicLiminfApproxSet_eq_liminfDimFormula
    {ι : Type*} [Fintype ι] [Nonempty ι] {S : ℕ → ℕ} {τ : ι → ℝ} {h_S : ℝ}
    (hS₀ : 1 ≤ S 0) (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h_S)
    (hgrow : ∀ j, h_S ≤ (S (j + 1) : ℝ) / (S j : ℝ)) :
    dimH (weightedPadicLiminfApproxSet p S τ) =
      ENNReal.ofReal (liminfDimFormula (fun _ : ι ↦ (1 : ℝ)) τ
        (Filter.limsup (fun j ↦ (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)) atTop)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hh_gt : 1 < h_S := (hτ_gt i₀).trans (hτ_lt i₀)
  have hS_pos : ∀ j, 1 ≤ S j := fun j ↦ (seq_pos_and_strictMono_of_ratio_ge hS₀ hh_gt hgrow j).1
  let S' : ℕ → ℕ+ := fun j ↦ (S j).toPNat'
  let β : ℕ+ → ℝ := fun k ↦ (p : ℝ) ^ (k : ℕ)
  let P : ι → ℕ+ → Set ℤ_[p] := fun _ k ↦ padicRatSet p k
  have hcoe : ∀ m, (S' m : ℕ) = S m := fun m ↦ by
    have := hS_pos m; dsimp only [S']; rw [Nat.toPNat'_coe]; split_ifs <;> omega
  have hβS : (β ∘ S') = (fun m ↦ (p : ℝ) ^ S m) := by
    ext m; dsimp only [Function.comp_def, β]; rw [hcoe m]
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hβ₀ : 1 < β (S' 0) :=
    one_lt_pow₀ hp_gt (PNat.ne_zero (S' 0))
  have hgrowth' : ∀ j, h_S ≤ growthRatio (β ∘ S') j := fun j ↦ by
    rw [hβS, growthRatio_padicPow_eq p S j]
    exact hgrow j
  have hseed : ∃ᶠ j₁ in atTop, ∃ p₀ : ι → ℤ_[p], (∀ i, p₀ i ∈ P i (S' j₁)) ∧
      Set.univ.pi (fun i ↦ Metric.ball (p₀ i) ((β (S' j₁)) ^ (-τ i))) ⊆
        ⋂ j ∈ Finset.range j₁, prodLayer β P (S' j) τ :=
    Filter.Frequently.of_forall fun j₁ ↦ by
      obtain ⟨p₀, hp₀, hsub⟩ :=
        forall_seed_padicRatSet p hS_pos hτ_gt (fun j i ↦ (hτ_lt i).trans_le (hgrow j)) j₁
      refine ⟨p₀, fun i ↦ ?_, ?_⟩
      · change p₀ i ∈ padicRatSet p (S' j₁ : ℕ); rw [hcoe j₁]; exact hp₀ i
      · simpa only [β, hcoe j₁] using hsub
  borelize ℤ_[p]
  rw [weightedPadicLiminfApproxSet_eq_liminfApproxSet p hS_pos τ]
  have hmain := dimH_liminfApproxSet_eq_of_isWeakAbstractRationalSystem_of_seed
    (F := fun _ : ι ↦ ℤ_[p])
    (fun _ ↦ PadicInt.totallyBounded_univ p)
    (fun _ ↦ isOpenBallAhlforsRegularWith_padicHaarMeasure p)
    (fun _ ↦ isWeakAbstractRationalSystem_padicRatSet p)
    hβ₀ hτ_gt hτ_lt hgrowth' hseed
  rwa [hβS, limsup_cumLogRatio_padicPow_eq p S] at hmain

/-- Exact Hausdorff dimension of the weighted $p$-adic liminf approximation set
`weightedPadicLiminfApproxSet p S τ` on `(ι → ℤ_[p])` under `1 < τ i < h_S`, using `1 < τ i` and
`Filter.limsup` in `α_S`. -/
theorem dimH_weightedPadicLiminfApproxSet_eq
    {ι : Type*} [Fintype ι] [Nonempty ι] {S : ℕ → ℕ} {τ : ι → ℝ} {h_S : ℝ}
    (hS₀ : 1 ≤ S 0) (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h_S)
    (hgrow : ∀ j, h_S ≤ (S (j + 1) : ℝ) / (S j : ℝ)) :
    let α_S := Filter.limsup (fun j ↦ (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)) atTop
    dimH (weightedPadicLiminfApproxSet p S τ) =
      ENNReal.ofReal (⨅ k : ι, (1 / τ k) * ((Fintype.card ι : ℝ) - α_S * ∑ i, (τ i - 1) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ τ i ≤ τ k), (τ k - τ i))) := by
  rw [dimH_weightedPadicLiminfApproxSet_eq_liminfDimFormula p hS₀ hτ_gt hτ_lt hgrow,
    liminfDimFormula_one_eq_ciInf]

/-- Exact Hausdorff dimension of the one-dimensional $p$-adic liminf approximation set
`padicLiminfApproxSet p S τ` on `ℤ_[p]` for `1 < τ < h_S`. -/
theorem dimH_padicLiminfApproxSet_eq
    {S : ℕ → ℕ} {τ h_S : ℝ}
    (hS₀ : 1 ≤ S 0) (hτ_gt : 1 < τ) (hτ_lt : τ < h_S)
    (hgrow : ∀ j, h_S ≤ (S (j + 1) : ℝ) / (S j : ℝ)) :
    let α_S := Filter.limsup (fun j ↦ (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)) atTop
    dimH (padicLiminfApproxSet p S τ) = ENNReal.ofReal ((1 / τ) * (1 - α_S * (τ - 1))) := by
  rw [dimH_padicLiminfApproxSet_eq_dimH_weighted p S τ,
    dimH_weightedPadicLiminfApproxSet_eq_liminfDimFormula p hS₀
      (fun _ : Unit ↦ hτ_gt) (fun _ : Unit ↦ hτ_lt) hgrow,
    liminfDimFormula_unique]

private lemma limsup_cumLogRatio_max_one_eq {S : ℕ → ℕ} {h_S : ℝ}
    (hh_gt : 1 < h_S) (hS_pos : ∀ᶠ j in atTop, 1 ≤ S j)
    (hlim : h_S ≤ Filter.liminf (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) atTop) :
    Filter.limsup (cumLogRatio (fun j ↦ (p : ℝ) ^ max 1 (S j))) atTop =
      Filter.limsup (fun j ↦ (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)) atTop := by
  let b : ℕ → ℝ := fun j ↦ (p : ℝ) ^ max 1 (S j)
  let u : ℕ → ℝ := cumLogRatio b
  let v : ℕ → ℝ := fun j ↦ (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  have hb_one : ∀ᶠ j in atTop, 1 < b j := Filter.Eventually.of_forall fun j ↦
    one_lt_pow₀ hp_gt (by positivity)
  have hbdd_ratio : Filter.IsBoundedUnder (· ≥ ·) atTop (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun j ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩
  have hh'₁ : 1 < (1 + h_S) / 2 := by linarith
  have hh'₂ : (1 + h_S) / 2 < h_S := by linarith
  have hratio_evt : ∀ᶠ j in atTop, (1 + h_S) / 2 ≤ (S (j + 1) : ℝ) / (S j : ℝ) :=
    (Filter.eventually_lt_of_lt_liminf (hh'₂.trans_le hlim) hbdd_ratio).mono fun _ h ↦ h.le
  have hevt_grow : ∀ᶠ j in atTop, 1 < b j ∧ (1 + h_S) / 2 ≤ growthRatio b j := by
    filter_upwards [hb_one, hS_pos, (tendsto_add_atTop_nat 1).eventually hS_pos, hratio_evt]
      with j hj1 hjS hjS1 hrat
    refine ⟨hj1, ?_⟩
    rw [growthRatio_def]
    have hm1 : max 1 (S j) = S j := max_eq_right hjS
    have hm2 : max 1 (S (j + 1)) = S (j + 1) := max_eq_right hjS1
    dsimp only [b]
    rw [hm1, hm2, Real.log_pow, Real.log_pow, mul_div_mul_right _ _ hlogp.ne']
    exact hrat
  have hlogb_atTop : Tendsto (fun j ↦ Real.log (b j)) atTop atTop :=
    tendsto_log_atTop_of_eventually_growthRatio_ge hh'₁ hevt_grow
  have hS_atTop : Tendsto (fun j ↦ (S j : ℝ)) atTop atTop := by
    have hdiv : Tendsto (fun j ↦ Real.log (b j) / Real.log (p : ℝ)) atTop atTop :=
      hlogb_atTop.atTop_div_const hlogp
    refine hdiv.congr' ?_
    filter_upwards [hS_pos] with j hj
    dsimp only [b]
    rw [max_eq_right hj, Real.log_pow, mul_div_cancel_right₀ _ hlogp.ne']
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hS_pos
  set C : ℝ := ∑ i ∈ Finset.range N, (((max 1 (S i) : ℕ) : ℝ) - (S i : ℝ))
  have hC_zero : Tendsto (fun j ↦ C / (S j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hS_atTop
  have heq_evt : ∀ᶠ j in atTop, u j - v j = C / (S j : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop N] with j hj
    have hj1 : 1 ≤ S j := hN j hj
    have hu : u j = (∑ i ∈ Finset.range j, ((max 1 (S i) : ℕ) : ℝ)) / (S j : ℝ) := by
      dsimp only [u, b]
      rw [cumLogRatio_padicPow_eq p (fun m ↦ max 1 (S m)) j, max_eq_right hj1]
    rw [hu]
    dsimp only [v]
    rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico _ hj,
      Finset.sum_Ico_eq_sum_range]
    have htail_zero : ∑ x ∈ Finset.range (j - N),
        (((max 1 (S (N + x)) : ℕ) : ℝ) - (S (N + x) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [max_eq_right (hN (N + x) (Nat.le_add_right N x)), sub_self]
    rw [htail_zero, add_zero]
  have hbdd_u := isBoundedUnder_cumLogRatio hh'₁ hevt_grow
  have hcob_u := isCoboundedUnder_cumLogRatio hh'₁ hevt_grow
  have hbdd_v : Filter.IsBoundedUnder (· ≤ ·) atTop v := by
    obtain ⟨M, hM⟩ := hbdd_u
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.eventually_map.mp hM)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp heq_evt
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hC_zero).1 (-1) (by norm_num))
    refine ⟨M + 1, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨max K (max N₁ N₂),
      fun j hj ↦ ?_⟩)⟩
    have h1 := hK j ((le_max_left _ _).trans hj)
    have h2 := hN₁ j ((le_max_left _ _).trans ((le_max_right _ _).trans hj))
    have h3 := hN₂ j ((le_max_right _ _).trans ((le_max_right _ _).trans hj))
    linarith
  have hcob_v : Filter.IsCoboundedUnder (· ≤ ·) atTop v := by
    obtain ⟨M, hM⟩ := hcob_u
    refine ⟨M - 1, fun a ha ↦ ?_⟩
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.eventually_map.mp ha)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp heq_evt
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hC_zero).2 1 (by norm_num))
    have ha1 : M ≤ a + 1 := hM (a + 1) (Filter.eventually_map.mpr (Filter.eventually_atTop.mpr
      ⟨max K (max N₁ N₂), fun j hj ↦ by
        have h1 := hK j ((le_max_left _ _).trans hj)
        have h2 := hN₁ j ((le_max_left _ _).trans ((le_max_right _ _).trans hj))
        have h3 := hN₂ j ((le_max_right _ _).trans ((le_max_right _ _).trans hj))
        linarith⟩))
    linarith
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    suffices Filter.limsup u atTop - ε ≤ Filter.limsup v atTop by linarith
    refine Filter.le_limsup_of_le hbdd_v fun a ha ↦ ?_
    have hlim_u : Filter.limsup u atTop ≤ a + ε := Filter.limsup_le_of_le hcob_u (by
      filter_upwards [heq_evt, (tendsto_order.mp hC_zero).2 ε hε, ha] with j hj1 hj2 hj3
      linarith)
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    suffices Filter.limsup v atTop - ε ≤ Filter.limsup u atTop by linarith
    refine Filter.le_limsup_of_le hbdd_u fun a ha ↦ ?_
    have hlim_v : Filter.limsup v atTop ≤ a + ε := Filter.limsup_le_of_le hcob_v (by
      filter_upwards [heq_evt, (tendsto_order.mp hC_zero).1 (-ε) (neg_lt_zero.mpr hε), ha]
        with j hj1 hj2 hj3
      linarith)
    linarith

/-- Eventual weighted $p$-adic Hausdorff dimension equality under `∀ᶠ j in atTop, 1 ≤ S j`
and `h_S ≤ Filter.liminf (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) atTop`. -/
theorem dimH_eventuallyWeightedPadicLiminfApproxSet_eq
    {ι : Type*} [Fintype ι] [Nonempty ι] {S : ℕ → ℕ} {τ : ι → ℝ} {h_S : ℝ}
    (hS_pos : ∀ᶠ j in atTop, 1 ≤ S j)
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h_S)
    (hlim : h_S ≤ Filter.liminf (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) atTop) :
    let α_S := Filter.limsup (fun j ↦ (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)) atTop
    dimH (eventuallyWeightedPadicLiminfApproxSet p S τ) =
      ENNReal.ofReal (⨅ k : ι, (1 / τ k) * ((Fintype.card ι : ℝ) - α_S * ∑ i, (τ i - 1) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ τ i ≤ τ k), (τ k - τ i))) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hh_gt : 1 < h_S := (hτ_gt i₀).trans (hτ_lt i₀)
  let S' : ℕ → ℕ+ := fun j ↦ (S j).toPNat'
  let β : ℕ+ → ℝ := fun k ↦ (p : ℝ) ^ (k : ℕ)
  let P : ι → ℕ+ → Set ℤ_[p] := fun _ k ↦ padicRatSet p k
  have hcoe : ∀ m, (S' m : ℕ) = max 1 (S m) := fun m ↦ by
    dsimp only [S']; rw [Nat.toPNat'_coe]; split_ifs with h <;> omega
  have hβS : (β ∘ S') = (fun m ↦ (p : ℝ) ^ max 1 (S m)) := by
    ext m; dsimp only [Function.comp_def, β]; rw [hcoe m]
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hβ_one : ∀ᶠ j in atTop, 1 < β (S' j) := Filter.Eventually.of_forall fun j ↦
    one_lt_pow₀ hp_gt (PNat.ne_zero (S' j))
  have hbdd_ratio : Filter.IsBoundedUnder (· ≥ ·) atTop (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun j ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩
  have hgrowth' : ∀ h' < h_S, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S') j := by
    intro h' hh'₁ _
    have hlt := Filter.eventually_lt_of_lt_liminf (hh'₁.trans_le hlim) hbdd_ratio
    filter_upwards [hS_pos, (tendsto_add_atTop_nat 1).eventually hS_pos, hlt] with j hj hj1 hr
    rw [hβS, growthRatio_padicPow_eq p (fun m ↦ max 1 (S m)) j,
      max_eq_right hj, max_eq_right hj1]
    exact hr.le
  borelize ℤ_[p]
  rw [eventuallyWeightedPadicLiminfApproxSet_eq_eventuallyLiminfApproxSet p hS_pos τ]
  have hmain := dimH_eventuallyLiminfApproxSet_eq_of_isWeakAbstractRationalSystem
    (F := fun _ : ι ↦ ℤ_[p])
    (fun _ ↦ PadicInt.totallyBounded_univ p)
    (fun _ ↦ isOpenBallAhlforsRegularWith_padicHaarMeasure p)
    (fun _ ↦ isWeakAbstractRationalSystem_padicRatSet p)
    hβ_one hτ_gt hτ_lt hgrowth'
  have hlim_eq : Filter.limsup (cumLogRatio (β ∘ S')) atTop =
      Filter.limsup (fun j ↦ (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)) atTop := by
    rw [hβS]
    exact limsup_cumLogRatio_max_one_eq p hh_gt hS_pos hlim
  rw [hmain, hlim_eq, liminfDimFormula_one_eq_ciInf]

/-- Eventual one-dimensional $p$-adic Hausdorff dimension equality under `∀ᶠ j in atTop, 1 ≤ S j`
and `h_S ≤ Filter.liminf (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) atTop`. -/
theorem dimH_eventuallyPadicLiminfApproxSet_eq
    {S : ℕ → ℕ} {τ h_S : ℝ}
    (hS_pos : ∀ᶠ j in atTop, 1 ≤ S j)
    (hτ_gt : 1 < τ) (hτ_lt : τ < h_S)
    (hlim : h_S ≤ Filter.liminf (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) atTop) :
    let α_S := Filter.limsup (fun j ↦ (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)) atTop
    dimH (eventuallyPadicLiminfApproxSet p S τ) =
      ENNReal.ofReal ((1 / τ) * (1 - α_S * (τ - 1))) := by
  rw [dimH_eventuallyPadicLiminfApproxSet_eq_dimH_eventuallyWeighted p S τ,
    dimH_eventuallyWeightedPadicLiminfApproxSet_eq p hS_pos
      (fun _ : Unit ↦ hτ_gt) (fun _ : Unit ↦ hτ_lt) hlim,
    ← liminfDimFormula_one_eq_ciInf, liminfDimFormula_unique]

/-- Convergent-ratio specialization of `dimH_weightedPadicLiminfApproxSet_eq` when
`((S (j + 1) : ℝ) / (S j : ℝ)) → k` (`α_S = 1 / (k - 1)`). -/
theorem dimH_weightedPadicLiminfApproxSet_eq_of_tendsto
    {ι : Type*} [Fintype ι] [Nonempty ι] {S : ℕ → ℕ} {τ : ι → ℝ} {k h_S : ℝ}
    (hS₀ : 1 ≤ S 0) (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h_S)
    (hgrow : ∀ j, h_S ≤ (S (j + 1) : ℝ) / (S j : ℝ))
    (htend : Tendsto (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) atTop (𝓝 k)) :
    dimH (weightedPadicLiminfApproxSet p S τ) =
      ENNReal.ofReal (⨅ m : ι, (1 / τ m) * ((Fintype.card ι : ℝ) -
        (1 / (k - 1)) * ∑ i, (τ i - 1) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ τ i ≤ τ m), (τ m - τ i))) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hh_gt : 1 < h_S := (hτ_gt i₀).trans (hτ_lt i₀)
  have hS_pos : ∀ j, 1 ≤ S j := fun j ↦ (seq_pos_and_strictMono_of_ratio_ge hS₀ hh_gt hgrow j).1
  have hk_ge : h_S ≤ k := ge_of_tendsto htend (Filter.Eventually.of_forall hgrow)
  have hk_gt : 1 < k := hh_gt.trans_le hk_ge
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hβ_one : ∀ᶠ j in atTop, 1 < (p : ℝ) ^ S j :=
    Filter.Eventually.of_forall fun j ↦ one_lt_pow₀ hp_gt (Nat.pos_iff_ne_zero.mp (hS_pos j))
  have htend_growth : Tendsto (growthRatio (fun j ↦ (p : ℝ) ^ S j)) atTop (𝓝 k) :=
    htend.congr fun j ↦ (growthRatio_padicPow_eq p S j).symm
  have hlim_eq : Filter.limsup (fun j ↦ (∑ i ∈ Finset.range j, (S i : ℝ)) / (S j : ℝ)) atTop =
      1 / (k - 1) := by
    rw [← limsup_cumLogRatio_padicPow_eq p S]
    exact limsup_cumLogRatio_eq_of_tendsto_growthRatio hk_gt hβ_one htend_growth
  simpa only [hlim_eq] using dimH_weightedPadicLiminfApproxSet_eq p hS₀ hτ_gt hτ_lt hgrow

/-- Convergent-ratio specialization of `dimH_padicLiminfApproxSet_eq` when
`((S (j + 1) : ℝ) / (S j : ℝ)) → k` (`α_S = 1 / (k - 1)`). -/
theorem dimH_padicLiminfApproxSet_eq_of_tendsto
    {S : ℕ → ℕ} {τ k h_S : ℝ}
    (hS₀ : 1 ≤ S 0) (hτ_gt : 1 < τ) (hτ_lt : τ < h_S)
    (hgrow : ∀ j, h_S ≤ (S (j + 1) : ℝ) / (S j : ℝ))
    (htend : Tendsto (fun j ↦ (S (j + 1) : ℝ) / (S j : ℝ)) atTop (𝓝 k)) :
    dimH (padicLiminfApproxSet p S τ) =
      ENNReal.ofReal ((1 / τ) * (1 - (1 / (k - 1)) * (τ - 1))) := by
  rw [dimH_padicLiminfApproxSet_eq_dimH_weighted p S τ,
    dimH_weightedPadicLiminfApproxSet_eq_of_tendsto p hS₀
      (fun _ : Unit ↦ hτ_gt) (fun _ : Unit ↦ hτ_lt) hgrow htend,
    ← liminfDimFormula_one_eq_ciInf, liminfDimFormula_unique]

end PadicDimensionTheorems

end Papers.arxiv_2309_13338
