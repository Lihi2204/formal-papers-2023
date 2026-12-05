module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zheng, "Twisted recurrence for
   dynamical systems with exponential decay of correlations", arXiv:2301.04736,
   https://arxiv.org/abs/2301.04736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2301_04736.Defs
public import Papers.arxiv_2301_04736.SymbolicModels

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

/-!
# Dyadic Bernoulli and Middle-Third Cantor Models on `[0, 1]`

Specializations of the generic symbolic digit coding from `SymbolicModels` to dyadic Bernoulli
`(1 - w, w)` measures and the canonical middle-third Cantor measure on `I := Set.Icc (0 : ℝ) 1`,
providing concrete intended-domain witnesses and sharp counterexamples for Jiajie Zheng's paper
*"Twisted recurrence for dynamical systems with exponential decay of correlations"*
(`arXiv:2301.04736`), formalized under standard Lean axioms.

## Main declarations

- **Dyadic Bernoulli `(1 - w, w)` model**: `dyadicBernoulliMeasure`, `dyadicBernoulliMeasure_def`,
  `nullSingletonClass_dyadicBernoulliMeasure`, `hasBallRadiusProperty_dyadicBernoulliMeasure`,
  `measurePreserving_betaMapI_dyadicBernoulliMeasure`,
  `hasL1BVCorrelationDecay_dyadicBernoulliMeasure`, `dyadicCylinderIcc`,
  `dyadicCylinderIcc_def`, `mem_dyadicCylinderIcc_iff`, `iUnion_dyadicCylinderIcc_eq_univ`,
  `dyadicCylinderIcc_eq_cylIccGen`, `digitMap_mem_dyadicCylinderIcc`,
  `dyadicBernoulliMeasure_cylinder`, `isUpperAhlforsRegular_dyadicBernoulliMeasure`,
  `support_dyadicBernoulliMeasure`, `dyadicBernoulliMeasure_half_eq_restrictIccVolume`.
- **Middle-third Cantor measure**: `middleThirdCantorMeasure`, `middleThirdCantorMeasure_def`,
  `hasBallRadiusProperty_middleThirdCantorMeasure`,
  `measurePreserving_betaMapI_middleThirdCantorMeasure`,
  `hasL1BVCorrelationDecay_middleThirdCantorMeasure`, `isAhlforsRegular_middleThirdCantorMeasure`,
  `isUpperAhlforsRegular_middleThirdCantorMeasure`, `half_notMem_support_middleThirdCantorMeasure`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2301_04736

/-! ### Dyadic Bernoulli `(1 - w, w)` Specialization -/

section DyadicBernoulli

private lemma exists_inv_pow_le_and_le {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx0 : 0 < x)
    (hx1 : x ≤ 1) : ∃ n : ℕ, r ^ (n + 1) ≤ x ∧ x ≤ r ^ n := by
  rcases eq_or_lt_of_le hx1 with rfl | _
  · exact ⟨0, by simpa using hr1.le, by simp⟩
  · obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).eventually
      (gt_mem_nhds hx0)).exists
    have h_ind : ∀ k : ℕ, r ^ k ≤ x → ∃ n : ℕ, r ^ (n + 1) ≤ x ∧ x ≤ r ^ n := fun k ↦ by
      induction k with
      | zero => intro hk; rw [pow_zero] at hk; linarith
      | succ m ih =>
        intro hm; rcases le_or_gt x (r ^ m) with h | h
        · exact ⟨m, hm, h⟩
        · exact ih h.le
    exact h_ind K hK.le

private lemma rpow_nat_comm {a : ℝ} (ha : 0 ≤ a) (s : ℝ) (n : ℕ) : (a ^ s) ^ n = (a ^ n) ^ s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha, Real.rpow_natCast]

/-- Dyadic Bernoulli measure on `I` assigning weight `w` to digit `1` and `1 - w` to digit `0`. -/
noncomputable def dyadicBernoulliMeasure (w : I) : Measure I :=
  symbolicMeasure 2 0 1 (by decide) (by decide) (by decide) w

/-- Definitional unfolding of `dyadicBernoulliMeasure`. -/
theorem dyadicBernoulliMeasure_def (w : I) :
    dyadicBernoulliMeasure w =
      symbolicMeasure 2 0 1 (by decide) (by decide) (by decide) w := rfl

/-- `dyadicBernoulliMeasure w` is a probability measure on `I`. -/
instance instIsProbabilityMeasureDyadicBernoulliMeasure (w : I) :
    IsProbabilityMeasure (dyadicBernoulliMeasure w) := by
  rw [dyadicBernoulliMeasure_def]; infer_instance

/-- When `w ∈ (0, 1)`, `dyadicBernoulliMeasure w` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_dyadicBernoulliMeasure {w : I} (hw : (w : ℝ) ∈ Set.Ioo 0 1) :
    NullSingletonClass (dyadicBernoulliMeasure w) :=
  nullSingletonClass_symbolicMeasure (by decide) (by decide) (by decide) hw

/-- When `w ∈ (0, 1)`, `dyadicBernoulliMeasure w` satisfies `HasBallRadiusProperty`. -/
theorem hasBallRadiusProperty_dyadicBernoulliMeasure {w : I} (hw : (w : ℝ) ∈ Set.Ioo 0 1) :
    HasBallRadiusProperty (dyadicBernoulliMeasure w) :=
  hasBallRadiusProperty_symbolicMeasure (by decide) (by decide) (by decide) hw

/-- When `w ∈ (0, 1)`, `betaMapI 2` preserves `dyadicBernoulliMeasure w`. -/
theorem measurePreserving_betaMapI_dyadicBernoulliMeasure {w : I} (hw : (w : ℝ) ∈ Set.Ioo 0 1) :
    MeasurePreserving (betaMapI 2) (dyadicBernoulliMeasure w) (dyadicBernoulliMeasure w) :=
  measurePreserving_betaMapI_symbolicMeasure (by decide) (by decide) (by decide) hw

/-- When `w ∈ (0, 1)`, `(dyadicBernoulliMeasure w, betaMapI 2)` has exponential `L¹`-vs-`BV`
correlation decay with rate `2 * (max w (1 - w)) ^ n`. -/
theorem hasL1BVCorrelationDecay_dyadicBernoulliMeasure {w : I} (hw : (w : ℝ) ∈ Set.Ioo 0 1) :
    HasL1BVCorrelationDecay (dyadicBernoulliMeasure w) (betaMapI 2)
      (fun n ↦ 2 * (max (w : ℝ) (1 - w)) ^ n) :=
  hasL1BVCorrelationDecay_symbolicMeasure (by decide) (by decide) (by decide) hw

/-- The closed dyadic cylinder interval of length `2⁻ⁿ` indexed by `τ : Fin n → Bool`. -/
noncomputable def dyadicCylinderIcc (n : ℕ) (τ : Fin n → Bool) : Set I :=
  Subtype.val ⁻¹' Set.Icc
    (∑ k : Fin n, (if τ k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k.1 + 1))
    (∑ k : Fin n, (if τ k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k.1 + 1) + (2 : ℝ)⁻¹ ^ n)

/-- Definitional unfolding of `dyadicCylinderIcc`. -/
theorem dyadicCylinderIcc_def (n : ℕ) (τ : Fin n → Bool) :
    dyadicCylinderIcc n τ =
      Subtype.val ⁻¹' Set.Icc
        (∑ k : Fin n, (if τ k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k.1 + 1))
        (∑ k : Fin n, (if τ k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k.1 + 1) + (2 : ℝ)⁻¹ ^ n) := rfl

/-- Membership characterization for `dyadicCylinderIcc`. -/
@[simp, grind =]
theorem mem_dyadicCylinderIcc_iff {n : ℕ} {τ : Fin n → Bool} {x : I} :
    x ∈ dyadicCylinderIcc n τ ↔
      (x : ℝ) ∈ Set.Icc
        (∑ k : Fin n, (if τ k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k.1 + 1))
        (∑ k : Fin n, (if τ k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k.1 + 1) + (2 : ℝ)⁻¹ ^ n) :=
  Iff.rfl

/-- Identification of `dyadicCylinderIcc n τ` with the generic cylinder interval
`cylIccGen 2 (boolDigit 0 1) n τ`. -/
theorem dyadicCylinderIcc_eq_cylIccGen (n : ℕ) (τ : Fin n → Bool) :
    dyadicCylinderIcc n τ = cylIccGen 2 (boolDigit 0 1) n τ := by
  ext x
  simp only [mem_dyadicCylinderIcc_iff, mem_cylIccGen_iff, cylLeftGen_def, Set.mem_Icc,
    Nat.cast_ofNat]
  have hleft :
      (∑ k : Fin n, (if τ k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k.1 + 1)) =
        ∑ k : Fin n, (boolDigit 0 1 (τ k) : ℝ) / (2 : ℝ) ^ (k.1 + 1) :=
    Finset.sum_congr rfl fun k _ ↦ by
      cases τ k <;> simp [boolDigit_false, boolDigit_true]
  rw [hleft]

/-- Any binary sequence `ω : ℕ → Bool` maps into its own `n`-th dyadic cylinder interval. -/
theorem digitMap_mem_dyadicCylinderIcc (n : ℕ) (ω : ℕ → Bool) :
    digitMap 2 0 1 (by decide) (by decide) (by decide) ω ∈
      dyadicCylinderIcc n (fun k ↦ ω k.1) := by
  rw [dyadicCylinderIcc_eq_cylIccGen, mem_cylIccGen_iff, coe_digitMap, digitSeq_eq_digitSeqGen]
  exact digitSeqGen_mem_Icc_of_mem_cyl (by decide : 2 ≤ 2) (boolDigit 0 1)
    (boolDigit_lt (b := 2) (by decide) (by decide)) (show ω ∈ cylSetGen n (fun k ↦ ω k.1) from
      fun _ ↦ rfl)

private def boolCode (n : ℕ) (τ : Fin n → Bool) : ℕ :=
  baseCode 2 n (fun k ↦ if τ k then 1 else 0)

private lemma boolCode_injective (n : ℕ) : Function.Injective (boolCode n) := fun τ₁ τ₂ h ↦ by
  have h1 := baseCode_injective 2 n h
  ext k; have hk := congrFun h1 k; cases h1' : τ₁ k <;> cases h2' : τ₂ k <;> simp_all

private lemma dyadic_left_eq_boolCode_div (n : ℕ) (τ : Fin n → Bool) :
    (∑ k : Fin n, (if τ k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k.1 + 1)) =
      (boolCode n τ : ℝ) / (2 : ℝ) ^ n := by
  have h1 := cylLeftGen_fin_eq_div n (fun k ↦ if τ k then (1 : Fin 2) else 0)
  push_cast at h1; rw [boolCode, ← h1, cylLeftGen_def]
  exact Finset.sum_congr rfl fun k _ ↦ by cases τ k <;> simp

/-- For every `n`, the `n`-th dyadic cylinder intervals cover `I`. -/
theorem iUnion_dyadicCylinderIcc_eq_univ (n : ℕ) :
    (⋃ τ : Fin n → Bool, dyadicCylinderIcc n τ) = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let m : ℕ := if (x : ℝ) = 1 then 2 ^ n - 1 else Nat.floor ((x : ℝ) * (2 : ℝ) ^ n)
  have hm_lt : m < 2 ^ n := by
    by_cases hx1 : (x : ℝ) = 1
    · simp only [m, hx1, ↓reduceIte]; exact Nat.sub_lt (by positivity) zero_lt_one
    · simp only [m, hx1, ↓reduceIte]
      exact Nat.cast_lt (α := ℝ) |>.mp (by
        push_cast; exact (Nat.floor_le (mul_nonneg x.2.1 h2n_pos.le)).trans_lt
          (by nlinarith [lt_of_le_of_ne x.2.2 hx1]))
  obtain ⟨u, hu⟩ := exists_baseCode_eq (by decide : 0 < 2) n m hm_lt
  let τ : Fin n → Bool := fun k ↦ (u k).1 = 1
  have hu_eq : (fun k ↦ if τ k then (1 : Fin 2) else 0) = u := by
    funext k
    have hk2 := (u k).2
    dsimp only [τ]
    split_ifs with h
    · exact Fin.ext (by simp [decide_eq_true_eq.mp h])
    · refine Fin.ext ?_
      rw [Fin.val_zero]
      have hne1 : (u k).1 ≠ 1 := by simpa [decide_eq_true_eq] using h
      omega
  refine ⟨τ, ?_⟩
  rw [mem_dyadicCylinderIcc_iff, Set.mem_Icc, dyadic_left_eq_boolCode_div,
    show boolCode n τ = m from by rw [boolCode, hu_eq, hu], inv_pow, inv_eq_one_div, ← add_div]
  by_cases hx1 : (x : ℝ) = 1
  · simp only [m, hx1, ↓reduceIte]; rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_one]
    push_cast; exact ⟨(div_le_one h2n_pos).mpr (by linarith),
      by rw [show (2 : ℝ) ^ n - 1 + 1 = (2 : ℝ) ^ n by ring, div_self h2n_pos.ne']⟩
  · simp only [m, hx1, ↓reduceIte]
    exact ⟨(div_le_iff₀ h2n_pos).mpr (Nat.floor_le (mul_nonneg x.2.1 h2n_pos.le)),
      (le_div_iff₀ h2n_pos).mpr (Nat.lt_floor_add_one ((x : ℝ) * (2 : ℝ) ^ n)).le⟩

/-- Exact measure of a dyadic cylinder interval `dyadicCylinderIcc n τ` under
`dyadicBernoulliMeasure w` for `w ∈ (0, 1)`. -/
theorem dyadicBernoulliMeasure_cylinder {w : I} (hw : (w : ℝ) ∈ Set.Ioo 0 1) (n : ℕ)
    (τ : Fin n → Bool) :
    dyadicBernoulliMeasure w (dyadicCylinderIcc n τ) =
      ∏ k : Fin n, (if τ k then ENNReal.ofReal (w : ℝ) else ENNReal.ofReal (1 - (w : ℝ))) := by
  have hns : NullSingletonClass ((Measure.infinitePi fun _ : ℕ ↦
      ProbabilityTheory.bernoulliMeasure true false w).map
      (digitMapGen (by decide : 2 ≤ 2) (boolDigit 0 1)
        (boolDigit_lt (b := 2) (by decide) (by decide)))) := by
    simpa only [dyadicBernoulliMeasure_def, symbolicMeasure_def, digitMap_eq_digitMapGen,
      bernoulliSeqMeasure_def] using nullSingletonClass_dyadicBernoulliMeasure hw
  have hd_meas : Measurable (digitMapGen (by decide : 2 ≤ 2) (boolDigit 0 1)
      (boolDigit_lt (b := 2) (by decide) (by decide))) :=
    measurable_digitMapGen (by decide) (boolDigit 0 1)
      (boolDigit_lt (b := 2) (by decide) (by decide))
  have hcyl_meas : MeasurableSet (dyadicCylinderIcc n τ) := by
    rw [dyadicCylinderIcc_def]
    exact isClosed_Icc.measurableSet.preimage measurable_subtype_coe
  rw [dyadicBernoulliMeasure_def, symbolicMeasure_def, digitMap_eq_digitMapGen,
    bernoulliSeqMeasure_def, Measure.map_apply hd_meas hcyl_meas, dyadicCylinderIcc_eq_cylIccGen,
    measure_preimage_cylIccGen (by decide) (boolDigit 0 1) (boolDigit_injective (by decide))
      (boolDigit_lt (b := 2) (by decide) (by decide)) _ hns,
    measure_cylSetGen]
  exact Finset.prod_congr rfl fun k _ ↦ bernoulliMeasure_singleton w (τ k)

/-- For `w ∈ (0, 1)`, `dyadicBernoulliMeasure w` is upper Ahlfors `s`-regular with exponent
`s = -log (max w (1 - w)) / log 2`. -/
theorem isUpperAhlforsRegular_dyadicBernoulliMeasure {w : I} (hw : (w : ℝ) ∈ Set.Ioo 0 1) :
    IsUpperAhlforsRegular (dyadicBernoulliMeasure w)
      (-Real.log (max (w : ℝ) (1 - w)) / Real.log 2) := by
  let M : ℝ := max (w : ℝ) (1 - w); let s : ℝ := -Real.log M / Real.log 2
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (by
    rcases le_total (w : ℝ) (1 - w) with h | h <;> [rw [show M = 1 - w from max_eq_right h];
      rw [show M = w from max_eq_left h]] <;> linarith)
  have hM_lt1 : M < 1 := max_lt hw.2 (by linarith [hw.1])
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs_pos : 0 < s := div_pos (neg_pos.mpr (Real.log_neg hM_pos hM_lt1)) hlog2
  refine ⟨hs_pos, 3 * (2 : ℝ) ^ s, by positivity, fun x _ r hr ↦ ?_⟩
  obtain ⟨n, hn_le, hn_hi⟩ :=
    exists_inv_pow_le_and_le (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) hr.1 hr.2
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let m : ℕ := Nat.floor ((x : ℝ) * (2 : ℝ) ^ n)
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun τ ↦ (m : ℤ) - 1 ≤ (boolCode n τ : ℤ) ∧ (boolCode n τ : ℤ) ≤ m + 1)
  have hS_card : S.card ≤ 3 := by
    let T : Finset ℤ := {(m : ℤ) - 1, (m : ℤ), (m : ℤ) + 1}
    exact (Finset.card_image_of_injective S fun _ _ h ↦ boolCode_injective n (Int.ofNat.inj h)
      ).symm.trans_le ((Finset.card_le_card (fun z hz ↦ by
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hz; have := Finset.mem_filter.mp hτ
        simp only [T, Finset.mem_insert, Finset.mem_singleton]; omega :
        S.image (fun τ ↦ (boolCode n τ : ℤ)) ⊆ T)).trans ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  have hball_sub : Metric.ball x r ⊆ ⋃ τ ∈ S, dyadicCylinderIcc n τ := fun y hy ↦ by
    obtain ⟨τ, hτ⟩ := Set.mem_iUnion.mp (iUnion_dyadicCylinderIcc_eq_univ n ▸ Set.mem_univ y)
    refine Set.mem_iUnion₂.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hτ⟩
    rw [mem_dyadicCylinderIcc_iff, Set.mem_Icc, dyadic_left_eq_boolCode_div, inv_pow,
      inv_eq_one_div, ← add_div] at hτ
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hy
    rw [inv_pow, inv_eq_one_div] at hn_hi
    have hL := (div_le_iff₀ h2n_pos).mp hτ.1; have hU := (le_div_iff₀ h2n_pos).mp hτ.2
    have hy1 := (div_lt_iff₀ h2n_pos).mp
      (by rw [neg_div]; linarith [hy.1, hn_hi] : (-1 : ℝ) / (2 : ℝ) ^ n < y - x)
    have hy2 := (lt_div_iff₀ h2n_pos).mp
      (by linarith [hy.2, hn_hi] : (y : ℝ) - x < 1 / (2 : ℝ) ^ n)
    have hm1 := Nat.floor_le (mul_nonneg x.2.1 h2n_pos.le)
    have hm2 := Nat.lt_floor_add_one ((x : ℝ) * (2 : ℝ) ^ n)
    have h1 : (m : ℤ) - 2 < (boolCode n τ : ℤ) := by
      exact_mod_cast (show ((m : ℤ) : ℝ) - 2 < ((boolCode n τ : ℤ) : ℝ) from by
        push_cast; linarith)
    have h2 : (boolCode n τ : ℤ) < (m : ℤ) + 2 := by
      exact_mod_cast (show ((boolCode n τ : ℤ) : ℝ) < ((m : ℤ) : ℝ) + 2 from by
        push_cast; linarith)
    exact ⟨by omega, by omega⟩
  have hcyl_le : ∀ τ : Fin n → Bool,
      dyadicBernoulliMeasure w (dyadicCylinderIcc n τ) ≤ ENNReal.ofReal (M ^ n) := fun τ ↦ by
    rw [dyadicBernoulliMeasure_cylinder hw]
    refine (Finset.prod_le_prod fun k _ ↦ ?_).trans_eq (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hM_pos.le])
    cases τ k
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · simp only [↓reduceIte]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hpow_eq : ((2 : ℝ)⁻¹) ^ s = M := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.log_inv,
      show -Real.log 2 * s = Real.log M by dsimp [s]; field_simp [hlog2.ne'], Real.exp_log hM_pos]
  have hMn_le : M ^ n ≤ (2 : ℝ) ^ s * r ^ s := calc
    M ^ n = ((2 : ℝ)⁻¹ ^ n) ^ s := by rw [← hpow_eq, rpow_nat_comm (by norm_num)]
    _ ≤ (2 * r) ^ s :=
        Real.rpow_le_rpow (by positivity) (by rw [pow_succ'] at hn_le; linarith) hs_pos.le
    _ = (2 : ℝ) ^ s * r ^ s := Real.mul_rpow (by norm_num) hr.1.le
  calc dyadicBernoulliMeasure w (Metric.ball x r)
      ≤ dyadicBernoulliMeasure w (⋃ τ ∈ S, dyadicCylinderIcc n τ) := measure_mono hball_sub
    _ ≤ ∑ τ ∈ S, dyadicBernoulliMeasure w (dyadicCylinderIcc n τ) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ S, ENNReal.ofReal (M ^ n) := Finset.sum_le_sum fun τ _ ↦ hcyl_le τ
    _ ≤ ENNReal.ofReal (3 * M ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul, show ENNReal.ofReal (3 * M ^ n) =
          (3 : ℝ≥0∞) * ENNReal.ofReal (M ^ n) by
            rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ENNReal.ofReal_mul (by norm_num)]]
        gcongr; exact_mod_cast hS_card
    _ ≤ ENNReal.ofReal (3 * (2 : ℝ) ^ s * r ^ s) := ENNReal.ofReal_le_ofReal (by linarith [hMn_le])

/-- When `w ∈ (0, 1)`, the topological support of `dyadicBernoulliMeasure w` is all of `I`. -/
theorem support_dyadicBernoulliMeasure {w : I} (hw : (w : ℝ) ∈ Set.Ioo 0 1) :
    (dyadicBernoulliMeasure w).support = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true]; rw [Measure.mem_support_iff_forall]
  intro U hU; obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num)).eventually (gt_mem_nhds hr_pos)).exists
  obtain ⟨τ, hτ⟩ := Set.mem_iUnion.mp (iUnion_dyadicCylinderIcc_eq_univ n ▸ Set.mem_univ x)
  have hsub_ball : dyadicCylinderIcc n τ ⊆ Metric.ball x r := fun y hy ↦ by
    rw [mem_dyadicCylinderIcc_iff, Set.mem_Icc] at hτ hy
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hτ.2, hy.1, hn], by linarith [hτ.1, hy.2, hn]⟩
  have hpos_cyl : 0 < dyadicBernoulliMeasure w (dyadicCylinderIcc n τ) := by
    rw [pos_iff_ne_zero, dyadicBernoulliMeasure_cylinder hw, Finset.prod_ne_zero_iff]
    intro k _
    cases τ k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (ENNReal.ofReal_pos.mpr (by linarith [hw.2])).ne'
    · simp only [↓reduceIte]
      exact (ENNReal.ofReal_pos.mpr hw.1).ne'
  exact hpos_cyl.trans_le (measure_mono (hsub_ball.trans hr_sub))

/-- At `w = 1 / 2`, `dyadicBernoulliMeasure` equals normalized Lebesgue measure
`restrictIccVolume`. -/
theorem dyadicBernoulliMeasure_half_eq_restrictIccVolume :
    dyadicBernoulliMeasure ⟨1 / 2, by norm_num⟩ = restrictIccVolume := by
  let w : I := ⟨1 / 2, by norm_num⟩; let toFin2 : Bool → Fin 2 := fun c ↦ if c then 1 else 0
  have htoFin2_meas : Measurable toFin2 := Measurable.of_discrete
  have hmap1 : (ProbabilityTheory.bernoulliMeasure true false w).map toFin2 =
      uniformFinMeasure 2 := by
    refine Measure.ext_of_singleton fun a ↦ ?_
    rw [Measure.map_apply htoFin2_meas (MeasurableSet.singleton a), uniformFinMeasure_singleton]
    rcases (by omega : (a : ℕ) = 0 ∨ (a : ℕ) = 1) with ha | ha
    · obtain rfl : a = 0 := Fin.ext ha
      rw [show toFin2 ⁻¹' {(0 : Fin 2)} = {false} by ext c; cases c <;> simp [toFin2]]
      exact bernoulliMeasure_half_singleton false
    · obtain rfl : a = 1 := Fin.ext ha
      rw [show toFin2 ⁻¹' {(1 : Fin 2)} = {true} by ext c; cases c <;> simp [toFin2]]
      exact bernoulliMeasure_half_singleton true
  have _ := isProbabilityMeasure_uniformFinMeasure (by decide : 0 < 2)
  have hpi : (bernoulliSeqMeasure w).map (fun ω k ↦ toFin2 (ω k)) =
      Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure 2) := by
    rw [bernoulliSeqMeasure_def, Measure.infinitePi_map_pi _ (fun _ ↦ htoFin2_meas)]
    congr 1; ext1 _; exact hmap1
  let ψ : (ℕ → Fin 2) → I := digitMapGen (by decide : 2 ≤ 2) Fin.val (fun a ↦ a.2)
  let seqToFin2 : (ℕ → Bool) → (ℕ → Fin 2) := fun ω k ↦ toFin2 (ω k)
  have hcomp : digitMap 2 0 1 (by decide) (by decide) (by decide) = ψ ∘ seqToFin2 := by
    ext ω; change digitSeq 2 0 1 ω = digitSeqGen 2 Fin.val (fun k ↦ toFin2 (ω k))
    rw [digitSeq_def, digitSeqGen_def]; exact tsum_congr fun k ↦ by cases ω k <;> simp [toFin2]
  change (bernoulliSeqMeasure w).map (digitMap 2 0 1 (by decide) (by decide) (by decide)) = _
  rw [hcomp, ← Measure.map_map (g := ψ) (f := seqToFin2)
      (measurable_digitMapGen (by decide) Fin.val (fun a ↦ a.2))
      (Measurable.of_eval fun k ↦ htoFin2_meas.comp (measurable_pi_apply k)),
    hpi, map_uniformDigitMap_eq_restrictIccVolume (by decide)]

end DyadicBernoulli

/-! ### Middle-Third Cantor Measure Specialization -/

section MiddleThirdCantor

/-- The canonical middle-third Cantor measure on `I`, modeled as `symbolicMeasure 3 0 2 (1/2)`. -/
noncomputable def middleThirdCantorMeasure : Measure I :=
  symbolicMeasure 3 0 2 (by decide) (by decide) (by decide) ⟨1 / 2, by norm_num⟩

/-- Definitional unfolding of `middleThirdCantorMeasure`. -/
theorem middleThirdCantorMeasure_def :
    middleThirdCantorMeasure =
      symbolicMeasure 3 0 2 (by decide) (by decide) (by decide) ⟨1 / 2, by norm_num⟩ := rfl

/-- `middleThirdCantorMeasure` is a probability measure on `I`. -/
instance instIsProbabilityMeasureMiddleThirdCantorMeasure :
    IsProbabilityMeasure middleThirdCantorMeasure := by
  rw [middleThirdCantorMeasure_def]; infer_instance

/-- Singletons have measure zero under `middleThirdCantorMeasure`. -/
instance instNullSingletonClassMiddleThirdCantorMeasure :
    NullSingletonClass middleThirdCantorMeasure :=
  nullSingletonClass_symbolicMeasure (by decide) (by decide) (by decide)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)

/-- `middleThirdCantorMeasure` satisfies `HasBallRadiusProperty`. -/
theorem hasBallRadiusProperty_middleThirdCantorMeasure :
    HasBallRadiusProperty middleThirdCantorMeasure := NullSingletonClass.hasBallRadiusProperty

/-- `betaMapI 3` preserves `middleThirdCantorMeasure`. -/
theorem measurePreserving_betaMapI_middleThirdCantorMeasure :
    MeasurePreserving (betaMapI 3) middleThirdCantorMeasure middleThirdCantorMeasure :=
  measurePreserving_betaMapI_symbolicMeasure (by decide) (by decide) (by decide)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)

/-- `(middleThirdCantorMeasure, betaMapI 3)` has exponential `L¹`-vs-`BV` correlation decay with
rate `2 * (1 / 2) ^ n`. -/
theorem hasL1BVCorrelationDecay_middleThirdCantorMeasure :
    HasL1BVCorrelationDecay middleThirdCantorMeasure (betaMapI 3)
      (fun n ↦ 2 * (1 / 2 : ℝ) ^ n) := by
  have hdec := hasL1BVCorrelationDecay_symbolicMeasure (b := 3) (d₀ := 0) (d₁ := 2)
    (by decide) (by decide) (by decide) (w := ⟨1 / 2, by norm_num⟩) (by norm_num)
  rw [middleThirdCantorMeasure_def]
  simpa only [show max (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num] using hdec

private lemma cantor_sep_of_ne {ω₁ ω₂ : ℕ → Bool} {n : ℕ} (hneq : ∃ k : Fin n, ω₁ k.1 ≠ ω₂ k.1) :
    ((3 : ℝ)⁻¹) ^ n ≤ |digitSeq 3 0 2 ω₁ - digitSeq 3 0 2 ω₂| := by
  let τ₁ : Fin n → Bool := fun k ↦ ω₁ k.1; let τ₂ : Fin n → Bool := fun k ↦ ω₂ k.1
  have h1 := digitSeqGen_mem_Icc_of_mem_cyl (by decide : 2 ≤ 3) (boolDigit 0 2)
    (boolDigit_lt (b := 3) (by decide) (by decide)) (show ω₁ ∈ cylSetGen n τ₁ from fun _ ↦ rfl)
  have h2 := digitSeqGen_mem_Icc_of_mem_cyl (by decide : 2 ≤ 3) (boolDigit 0 2)
    (boolDigit_lt (b := 3) (by decide) (by decide)) (show ω₂ ∈ cylSetGen n τ₂ from fun _ ↦ rfl)
  have hsep := cylLeftGen_sep_of_ne_gap (by decide : 2 ≤ 3) (boolDigit 0 2)
    (boolDigit_injective (by decide)) (boolDigit_lt (b := 3) (by decide) (by decide)) (Δ := 2)
    (by omega) (fun a₁ a₂ h ↦ by
      cases a₁ <;> cases a₂ <;> simp [boolDigit_false, boolDigit_true] at h ⊢)
    (fun heq ↦ let ⟨k, hk⟩ := hneq; hk (congrFun heq k))
  rw [digitSeq_eq_digitSeqGen, digitSeq_eq_digitSeqGen]
  rcases hsep with h | h
  · rw [abs_sub_comm]; exact le_trans (by linarith [h1.2, h2.1]) (le_abs_self _)
  · exact le_trans (by linarith [h1.1, h2.2]) (le_abs_self _)

/-- `middleThirdCantorMeasure` is Ahlfors `(log 2 / log 3)`-regular on `I`. -/
theorem isAhlforsRegular_middleThirdCantorMeasure :
    IsAhlforsRegular middleThirdCantorMeasure (Real.log 2 / Real.log 3) := by
  let δ : ℝ := Real.log 2 / Real.log 3; have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hδ_pos : 0 < δ := div_pos (Real.log_pos (by norm_num)) hlog3
  let c : ℝ := max 4 ((6 : ℝ) ^ δ)
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h3_rpow : ((3 : ℝ)⁻¹) ^ δ = (2 : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.log_inv,
      show -Real.log 3 * δ = -Real.log 2 by dsimp [δ]; field_simp [hlog3.ne'],
      Real.exp_neg, Real.exp_log (by norm_num)]
  refine ⟨hδ_pos, c, hc_pos, fun x hx r hr ↦ ?_⟩
  let φ := digitMap 3 0 2 (by decide) (by decide) (by decide)
  have hφ_cont := continuous_digitMap 3 0 2 (by decide) (by decide) (by decide)
  have hφ_meas := measurable_digitMap 3 0 2 (by decide) (by decide) (by decide)
  obtain ⟨ω, rfl⟩ : x ∈ Set.range φ := by
    by_contra hx_not
    have hopen : IsOpen (Set.range φ)ᶜ := (isCompact_range hφ_cont).isClosed.isOpen_compl
    exact ((Measure.mem_support_iff_forall x).mp hx _ (hopen.mem_nhds hx_not)).ne' (by
      rw [middleThirdCantorMeasure_def, symbolicMeasure_def, Measure.map_apply hφ_meas
        hopen.measurableSet, show φ ⁻¹' (Set.range φ)ᶜ = ∅ by ext ω; simp, measure_empty])
  let w : I := ⟨1 / 2, by norm_num⟩
  have hcyl_half : ∀ (m : ℕ) (τ : Fin m → Bool),
      bernoulliSeqMeasure w (cylSetGen m τ) = ((2 : ℝ≥0∞)⁻¹) ^ m := fun m τ ↦ by
    have hterm : ∀ k : Fin m, ProbabilityTheory.bernoulliMeasure true false w {τ k} =
        (2 : ℝ≥0∞)⁻¹ := fun k ↦ bernoulliMeasure_half_singleton (τ k)
    rw [bernoulliSeqMeasure_def, measure_cylSetGen]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmap_ball : ∀ (U : Set I), MeasurableSet U →
      middleThirdCantorMeasure U = bernoulliSeqMeasure w (φ ⁻¹' U) := fun U hU ↦ by
    rw [middleThirdCantorMeasure_def, symbolicMeasure_def, Measure.map_apply hφ_meas hU]
  constructor
  · obtain ⟨n, hn_lo, hn_hi⟩ :=
      exists_inv_pow_le_and_le (by norm_num : (0 : ℝ) < 3⁻¹) (by norm_num) hr.1 hr.2
    let τ : Fin (n + 2) → Bool := fun k ↦ ω k.1
    have hsub_ball : cylSetGen (n + 2) τ ⊆ φ ⁻¹' Metric.ball (φ ω) r := fun ω' hω' ↦ by
      have h1 := digitSeqGen_mem_Icc_of_mem_cyl (by decide : 2 ≤ 3) (boolDigit 0 2)
        (boolDigit_lt (b := 3) (by decide) (by decide)) hω'
      have h2 := digitSeqGen_mem_Icc_of_mem_cyl (by decide : 2 ≤ 3) (boolDigit 0 2)
        (boolDigit_lt (b := 3) (by decide) (by decide))
        (show ω ∈ cylSetGen (n + 2) τ from fun _ ↦ rfl)
      have hdist : |(φ ω' : ℝ) - (φ ω : ℝ)| ≤ ((3 : ℝ)⁻¹) ^ (n + 2) := by
        rw [coe_digitMap, coe_digitMap, digitSeq_eq_digitSeqGen, digitSeq_eq_digitSeqGen]
        exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hlt : ((3 : ℝ)⁻¹) ^ (n + 2) < ((3 : ℝ)⁻¹) ^ (n + 1) :=
        by rw [pow_succ']; linarith [(by positivity : (0 : ℝ) < ((3 : ℝ)⁻¹) ^ (n + 1))]
      rw [Set.mem_preimage, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      exact hdist.trans_lt (hlt.trans_le hn_lo)
    have hr_pow : r ^ δ ≤ ((2 : ℝ)⁻¹) ^ n := (Real.rpow_le_rpow hr.1.le hn_hi hδ_pos.le).trans_eq
      (by rw [← rpow_nat_comm (by norm_num), h3_rpow])
    have hc_inv : c⁻¹ ≤ 1 / 4 :=
      (inv_le_comm₀ hc_pos (by norm_num)).mpr (by linarith [le_max_left 4 ((6 : ℝ) ^ δ)])
    calc ENNReal.ofReal (c⁻¹ * r ^ δ)
        ≤ ENNReal.ofReal ((1 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ n) := ENNReal.ofReal_le_ofReal
          (mul_le_mul hc_inv hr_pow (Real.rpow_nonneg hr.1.le δ) (by norm_num))
      _ = ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) := by
          rw [show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 by norm_num, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, pow_add, mul_comm]
      _ = bernoulliSeqMeasure w (cylSetGen (n + 2) τ) := (hcyl_half (n + 2) τ).symm
      _ ≤ bernoulliSeqMeasure w (φ ⁻¹' Metric.ball (φ ω) r) := measure_mono hsub_ball
      _ = middleThirdCantorMeasure (Metric.ball (φ ω) r) :=
          (hmap_ball _ Metric.isOpen_ball.measurableSet).symm
  · rcases lt_or_ge (1 / 2 : ℝ) r with hr_gt | hr_le
    · have h1 : (1 : ℝ) ≤ c * r ^ δ := calc
        (1 : ℝ) = (2 : ℝ) ^ δ * (1 / 2 : ℝ) ^ δ := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        _ ≤ c * r ^ δ := mul_le_mul ((Real.rpow_le_rpow (by norm_num) (by norm_num : (2 : ℝ) ≤ 6)
            hδ_pos.le).trans (le_max_right _ _))
          (Real.rpow_le_rpow (by norm_num) hr_gt.le hδ_pos.le) (by positivity) hc_pos.le
      exact (measure_mono (Set.subset_univ _)).trans
        (le_trans measure_univ.le (ENNReal.one_le_ofReal.mpr h1))
    · obtain ⟨n, hn_lo, hn_hi⟩ := exists_inv_pow_le_and_le (by norm_num : (0 : ℝ) < 3⁻¹)
        (by norm_num) (by linarith [hr.1] : 0 < 2 * r) (by linarith)
      let τ : Fin n → Bool := fun k ↦ ω k.1
      have hsub : φ ⁻¹' Metric.ball (φ ω) r ⊆ cylSetGen n τ := fun ω' hω' k ↦ by
        rw [Set.mem_preimage, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hω'; by_contra hne
        exact not_le_of_gt ((hω'.trans (by linarith [hr.1])).trans_le hn_hi)
          (by rw [coe_digitMap, coe_digitMap]; exact cantor_sep_of_ne ⟨k, hne⟩)
      have hpow_le : ((2 : ℝ)⁻¹) ^ n ≤ c * r ^ δ := calc
        ((2 : ℝ)⁻¹) ^ n = (((3 : ℝ)⁻¹) ^ n) ^ δ := by rw [← rpow_nat_comm (by norm_num), h3_rpow]
        _ ≤ (6 * r) ^ δ :=
            Real.rpow_le_rpow (by positivity) (by rw [pow_succ'] at hn_lo; linarith) hδ_pos.le
        _ = (6 : ℝ) ^ δ * r ^ δ := Real.mul_rpow (by norm_num) hr.1.le
        _ ≤ c * r ^ δ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.1.le δ)
      calc middleThirdCantorMeasure (Metric.ball (φ ω) r)
          = bernoulliSeqMeasure w (φ ⁻¹' Metric.ball (φ ω) r) :=
            hmap_ball _ Metric.isOpen_ball.measurableSet
        _ ≤ bernoulliSeqMeasure w (cylSetGen n τ) := measure_mono hsub
        _ = ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n) := by
            rw [hcyl_half n τ, ENNReal.ofReal_pow (by norm_num),
              ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal (c * r ^ δ) := ENNReal.ofReal_le_ofReal hpow_le

/-- `middleThirdCantorMeasure` is upper Ahlfors `(log 2 / log 3)`-regular on `I`. -/
theorem isUpperAhlforsRegular_middleThirdCantorMeasure :
    IsUpperAhlforsRegular middleThirdCantorMeasure (Real.log 2 / Real.log 3) :=
  isAhlforsRegular_middleThirdCantorMeasure.isUpperAhlforsRegular

/-- The midpoint `1 / 2` lies outside the topological support of `middleThirdCantorMeasure`. -/
theorem half_notMem_support_middleThirdCantorMeasure :
    (⟨1 / 2, by norm_num⟩ : I) ∉ middleThirdCantorMeasure.support := by
  let U : Set I := Subtype.val ⁻¹' Set.Ioo (1 / 3) (2 / 3)
  have hU_open : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hemp : (digitMap 3 0 2 (by decide) (by decide) (by decide)) ⁻¹' U = ∅ := by
    ext ω
    simp only [U, Set.mem_preimage, Set.mem_Ioo, coe_digitMap, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    have h := digitSeqGen_mem_Icc_of_mem_cyl (by decide : 2 ≤ 3) (boolDigit 0 2)
      (boolDigit_lt (b := 3) (by decide) (by decide))
      (τ := fun _ : Fin 1 ↦ ω 0)
      (show ω ∈ cylSetGen 1 (fun _ : Fin 1 ↦ ω 0) from
        fun k ↦ congrArg ω (congrArg Fin.val (Fin.eq_zero k)))
    rw [← digitSeq_eq_digitSeqGen, cylLeftGen_def, Fin.sum_univ_one] at h
    cases h0 : ω 0
    · simp only [h0, boolDigit_false, Nat.cast_zero, zero_div, zero_add, Fin.val_zero,
        pow_one, Set.mem_Icc] at h
      intro hlt
      exfalso
      linarith [h.2]
    · simp only [h0, boolDigit_true, Fin.val_zero, zero_add, pow_one, Nat.cast_ofNat,
        Set.mem_Icc] at h
      intro _
      linarith [h.1]
  exact Measure.notMem_support_iff_exists.mpr
    ⟨U, hU_open.mem_nhds (by simp only [U, Set.mem_preimage, Set.mem_Ioo]; norm_num), by
      rw [middleThirdCantorMeasure_def, symbolicMeasure_def, Measure.map_apply
        (measurable_digitMap 3 0 2 (by decide) (by decide) (by decide)) hU_open.measurableSet,
        hemp, measure_empty]⟩

end MiddleThirdCantor

end Papers.arxiv_2301_04736
