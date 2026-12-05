module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Bridges, William Craig, "On the
   distribution of the norm of partitions", arXiv:2308.00123, https://arxiv.org/abs/2308.00123,
   DOI: https://doi.org/10.1007/s11139-024-00969-5. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_00123/README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2308_00123.MomentsTheorem

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Variance, Second-Moment Blowup, and Degeneracy of Rescaled Distributions

Formalizes the distributional consequences of Theorem 1.2 in Bridges and Craig
(`arXiv:2308.00123`, Abstract and Remark 1.3(2)):

1. **Partition norm variance (`normVariance`)**: defines
   `normVariance n = E_n((N - E_n(N))^2)`, proves `normVariance n = E_n(N^2) - E_n(N)^2 ≥ 0`,
   and shows `0 < normVariance n` (hence `E_n(N)^2 - E_n(N^2) < 0`) for every `n ≥ 2`.
2. **Asymptotic moment-ratio collapse**: from `normMoment_isEquivalent` at `ℓ = 1` and `ℓ = 2`
   and `tendsto_partitionCount_atTop`, proves `E_n(N)^2 / E_n(N^2) → 0` and
   `E_n(N^2) / E_n(N)^2 → ∞` as `n → ∞`.
3. **Collapse of rescaled laws to `δ₀`**: for any rescaling `N / a_n` (`a_n > 0`) with bounded
   second moments, proves `E_n(N / a_n) → 0`, Markov tail collapse, and weak convergence of
   `rescaledPartitionNormLaw n (a n)` to `MeasureTheory.diracProba 0` in `ProbabilityMeasure ℝ`
   (together with the method-of-moments formulation `eq_dirac_zero_of_moment_tendsto` and the
   canonical `a_n = √(E_n(N^2))` witness).

All results in this module hold under standard Lean axioms.

## Main declarations

- `normVariance`, `normVariance_def`, `normVariance_eq_moment_two_sub_sq`, `normVariance_nonneg`,
  `normVariance_pos`, `normMoment_one_sq_sub_normMoment_two_lt_zero`.
- `tendsto_normMoment_one_sq_div_normMoment_two`,
  `tendsto_normMoment_two_div_normMoment_one_sq_atTop`.
- `rescaledPartitionNormPMF`, `rescaledPartitionNormPMF_def`, `rescaledPartitionNormLaw`,
  `rescaledPartitionNormLaw_def`, `rescaledPartitionNormLaw_nonneg`.
- `tendsto_rescaled_first_moment_zero_of_bdd_second_moment`,
  `tendsto_rescaled_tail_zero_of_bdd_second_moment`,
  `tendsto_rescaledPartitionNormLaw_dirac_zero_of_bdd_second_moment`,
  `eq_dirac_zero_of_bdd_second_moment`, `eq_dirac_zero_of_moment_tendsto`,
  `tendsto_rescaledPartitionNormLaw_sqrt_second_moment`.

## Source correspondence

Source: `main.tex` (`arXiv:2308.00123`):
- Abstract (line 160) and Remark 1.3(2) (line 208): `normVariance`, `normVariance_pos`,
  `tendsto_normMoment_one_sq_div_normMoment_two`,
  `tendsto_rescaledPartitionNormLaw_dirac_zero_of_bdd_second_moment`,
  `eq_dirac_zero_of_moment_tendsto`.

## Formalization Notes

Remark 1.3(2) (`main.tex`, line 208) writes `\textnormal{Var}(E_n) := E_n(N)^2 - E_n(N^2) ≥ 0`
with the variance sign reversed and omits the `L^2`-boundedness / moment-convergence hypothesis
when deducing weak non-convergence to a non-trivial law on `[0, ∞)` (`Errata.lean`).
-/

public section

open Asymptotics Filter MeasureTheory
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2308_00123

/-! ### Variance of the partition norm -/

/-- The true variance `Var_n(N) = E_n((N - E_n(N))^2)` of the partition norm under the uniform
probability measure on `n.Partition`. -/
noncomputable def normVariance (n : ℕ) : ℝ :=
  uniformExpectation n (fun p ↦ ((partitionNorm p : ℝ) - normMoment n 1) ^ 2)

/-- Definitional unfolding of `normVariance`. -/
theorem normVariance_def (n : ℕ) :
    normVariance n = uniformExpectation n (fun p ↦ ((partitionNorm p : ℝ) - normMoment n 1) ^ 2) :=
  by rw [normVariance]

/-- Identity `Var_n(N) = E_n(N^2) - E_n(N)^2`. -/
theorem normVariance_eq_moment_two_sub_sq (n : ℕ) :
    normVariance n = normMoment n 2 - (normMoment n 1) ^ 2 := by
  rw [normVariance]
  have hfun :
      (fun p : n.Partition ↦ ((partitionNorm p : ℝ) - normMoment n 1) ^ 2) =
        fun p ↦ (partitionNorm p : ℝ) ^ 2 -
          (2 * normMoment n 1) * (partitionNorm p : ℝ) ^ 1 + (normMoment n 1) ^ 2 := by
    ext p
    ring
  rw [hfun, uniformExpectation_add, uniformExpectation_sub, uniformExpectation_smul,
    uniformExpectation_const, ← normMoment_def, ← normMoment_def]
  ring

/-- Nonnegativity of the partition norm variance `0 ≤ normVariance n` for all `n : ℕ`. -/
theorem normVariance_nonneg (n : ℕ) : 0 ≤ normVariance n := by
  rw [normVariance]
  exact uniformExpectation_nonneg fun _ ↦ sq_nonneg _

private def allOnesPartition (n : ℕ) : n.Partition where
  parts := Multiset.replicate n 1
  parts_pos {i} hi := by
    rw [Multiset.eq_of_mem_replicate hi]
    decide
  parts_sum := by
    simp

private lemma partitionNorm_allOnesPartition (n : ℕ) :
    partitionNorm (allOnesPartition n) = 1 := by
  rw [partitionNorm_def, allOnesPartition, Multiset.prod_replicate, one_pow]

/-- Strict positivity `0 < normVariance n` for every `n ≥ 2`. -/
theorem normVariance_pos {n : ℕ} (hn : 2 ≤ n) : 0 < normVariance n := by
  rw [normVariance, uniformExpectation_def]
  refine div_pos ?_ (partitionCount_cast_pos n)
  let p₁ : n.Partition := allOnesPartition n
  let p₂ : n.Partition := Nat.Partition.indiscrete n
  have h1 : partitionNorm p₁ = 1 := partitionNorm_allOnesPartition n
  have h2 : partitionNorm p₂ = n := partitionNorm_indiscrete (by omega)
  have hne : (partitionNorm p₁ : ℝ) ≠ (partitionNorm p₂ : ℝ) := by
    rw [h1, h2]
    exact_mod_cast (by omega : 1 ≠ n)
  have hpos_term :
      0 < ((partitionNorm p₁ : ℝ) - normMoment n 1) ^ 2 ∨
        0 < ((partitionNorm p₂ : ℝ) - normMoment n 1) ^ 2 := by
    by_contra hcon
    push Not at hcon
    have heq1 : (partitionNorm p₁ : ℝ) = normMoment n 1 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcon.1 (sq_nonneg _)))
    have heq2 : (partitionNorm p₂ : ℝ) = normMoment n 1 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcon.2 (sq_nonneg _)))
    exact hne (heq1.trans heq2.symm)
  rcases hpos_term with hp₁ | hp₂
  · exact lt_of_lt_of_le hp₁
      (Finset.single_le_sum
        (f := fun p : n.Partition ↦ ((partitionNorm p : ℝ) - normMoment n 1) ^ 2)
        (fun p _ ↦ sq_nonneg _) (Finset.mem_univ p₁))
  · exact lt_of_lt_of_le hp₂
      (Finset.single_le_sum
        (f := fun p : n.Partition ↦ ((partitionNorm p : ℝ) - normMoment n 1) ^ 2)
        (fun p _ ↦ sq_nonneg _) (Finset.mem_univ p₂))

/-- For every `n ≥ 2`, the reversed expression `E_n(N)^2 - E_n(N^2)` is strictly negative. -/
theorem normMoment_one_sq_sub_normMoment_two_lt_zero {n : ℕ} (hn : 2 ≤ n) :
    (normMoment n 1) ^ 2 - normMoment n 2 < 0 := by
  have h := normVariance_pos hn
  rw [normVariance_eq_moment_two_sub_sq] at h
  linarith

/-! ### Asymptotic ratio `E_n(N)^2 / E_n(N^2) → 0` -/

private lemma tendsto_zero_of_isEquivalent {f g : ℕ → ℝ} (h : f ~[atTop] g)
    (hg : Tendsto g atTop (nhds 0)) : Tendsto f atTop (nhds 0) := by
  have hbigO : f =O[atTop] g := h.isBigO
  exact (hbigO.trans_tendsto hg)

/-- Ratio collapse `E_n(N)^2 / E_n(N^2) → 0` as `n → ∞`, from `normMoment_isEquivalent` at
`ℓ = 1` and `ℓ = 2` and `tendsto_partitionCount_atTop`. -/
theorem tendsto_normMoment_one_sq_div_normMoment_two :
    Tendsto (fun n : ℕ ↦ (normMoment n 1) ^ 2 / normMoment n 2) atTop (nhds 0) := by
  have h1 := normMoment_isEquivalent (ℓ := 1) (by decide)
  have h2 := normMoment_isEquivalent (ℓ := 2) (by decide)
  have hsq : (fun n : ℕ ↦ (normMoment n 1) ^ 2) ~[atTop]
      (fun n : ℕ ↦ ((momentConst 1 (n % 3)).re * (3 : ℝ) ^ (((1 : ℝ) * (n : ℝ)) / 3) /
        (partitionCount n : ℝ)) ^ 2) := by
    have hmul := h1.mul h1
    refine (hmul.congr_left (Eventually.of_forall fun n ↦ (sq _).symm)).congr_right
      (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Pi.mul_apply]
    push_cast
    ring
  have hdiv := hsq.div h2
  let r : ℕ → ℝ := fun k ↦ (momentConst 1 k).re ^ 2 / (momentConst 2 k).re
  let M : ℝ := max (r 0) (max (r 1) (r 2))
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos (momentConst_re_pos (by decide) 0))
      (momentConst_re_pos (by decide) 0)) (le_max_left _ _)
  have heq :
      (fun n : ℕ ↦ (normMoment n 1) ^ 2 / normMoment n 2) ~[atTop]
        (fun n : ℕ ↦ r (n % 3) / (partitionCount n : ℝ)) := by
    refine hdiv.congr_right (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Pi.div_apply, r]
    have hpow_ne : (3 : ℝ) ^ (((2 : ℝ) * (n : ℝ)) / 3) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hpow_mul :
        (3 : ℝ) ^ (((1 : ℝ) * (n : ℝ)) / 3) * (3 : ℝ) ^ (((1 : ℝ) * (n : ℝ)) / 3) =
          (3 : ℝ) ^ (((2 : ℝ) * (n : ℝ)) / 3) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have hp_ne : (partitionCount n : ℝ) ≠ 0 := partitionCount_cast_ne_zero n
    have hc2_ne : (momentConst 2 (n % 3)).re ≠ 0 := (momentConst_re_pos (by decide) _).ne'
    push_cast
    rw [div_pow, mul_pow, sq ((3 : ℝ) ^ _), hpow_mul]
    field_simp [hpow_ne, hp_ne, hc2_ne]
  have hr_le (n : ℕ) : 0 ≤ r (n % 3) ∧ r (n % 3) ≤ M := by
    refine ⟨div_nonneg (sq_nonneg _) (momentConst_re_pos (by decide) _).le, ?_⟩
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [h]
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hM_lim : Tendsto (fun n : ℕ ↦ M / (partitionCount n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_partitionCount_atTop
  have hbound : Tendsto (fun n : ℕ ↦ r (n % 3) / (partitionCount n : ℝ)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM_lim
      (fun n ↦ div_nonneg (hr_le n).1 (partitionCount_cast_pos n).le)
      (fun n ↦ div_le_div_of_nonneg_right (hr_le n).2 (partitionCount_cast_pos n).le)
  exact tendsto_zero_of_isEquivalent heq hbound

/-- Divergence `E_n(N^2) / E_n(N)^2 → ∞` as `n → ∞`. -/
theorem tendsto_normMoment_two_div_normMoment_one_sq_atTop :
    Tendsto (fun n : ℕ ↦ normMoment n 2 / (normMoment n 1) ^ 2) atTop atTop := by
  have hlim : Tendsto (fun n : ℕ ↦ ((normMoment n 1) ^ 2 / normMoment n 2)⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_normMoment_one_sq_div_normMoment_two, ?_⟩
    exact Eventually.of_forall fun n ↦
      div_pos (pow_pos (normMoment_pos n 1) 2) (normMoment_pos n 2)
  refine hlim.congr fun n ↦ ?_
  rw [inv_div]

/-! ### Rescaled laws and collapse to `δ₀` on `[0, ∞)` -/

/-- The `PMF ℝ` law of the rescaled partition norm `N(p) / a` under `uniformPartitionPMF n`. -/
noncomputable def rescaledPartitionNormPMF (n : ℕ) (a : ℝ) : PMF ℝ :=
  (uniformPartitionPMF n).map (fun p : n.Partition ↦ (partitionNorm p : ℝ) / a)

/-- Definitional unfolding of `rescaledPartitionNormPMF`. -/
theorem rescaledPartitionNormPMF_def (n : ℕ) (a : ℝ) :
    rescaledPartitionNormPMF n a =
      (uniformPartitionPMF n).map (fun p : n.Partition ↦ (partitionNorm p : ℝ) / a) := by
  rw [rescaledPartitionNormPMF]

/-- The `ProbabilityMeasure ℝ` law of the rescaled partition norm `N(p) / a` under
`uniformPartitionPMF n`. -/
noncomputable def rescaledPartitionNormLaw (n : ℕ) (a : ℝ) : ProbabilityMeasure ℝ :=
  (rescaledPartitionNormPMF n a).toMeasure.toProbabilityMeasure

/-- Definitional unfolding of `rescaledPartitionNormLaw`. -/
theorem rescaledPartitionNormLaw_def (n : ℕ) (a : ℝ) :
    rescaledPartitionNormLaw n a = (rescaledPartitionNormPMF n a).toMeasure.toProbabilityMeasure :=
  by rw [rescaledPartitionNormLaw]

private lemma rescaledPartitionNormLaw_toMeasure_eq (n : ℕ) (a : ℝ) :
    (rescaledPartitionNormLaw n a : Measure ℝ) =
      @Measure.map n.Partition ℝ ⊤ _ (fun p : n.Partition ↦ (partitionNorm p : ℝ) / a)
        (@PMF.toMeasure n.Partition ⊤ (uniformPartitionPMF n)) := by
  let _ : MeasurableSpace n.Partition := ⊤
  have _ : DiscreteMeasurableSpace n.Partition := ⟨fun _ ↦ trivial⟩
  have hf : Measurable (fun p : n.Partition ↦ (partitionNorm p : ℝ) / a) := Measurable.of_discrete
  rw [rescaledPartitionNormLaw_def, Measure.coe_toProbabilityMeasure, rescaledPartitionNormPMF_def,
    PMF.toMeasure_map _ _ hf]

/-- For every `a > 0`, `rescaledPartitionNormLaw n a` is supported on `[0, ∞)` (puts zero mass on
`(-∞, 0)`). -/
theorem rescaledPartitionNormLaw_nonneg {n : ℕ} {a : ℝ} (ha : 0 < a) :
    (rescaledPartitionNormLaw n a : Measure ℝ) (Set.Iio 0) = 0 := by
  let _ : MeasurableSpace n.Partition := ⊤
  have _ : DiscreteMeasurableSpace n.Partition := ⟨fun _ ↦ trivial⟩
  have hf : Measurable (fun p : n.Partition ↦ (partitionNorm p : ℝ) / a) := Measurable.of_discrete
  rw [rescaledPartitionNormLaw_toMeasure_eq, Measure.map_apply hf measurableSet_Iio]
  have hempty : (fun p : n.Partition ↦ (partitionNorm p : ℝ) / a) ⁻¹' Set.Iio 0 = ∅ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
    exact div_nonneg (Nat.cast_nonneg _) ha.le
  rw [hempty, measure_empty]

/-- For any rescaling `N / a_n` with `a_n > 0` eventually and uniformly bounded second moments,
the first moment `E_n(N / a_n)` tends to `0` as `n → ∞`. -/
theorem tendsto_rescaled_first_moment_zero_of_bdd_second_moment {a : ℕ → ℝ}
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hbdd : ∃ C : ℝ, ∀ᶠ n in atTop,
      uniformExpectation n (fun p ↦ ((partitionNorm p : ℝ) / a n) ^ 2) ≤ C) :
    Tendsto (fun n : ℕ ↦ uniformExpectation n (fun p ↦ (partitionNorm p : ℝ) / a n))
      atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := by
    obtain ⟨n, hn⟩ := (ha.and hC).exists
    exact le_trans (uniformExpectation_nonneg fun _ ↦ sq_nonneg _) hn.2
  have hratio_C : Tendsto (fun n : ℕ ↦ C * ((normMoment n 1) ^ 2 / normMoment n 2))
      atTop (nhds 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul tendsto_normMoment_one_sq_div_normMoment_two
  have hsq_tend : Tendsto (fun n : ℕ ↦
      (uniformExpectation n (fun p ↦ (partitionNorm p : ℝ) / a n)) ^ 2) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio_C
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [ha, hC] with n hna hnC
    have hm1 : uniformExpectation n (fun p ↦ (partitionNorm p : ℝ) / a n) =
        normMoment n 1 / a n := by
      have hfn : (fun p : n.Partition ↦ (partitionNorm p : ℝ) / a n) =
          fun p ↦ (a n)⁻¹ * (partitionNorm p : ℝ) ^ 1 := by
        ext p
        rw [pow_one, div_eq_mul_inv, mul_comm]
      rw [hfn, uniformExpectation_smul, ← normMoment_def, mul_comm, ← div_eq_mul_inv]
    have hm2 : uniformExpectation n (fun p ↦ ((partitionNorm p : ℝ) / a n) ^ 2) =
        normMoment n 2 / (a n) ^ 2 := by
      have hfn : (fun p : n.Partition ↦ ((partitionNorm p : ℝ) / a n) ^ 2) =
          fun p ↦ ((a n) ^ 2)⁻¹ * (partitionNorm p : ℝ) ^ 2 := by
        ext p
        rw [div_pow, div_eq_mul_inv, mul_comm]
      rw [hfn, uniformExpectation_smul, ← normMoment_def, mul_comm, ← div_eq_mul_inv]
    have hmul_eq :
        (normMoment n 1 / a n) ^ 2 =
          ((normMoment n 1) ^ 2 / normMoment n 2) * (normMoment n 2 / (a n) ^ 2) := by
      have ha0 : a n ≠ 0 := hna.ne'
      have hm20 : normMoment n 2 ≠ 0 := (normMoment_pos n 2).ne'
      field_simp [ha0, hm20]
    rw [hm1, hmul_eq, ← hm2]
    exact (mul_le_mul_of_nonneg_left hnC
      (div_nonneg (sq_nonneg _) (normMoment_pos n 2).le)).trans_eq (mul_comm _ C)
  have hlim_abs := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simp only [Function.comp_def, Real.sqrt_zero] at hlim_abs
  refine hlim_abs.congr' ?_
  filter_upwards [ha] with n hna
  exact Real.sqrt_sq (uniformExpectation_nonneg fun p ↦ div_nonneg (Nat.cast_nonneg _) hna.le)

private lemma rescaledPartitionNormLaw_integral_id_eq {n : ℕ} {a : ℝ} :
    ∫ x : ℝ, x ∂(rescaledPartitionNormLaw n a : Measure ℝ) =
      uniformExpectation n (fun p ↦ (partitionNorm p : ℝ) / a) := by
  let _ : MeasurableSpace n.Partition := ⊤
  have _ : DiscreteMeasurableSpace n.Partition := ⟨fun _ ↦ trivial⟩
  have hf : Measurable (fun p : n.Partition ↦ (partitionNorm p : ℝ) / a) := Measurable.of_discrete
  rw [rescaledPartitionNormLaw_toMeasure_eq]
  change ∫ y : ℝ, id y ∂@Measure.map n.Partition ℝ ⊤ _
      (fun p : n.Partition ↦ (partitionNorm p : ℝ) / a)
      (@PMF.toMeasure n.Partition ⊤ (uniformPartitionPMF n)) =
    uniformExpectation n (fun p ↦ (partitionNorm p : ℝ) / a)
  rw [MeasureTheory.integral_map hf.aemeasurable aestronglyMeasurable_id, PMF.integral_eq_sum]
  simp [uniformExpectation_def, div_eq_inv_mul, Finset.mul_sum]

private lemma rescaledPartitionNormLaw_integrable_id {n : ℕ} {a : ℝ} :
    Integrable (fun x : ℝ ↦ x) (rescaledPartitionNormLaw n a : Measure ℝ) := by
  let _ : MeasurableSpace n.Partition := ⊤
  have _ : DiscreteMeasurableSpace n.Partition := ⟨fun _ ↦ trivial⟩
  have hf : Measurable (fun p : n.Partition ↦ (partitionNorm p : ℝ) / a) := Measurable.of_discrete
  rw [rescaledPartitionNormLaw_toMeasure_eq]
  change Integrable id (@Measure.map n.Partition ℝ ⊤ _
    (fun p : n.Partition ↦ (partitionNorm p : ℝ) / a)
    (@PMF.toMeasure n.Partition ⊤ (uniformPartitionPMF n)))
  rw [integrable_map_measure aestronglyMeasurable_id hf.aemeasurable]
  exact Integrable.of_finite

/-- Markov tail collapse: for any rescaling `N / a_n` (`a_n > 0` eventually) with bounded second
moments, `P_n(N / a_n ≥ ε) → 0` as `n → ∞` for every `ε > 0`. -/
theorem tendsto_rescaled_tail_zero_of_bdd_second_moment {a : ℕ → ℝ}
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hbdd : ∃ C : ℝ, ∀ᶠ n in atTop,
      uniformExpectation n (fun p ↦ ((partitionNorm p : ℝ) / a n) ^ 2) ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (rescaledPartitionNormLaw n (a n) : Measure ℝ).real (Set.Ici ε))
      atTop (nhds 0) := by
  have hmom := tendsto_rescaled_first_moment_zero_of_bdd_second_moment ha hbdd
  have hdiv : Tendsto (fun n : ℕ ↦
      uniformExpectation n (fun p ↦ (partitionNorm p : ℝ) / a n) / ε) atTop (nhds 0) := by
    simpa [zero_div] using hmom.div_const ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    (Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [ha] with n hna
  have hnonneg : 0 ≤ᵐ[(rescaledPartitionNormLaw n (a n) : Measure ℝ)] (fun x : ℝ ↦ x) := by
    rw [EventuallyLE, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (rescaledPartitionNormLaw_nonneg hna)
    simpa [not_le] using hx
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hnonneg
    (rescaledPartitionNormLaw_integrable_id (n := n) (a := a n)) ε
  rw [rescaledPartitionNormLaw_integral_id_eq] at hmarkov
  exact (le_div_iff₀' hε).mpr hmarkov

/-- Weak convergence collapse to `δ₀`: under `a_n > 0` eventually and bounded second moments,
`rescaledPartitionNormLaw n (a n) → diracProba 0` in `ProbabilityMeasure ℝ`. -/
theorem tendsto_rescaledPartitionNormLaw_dirac_zero_of_bdd_second_moment {a : ℕ → ℝ}
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hbdd : ∃ C : ℝ, ∀ᶠ n in atTop,
      uniformExpectation n (fun p ↦ ((partitionNorm p : ℝ) / a n) ^ 2) ≤ C) :
    Tendsto (fun n : ℕ ↦ rescaledPartitionNormLaw n (a n)) atTop
      (nhds (MeasureTheory.diracProba (0 : ℝ))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hdirac : ∫ x : ℝ, f x ∂((MeasureTheory.diracProba (0 : ℝ) : ProbabilityMeasure ℝ) :
      Measure ℝ) = f 0 := by
    simp [MeasureTheory.diracProba, MeasureTheory.integral_dirac]
  rw [hdirac, Metric.tendsto_atTop]
  intro η hη
  have hcont : ContinuousAt f 0 := f.continuous.continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (half_pos hη)
  have htail := tendsto_rescaled_tail_zero_of_bdd_second_moment ha hbdd hδ
  have hcoef : Tendsto (fun n : ℕ ↦
      (2 * ‖f‖ + 1) * (rescaledPartitionNormLaw n (a n) : Measure ℝ).real (Set.Ici δ))
      atTop (nhds 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul htail
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hcoef) (η / 2) (half_pos hη)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ha
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hna : 0 < a n := hN₂ n hn2
  let μ : Measure ℝ := (rescaledPartitionNormLaw n (a n) : Measure ℝ)
  have hint_f : Integrable f μ := f.integrable μ
  have hint_c : Integrable (fun _ : ℝ ↦ f 0) μ := integrable_const (f 0)
  have hsub_int : ∫ x : ℝ, f x ∂μ - f 0 = ∫ x : ℝ, (f x - f 0) ∂μ := by
    rw [integral_sub hint_f hint_c, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hle_abs : |∫ x : ℝ, f x ∂μ - f 0| ≤ ∫ x : ℝ, |f x - f 0| ∂μ := by
    rw [hsub_int]
    exact MeasureTheory.abs_integral_le_integral_abs
  let g : ℝ → ℝ := fun x ↦ η / 2 + (2 * ‖f‖ + 1) * (Set.Ici δ).indicator (fun _ ↦ 1) x
  have hind_int : Integrable ((Set.Ici δ).indicator (fun _ : ℝ ↦ (1 : ℝ))) μ :=
    (integrable_indicator_iff measurableSet_Ici).mpr
      (integrableOn_const (hs := measure_ne_top μ _))
  have hg_int : Integrable g μ := (integrable_const _).add (hind_int.const_mul _)
  have hpt : ∀ᵐ x ∂μ, |f x - f 0| ≤ g x := by
    have hnonneg_ae : ∀ᵐ x ∂μ, 0 ≤ x := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (rescaledPartitionNormLaw_nonneg hna)
      simpa [not_le] using hx
    filter_upwards [hnonneg_ae] with x hx0
    dsimp only [g]
    by_cases hlt : x < δ
    · have hdist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
        exact hlt
      have hfx : |f x - f 0| < η / 2 := by
        simpa [Real.dist_eq] using hδ_ball hdist
      have hind : 0 ≤ (2 * ‖f‖ + 1) * (Set.Ici δ).indicator (fun _ ↦ (1 : ℝ)) x :=
        mul_nonneg (by positivity) (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
      linarith
    · have hx_ici : x ∈ Set.Ici δ := not_lt.mp hlt
      rw [Set.indicator_of_mem hx_ici, mul_one]
      have h1 : |f x - f 0| ≤ |f x| + |f 0| := abs_sub _ _
      have h2 : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
      have h3 : |f 0| ≤ ‖f‖ := f.norm_coe_le_norm 0
      linarith
  have hint_mono : ∫ x : ℝ, |f x - f 0| ∂μ ≤ ∫ x : ℝ, g x ∂μ :=
    integral_mono_ae ((hint_f.sub hint_c).abs) hg_int hpt
  have hg_eval : ∫ x : ℝ, g x ∂μ = η / 2 + (2 * ‖f‖ + 1) * μ.real (Set.Ici δ) := by
    dsimp only [g]
    rw [integral_add (integrable_const _) (hind_int.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
  have hη2 : (2 * ‖f‖ + 1) * μ.real (Set.Ici δ) < η / 2 := by
    have hspec := hN₁ n hn1
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) MeasureTheory.measureReal_nonneg)] at hspec
    exact hspec
  rw [Real.dist_eq]
  linarith

/-- Any `L²`-bounded rescaling `N / a_n` (`a_n > 0` eventually) converging weakly to a probability
measure `μ` on `ℝ` forces `μ = δ₀`. -/
theorem eq_dirac_zero_of_bdd_second_moment {a : ℕ → ℝ} {μ : ProbabilityMeasure ℝ}
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hbdd : ∃ C : ℝ, ∀ᶠ n in atTop,
      uniformExpectation n (fun p ↦ ((partitionNorm p : ℝ) / a n) ^ 2) ≤ C)
    (hlim : Tendsto (fun n : ℕ ↦ rescaledPartitionNormLaw n (a n)) atTop (nhds μ)) :
    μ = MeasureTheory.diracProba (0 : ℝ) :=
  tendsto_nhds_unique hlim
    (tendsto_rescaledPartitionNormLaw_dirac_zero_of_bdd_second_moment ha hbdd)

/-- Method-of-moments collapse: if a probability measure `μ` on `[0, ∞)` has `Integrable id μ` and
its first moment equals the limit of `E_n(N / a_n)` while `E_n((N / a_n)^2)` converges to a finite
limit `m₂`, then `μ = δ₀`. -/
theorem eq_dirac_zero_of_moment_tendsto {a : ℕ → ℝ} {μ : ProbabilityMeasure ℝ}
    (hsupp : (μ : Measure ℝ) (Set.Iio 0) = 0)
    (hint : Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ))
    (hm₁ : Tendsto (fun n : ℕ ↦ uniformExpectation n (fun p ↦ (partitionNorm p : ℝ) / a n))
      atTop (nhds (∫ x : ℝ, x ∂(μ : Measure ℝ))))
    {m₂ : ℝ}
    (hm₂ : Tendsto (fun n : ℕ ↦ uniformExpectation n (fun p ↦ ((partitionNorm p : ℝ) / a n) ^ 2))
      atTop (nhds m₂))
    (ha : ∀ᶠ n in atTop, 0 < a n) :
    μ = MeasureTheory.diracProba (0 : ℝ) := by
  have hbdd : ∃ C : ℝ, ∀ᶠ n in atTop,
      uniformExpectation n (fun p ↦ ((partitionNorm p : ℝ) / a n) ^ 2) ≤ C :=
    ⟨m₂ + 1, ((tendsto_order.mp hm₂).2 (m₂ + 1) (by linarith)).mono fun _ h ↦ h.le⟩
  have hm₁_zero := tendsto_rescaled_first_moment_zero_of_bdd_second_moment ha hbdd
  have hint_zero : ∫ x : ℝ, x ∂(μ : Measure ℝ) = 0 := tendsto_nhds_unique hm₁ hm₁_zero
  have hnonneg : 0 ≤ᵐ[(μ : Measure ℝ)] (fun x : ℝ ↦ x) := by
    rw [EventuallyLE, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hsupp
    simpa [not_le] using hx
  have hae_zero : (fun x : ℝ ↦ x) =ᵐ[(μ : Measure ℝ)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hint_zero
  have hnull : (μ : Measure ℝ) ({0}ᶜ : Set ℝ) = 0 := by
    change ∀ᵐ x ∂(μ : Measure ℝ), x = 0 at hae_zero
    rw [ae_iff] at hae_zero
    simpa [Set.compl_def] using hae_zero
  apply ProbabilityMeasure.toMeasure_injective
  change (μ : Measure ℝ) = Measure.dirac (0 : ℝ)
  ext s hs
  by_cases h0 : (0 : ℝ) ∈ s
  · have h2 : (μ : Measure ℝ) sᶜ = 0 :=
      measure_mono_null (fun x hx ↦ by
        simpa [Set.mem_compl_iff] using fun hEq : x = 0 ↦ hx (hEq ▸ h0)) hnull
    have hsum : (μ : Measure ℝ) s + (μ : Measure ℝ) sᶜ = (μ : Measure ℝ) Set.univ :=
      measure_add_measure_compl hs
    rw [h2, add_zero, measure_univ] at hsum
    rw [hsum, Measure.dirac_apply_of_mem h0]
  · have hsub : s ⊆ ({0}ᶜ : Set ℝ) := fun x hx hEq ↦ h0 (hEq ▸ hx)
    rw [measure_mono_null hsub hnull, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0]

/-- Concrete witness: normalizing by `a_n = √(E_n(N^2))` yields `E_n((N / a_n)^2) = 1` for all `n`
and weak convergence `rescaledPartitionNormLaw n (√(E_n(N^2))) → δ₀`. -/
theorem tendsto_rescaledPartitionNormLaw_sqrt_second_moment :
    Tendsto (fun n : ℕ ↦ rescaledPartitionNormLaw n (Real.sqrt (normMoment n 2))) atTop
      (nhds (MeasureTheory.diracProba (0 : ℝ))) := by
  refine tendsto_rescaledPartitionNormLaw_dirac_zero_of_bdd_second_moment
    (Eventually.of_forall fun n ↦ Real.sqrt_pos.mpr (normMoment_pos n 2)) ⟨1, ?_⟩
  refine Eventually.of_forall fun n ↦ ?_
  have hm2 :
      uniformExpectation n (fun p ↦ ((partitionNorm p : ℝ) / Real.sqrt (normMoment n 2)) ^ 2) =
        1 := by
    simp_rw [div_pow, Real.sq_sqrt (normMoment_pos n 2).le, div_eq_inv_mul,
      uniformExpectation_smul, ← normMoment_def]
    exact inv_mul_cancel₀ (normMoment_pos n 2).ne'
  exact hm2.le

end Papers.arxiv_2308_00123
