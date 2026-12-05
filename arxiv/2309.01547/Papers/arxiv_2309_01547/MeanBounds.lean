module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. M. Skriganov, "Discrepancies and their means", arXiv:2309.01547 (v1),
https://arxiv.org/abs/2309.01547v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_01547.DistributionDiscrepancy

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Distribution Main Identity, Mean Bounds, and $L_\infty$ Equivalence

This module establishes the distribution Main Identity, Lemma 1 (bounding $L_\infty[\mathscr{D}]$
from above by shifted sub-torus means), the repaired Lemma 2 (bounding $L_q^*[\mathscr{D}]$ from
below by $2^{|J| - d} \lambda_J^*[\mathscr{D}]$ for $1 \le q \le \infty$), monotonicity of
$L_q[\mathscr{D}]$ and $L_q^*[\mathscr{D}]$, and Lemma 3 ($L_\infty[\mathscr{D}] \le
L_\infty^*[\mathscr{D}] \le 3^d L_\infty[\mathscr{D}]$).

## Main declarations

* `Papers.arxiv_2309_01547.distLocalDiscrepancy_eq_sum_distAlternantMean`,
  `Papers.arxiv_2309_01547.abs_distAlternantMean_le_two_pow_mul_shiftedPartialMean`,
  `Papers.arxiv_2309_01547.linfDiscrepancy_le_sum_two_pow_mul_shiftedPartialMean`: distribution
  Main Identity and Lemma 1 upper bound on $L_\infty[\mathscr{D}]$ via shifted partial means.
* `Papers.arxiv_2309_01547.integral_Icc_distMean_shift_compl`,
  `Papers.arxiv_2309_01547.two_zpow_mul_shiftedPartialMean_le_shiftedLpDiscrepancy`,
  `Papers.arxiv_2309_01547.two_zpow_mul_shiftedPartialMean_le_shiftedLinfDiscrepancy`: sub-cube
  shift averaging and repaired Lemma 2 lower bound
  $2^{|J|-d} \lambda_J^*[\mathscr{D}] \le L_q^*[\mathscr{D}]$ ($1 \le q \le \infty$).
* `Papers.arxiv_2309_01547.lpDiscrepancy_mono`,
  `Papers.arxiv_2309_01547.shiftedLpDiscrepancy_mono`,
  `Papers.arxiv_2309_01547.lpDiscrepancy_le_linfDiscrepancy`,
  `Papers.arxiv_2309_01547.shiftedLpDiscrepancy_le_shiftedLinfDiscrepancy`: monotonicity of $L_q$
  and shifted $L_q^*$ discrepancies in $q > 0$.
* `Papers.arxiv_2309_01547.linfDiscrepancy_le_shiftedLinfDiscrepancy`,
  `Papers.arxiv_2309_01547.shiftedLinfDiscrepancy_le_three_pow_mul_linfDiscrepancy`,
  `Papers.arxiv_2309_01547.linfDiscrepancy_and_shiftedLinfDiscrepancy_bounds`: Lemma 3
  equivalence $L_\infty[\mathscr{D}] \le L_\infty^*[\mathscr{D}] \le 3^d L_\infty[\mathscr{D}]$.

## Source correspondence

Formalizes lines 336–446
of M. M. Skriganov, *Discrepancies and their means*, `arXiv:2309.01547v1`.

## Formalization Notes

* Line 357 requires absolute values in $\lambda_J^*[\mathscr{D}]$.
* Line 376 states $L_q^*[\mathscr{D}] \ge 2^{d - |J|} \lambda_J^*[\mathscr{D}]$;
  the sub-cube integration on lines 395–397 yields $2^{-|J'|} = 2^{|J| - d}$ rather than
  $2^{d - |J|}$.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2309_01547

/-! ### 3. Distribution Main Identity and Upper Bound -/

/-- Distribution Main Identity: for $Y \in [0, 1]^d$,
$L[\mathscr{D}, Y] = \sum_{J \subseteq [d]} v_{J^c}(Y)\,
\lambda_J^{(\mathrm{alt})}[\mathscr{D} \mid Y_J]$. -/
theorem distLocalDiscrepancy_eq_sum_distAlternantMean {d : ℕ} (D : PeriodicPointSet d)
    {Y : Fin d → ℝ} (hY : Y ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    distLocalDiscrepancy D Y =
      ∑ J : Finset (Fin d), partialBoxVol Jᶜ Y * distAlternantMean J D Y := by
  rw [distLocalDiscrepancy_def]
  simp_rw [torusPointDiscrepancy_def,
    fun z ↦ pointDiscrepancy_eq_sum_alternant_partialPointMean (fromUnitTorus z) hY]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [distAlternantMean_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ rfl

/-- Bound on the distribution alternant:
$|\lambda_J^{(\mathrm{alt})}[\mathscr{D} \mid Y_J]| \le 2^{|J|} \lambda_J^*[\mathscr{D}]$. -/
theorem abs_distAlternantMean_le_two_pow_mul_shiftedPartialMean {d : ℕ} (J : Finset (Fin d))
    (D : PeriodicPointSet d) (Y : Fin d → ℝ) :
    |distAlternantMean J D Y| ≤ (2 : ℝ) ^ J.card * shiftedPartialMean J D := by
  rw [distAlternantMean_eq_sum_cubeVertexShift]
  calc |∑ θ : J → Fin 2,
          (-1 : ℝ) ^ (∑ j : J, (θ j).val) *
            distPartialMean J (D.shift (cubeVertexShift J θ 0 Y))|
      ≤ ∑ θ : J → Fin 2,
          |(-1 : ℝ) ^ (∑ j : J, (θ j).val) *
            distPartialMean J (D.shift (cubeVertexShift J θ 0 Y))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ θ : J → Fin 2, |distPartialMean J (D.shift (cubeVertexShift J θ 0 Y))| :=
        Finset.sum_congr rfl fun θ _ ↦ by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ _ : J → Fin 2, shiftedPartialMean J D :=
        Finset.sum_le_sum fun θ _ ↦
          abs_distPartialMean_shift_le_shiftedPartialMean J D (cubeVertexShift J θ 0 Y)
    _ = (2 : ℝ) ^ J.card * shiftedPartialMean J D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Upper bound $L_\infty[\mathscr{D}] \le \sum_{J \subseteq [d]} 2^{|J|}
\lambda_J^*[\mathscr{D}]$. -/
theorem linfDiscrepancy_le_sum_two_pow_mul_shiftedPartialMean {d : ℕ} (D : PeriodicPointSet d) :
    linfDiscrepancy D ≤ ∑ J : Finset (Fin d), (2 : ℝ) ^ J.card * shiftedPartialMean J D := by
  rw [linfDiscrepancy_def]
  refine csSup_le ⟨|distLocalDiscrepancy D 0|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨Y, hY, rfl⟩
  dsimp only
  rw [distLocalDiscrepancy_eq_sum_distAlternantMean D hY]
  calc |∑ J : Finset (Fin d), partialBoxVol Jᶜ Y * distAlternantMean J D Y|
      ≤ ∑ J : Finset (Fin d), |partialBoxVol Jᶜ Y * distAlternantMean J D Y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ J : Finset (Fin d), partialBoxVol Jᶜ Y * |distAlternantMean J D Y| :=
        Finset.sum_congr rfl fun J _ ↦ by
          rw [abs_mul, abs_of_nonneg (partialBoxVol_nonneg Jᶜ hY)]
    _ ≤ ∑ J : Finset (Fin d), 1 * ((2 : ℝ) ^ J.card * shiftedPartialMean J D) :=
        Finset.sum_le_sum fun J _ ↦ mul_le_mul (partialBoxVol_le_one Jᶜ hY)
          (abs_distAlternantMean_le_two_pow_mul_shiftedPartialMean J D Y) (abs_nonneg _) zero_le_one
    _ = ∑ J : Finset (Fin d), (2 : ℝ) ^ J.card * shiftedPartialMean J D := by simp_rw [one_mul]

/-! ### 4. Sub-Cube Shift Averaging and Repaired Lower Bound -/

private lemma integral_Icc_fract_add (x : ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, (1 - Int.fract (x + t)) = (2 : ℝ)⁻¹ := by
  set u := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  have hshift : (fun t : ℝ ↦ 1 - Int.fract (x + t)) = fun t ↦ 1 - Int.fract (u + t) := by
    ext t; rw [show x + t = (u + t) + (⌊x⌋ : ℤ) by simp only [u, Int.fract]; ring,
      Int.fract_add_intCast]
  rw [hshift, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hm : Measurable (fun t : ℝ ↦ 1 - Int.fract (u + t)) :=
    measurable_const.sub (measurable_fract.comp (measurable_const.add measurable_id))
  have hint_fn (a b : ℝ) : IntervalIntegrable (fun t : ℝ ↦ 1 - Int.fract (u + t)) volume a b := by
    have hvol : volume (Set.uIcc a b) < ⊤ := by
      rw [Set.uIcc, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    refine (IntegrableOn.of_bound hvol hm.aestronglyMeasurable 1 ?_).intervalIntegrable
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with t _
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.fract_lt_one _).le)]
    exact sub_le_self 1 (Int.fract_nonneg _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_fn 0 (1 - u)) (hint_fn (1 - u) 1)]
  have h1 : ∫ t in (0 : ℝ)..(1 - u), (1 - Int.fract (u + t)) = (1 - u) ^ 2 / 2 := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hu1.le),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : Set.EqOn (fun t : ℝ ↦ 1 - Int.fract (u + t)) (fun t ↦ (1 - u) - t)
        (Set.Ioo 0 (1 - u)) := fun t ht ↦ by
      dsimp only; rw [Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr hu1.le),
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]; ring
  have h2 : ∫ t in (1 - u)..(1 : ℝ), (1 - Int.fract (u + t)) =
      (2 - u) * u - (1 - (1 - u) ^ 2) / 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : Set.EqOn (fun t : ℝ ↦ 1 - Int.fract (u + t)) (fun t ↦ (2 - u) - t)
        (Set.Ioo (1 - u) 1) := fun t ht ↦ by
      dsimp only
      rw [show u + t = (u + t - 1) + ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]; ring
  rw [h1, h2]; ring

private lemma setIntegral_Icc_pi_prod' {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) :
    ∫ y in Set.Icc (0 : ι → ℝ) 1, ∏ i : ι, f i (y i) =
      ∏ i : ι, ∫ t in Set.Icc (0 : ℝ) 1, f i t := by
  have : ∀ _ : ι, IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  rw [show Set.Icc (0 : ι → ℝ) 1 = Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 from by
    ext y; simp [Set.mem_Icc, Pi.le_def], volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod f

private lemma volume_Icc_zero_one_pi' (ι : Type*) [Fintype ι] :
    volume (Set.Icc (0 : ι → ℝ) 1) = 1 := by
  rw [show Set.Icc (0 : ι → ℝ) 1 = Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 from by
    ext y; simp [Set.mem_Icc, Pi.le_def], volume_pi_pi]
  simp [Real.volume_Icc]

private lemma measurableSet_Icc_zero_one (ι : Type*) [Countable ι] :
    MeasurableSet (Set.Icc (0 : ι → ℝ) 1) := by
  rw [show Set.Icc (0 : ι → ℝ) 1 = Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 from by
    ext y; simp [Set.mem_Icc, Pi.le_def]]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma distMean_shift_compl_eq {d : ℕ} (J : Finset (Fin d)) (D : PeriodicPointSet d)
    (Z : Fin d → ℝ) (W : ↥(Jᶜ : Finset (Fin d)) → ℝ) :
    distMean (D.shift (fun j ↦ if hj : j ∈ Jᶜ then W ⟨j, hj⟩ else Z j)) =
      ∑ X ∈ D.unitCubeReps,
        (∏ j ∈ J, (1 - Int.fract (X j + Z j))) *
          (∏ j : ↥(Jᶜ : Finset (Fin d)), (1 - Int.fract (X j.1 + W j))) -
        (D.residues.card : ℝ) * ((2 : ℝ) ^ d)⁻¹ := by
  classical
  rw [distMean_def, distPartialMean_shift_eq_sum_unitCubeReps]
  simp_rw [partialPointMean_univ, pointMean_eq_prod_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, PeriodicPointSet.card_unitCubeReps]
  congr 1; refine Finset.sum_congr rfl fun X _ ↦ ?_; simp_rw [Pi.add_apply]
  rw [← Finset.prod_mul_prod_compl (s := J) (f := fun j ↦
    1 - Int.fract (X j + if hj : j ∈ Jᶜ then W ⟨j, hj⟩ else Z j))]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [dite_eq_right (Finset.notMem_compl.mpr hj)]
  · rw [← Finset.prod_coe_sort (Jᶜ : Finset (Fin d))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [dite_eq_left j.2]

private lemma integrableOn_fract_prod_compl {d : ℕ} (J : Finset (Fin d)) (X Z : Fin d → ℝ) :
    IntegrableOn (fun W : ↥(Jᶜ : Finset (Fin d)) → ℝ ↦
      (∏ j ∈ J, (1 - Int.fract (X j + Z j))) *
        (∏ j : ↥(Jᶜ : Finset (Fin d)), (1 - Int.fract (X j.1 + W j))))
      (Set.Icc (0 : ↥(Jᶜ : Finset (Fin d)) → ℝ) 1) := by
  have hvol : volume (Set.Icc (0 : ↥(Jᶜ : Finset (Fin d)) → ℝ) 1) < ⊤ := by
    rw [volume_Icc_zero_one_pi']; exact ENNReal.one_lt_top
  have hm : Measurable (fun W : ↥(Jᶜ : Finset (Fin d)) → ℝ ↦
      (∏ j ∈ J, (1 - Int.fract (X j + Z j))) *
        (∏ j : ↥(Jᶜ : Finset (Fin d)), (1 - Int.fract (X j.1 + W j)))) :=
    measurable_const.mul (Finset.measurable_prod Finset.univ fun j _ ↦
      measurable_const.sub (measurable_fract.comp (measurable_const.add (measurable_pi_apply j))))
  refine IntegrableOn.of_bound hvol hm.aestronglyMeasurable 1 (ae_restrict_mem
    (measurableSet_Icc_zero_one (↥(Jᶜ : Finset (Fin d)))) |>.mono fun W _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hb : ∀ {α : Type} (s : Finset α) (f : α → ℝ),
      |∏ i ∈ s, (1 - Int.fract (f i))| ≤ 1 := fun s f ↦ by
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (Int.fract_lt_one _).le)]
    exact Finset.prod_le_one₀ (fun _ _ ↦ sub_nonneg.mpr (Int.fract_lt_one _).le)
      fun _ _ ↦ sub_le_self 1 (Int.fract_nonneg _)
  exact (mul_le_mul (hb J _) (hb Finset.univ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Sub-cube shift averaging identity: averaging $\lambda[\mathscr{D} + (W_{J^c}, Z_J)]$ over
$W \in [0, 1]^{J^c}$ yields $2^{-(d - |J|)} \lambda_J[\mathscr{D} + Z]$. -/
theorem integral_Icc_distMean_shift_compl {d : ℕ} (J : Finset (Fin d))
    (D : PeriodicPointSet d) (Z : Fin d → ℝ) :
    ∫ W in Set.Icc (0 : ↥(Jᶜ : Finset (Fin d)) → ℝ) 1,
        distMean (D.shift (fun j ↦ if hj : j ∈ Jᶜ then W ⟨j, hj⟩ else Z j)) =
      ((2 : ℝ) ^ (d - J.card))⁻¹ * distPartialMean J (D.shift Z) := by
  classical
  simp_rw [distMean_shift_compl_eq J D Z]
  have hvol : volume (Set.Icc (0 : ↥(Jᶜ : Finset (Fin d)) → ℝ) 1) < ⊤ := by
    rw [volume_Icc_zero_one_pi']; exact ENNReal.one_lt_top
  have hint_sum : IntegrableOn (fun W : ↥(Jᶜ : Finset (Fin d)) → ℝ ↦
      ∑ X ∈ D.unitCubeReps, (∏ j ∈ J, (1 - Int.fract (X j + Z j))) *
        (∏ j : ↥(Jᶜ : Finset (Fin d)), (1 - Int.fract (X j.1 + W j))))
      (Set.Icc (0 : ↥(Jᶜ : Finset (Fin d)) → ℝ) 1) :=
    integrable_finsetSum D.unitCubeReps fun X _ ↦ integrableOn_fract_prod_compl J X Z
  rw [integral_sub hint_sum (integrableOn_const (hs := hvol.ne)),
    integral_finsetSum D.unitCubeReps fun X _ ↦ integrableOn_fract_prod_compl J X Z,
    setIntegral_const, smul_eq_mul, measureReal_def, volume_Icc_zero_one_pi',
    ENNReal.toReal_one, one_mul]
  have hterm (X : Fin d → ℝ) :
      ∫ W in Set.Icc (0 : ↥(Jᶜ : Finset (Fin d)) → ℝ) 1,
          (∏ j ∈ J, (1 - Int.fract (X j + Z j))) *
            (∏ j : ↥(Jᶜ : Finset (Fin d)), (1 - Int.fract (X j.1 + W j))) =
        ((2 : ℝ) ^ (d - J.card))⁻¹ * (∏ j ∈ J, (1 - Int.fract (X j + Z j))) := by
    rw [integral_const_mul, setIntegral_Icc_pi_prod' (fun (j : ↥(Jᶜ : Finset (Fin d))) t ↦
      1 - Int.fract (X j.1 + t))]
    simp_rw [integral_Icc_fract_add, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_compl, Fintype.card_fin, inv_pow, mul_comm]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [distPartialMean_shift_eq_sum_unitCubeReps]
  simp_rw [partialPointMean_eq_prod_sub, Finset.sum_sub_distrib, Finset.sum_const,
    PeriodicPointSet.card_unitCubeReps, nsmul_eq_mul, mul_sub]
  congr 1
  have hd_card : J.card + (d - J.card) = d := Nat.add_sub_cancel' (by
    simpa using Finset.card_le_univ J)
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (d - J.card))⁻¹ (D.residues.card : ℝ),
    mul_assoc (D.residues.card : ℝ), ← mul_inv, ← pow_add, add_comm, hd_card]

/-- Shifted mean bound $\lambda^*[\mathscr{D}] \le L_1^*[\mathscr{D}]$. -/
theorem shiftedMean_le_shiftedLpDiscrepancy_one {d : ℕ} (D : PeriodicPointSet d) :
    shiftedMean D ≤ shiftedLpDiscrepancy 1 D := by
  rw [shiftedMean_def, shiftedPartialMean_def]
  refine csSup_le ⟨|distPartialMean Finset.univ (D.shift 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨Z, _, rfl⟩; dsimp only
  rw [distPartialMean_univ, distMean_eq_integral_distLocalDiscrepancy]
  calc |∫ Y in Set.Icc (0 : Fin d → ℝ) 1, distLocalDiscrepancy (D.shift Z) Y|
      ≤ ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, |distLocalDiscrepancy (D.shift Z) Y| :=
        abs_integral_le_integral_abs
    _ = lpDiscrepancy 1 (D.shift Z) := (lpDiscrepancy_one_eq_integral (D.shift Z)).symm
    _ ≤ shiftedLpDiscrepancy 1 D := lpDiscrepancy_shift_le_shiftedLpDiscrepancy zero_lt_one D Z

/-- Monotonicity of `lpDiscrepancy` in $q > 0$: $L_q[\mathscr{D}] \le L_p[\mathscr{D}]$ for
$0 < q \le p$. -/
theorem lpDiscrepancy_mono {d : ℕ} {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    (D : PeriodicPointSet d) :
    lpDiscrepancy q D ≤ lpDiscrepancy p D := by
  have hp : 0 < p := hq.trans_le hqp
  let μ : Measure (Fin d → ℝ) := volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, volume_Icc_zero_one_pi']⟩
  let r : ℝ := p / q
  have hr : 1 ≤ r := (one_le_div hq).mpr hqp
  have hcomp : (fun Y : Fin d → ℝ ↦ (|distLocalDiscrepancy D Y| ^ q) ^ r) =
      fun Y ↦ |distLocalDiscrepancy D Y| ^ p := by
    ext Y; simp only [← Real.rpow_mul (abs_nonneg _), r, mul_div_cancel₀ _ hq.ne']
  have hjensen := (convexOn_rpow hr).map_integral_le (continuousOn_id.rpow_const fun x _ ↦
    Or.inr (zero_le_one.trans hr)) isClosed_Ici
    (Filter.Eventually.of_forall fun Y ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (integrableOn_rpow_abs_distLocalDiscrepancy hq D) (by
      change Integrable (fun Y : Fin d → ℝ ↦ (|distLocalDiscrepancy D Y| ^ q) ^ r) μ
      rw [hcomp]; exact integrableOn_rpow_abs_distLocalDiscrepancy hp D)
  have hcomp_eq : (∫ Y, (|distLocalDiscrepancy D Y| ^ q) ^ r ∂μ) = lpDiscrepancy p D ^ p := by
    rw [hcomp]; exact (lpDiscrepancy_rpow_eq_integral hp D).symm
  change (∫ Y, |distLocalDiscrepancy D Y| ^ q ∂μ) ^ r ≤
      ∫ Y, (|distLocalDiscrepancy D Y| ^ q) ^ r ∂μ at hjensen
  rw [hcomp_eq, ← lpDiscrepancy_rpow_eq_integral hq D,
    ← Real.rpow_mul (lpDiscrepancy_nonneg q D), show q * r = p from mul_div_cancel₀ _ hq.ne']
    at hjensen
  exact (Real.rpow_le_rpow_iff (lpDiscrepancy_nonneg q D) (lpDiscrepancy_nonneg p D) hp).mp hjensen

/-- Monotonicity of `shiftedLpDiscrepancy` in $q > 0$: $L_q^*[\mathscr{D}] \le
L_p^*[\mathscr{D}]$ for $0 < q \le p$. -/
theorem shiftedLpDiscrepancy_mono {d : ℕ} {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    (D : PeriodicPointSet d) :
    shiftedLpDiscrepancy q D ≤ shiftedLpDiscrepancy p D := by
  have hp : 0 < p := hq.trans_le hqp
  rw [shiftedLpDiscrepancy_def]
  refine csSup_le ⟨lpDiscrepancy q (D.torusShift 0), 0, rfl⟩ ?_
  rintro _ ⟨w, rfl⟩
  exact (lpDiscrepancy_mono hq hqp (D.torusShift w)).trans (by
    simpa [PeriodicPointSet.shift_def] using
      lpDiscrepancy_shift_le_shiftedLpDiscrepancy hp D (fromUnitTorus w))

/-- Upper bound $L_q[\mathscr{D}] \le L_\infty[\mathscr{D}]$ for $q > 0$. -/
theorem lpDiscrepancy_le_linfDiscrepancy {d : ℕ} {q : ℝ} (hq : 0 < q) (D : PeriodicPointSet d) :
    lpDiscrepancy q D ≤ linfDiscrepancy D := by
  rw [lpDiscrepancy_def]
  have hint : ∫ Y in Set.Icc (0 : Fin d → ℝ) 1, |distLocalDiscrepancy D Y| ^ q ≤
      linfDiscrepancy D ^ q := by
    have hconst : linfDiscrepancy D ^ q =
        ∫ _ in Set.Icc (0 : Fin d → ℝ) 1, linfDiscrepancy D ^ q := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_Icc_zero_one_pi',
        ENNReal.toReal_one, one_mul]
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_rpow_abs_distLocalDiscrepancy hq D)
      (integrableOn_const (hs := by rw [volume_Icc_zero_one_pi']; simp))
      (measurableSet_Icc_zero_one (Fin d)) fun Y hY ↦ ?_
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_distLocalDiscrepancy_le_linfDiscrepancy D hY) hq.le
  calc (∫ Y in Set.Icc (0 : Fin d → ℝ) 1, |distLocalDiscrepancy D Y| ^ q) ^ (1 / q)
      ≤ (linfDiscrepancy D ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint
          (div_nonneg zero_le_one hq.le)
    _ = linfDiscrepancy D := by
        rw [← Real.rpow_mul (linfDiscrepancy_nonneg D), mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Upper bound $L_q^*[\mathscr{D}] \le L_\infty^*[\mathscr{D}]$ for $q > 0$. -/
theorem shiftedLpDiscrepancy_le_shiftedLinfDiscrepancy {d : ℕ} {q : ℝ} (hq : 0 < q)
    (D : PeriodicPointSet d) :
    shiftedLpDiscrepancy q D ≤ shiftedLinfDiscrepancy D := by
  rw [shiftedLpDiscrepancy_def]
  refine csSup_le ⟨lpDiscrepancy q (D.torusShift 0), 0, rfl⟩ ?_
  rintro _ ⟨w, rfl⟩
  exact (lpDiscrepancy_le_linfDiscrepancy hq (D.torusShift w)).trans (by
    simpa [PeriodicPointSet.shift_def] using
      linfDiscrepancy_shift_le_shiftedLinfDiscrepancy D (fromUnitTorus w))

private lemma two_zpow_mul_shiftedPartialMean_le_shiftedMean {d : ℕ} (D : PeriodicPointSet d)
    (J : Finset (Fin d)) :
    (2 : ℝ) ^ ((J.card : ℤ) - (d : ℤ)) * shiftedPartialMean J D ≤ shiftedMean D := by
  have hle : J.card ≤ d := by simpa using Finset.card_le_univ J
  have hz : (2 : ℝ) ^ ((J.card : ℤ) - (d : ℤ)) = ((2 : ℝ) ^ (d - J.card))⁻¹ := by
    rw [show (J.card : ℤ) - (d : ℤ) = -((d - J.card : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  rw [hz, shiftedPartialMean_def]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d - J.card) := by positivity
  refine (inv_mul_le_iff₀ h2pos).mpr (csSup_le ⟨|distPartialMean J (D.shift 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_)
  rintro _ ⟨Z, _, rfl⟩; dsimp only
  refine (inv_mul_le_iff₀ h2pos).mp ?_
  have hmean := integral_Icc_distMean_shift_compl J D Z
  have hmeas : Measurable (fun W : ↥(Jᶜ : Finset (Fin d)) → ℝ ↦
      |distMean (D.shift (fun j ↦ if hj : j ∈ Jᶜ then W ⟨j, hj⟩ else Z j))|) := by
    rw [show (fun W : ↥(Jᶜ : Finset (Fin d)) → ℝ ↦
        |distMean (D.shift (fun j ↦ if hj : j ∈ Jᶜ then W ⟨j, hj⟩ else Z j))|) =
        fun W ↦ |∑ X ∈ D.unitCubeReps, (∏ j ∈ J, (1 - Int.fract (X j + Z j))) *
          (∏ j : ↥(Jᶜ : Finset (Fin d)), (1 - Int.fract (X j.1 + W j))) -
          (D.residues.card : ℝ) * ((2 : ℝ) ^ d)⁻¹| from
      funext fun W ↦ congrArg abs (distMean_shift_compl_eq J D Z W)]
    exact ((Finset.measurable_sum D.unitCubeReps fun X _ ↦
      measurable_const.mul (Finset.measurable_prod Finset.univ fun (j : ↥(Jᶜ : Finset (Fin d))) _ ↦
        measurable_const.sub (measurable_fract.comp
          (measurable_const.add (measurable_pi_apply j))))).sub measurable_const).norm
  have hvol : volume (Set.Icc (0 : ↥(Jᶜ : Finset (Fin d)) → ℝ) 1) < ⊤ := by
    rw [volume_Icc_zero_one_pi']; exact ENNReal.one_lt_top
  have hint1 : IntegrableOn (fun W : ↥(Jᶜ : Finset (Fin d)) → ℝ ↦
      |distMean (D.shift (fun j ↦ if hj : j ∈ Jᶜ then W ⟨j, hj⟩ else Z j))|)
      (Set.Icc (0 : ↥(Jᶜ : Finset (Fin d)) → ℝ) 1) := by
    refine IntegrableOn.of_bound hvol hmeas.aestronglyMeasurable (D.residues.card : ℝ)
      (ae_restrict_mem (measurableSet_Icc_zero_one (↥(Jᶜ : Finset (Fin d)))) |>.mono
        fun W _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, distMean_def, distPartialMean_def]
    calc |∑ z ∈ (D.shift _).residues, torusPartialPointMean Finset.univ z|
        ≤ ∑ z ∈ (D.shift _).residues, |torusPartialPointMean Finset.univ z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ (D.shift _).residues, (1 : ℝ) :=
          Finset.sum_le_sum fun z _ ↦ abs_partialPointMean_le_one Finset.univ (fromUnitTorus z)
      _ = D.residues.card := by simp [D.card_residues_shift]
  calc ((2 : ℝ) ^ (d - J.card))⁻¹ * |distPartialMean J (D.shift Z)|
      = |((2 : ℝ) ^ (d - J.card))⁻¹ * distPartialMean J (D.shift Z)| := by
        rw [abs_mul]; congr 1
        exact (abs_of_nonneg (inv_nonneg.mpr (pow_nonneg zero_le_two (d - J.card)))).symm
    _ = |∫ W in Set.Icc (0 : ↥(Jᶜ : Finset (Fin d)) → ℝ) 1,
          distMean (D.shift (fun j ↦ if hj : j ∈ Jᶜ then W ⟨j, hj⟩ else Z j))| := by rw [hmean]
    _ ≤ ∫ W in Set.Icc (0 : ↥(Jᶜ : Finset (Fin d)) → ℝ) 1,
          |distMean (D.shift (fun j ↦ if hj : j ∈ Jᶜ then W ⟨j, hj⟩ else Z j))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in Set.Icc (0 : ↥(Jᶜ : Finset (Fin d)) → ℝ) 1, shiftedMean D :=
        setIntegral_mono_on hint1 (integrableOn_const (hs := hvol.ne))
          (measurableSet_Icc_zero_one (↥(Jᶜ : Finset (Fin d)))) fun W _ ↦ by
            rw [distMean_def, ← shiftedPartialMean_univ]
            exact abs_distPartialMean_shift_le_shiftedPartialMean Finset.univ D _
    _ = shiftedMean D := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_Icc_zero_one_pi',
          ENNReal.toReal_one, one_mul]

/-- Repaired lower bound for $1 \le q < \infty$: $2^{|J| - d} \lambda_J^*[\mathscr{D}] \le
L_q^*[\mathscr{D}]$. -/
theorem two_zpow_mul_shiftedPartialMean_le_shiftedLpDiscrepancy {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (D : PeriodicPointSet d) (J : Finset (Fin d)) :
    (2 : ℝ) ^ ((J.card : ℤ) - (d : ℤ)) * shiftedPartialMean J D ≤ shiftedLpDiscrepancy q D :=
  (two_zpow_mul_shiftedPartialMean_le_shiftedMean D J).trans
    ((shiftedMean_le_shiftedLpDiscrepancy_one D).trans (shiftedLpDiscrepancy_mono zero_lt_one hq D))

/-- Repaired lower bound for $q = \infty$: $2^{|J| - d} \lambda_J^*[\mathscr{D}] \le
L_\infty^*[\mathscr{D}]$. -/
theorem two_zpow_mul_shiftedPartialMean_le_shiftedLinfDiscrepancy {d : ℕ}
    (D : PeriodicPointSet d) (J : Finset (Fin d)) :
    (2 : ℝ) ^ ((J.card : ℤ) - (d : ℤ)) * shiftedPartialMean J D ≤ shiftedLinfDiscrepancy D :=
  (two_zpow_mul_shiftedPartialMean_le_shiftedLpDiscrepancy le_rfl D J).trans
    (shiftedLpDiscrepancy_le_shiftedLinfDiscrepancy zero_lt_one D)

/-! ### 5. Equivalence of $L_\infty$ and Shifted $L_\infty$ Discrepancies -/

private noncomputable def shiftDecompCoeff (y w : ℝ) (k : Fin 3) : ℝ :=
  match k with
  | 0 => 1
  | 1 => -1
  | 2 => if y + w < 1 then 0 else 1

private noncomputable def shiftDecompPt (y w : ℝ) (k : Fin 3) : ℝ :=
  match k with
  | 0 => if y + w < 1 then y + w else y + w - 1
  | 1 => w
  | 2 => 1

private lemma abs_shiftDecompCoeff_le_one (y w : ℝ) (k : Fin 3) :
    |shiftDecompCoeff y w k| ≤ 1 := by
  fin_cases k <;> dsimp [shiftDecompCoeff] <;> [norm_num; norm_num; split_ifs <;> norm_num]

private lemma shiftDecompPt_mem_Icc {y w : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Ico (0 : ℝ) 1) (k : Fin 3) :
    shiftDecompPt y w k ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases k <;> dsimp [shiftDecompPt]
  · split_ifs with h
    · exact ⟨by linarith [hy.1, hw.1], h.le⟩
    · exact ⟨by linarith, by linarith [hy.2, hw.2]⟩
  · exact ⟨hw.1, hw.2.le⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma fractBoxInd_sub_eq_sum_shiftDecomp {y w : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) :
    fractBoxInd (x - w) y =
      ∑ k : Fin 3, shiftDecompCoeff y w k * fractBoxInd x (shiftDecompPt y w k) := by
  rw [Fin.sum_univ_three]; dsimp [shiftDecompCoeff, shiftDecompPt]
  set u := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hxw : Int.fract (x - w) = Int.fract (u - w) := by
    rw [show x - w = (u - w) + (⌊x⌋ : ℤ) by simp only [u, Int.fract]; ring, Int.fract_add_intCast]
  by_cases hyw : y + w < 1
  · simp only [ite_eq_left hyw, zero_mul, add_zero, one_mul, neg_one_mul]
    by_cases huw : u < w
    · have hfl : ⌊u - w⌋ = -1 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hw.2], by norm_num; linarith⟩
      have hfr : Int.fract (u - w) = u - w + 1 := by rw [Int.fract, hfl]; push_cast; ring
      have hn : ¬ Int.fract (x - w) < y := by rw [hxw, hfr]; linarith [hu0, hyw]
      rw [fractBoxInd_of_le (not_lt.mp hn), fractBoxInd_of_lt (by linarith [hy.1]),
        fractBoxInd_of_lt huw]; ring
    · have hfr : Int.fract (u - w) = u - w :=
        Int.fract_eq_self.mpr ⟨by linarith [not_lt.mp huw], by linarith [hw.1, Int.fract_lt_one x]⟩
      rw [fractBoxInd_of_le (not_lt.mp huw)]
      by_cases h : u < y + w
      · rw [fractBoxInd_of_lt (by rw [hxw, hfr]; linarith), fractBoxInd_of_lt h]; ring
      · rw [fractBoxInd_of_le (by rw [hxw, hfr]; linarith), fractBoxInd_of_le (not_lt.mp h)]; ring
  · simp only [ite_eq_right hyw, one_mul, neg_one_mul, fractBoxInd_of_one_le le_rfl]
    have h1yw : 1 ≤ y + w := not_lt.mp hyw
    by_cases huw : u < w
    · have hfl : ⌊u - w⌋ = -1 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hw.2], by norm_num; linarith⟩
      have hfr : Int.fract (u - w) = u - w + 1 := by rw [Int.fract, hfl]; push_cast; ring
      rw [fractBoxInd_of_lt huw]
      by_cases h : u < y + w - 1
      · rw [fractBoxInd_of_lt (by rw [hxw, hfr]; linarith), fractBoxInd_of_lt h]; ring
      · rw [fractBoxInd_of_le (by rw [hxw, hfr]; linarith), fractBoxInd_of_le (not_lt.mp h)]; ring
    · have hfr : Int.fract (u - w) = u - w :=
        Int.fract_eq_self.mpr ⟨by linarith [not_lt.mp huw], by linarith [hw.1, Int.fract_lt_one x]⟩
      rw [fractBoxInd_of_lt (by rw [hxw, hfr]; linarith [hy.2, Int.fract_lt_one x]),
        fractBoxInd_of_le (not_lt.mp huw), fractBoxInd_of_le (by linarith [hy.2])]; ring

private lemma id_eq_sum_shiftDecomp (y w : ℝ) :
    y = ∑ k : Fin 3, shiftDecompCoeff y w k * shiftDecompPt y w k := by
  rw [Fin.sum_univ_three]; dsimp [shiftDecompCoeff, shiftDecompPt]; split_ifs <;> ring

/-- Lower bound $L_\infty[\mathscr{D}] \le L_\infty^*[\mathscr{D}]$. -/
theorem linfDiscrepancy_le_shiftedLinfDiscrepancy {d : ℕ} (D : PeriodicPointSet d) :
    linfDiscrepancy D ≤ shiftedLinfDiscrepancy D := by
  simpa using linfDiscrepancy_shift_le_shiftedLinfDiscrepancy D 0

/-- Upper bound $L_\infty^*[\mathscr{D}] \le 3^d L_\infty[\mathscr{D}]$. -/
theorem shiftedLinfDiscrepancy_le_three_pow_mul_linfDiscrepancy {d : ℕ}
    (D : PeriodicPointSet d) :
    shiftedLinfDiscrepancy D ≤ (3 : ℝ) ^ d * linfDiscrepancy D := by
  rw [shiftedLinfDiscrepancy_eq_sSup_Icc]
  refine csSup_le ⟨linfDiscrepancy (D.shift 0), 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨Z, _, rfl⟩; dsimp only; rw [linfDiscrepancy_def]
  refine csSup_le ⟨|distLocalDiscrepancy (D.shift Z) 0|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨Y, hY, rfl⟩; dsimp only
  let w : Fin d → ℝ := fun j ↦ Int.fract (-Z j)
  have hw (j : Fin d) : w j ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hpoint (X : Fin d → ℝ) : pointDiscrepancy (X + Z) Y =
      ∑ κ : Fin d → Fin 3, (∏ j : Fin d, shiftDecompCoeff (Y j) (w j) (κ j)) *
        pointDiscrepancy X (fun j ↦ shiftDecompPt (Y j) (w j) (κ j)) := by
    have hm : ∃ m : Fin d → ℤ, X + Z = (X - w) + intVecCast m :=
      ⟨fun j ↦ -⌊-Z j⌋, funext fun j ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, intVecCast_apply, w, Int.fract, Int.cast_neg]; ring⟩
    obtain ⟨m, hm⟩ := hm
    rw [hm, show intVecCast m = fun j ↦ (m j : ℝ) from rfl, pointDiscrepancy_add_intCast,
      pointDiscrepancy_def, boxInd_def, partialBoxInd_def, boxVol_def, partialBoxVol_def]
    have hInd : (∏ j : Fin d, fractBoxInd ((X - w) j) (Y j)) =
        ∑ κ : Fin d → Fin 3, (∏ j : Fin d, shiftDecompCoeff (Y j) (w j) (κ j)) *
          boxInd X (fun j ↦ shiftDecompPt (Y j) (w j) (κ j)) := by
      simp_rw [Pi.sub_apply, fun j ↦ fractBoxInd_sub_eq_sum_shiftDecomp ⟨hY.1 j, hY.2 j⟩ (hw j)
        (X j), Fintype.prod_sum]
      exact Finset.sum_congr rfl fun κ _ ↦ by
        rw [Finset.prod_mul_distrib, boxInd_def, partialBoxInd_def]
    have hVol : (∏ j : Fin d, Y j) =
        ∑ κ : Fin d → Fin 3, (∏ j : Fin d, shiftDecompCoeff (Y j) (w j) (κ j)) *
          boxVol (fun j ↦ shiftDecompPt (Y j) (w j) (κ j)) := by
      conv_lhs => rw [show (∏ j : Fin d, Y j) = ∏ j : Fin d, ∑ k : Fin 3,
        shiftDecompCoeff (Y j) (w j) k * shiftDecompPt (Y j) (w j) k from
          Finset.prod_congr rfl fun j _ ↦ id_eq_sum_shiftDecomp (Y j) (w j), Fintype.prod_sum]
      exact Finset.sum_congr rfl fun κ _ ↦ by
        rw [Finset.prod_mul_distrib, boxVol_def, partialBoxVol_def]
    rw [hInd, hVol, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun κ _ ↦ by rw [pointDiscrepancy_def, mul_sub]
  have hdist : distLocalDiscrepancy (D.shift Z) Y =
      ∑ κ : Fin d → Fin 3, (∏ j : Fin d, shiftDecompCoeff (Y j) (w j) (κ j)) *
        distLocalDiscrepancy D (fun j ↦ shiftDecompPt (Y j) (w j) (κ j)) := by
    rw [distLocalDiscrepancy_shift]; simp_rw [hpoint]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [distLocalDiscrepancy_eq_sum_unitCubeReps, Finset.mul_sum]
  rw [hdist]
  calc |∑ κ : Fin d → Fin 3, (∏ j : Fin d, shiftDecompCoeff (Y j) (w j) (κ j)) *
          distLocalDiscrepancy D (fun j ↦ shiftDecompPt (Y j) (w j) (κ j))|
      ≤ ∑ κ : Fin d → Fin 3, |(∏ j : Fin d, shiftDecompCoeff (Y j) (w j) (κ j)) *
          distLocalDiscrepancy D (fun j ↦ shiftDecompPt (Y j) (w j) (κ j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d → Fin 3, linfDiscrepancy D := Finset.sum_le_sum fun κ _ ↦ by
        rw [abs_mul]
        have hc : |∏ j : Fin d, shiftDecompCoeff (Y j) (w j) (κ j)| ≤ 1 := by
          rw [Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
            abs_shiftDecompCoeff_le_one (Y j) (w j) (κ j)
        have hl := abs_distLocalDiscrepancy_le_linfDiscrepancy D
          ⟨fun j ↦ (shiftDecompPt_mem_Icc ⟨hY.1 j, hY.2 j⟩ (hw j) (κ j)).1,
           fun j ↦ (shiftDecompPt_mem_Icc ⟨hY.1 j, hY.2 j⟩ (hw j) (κ j)).2⟩
        exact (mul_le_mul hc hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (3 : ℝ) ^ d * linfDiscrepancy D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Equivalence of $L_\infty[\mathscr{D}]$ and $L_\infty^*[\mathscr{D}]$:
$L_\infty[\mathscr{D}] \le L_\infty^*[\mathscr{D}] \le 3^d L_\infty[\mathscr{D}]$. -/
theorem linfDiscrepancy_and_shiftedLinfDiscrepancy_bounds {d : ℕ} (D : PeriodicPointSet d) :
    linfDiscrepancy D ≤ shiftedLinfDiscrepancy D ∧
      shiftedLinfDiscrepancy D ≤ (3 : ℝ) ^ d * linfDiscrepancy D :=
  ⟨linfDiscrepancy_le_shiftedLinfDiscrepancy D,
    shiftedLinfDiscrepancy_le_three_pow_mul_linfDiscrepancy D⟩


end Papers.arxiv_2309_01547
