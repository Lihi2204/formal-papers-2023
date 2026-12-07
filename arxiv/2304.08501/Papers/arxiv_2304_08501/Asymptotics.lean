module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Michael Hartglass, Daniel
   Ostrov, Byron Walden, "A Fair Shake: How close can the sum of $n$-sided dice be to a uniform
   distribution?", arXiv:2304.08501 (v2), https://arxiv.org/abs/2304.08501v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2304_08501.OptimalTwoDice

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Section 3 Asymptotic Decay and Weak Convergence to the Continuous Limit

This module formalizes Remarks 1 and 2 at the end of Section 3 of
Asgarli, Hartglass, Ostrov, and Walden (`arXiv:2304.08501v2`):

- **Remark 1 ($O(1/n^2)$ convergence to zero)**: `tendsto_optimalTwoDiceDist_atTop` and
  `optimalTwoDiceDist_isBigO`, showing that $D_{\min}(n) = \frac{1}{2(2n-1)(3n-2)} \to 0$ as
  $n \to \infty$ at rate $O(1/n^2)$.
- **Remark 2 (Continuous convolution identity and weak convergence)**:
  - The limiting continuous probability measures `bernoulliZeroOneMeasure`
    ($\frac{1}{2}(\delta_0 + \delta_1)$), `unitUniformMeasure` ($\mathrm{Unif}[0, 1]$), and
    `twoUniformMeasure` ($\mathrm{Unif}[0, 2]$) on $\mathbb{R}$, verified uniform via
    `MeasureTheory.pdf.IsUniform`, together with the convolution identity
    $X + Y \sim \mathrm{Unif}[0, 2]$ for independent $X \sim \frac{1}{2}(\delta_0 + \delta_1)$ and
    $Y \sim \mathrm{Unif}[0, 1]$ (`map_add_bernoulliZeroOne_prod_unitUniform`).
  - Normalized discrete optimal dice laws `normalizedDieMeasure`, `optimalEndpointNormMeasure`, and
    `optimalInteriorNormMeasure` supported on $\{1/n, 2/n, \dots, 1\}$, and weak convergence
    (convergence in distribution in `MeasureTheory.ProbabilityMeasure ℝ`) as $n \to \infty$:
    `tendsto_optimalEndpointNormMeasure` and `tendsto_optimalInteriorNormMeasure`.

## Main declarations

- `Papers.arxiv_2304_08501.tendsto_optimalTwoDiceDist_atTop`
- `Papers.arxiv_2304_08501.optimalTwoDiceDist_isBigO`
- `Papers.arxiv_2304_08501.bernoulliZeroOneMeasure`
- `Papers.arxiv_2304_08501.unitUniformMeasure`
- `Papers.arxiv_2304_08501.twoUniformMeasure`
- `Papers.arxiv_2304_08501.isUniform_unitUniformMeasure`
- `Papers.arxiv_2304_08501.isUniform_twoUniformMeasure`
- `Papers.arxiv_2304_08501.map_add_bernoulliZeroOne_prod_unitUniform`
- `Papers.arxiv_2304_08501.normalizedDieMeasure`
- `Papers.arxiv_2304_08501.optimalEndpointNormMeasure`
- `Papers.arxiv_2304_08501.optimalInteriorNormMeasure`
- `Papers.arxiv_2304_08501.tendsto_optimalEndpointNormMeasure`
- `Papers.arxiv_2304_08501.tendsto_optimalInteriorNormMeasure`

## Source correspondence

- `main.tex`:
  - Section 3, Remark 1 (lines 292–294): `tendsto_optimalTwoDiceDist_atTop`,
    `optimalTwoDiceDist_isBigO`.
  - Section 3, Remark 2 (lines 296–298): `bernoulliZeroOneMeasure`, `unitUniformMeasure`,
    `twoUniformMeasure`, `isUniform_unitUniformMeasure`, `isUniform_twoUniformMeasure`,
    `map_add_bernoulliZeroOne_prod_unitUniform`, `normalizedDieMeasure`,
    `optimalEndpointNormMeasure`, `optimalInteriorNormMeasure`,
    `tendsto_optimalEndpointNormMeasure`, `tendsto_optimalInteriorNormMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_08501

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction

section RemarkOne

private lemma optimalTwoDiceDist_le_inv_sq {n : ℕ} (hn : 2 ≤ n) :
    optimalTwoDiceDist n ≤ 1 / (n : ℝ) ^ 2 := by
  rw [optimalTwoDiceDist_def]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hle : (n : ℝ) ^ 2 ≤ 2 * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2) := by
    have hquad : (0 : ℝ) ≤ 11 * (n : ℝ) ^ 2 - 14 * (n : ℝ) + 4 := by
      have hid :
          11 * (n : ℝ) ^ 2 - 14 * (n : ℝ) + 4 =
            (11 * (n : ℝ) - 4) * ((n : ℝ) - 1) + (n : ℝ) := by
        ring
      nlinarith
    linarith
  exact one_div_le_one_div_of_le hsq_pos hle

/-- Remark 1: the optimal two-dice sum-of-squares distance $D_{\min}(n)$ is $O(1 / n^2)$ as
$n \to \infty$. -/
theorem optimalTwoDiceDist_isBigO :
    Asymptotics.IsBigO Filter.atTop optimalTwoDiceDist (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hnonneg : 0 ≤ optimalTwoDiceDist n := (optimalTwoDiceDist_pos hn).le
  have hsq_nonneg : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hsq_nonneg, one_mul]
  exact optimalTwoDiceDist_le_inv_sq hn

/-- Remark 1: the optimal two-dice sum-of-squares distance $D_{\min}(n)$ converges to $0$ as
$n \to \infty$. -/
theorem tendsto_optimalTwoDiceDist_atTop :
    Filter.Tendsto optimalTwoDiceDist Filter.atTop (nhds 0) := by
  have h_zero : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
  have h_upper : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    have h1n : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (n : ℝ)⁻¹) Filter.atTop (nhds (0 * 0)) :=
      h1n.mul h1n
    rw [mul_zero] at hmul
    simpa [one_div, sq] using hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_zero h_upper
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ (optimalTwoDiceDist_pos hn).le⟩)
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ optimalTwoDiceDist_le_inv_sq hn⟩)

end RemarkOne

section ContinuousLimit

/-- The limiting continuous probability measure $\frac{1}{2}(\delta_0 + \delta_1)$ on $\mathbb{R}$
assigning probability $\frac{1}{2}$ to each of $0$ and $1$. -/
noncomputable def bernoulliZeroOneMeasure : MeasureTheory.ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1 / 2) • MeasureTheory.Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 / 2) • MeasureTheory.Measure.dirac (1 : ℝ),
    ⟨by simp [← two_mul, ENNReal.mul_inv_cancel]⟩⟩

/-- Unfolding formula for the underlying measure of `bernoulliZeroOneMeasure`. -/
lemma coe_bernoulliZeroOneMeasure :
    (bernoulliZeroOneMeasure : MeasureTheory.Measure ℝ) =
      ENNReal.ofReal (1 / 2) • MeasureTheory.Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 2) • MeasureTheory.Measure.dirac (1 : ℝ) :=
  rfl

/-- The uniform probability measure $\mathrm{Unif}[0, 1]$ on $\mathbb{R}$. -/
noncomputable def unitUniformMeasure : MeasureTheory.ProbabilityMeasure ℝ :=
  ⟨MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), ⟨by simp⟩⟩

/-- Unfolding formula for the underlying measure of `unitUniformMeasure`. -/
lemma coe_unitUniformMeasure :
    (unitUniformMeasure : MeasureTheory.Measure ℝ) =
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) :=
  rfl

/-- The uniform probability measure $\mathrm{Unif}[0, 2]$ on $\mathbb{R}$. -/
noncomputable def twoUniformMeasure : MeasureTheory.ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1 / 2) • MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 2),
    ⟨by simp [Real.volume_Icc, ENNReal.inv_mul_cancel]⟩⟩

/-- Unfolding formula for the underlying measure of `twoUniformMeasure`. -/
lemma coe_twoUniformMeasure :
    (twoUniformMeasure : MeasureTheory.Measure ℝ) =
      ENNReal.ofReal (1 / 2) • MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 2) :=
  rfl

/-- `unitUniformMeasure` has uniform law on $[0, 1]$ with respect to Lebesgue measure. -/
lemma isUniform_unitUniformMeasure :
    MeasureTheory.pdf.IsUniform id (Set.Icc (0 : ℝ) 1)
      (unitUniformMeasure : MeasureTheory.Measure ℝ) := by
  refine ⟨aemeasurable_id, ?_⟩
  rw [MeasureTheory.Measure.map_id, coe_unitUniformMeasure, ProbabilityTheory.cond]
  simp

/-- `twoUniformMeasure` has uniform law on $[0, 2]$ with respect to Lebesgue measure. -/
lemma isUniform_twoUniformMeasure :
    MeasureTheory.pdf.IsUniform id (Set.Icc (0 : ℝ) 2)
      (twoUniformMeasure : MeasureTheory.Measure ℝ) := by
  refine ⟨aemeasurable_id, ?_⟩
  rw [MeasureTheory.Measure.map_id, coe_twoUniformMeasure, ProbabilityTheory.cond]
  simp [Real.volume_Icc]

private lemma restrict_Icc_eq_Ioc (a b : ℝ) :
    MeasureTheory.volume.restrict (Set.Icc a b) = MeasureTheory.volume.restrict (Set.Ioc a b) :=
  (MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm

/-- Remark 2 (continuous convolution identity): if $X \sim \frac{1}{2}(\delta_0 + \delta_1)$ and
$Y \sim \mathrm{Unif}[0, 1]$ are independent, then $X + Y \sim \mathrm{Unif}[0, 2]$. -/
theorem map_add_bernoulliZeroOne_prod_unitUniform :
    (((bernoulliZeroOneMeasure : MeasureTheory.Measure ℝ).prod
        (unitUniformMeasure : MeasureTheory.Measure ℝ)).map
      (fun p : ℝ × ℝ ↦ p.1 + p.2)) =
      (twoUniformMeasure : MeasureTheory.Measure ℝ) := by
  ext s hs
  have hmeas_add : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  rw [MeasureTheory.Measure.map_apply hmeas_add hs,
    MeasureTheory.Measure.prod_apply (hmeas_add hs),
    coe_bernoulliZeroOneMeasure, coe_unitUniformMeasure, coe_twoUniformMeasure]
  rw [MeasureTheory.lintegral_add_measure, MeasureTheory.lintegral_smul_measure,
    MeasureTheory.lintegral_smul_measure,
    MeasureTheory.lintegral_dirac' _ (measurable_measure_prodMk_left (hmeas_add hs)),
    MeasureTheory.lintegral_dirac' _ (measurable_measure_prodMk_left (hmeas_add hs))]
  have hpre0 : Prod.mk (0 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) = s := by
    ext y
    simp
  have hpre1 :
      Prod.mk (1 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) =
        (fun y : ℝ ↦ 1 + y) ⁻¹' s := by
    ext y
    rfl
  rw [hpre0, hpre1, smul_apply, MeasureTheory.Measure.restrict_apply hs,
    MeasureTheory.Measure.restrict_apply (measurable_const_add 1 hs),
    MeasureTheory.Measure.restrict_apply hs]
  have htrans :
      MeasureTheory.volume (((fun y : ℝ ↦ 1 + y) ⁻¹' s) ∩ Set.Icc (0 : ℝ) 1) =
        MeasureTheory.volume (s ∩ Set.Icc (1 : ℝ) 2) := by
    have hmap : MeasureTheory.volume.map (fun y : ℝ ↦ 1 + y) = MeasureTheory.volume :=
      MeasureTheory.map_add_left_eq_self MeasureTheory.volume 1
    have hset :
        (fun y : ℝ ↦ 1 + y) ⁻¹' (s ∩ Set.Icc (1 : ℝ) 2) =
          ((fun y : ℝ ↦ 1 + y) ⁻¹' s) ∩ Set.Icc (0 : ℝ) 1 := by
      ext y
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
      constructor <;> rintro ⟨hy1, hy2, hy3⟩ <;> exact ⟨hy1, by linarith, by linarith⟩
    rw [← hset, ← MeasureTheory.Measure.map_apply (measurable_const_add 1)
      (hs.inter measurableSet_Icc), hmap]
  rw [htrans, smul_eq_mul, smul_eq_mul, ← mul_add]
  have hdisj : Disjoint (s ∩ Set.Ioc (0 : ℝ) 1) (s ∩ Set.Ioc (1 : ℝ) 2) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hle : x ≤ 1 := hx1.2.2
    have hgt : 1 < x := hx2.2.1
    linarith
  have hunion :
      (s ∩ Set.Ioc (0 : ℝ) 1) ∪ (s ∩ Set.Ioc (1 : ℝ) 2) = s ∩ Set.Ioc (0 : ℝ) 2 := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · rintro (⟨hxs, h0, h1⟩ | ⟨hxs, h1, h2⟩) <;> exact ⟨hxs, by linarith, by linarith⟩
    · rintro ⟨hxs, h0, h2⟩
      rcases le_or_gt x 1 with h1 | h1
      · exact Or.inl ⟨hxs, h0, h1⟩
      · exact Or.inr ⟨hxs, h1, h2⟩
  have hIcc01 :
      MeasureTheory.volume (s ∩ Set.Icc (0 : ℝ) 1) =
        MeasureTheory.volume (s ∩ Set.Ioc (0 : ℝ) 1) := by
    rw [← MeasureTheory.Measure.restrict_apply hs, ← MeasureTheory.Measure.restrict_apply hs,
      restrict_Icc_eq_Ioc]
  have hIcc12 :
      MeasureTheory.volume (s ∩ Set.Icc (1 : ℝ) 2) =
        MeasureTheory.volume (s ∩ Set.Ioc (1 : ℝ) 2) := by
    rw [← MeasureTheory.Measure.restrict_apply hs, ← MeasureTheory.Measure.restrict_apply hs,
      restrict_Icc_eq_Ioc]
  have hIcc02 :
      MeasureTheory.volume (s ∩ Set.Icc (0 : ℝ) 2) =
        MeasureTheory.volume (s ∩ Set.Ioc (0 : ℝ) 2) := by
    rw [← MeasureTheory.Measure.restrict_apply hs, ← MeasureTheory.Measure.restrict_apply hs,
      restrict_Icc_eq_Ioc]
  rw [hIcc01, hIcc12, hIcc02,
    ← MeasureTheory.measure_union hdisj (hs.inter measurableSet_Ioc), hunion, smul_eq_mul]

/-- Integration against `bernoulliZeroOneMeasure` evaluates to $\frac{1}{2}(f(0) + f(1))$. -/
lemma integral_bernoulliZeroOneMeasure (f : ℝ →ᵇ ℝ) :
    ∫ x, f x ∂(bernoulliZeroOneMeasure : MeasureTheory.Measure ℝ) =
      1 / 2 * f 0 + 1 / 2 * f 1 := by
  have hint : ∀ x : ℝ, MeasureTheory.Integrable f (MeasureTheory.Measure.dirac x) := fun x ↦
    MeasureTheory.Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall f.norm_coe_le_norm)
  rw [coe_bernoulliZeroOneMeasure,
    MeasureTheory.integral_add_measure
      ((hint 0).smul_measure ENNReal.ofReal_ne_top)
      ((hint 1).smul_measure ENNReal.ofReal_ne_top),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  simp

end ContinuousLimit

section WeakConvergence

/-- The probability measure on $\mathbb{R}$ induced by an $n$-sided probability die `p` with
faces normalized to $\{1/n, 2/n, \dots, 1\}$. -/
noncomputable def normalizedDieMeasure {n : ℕ} {p : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) : MeasureTheory.ProbabilityMeasure ℝ :=
  ⟨hp.toPMF.toMeasure.map (fun i : Fin n ↦ ((i.val + 1 : ℕ) : ℝ) / (n : ℝ)),
    ⟨by
      rw [MeasureTheory.Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
        Set.preimage_univ]
      exact MeasureTheory.measure_univ⟩⟩

/-- Integration against `normalizedDieMeasure hp` equals the finite expectation
$\sum_{i=0}^{n-1} p_i f((i + 1) / n)$. -/
lemma integral_normalizedDieMeasure {n : ℕ} {p : Fin n → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (f : ℝ →ᵇ ℝ) :
    ∫ x, f x ∂(normalizedDieMeasure hp : MeasureTheory.Measure ℝ) =
      ∑ i : Fin n, p i * f (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hcoe :
      (normalizedDieMeasure hp : MeasureTheory.Measure ℝ) =
        hp.toPMF.toMeasure.map (fun i : Fin n ↦ ((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) :=
    rfl
  rw [hcoe, MeasureTheory.integral_map (measurable_of_countable _).aemeasurable
    f.continuous.aestronglyMeasurable, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hp.toReal_toPMF_apply i, smul_eq_mul]

/-- The normalized probability measure on $\mathbb{R}$ of the endpoint-concentrated optimal die
for $n \ge 2$. -/
noncomputable def optimalEndpointNormMeasure {n : ℕ} (hn : 2 ≤ n) :
    MeasureTheory.ProbabilityMeasure ℝ :=
  normalizedDieMeasure (isProbDist_optimalEndpointDie hn)

/-- The normalized probability measure on $\mathbb{R}$ of the interior-weighted optimal die
for $n \ge 2$. -/
noncomputable def optimalInteriorNormMeasure {n : ℕ} (hn : 2 ≤ n) :
    MeasureTheory.ProbabilityMeasure ℝ :=
  normalizedDieMeasure (isProbDist_optimalInteriorDie hn)

private lemma sum_fin_split_ends'' {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℝ) :
    (∑ i : Fin n, g i) =
      g ⟨0, by omega⟩ + g ⟨n - 1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2), g i := by
  let i0 : Fin n := ⟨0, by omega⟩
  let iN : Fin n := ⟨n - 1, by omega⟩
  have hlast_ne : iN ≠ i0 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i0, iN] at hv
    omega
  have hlast_mem : iN ∈ Finset.univ.erase i0 :=
    Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ _⟩
  have hfilter :
      (Finset.univ.erase i0).erase iN =
        Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, true_and, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      have hv1 : i.val ≠ n - 1 := fun h ↦ h1 (Fin.ext h)
      have hv2 : i.val ≠ 0 := fun h ↦ h2 (Fin.ext h)
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hv := congrArg Fin.val h
        dsimp [iN] at hv
        omega
      · have hv := congrArg Fin.val h
        dsimp [i0] at hv
        omega
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i0),
    ← Finset.add_sum_erase (Finset.univ.erase i0) g hlast_mem, hfilter]
  ring

/-- Remark 2 (weak convergence of $X_n$): the normalized endpoint-concentrated optimal dice
measures converge in distribution (weakly in `MeasureTheory.ProbabilityMeasure ℝ`) to
`bernoulliZeroOneMeasure` ($\frac{1}{2}(\delta_0 + \delta_1)$) as $n \to \infty$. -/
theorem tendsto_optimalEndpointNormMeasure :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 2 ≤ n then optimalEndpointNormMeasure hn else bernoulliZeroOneMeasure)
      Filter.atTop (nhds bernoulliZeroOneMeasure) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hev :
      ∀ᶠ n : ℕ in Filter.atTop,
        (∫ x, f x ∂((if hn : 2 ≤ n then optimalEndpointNormMeasure hn
          else bernoulliZeroOneMeasure : MeasureTheory.ProbabilityMeasure ℝ) :
            MeasureTheory.Measure ℝ)) =
          1 / 2 * f (1 / (n : ℝ)) + 1 / 2 * f 1 := by
    refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
    rw [dite_eq_left hn, optimalEndpointNormMeasure, integral_normalizedDieMeasure,
      sum_fin_split_ends'' hn]
    have hinter :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
          optimalEndpointDie n i * f (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hi2⟩
      rw [optimalEndpointDie_interior hi1 hi2, zero_mul]
    have h0 :
        optimalEndpointDie n ⟨0, by omega⟩ * f ((((0 : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) =
          1 / 2 * f (1 / (n : ℝ)) := by
      rw [optimalEndpointDie_zero (by omega)]
      simp
    have hN :
        optimalEndpointDie n ⟨n - 1, by omega⟩ *
            f ((((n - 1) + 1 : ℕ) : ℝ) / (n : ℝ)) =
          1 / 2 * f 1 := by
      rw [optimalEndpointDie_last (by omega)]
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hsub, div_self hn_ne]
    rw [hinter, add_zero, h0, hN]
  rw [Filter.tendsto_congr' hev, integral_bernoulliZeroOneMeasure]
  have h1n : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hf0 : Filter.Tendsto (fun n : ℕ ↦ f (1 / (n : ℝ))) Filter.atTop (nhds (f 0)) :=
    (f.continuous.tendsto 0).comp h1n
  exact (tendsto_const_nhds.mul hf0).add tendsto_const_nhds

private noncomputable def riemannStep (f : ℝ →ᵇ ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then f 1 else f ((((Nat.floor ((n : ℝ) * x) + 1 : ℕ) : ℝ)) / (n : ℝ))

private lemma measurable_riemannStep (f : ℝ →ᵇ ℝ) (n : ℕ) : Measurable (riemannStep f n) := by
  unfold riemannStep
  split_ifs
  · exact measurable_const
  · refine f.continuous.measurable.comp ?_
    refine Measurable.div_const ?_ _
    refine measurable_from_top.comp ?_
    exact (Measurable.comp Nat.measurable_floor (measurable_const.mul measurable_id)).add_const 1

private lemma tendsto_riemannStep_of_mem_Ioo (f : ℝ →ᵇ ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ riemannStep f n x) Filter.atTop (nhds (f x)) := by
  have harg :
      Filter.Tendsto
        (fun n : ℕ ↦ (((Nat.floor ((n : ℝ) * x) + 1 : ℕ) : ℝ)) / (n : ℝ))
        Filter.atTop (nhds x) := by
    have h_lower : Filter.Tendsto (fun _ : ℕ ↦ x) Filter.atTop (nhds x) := tendsto_const_nhds
    have h_upper : Filter.Tendsto (fun n : ℕ ↦ x + 1 / (n : ℝ)) Filter.atTop (nhds x) := by
      simp_rw [one_div]
      simpa using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower h_upper
      (Filter.eventually_atTop.mpr ⟨(1 : ℕ), fun n hn ↦ ?_⟩)
      (Filter.eventually_atTop.mpr ⟨(1 : ℕ), fun n hn ↦ ?_⟩)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hnx_nn : 0 ≤ (n : ℝ) * x := mul_nonneg hn_pos.le hx.1.le
      have hle : (Nat.floor ((n : ℝ) * x) : ℝ) ≤ (n : ℝ) * x := Nat.floor_le hnx_nn
      have hlt : (n : ℝ) * x < (Nat.floor ((n : ℝ) * x) : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hn_pos]
      push_cast
      linarith
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hnx_nn : 0 ≤ (n : ℝ) * x := mul_nonneg hn_pos.le hx.1.le
      have hle : (Nat.floor ((n : ℝ) * x) : ℝ) ≤ (n : ℝ) * x := Nat.floor_le hnx_nn
      rw [div_le_iff₀ hn_pos]
      push_cast
      have hmul : (x + 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * x + 1 := by
        field_simp [hn_pos.ne']
      linarith
  have hev :
      ∀ᶠ n : ℕ in Filter.atTop,
        riemannStep f n x = f ((((Nat.floor ((n : ℝ) * x) + 1 : ℕ) : ℝ)) / (n : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨(1 : ℕ), fun n hn ↦ ?_⟩
    simp [riemannStep, Nat.ne_of_gt hn]
  rw [Filter.tendsto_congr' hev]
  exact (f.continuous.tendsto x).comp harg

private lemma integral_riemannStep_unitUniform (f : ℝ →ᵇ ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, riemannStep f n x ∂(unitUniformMeasure : MeasureTheory.Measure ℝ) =
      (1 / (n : ℝ)) * ∑ i : Fin n, f (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  rw [coe_unitUniformMeasure, restrict_Icc_eq_Ioc]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpart :
      Set.Ioc (0 : ℝ) 1 =
        ⋃ i : Fin n, Set.Ioc ((i.val : ℝ) / (n : ℝ)) (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    ext x
    simp only [Set.mem_Ioc, Set.mem_iUnion]
    constructor
    · rintro ⟨hx0, hx1⟩
      have hnx_pos : 0 < (n : ℝ) * x := mul_pos hn_pos hx0
      have hnx_le : (n : ℝ) * x ≤ (n : ℝ) := by nlinarith
      let k : ℕ := Nat.ceil ((n : ℝ) * x) - 1
      have hk_lt : k < n := by
        have hceil_le : Nat.ceil ((n : ℝ) * x) ≤ n := Nat.ceil_le.mpr hnx_le
        have hceil_pos : 1 ≤ Nat.ceil ((n : ℝ) * x) :=
          Nat.succ_le_of_lt (Nat.ceil_pos.mpr hnx_pos)
        omega
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · dsimp
        rw [div_lt_iff₀ hn_pos]
        by_cases hk0 : k = 0
        · rw [hk0]
          simp only [Nat.cast_zero]
          exact mul_pos hx0 hn_pos
        · have hceil_eq : k + 1 = Nat.ceil ((n : ℝ) * x) := by
            have hceil_pos : 1 ≤ Nat.ceil ((n : ℝ) * x) :=
              Nat.succ_le_of_lt (Nat.ceil_pos.mpr hnx_pos)
            omega
          have hlt_ceil : (k : ℝ) < (n : ℝ) * x := by
            by_contra! hle
            have : Nat.ceil ((n : ℝ) * x) ≤ k := Nat.ceil_le.mpr hle
            omega
          linarith
      · dsimp
        rw [le_div_iff₀ hn_pos]
        have hceil_pos : 1 ≤ Nat.ceil ((n : ℝ) * x) :=
          Nat.succ_le_of_lt (Nat.ceil_pos.mpr hnx_pos)
        have hceil_eq : k + 1 = Nat.ceil ((n : ℝ) * x) := by omega
        push_cast
        rw [← Nat.cast_add_one, hceil_eq, mul_comm x (n : ℝ)]
        exact Nat.le_ceil _
    · rintro ⟨i, hi1, hi2⟩
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) / (n : ℝ) := by positivity
      have hi_le1 : (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt i.isLt)
      exact ⟨lt_of_le_of_lt hi0 hi1, le_trans hi2 hi_le1⟩
  have hdisj :
      Pairwise (Function.onFun Disjoint
        (fun i : Fin n ↦ Set.Ioc ((i.val : ℝ) / (n : ℝ)) (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)))) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle1 : x ≤ (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) := hxi.2
      have hgt1 : ((j.val : ℝ) / (n : ℝ)) < x := hxj.1
      have hle2 : (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((j.val : ℝ) / (n : ℝ)) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt) hn_pos.le
      linarith
    · have hle1 : x ≤ (((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) := hxj.2
      have hgt1 : ((i.val : ℝ) / (n : ℝ)) < x := hxi.1
      have hle2 : (((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((i.val : ℝ) / (n : ℝ)) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hgt) hn_pos.le
      linarith
  rw [hpart,
    MeasureTheory.Measure.restrict_iUnion_ae hdisj.aedisjoint
      (fun _ ↦ measurableSet_Ioc.nullMeasurableSet),
    MeasureTheory.integral_sum_measure
      (MeasureTheory.Integrable.of_bound
        (measurable_riemannStep f n).aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun x ↦ by
          unfold riemannStep
          split_ifs <;> exact f.norm_coe_le_norm _)),
    tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hae :
      ∀ᵐ x ∂(MeasureTheory.volume.restrict
        (Set.Ioc ((i.val : ℝ) / (n : ℝ)) (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)))),
        riemannStep f n x = f (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    have hnull :
        MeasureTheory.volume ({(((i.val + 1 : ℕ) : ℝ) / (n : ℝ))} : Set ℝ) = 0 :=
      Real.volume_singleton
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.mem_of_superset (MeasureTheory.compl_mem_ae_iff.mpr hnull) fun x hx hmem ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    have hlt_right : x < (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) := lt_of_le_of_ne hmem.2 hx
    have hfloor : Nat.floor ((n : ℝ) * x) = i.val := by
      rw [Nat.floor_eq_iff (mul_nonneg hn_pos.le (le_trans (by positivity) hmem.1.le))]
      have h1 : (i.val : ℝ) < x * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hmem.1
      have h2 : x * (n : ℝ) < ((i.val + 1 : ℕ) : ℝ) := (lt_div_iff₀ hn_pos).mp hlt_right
      push_cast at h2
      refine ⟨by linarith, by linarith⟩
    simp [riemannStep, Nat.ne_of_gt hn, hfloor]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const,
    MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ,
    Real.volume_Ioc, ENNReal.toReal_ofReal (by
      have : ((i.val : ℝ) / (n : ℝ)) ≤ (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hn_pos.le
      linarith), smul_eq_mul]
  have hlen :
      (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) - ((i.val : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by
    push_cast
    field_simp [hn_pos.ne']
    ring
  rw [hlen, mul_comm]

private lemma tendsto_riemann_sum_unitUniform (f : ℝ →ᵇ ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, f (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)))
      Filter.atTop
      (nhds (∫ x, f x ∂(unitUniformMeasure : MeasureTheory.Measure ℝ))) := by
  have hev :
      ∀ᶠ n : ℕ in Filter.atTop,
        (1 / (n : ℝ)) * ∑ i : Fin n, f (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) =
          ∫ x, riemannStep f n x ∂(unitUniformMeasure : MeasureTheory.Measure ℝ) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (integral_riemannStep_unitUniform f hn).symm⟩
  rw [Filter.tendsto_congr' hev]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (measurable_riemannStep f n).aestronglyMeasurable)
    (MeasureTheory.integrable_const _)
    (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
      unfold riemannStep
      split_ifs <;> exact f.norm_coe_le_norm _)
    ?_
  rw [coe_unitUniformMeasure, restrict_Icc_eq_Ioc,
    MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
  have hnull : MeasureTheory.volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
  refine Filter.mem_of_superset (MeasureTheory.compl_mem_ae_iff.mpr hnull) fun x hx hmem ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  exact tendsto_riemannStep_of_mem_Ioo f ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩

/-- Remark 2 (weak convergence of $Y_n$): the normalized interior-weighted optimal dice measures
converge in distribution (weakly in `MeasureTheory.ProbabilityMeasure ℝ`) to
`unitUniformMeasure` ($\mathrm{Unif}[0, 1]$) as $n \to \infty$. -/
theorem tendsto_optimalInteriorNormMeasure :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 2 ≤ n then optimalInteriorNormMeasure hn else unitUniformMeasure)
      Filter.atTop (nhds unitUniformMeasure) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hev :
      ∀ᶠ n : ℕ in Filter.atTop,
        (∫ x, f x ∂((if hn : 2 ≤ n then optimalInteriorNormMeasure hn
          else unitUniformMeasure : MeasureTheory.ProbabilityMeasure ℝ) :
            MeasureTheory.Measure ℝ)) =
          (3 * (n : ℝ) / (3 * (n : ℝ) - 2)) *
              ((1 / (n : ℝ)) * ∑ i : Fin n, f (((i.val + 1 : ℕ) : ℝ) / (n : ℝ))) -
            (1 / (3 * (n : ℝ) - 2)) * f (1 / (n : ℝ)) -
            (1 / (3 * (n : ℝ) - 2)) * f 1 := by
    refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
    rw [dite_eq_left hn, optimalInteriorNormMeasure, integral_normalizedDieMeasure]
    have h3n2_ne : 3 * (n : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsplit_all := sum_fin_split_ends'' hn
      (fun i : Fin n ↦ f (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)))
    have hsplit_opt := sum_fin_split_ends'' hn
      (fun i : Fin n ↦ optimalInteriorDie n i * f (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)))
    have hinter :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
          optimalInteriorDie n i * f (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) =
        (3 / (3 * (n : ℝ) - 2)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - 2),
            f (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hi2⟩
      rw [optimalInteriorDie_interior hi1 hi2]
    have hlast_arg :
        ((((n - 1) + 1 : ℕ) : ℝ) / (n : ℝ)) = 1 := by
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
      rw [hsub, div_self hn_ne]
    rw [hsplit_opt, hinter, optimalInteriorDie_zero (by omega), optimalInteriorDie_last (by omega)]
    rw [hsplit_all]
    simp only [zero_add, Nat.cast_one, hlast_arg]
    field_simp [h3n2_ne, hn_ne]
    ring
  rw [Filter.tendsto_congr' hev]
  have hscale :
      Filter.Tendsto (fun n : ℕ ↦ 3 * (n : ℝ) / (3 * (n : ℝ) - 2)) Filter.atTop (nhds 1) := by
    have hev_s :
        ∀ᶠ n : ℕ in Filter.atTop,
          3 * (n : ℝ) / (3 * (n : ℝ) - 2) = 1 + 2 / (3 * (n : ℝ) - 2) := by
      refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
      have h3n2_ne : 3 * (n : ℝ) - 2 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
        linarith
      field_simp [h3n2_ne]
      ring
    rw [Filter.tendsto_congr' hev_s]
    have hden_top : Filter.Tendsto (fun n : ℕ ↦ 3 * (n : ℝ) - 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-2)
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    have h2_zero :
        Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (3 * (n : ℝ) - 2)) Filter.atTop (nhds 0) := by
      simp_rw [div_eq_mul_inv]
      simpa using Filter.Tendsto.const_mul (2 : ℝ) (tendsto_inv_atTop_zero.comp hden_top)
    simpa using tendsto_const_nhds.add h2_zero
  have h1_zero :
      Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (3 * (n : ℝ) - 2)) Filter.atTop (nhds 0) := by
    have hden_top : Filter.Tendsto (fun n : ℕ ↦ 3 * (n : ℝ) - 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-2)
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp hden_top
  have h1n : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hf0 : Filter.Tendsto (fun n : ℕ ↦ f (1 / (n : ℝ))) Filter.atTop (nhds (f 0)) :=
    (f.continuous.tendsto 0).comp h1n
  have hmain := hscale.mul (tendsto_riemann_sum_unitUniform f)
  have herr1 := h1_zero.mul hf0
  have herr2 := h1_zero.mul (tendsto_const_nhds (x := f 1))
  simpa using (hmain.sub herr1).sub herr2

end WeakConvergence

end Papers.arxiv_2304_08501
