module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   "An Optimal Periodic Dividend and Risk Control Problem for an Insurance Company",
   arXiv:2312.17131v2, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2312_17131.ProblemSetup
public import Papers.arxiv_2312_17131.Verification.BrownianPoissonModel
public import Papers.arxiv_2312_17131.Verification.PoissonCompensator
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Compensated-Poisson `L^2` Maximal Inequality

This module proves the `L^2` maximal estimate (`integral_sq_sSup_abs_poisson_le`) on `[0, T]`
for `dividendProcess Nγ H` with adapted left-continuous integrands `H`.

## Main declarations

* `lintegral_sq_poisson_Iic_abs_le`: second-moment bound for `\int_{[0, T]} |H_s| dN^\gamma_s`.
* `integral_sq_sSup_abs_poisson_le`: `L^2` maximal bound on `\sup_{t \le T} |L_t|`.

## Source correspondence

* `Document_5.tex` (`arXiv:2312.17131v2`): Subsection `\ref{S2.1}`,
  `L^2` contraction bounds for the periodic barrier SDE.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2312_17131

/-! ### 2. Compensated-Poisson `L^2` Maximal Inequality -/

section PoissonL2Bounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma measurable_ambientNullAugmentation_of_ae_eq {ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {t : ℝ≥0} {f f₀ : Ω → ℝ} (hf : Measurable f) (hf₀ : Measurable[ℋ t] f₀) (hae : f =ᵐ[P] f₀) :
    Measurable[ℋ.ambientNullAugmentation P t] f := by
  intro B hB
  have hB₀ : MeasurableSet[ℋ.ambientNullAugmentation P t] (f₀ ⁻¹' B) :=
    (ℋ.le_ambientNullAugmentation P t) _ (hf₀ hB)
  refine ℋ.measurableSet_ambientNullAugmentation_congr P t (hf hB) hB₀ ?_
  filter_upwards [hae] with ω hω
  simp [hω]

private lemma measurable_poisson_Ioc_ambientNullAugmentation {ℋ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) {a b : ℝ≥0} (hab : a ≤ b) :
    Measurable[ℋ.ambientNullAugmentation P b] (fun ω ↦ (Nγ ω).real (Set.Ioc a b)) := by
  have : IsLocallyFiniteMeasure ((γ : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hm : Measurable (fun ω ↦ (Nγ ω).real (Set.Ioc a b)) :=
    ((Measure.measurable_coe measurableSet_Ioc).ennreal_toReal).comp hSetup.isPoisson.measurable
  have hm₀ : Measurable[ℋ b]
      (fun ω ↦ (Nγ ω).real (Set.Ioc 0 b) - (Nγ ω).real (Set.Ioc 0 a)) :=
    (hSetup.adapted_N b).sub ((hSetup.adapted_N a).mono (ℋ.mono hab) le_rfl)
  refine measurable_ambientNullAugmentation_of_ae_eq hm hm₀ ?_
  filter_upwards [hSetup.isPoisson.ae_isLocallyFiniteMeasure] with ω hlf
  have : IsLocallyFiniteMeasure (Nγ ω) := hlf
  have hfin : (Nγ ω) (Set.Ioc 0 b) < ∞ := measure_Ioc_lt_top
  have hfin1 : (Nγ ω) (Set.Ioc 0 a) ≠ ∞ :=
    ((measure_mono (Set.Ioc_subset_Ioc_right hab)).trans_lt hfin).ne
  have hfin2 : (Nγ ω) (Set.Ioc a b) ≠ ∞ :=
    ((measure_mono (Set.Ioc_subset_Ioc_left zero_le)).trans_lt hfin).ne
  have hunion : (Nγ ω) (Set.Ioc 0 a ∪ Set.Ioc a b) =
      (Nγ ω) (Set.Ioc 0 a) + (Nγ ω) (Set.Ioc a b) :=
    measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
  rw [Set.Ioc_union_Ioc_eq_Ioc zero_le hab] at hunion
  simp [measureReal_def, hunion, ENNReal.toReal_add hfin1 hfin2]

private lemma poisson_compensated_step_moments {ℋ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) {a b : ℝ≥0} :
    let Z : Ω → ℝ := fun ω ↦ (Nγ ω).real (Set.Ioc a b) - (γ : ℝ) * ((b - a : ℝ≥0) : ℝ)
    Measurable[MeasurableSpace.comap
        (fun ω ↦ (Nγ ω).restrict (Set.Ioc a b)) inferInstance] Z ∧
      MemLp Z 2 P ∧ ∫ ω, Z ω ∂P = 0 ∧
      ∫ ω, (Z ω) ^ 2 ∂P = (γ : ℝ) * ((b - a : ℝ≥0) : ℝ) := by
  intro Z
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  have : IsLocallyFiniteMeasure ((γ : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  let cnt : Ω → ℝ := fun ω ↦ (Nγ ω).real (Set.Ioc a b)
  have hcnt_comap : Measurable[MeasurableSpace.comap
      (fun ω ↦ (Nγ ω).restrict (Set.Ioc a b)) inferInstance] cnt := by
    rw [show cnt = (fun μ : Measure ℝ≥0 ↦ μ.real (Set.Ioc a b)) ∘
        (fun ω ↦ (Nγ ω).restrict (Set.Ioc a b)) by
      ext ω; simp [cnt, measureReal_def, Measure.restrict_apply measurableSet_Ioc]]
    exact ((Measure.measurable_coe measurableSet_Ioc).ennreal_toReal).comp
      (measurable_iff_comap_le.mpr le_rfl)
  have hcnt_law : HasLaw cnt ((poissonMeasure (γ * (b - a))).map (Nat.cast : ℕ → ℝ)) P := by
    have hnat : HasLaw (fun ω ↦ ⌊(Nγ ω (Set.Ioc a b)).toNNReal⌋₊)
        (poissonMeasure (γ * (b - a))) P := by
      simpa only [smul_nnvolume_Ioc, ENNReal.toNNReal_coe] using
        hSetup.isPoisson.hasLaw_nat_count_Ioc a b
    refine ((hasLaw_map (P := poissonMeasure (γ * (b - a)))
      (X := (Nat.cast : ℕ → ℝ)) (measurable_of_countable _).aemeasurable).fun_comp
      hnat).congr ?_
    filter_upwards [hSetup.isPoisson.ae_exists_eq_natCast (A := Set.Ioc a b)
      measurableSet_Ioc measure_Ioc_lt_top] with ω ⟨k, hk⟩
    simp [cnt, measureReal_def, hk]
  have hcnt_lp2 : MemLp cnt 2 P := by
    simpa using (IdentDistrib.mk measurable_id.aemeasurable hcnt_law.aemeasurable
      (by rw [Measure.map_id, hcnt_law.map_eq])).memLp_snd
      (memLp_id_map_cast_poissonMeasure (γ * (b - a)) 2)
  have hcnt_exp : ∫ ω, cnt ω ∂P = (γ : ℝ) * ((b - a : ℝ≥0) : ℝ) := by
    simpa [NNReal.coe_mul] using integral_of_hasLaw_map_cast_poissonMeasure hcnt_law
  have hZ_exp : ∫ ω, Z ω ∂P = 0 := by
    change (∫ ω, (cnt ω - (γ : ℝ) * ((b - a : ℝ≥0) : ℝ)) ∂P) = 0
    rw [integral_sub (hcnt_lp2.integrable one_le_two) (integrable_const _), hcnt_exp,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hcnt_var : variance cnt P = (γ : ℝ) * ((b - a : ℝ≥0) : ℝ) := by
    simpa [NNReal.coe_mul] using variance_of_hasLaw_map_cast_poissonMeasure hcnt_law
  refine ⟨hcnt_comap.sub measurable_const, hcnt_lp2.sub (memLp_const _), hZ_exp, ?_⟩
  rw [← hcnt_var, variance_eq_integral hcnt_law.aemeasurable]
  exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only [Z]; rw [hcnt_exp])

private lemma integral_sq_dyadic_compensated_poisson_eq {ℋ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    {g : ℝ≥0 → Ω → ℝ} (hg_ad : Adapted (ℋ.ambientNullAugmentation P) g)
    {M : ℝ} (hM_nn : 0 ≤ M) (hg_bdd : ∀ s ω, |g s ω| ≤ M) (T : ℝ≥0) (m : ℕ) :
    let grid : ℕ → ℝ≥0 := fun k ↦ ((k : ℝ≥0) * T) / ((2 ^ m : ℕ) : ℝ≥0)
    let Z : ℕ → Ω → ℝ := fun k ω ↦
      (Nγ ω).real (Set.Ioc (grid k) (grid (k + 1))) -
        (γ : ℝ) * ((grid (k + 1) - grid k : ℝ≥0) : ℝ)
    MemLp (fun ω ↦ ∑ k ∈ Finset.range (2 ^ m), g (grid k) ω * Z k ω) 2 P ∧
      ∫ ω, (∑ k ∈ Finset.range (2 ^ m), g (grid k) ω * Z k ω) ^ 2 ∂P =
        ∑ k ∈ Finset.range (2 ^ m),
          (γ : ℝ) * ((grid (k + 1) - grid k : ℝ≥0) : ℝ) * ∫ ω, (g (grid k) ω) ^ 2 ∂P := by
  intro grid Z
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let ℋ' := ℋ.ambientNullAugmentation P
  have hSetup' := hSetup.ambientNullAugmentation
  have hgrid_mono : Monotone grid := fun j k hjk ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) T.coe_nonneg)
      (by positivity)
  let S (j : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range j, g (grid k) ω * Z k ω
  suffices hind : ∀ j : ℕ,
      Measurable[ℋ' (grid j)] (S j) ∧ MemLp (S j) 2 P ∧
        ∫ ω, (S j ω) ^ 2 ∂P = ∑ k ∈ Finset.range j,
          (γ : ℝ) * ((grid (k + 1) - grid k : ℝ≥0) : ℝ) * ∫ ω, (g (grid k) ω) ^ 2 ∂P by
    exact ⟨(hind (2 ^ m)).2.1, (hind (2 ^ m)).2.2⟩
  intro j
  induction j with
  | zero =>
    rw [show S 0 = 0 by ext ω; simp [S]]
    exact ⟨measurable_const, MemLp.zero, by simp⟩
  | succ j ih =>
    obtain ⟨hSj_meas, hSj_lp2, hSj_sq⟩ := ih
    have hle_j : grid j ≤ grid (j + 1) := hgrid_mono (Nat.le_succ j)
    obtain ⟨hZj_comap, hZj_lp2, hZj_exp, hZj_sq⟩ :=
      poisson_compensated_step_moments hSetup (a := grid j) (b := grid (j + 1))
    have hZj_meas' : Measurable[ℋ' (grid (j + 1))] (Z j) :=
      (measurable_poisson_Ioc_ambientNullAugmentation hSetup hle_j).sub measurable_const
    have hgj_meas : Measurable[ℋ' (grid j)] (g (grid j)) := hg_ad (grid j)
    have hSj1_eq : S (j + 1) = fun ω ↦ S j ω + g (grid j) ω * Z j ω := by
      ext ω; simp [S, Finset.sum_range_succ]
    have hSj1_meas : Measurable[ℋ' (grid (j + 1))] (S (j + 1)) := by
      rw [hSj1_eq]
      exact (hSj_meas.mono (ℋ'.mono hle_j) le_rfl).add
        ((hgj_meas.mono (ℋ'.mono hle_j) le_rfl).mul hZj_meas')
    have hgZ_meas : AEStronglyMeasurable (fun ω ↦ g (grid j) ω * Z j ω) P :=
      (((hgj_meas.mono (ℋ'.le _) le_rfl).mul
        (hZj_meas'.mono (ℋ'.le _) le_rfl)).stronglyMeasurable).aestronglyMeasurable
    have hgZ_lp2 : MemLp (fun ω ↦ g (grid j) ω * Z j ω) 2 P :=
      (hZj_lp2.const_mul M).mono hgZ_meas (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_nn]
        exact mul_le_mul_of_nonneg_right (hg_bdd (grid j) ω) (abs_nonneg _))
    have hSj1_lp2 : MemLp (S (j + 1)) 2 P := hSj1_eq ▸ hSj_lp2.add hgZ_lp2
    have hindep_ms := hSetup'.indep_N_Ioc hle_j
    have hind_cross : IndepFun (fun ω ↦ S j ω * g (grid j) ω) (Z j) P :=
      indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht ↦ by
        rw [Set.inter_comm]
        exact ((Indep_iff _ _ _).1 hindep_ms (Z j ⁻¹' t) ((fun ω ↦ S j ω * g (grid j) ω) ⁻¹' s)
          (measurableSet_preimage hZj_comap ht)
          (measurableSet_preimage (hSj_meas.mul hgj_meas) hs)).trans (mul_comm _ _)
    have hSg_int : Integrable (fun ω ↦ S j ω * g (grid j) ω) P :=
      ((hSj_lp2.integrable one_le_two).norm.const_mul M).mono'
        (((hSj_meas.mul hgj_meas).mono (ℋ'.le _) le_rfl).stronglyMeasurable).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          simp only [Real.norm_eq_abs, abs_mul]; rw [mul_comm |S j ω|]
          exact mul_le_mul_of_nonneg_right (hg_bdd (grid j) ω) (abs_nonneg _))
    have hcross_int := hind_cross.integrable_mul hSg_int (hZj_lp2.integrable one_le_two)
    have hcross_zero : ∫ ω, (S j ω * g (grid j) ω) * Z j ω ∂P = 0 := by
      rw [hind_cross.integral_fun_mul_eq_mul_integral hSg_int.aestronglyMeasurable
        (hZj_lp2.integrable one_le_two).aestronglyMeasurable, hZj_exp, mul_zero]
    have hind_sq : IndepFun (fun ω ↦ (g (grid j) ω) ^ 2) (fun ω ↦ (Z j ω) ^ 2) P :=
      indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht ↦ by
        rw [Set.inter_comm]
        exact ((Indep_iff _ _ _).1 hindep_ms ((fun ω ↦ (Z j ω) ^ 2) ⁻¹' t)
          ((fun ω ↦ (g (grid j) ω) ^ 2) ⁻¹' s)
          (measurableSet_preimage (hZj_comap.pow_const 2) ht)
          (measurableSet_preimage (hgj_meas.pow_const 2) hs)).trans (mul_comm _ _)
    have hgsq_int : Integrable (fun ω ↦ (g (grid j) ω) ^ 2) P :=
      Integrable.of_bound
        (((hgj_meas.pow_const 2).mono (ℋ'.le _) le_rfl).stronglyMeasurable).aestronglyMeasurable
        (M ^ 2) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (g (grid j) ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd (grid j) ω) 2)
    have hZsq_int : Integrable (fun ω ↦ (Z j ω) ^ 2) P := hZj_lp2.integrable_sq
    have hprod_sq_int := hind_sq.integrable_mul hgsq_int hZsq_int
    have hprod_sq_eq : ∫ ω, (g (grid j) ω) ^ 2 * (Z j ω) ^ 2 ∂P =
        (γ : ℝ) * ((grid (j + 1) - grid j : ℝ≥0) : ℝ) * ∫ ω, (g (grid j) ω) ^ 2 ∂P := by
      rw [hind_sq.integral_fun_mul_eq_mul_integral hgsq_int.aestronglyMeasurable
        hZsq_int.aestronglyMeasurable, hZj_sq, mul_comm]
    refine ⟨hSj1_meas, hSj1_lp2, ?_⟩
    rw [show (fun ω ↦ (S (j + 1) ω) ^ 2) = fun ω ↦
        ((S j ω) ^ 2 + 2 * ((S j ω * g (grid j) ω) * Z j ω)) + (g (grid j) ω) ^ 2 * (Z j ω) ^ 2 by
      ext ω; rw [hSj1_eq]; ring,
      integral_add (f := fun ω ↦ (S j ω) ^ 2 + 2 * ((S j ω * g (grid j) ω) * Z j ω))
        (g := fun ω ↦ (g (grid j) ω) ^ 2 * (Z j ω) ^ 2)
        (hSj_lp2.integrable_sq.add (hcross_int.const_mul 2)) hprod_sq_int,
      integral_add (f := fun ω ↦ (S j ω) ^ 2) (g := fun ω ↦ 2 * ((S j ω * g (grid j) ω) * Z j ω))
        hSj_lp2.integrable_sq (hcross_int.const_mul 2), integral_const_mul,
      hcross_zero, mul_zero, add_zero, hSj_sq, hprod_sq_eq, Finset.sum_range_succ]

private lemma exists_unique_dyadic_cell {T s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T) (m : ℕ) :
    let grid : ℕ → ℝ≥0 := fun k ↦ ((k : ℝ≥0) * T) / ((2 ^ m : ℕ) : ℝ≥0)
    ∃ k₀ < 2 ^ m, s ∈ Set.Ioc (grid k₀) (grid (k₀ + 1)) ∧
      ∀ j, j ≠ k₀ → s ∉ Set.Ioc (grid j) (grid (j + 1)) := by
  intro grid
  have hmono : Monotone grid := fun j k hjk ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) T.coe_nonneg)
      (by positivity)
  have hmem_top : s ∈ Set.Ioc (grid 0) (grid (2 ^ m)) := by
    simpa [grid, mul_div_cancel_left₀ T (by positivity : (((2 ^ m : ℕ) : ℝ≥0)) ≠ 0)] using hs
  have hex0 : ∃ k < 2 ^ m, s ∈ Set.Ioc (grid k) (grid (k + 1)) := by
    by_contra hnone; push Not at hnone
    have hlt (k : ℕ) (hk : k ≤ 2 ^ m) : grid k < s := by
      induction k with
      | zero => exact hmem_top.1
      | succ j ih => exact lt_of_not_ge fun hge ↦ hnone j hk ⟨ih (Nat.le_of_succ_le hk), hge⟩
    exact not_lt_of_ge hmem_top.2 (hlt (2 ^ m) le_rfl)
  obtain ⟨k₀, hk₀, hsk₀⟩ := hex0
  refine ⟨k₀, hk₀, hsk₀, fun j hj_ne hsj ↦ ?_⟩
  rcases lt_or_gt_of_ne hj_ne with hlt | hgt
  · exact not_lt_of_ge (hsj.2.trans (hmono (Nat.succ_le_of_lt hlt))) hsk₀.1
  · exact not_lt_of_ge (hsk₀.2.trans (hmono (Nat.succ_le_of_lt hgt))) hsj.1

private lemma tendsto_dyadic_step_of_leftContinuous {f : ℝ≥0 → ℝ} {T s : ℝ≥0}
    (hs : s ∈ Set.Ioc 0 T) (hlc : ContinuousWithinAt f (Set.Iio s) s) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (2 ^ m),
      (Set.Ioc (((k : ℝ≥0) * T) / ((2 ^ m : ℕ) : ℝ≥0))
        ((((k + 1 : ℕ) : ℝ≥0) * T) / ((2 ^ m : ℕ) : ℝ≥0))).indicator
        (fun _ ↦ f (((k : ℝ≥0) * T) / ((2 ^ m : ℕ) : ℝ≥0))) s) atTop (𝓝 (f s)) := by
  let grid (m k : ℕ) : ℝ≥0 := ((k : ℝ≥0) * T) / ((2 ^ m : ℕ) : ℝ≥0)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hlc ε hε
  have hpow : Tendsto (fun m : ℕ ↦ (T : ℝ) / ((2 ^ m : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, Function.comp_apply, mul_zero]
      using (tendsto_const_nhds (x := (T : ℝ))).mul (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  obtain ⟨M₁, hM₁⟩ := (hpow.eventually (Iio_mem_nhds hδ_pos)).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop M₁] with m hm
  obtain ⟨k₀, hk₀, hsk₀, hdisj⟩ := exists_unique_dyadic_cell hs m
  rw [Finset.sum_eq_single k₀ (fun j _ hj ↦ indicator_of_notMem (hdisj j hj) _)
    (fun hc ↦ absurd (Finset.mem_range.mpr hk₀) hc), indicator_of_mem hsk₀]
  refine hδ hsk₀.1 ?_
  rw [NNReal.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsk₀.1.le))]
  have hstep : (grid m (k₀ + 1) : ℝ) - (grid m k₀ : ℝ) = (T : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
    dsimp [grid]; push_cast; ring
  exact (by linarith [NNReal.coe_le_coe.mpr hsk₀.2] :
    (s : ℝ) - (grid m k₀ : ℝ) ≤ (T : ℝ) / ((2 ^ m : ℕ) : ℝ)).trans_lt (hM₁ m hm)

private lemma tendsto_dyadic_left_step_measure {μ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ]
    {f : ℝ≥0 → ℝ} {T : ℝ≥0} {M : ℝ} (hM_nn : 0 ≤ M) (hf_nn : ∀ s, 0 ≤ f s)
    (hf_le : ∀ s, f s ≤ M) (hf_lc : ∀ s ∈ Set.Ioc 0 T, ContinuousWithinAt f (Set.Iio s) s) :
    let grid : ℕ → ℕ → ℝ≥0 := fun m k ↦ ((k : ℝ≥0) * T) / ((2 ^ m : ℕ) : ℝ≥0)
    (∀ m : ℕ, 0 ≤ ∑ k ∈ Finset.range (2 ^ m),
        f (grid m k) * μ.real (Set.Ioc (grid m k) (grid m (k + 1))) ∧
      ∑ k ∈ Finset.range (2 ^ m),
        f (grid m k) * μ.real (Set.Ioc (grid m k) (grid m (k + 1))) ≤
          M * μ.real (Set.Ioc 0 T)) ∧
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (2 ^ m),
      f (grid m k) * μ.real (Set.Ioc (grid m k) (grid m (k + 1)))) atTop
      (𝓝 (∫ s in Set.Ioc 0 T, f s ∂μ)) := by
  intro grid
  have : IsFiniteMeasure (μ.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hgrid_mono (m : ℕ) : Monotone (grid m) := fun j k hjk ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) T.coe_nonneg)
      (by positivity)
  let step (m : ℕ) (s : ℝ≥0) : ℝ := ∑ k ∈ Finset.range (2 ^ m),
    (Set.Ioc (grid m k) (grid m (k + 1))).indicator (fun _ ↦ f (grid m k)) s
  have hstep_out (m : ℕ) {s : ℝ≥0} (hs : s ∉ Set.Ioc 0 T) : step m s = 0 :=
    Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (fun hsk ↦ hs <| Set.Ioc_subset_Ioc bot_le
      ((hgrid_mono m (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans_eq
        (by dsimp [grid]; exact mul_div_cancel_left₀ T (by positivity))) hsk) _
  have hstep_bdd (m : ℕ) (s : ℝ≥0) : 0 ≤ step m s ∧ step m s ≤ M := by
    refine ⟨Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ hf_nn _) s, ?_⟩
    by_cases hs : s ∈ Set.Ioc 0 T
    · obtain ⟨k₀, hk₀, hsk₀, hdisj⟩ := exists_unique_dyadic_cell hs m
      dsimp only [step]
      rw [Finset.sum_eq_single k₀ (fun j _ hj ↦ indicator_of_notMem (hdisj j hj) _)
        (fun hc ↦ absurd (Finset.mem_range.mpr hk₀) hc), indicator_of_mem hsk₀]
      exact hf_le _
    · rw [hstep_out m hs]; exact hM_nn
  have hsum_eq (m : ℕ) : (∑ k ∈ Finset.range (2 ^ m),
      f (grid m k) * μ.real (Set.Ioc (grid m k) (grid m (k + 1)))) =
      ∫ s in Set.Ioc 0 T, step m s ∂μ := by
    rw [← integral_indicator measurableSet_Ioc, show (Set.Ioc 0 T).indicator (step m) = step m by
      ext s; by_cases hs : s ∈ Set.Ioc 0 T
      · exact indicator_of_mem hs _
      · rw [indicator_of_notMem hs, hstep_out m hs]]
    dsimp only [step]
    rw [integral_finsetSum _ fun k _ ↦ (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm]
  have hstep_int (m : ℕ) : Integrable (step m) (μ.restrict (Set.Ioc 0 T)) :=
    Integrable.of_bound (Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦
      aestronglyMeasurable_const.indicator measurableSet_Ioc) M
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hstep_bdd m s).1]; exact (hstep_bdd m s).2)
  refine ⟨fun m ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hsum_eq m]; exact integral_nonneg fun s ↦ (hstep_bdd m s).1
  · rw [hsum_eq m]
    have hle := integral_mono (hstep_int m) (integrable_const M) fun s ↦ (hstep_bdd m s).2
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at hle
  · simp_rw [hsum_eq]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun m ↦ (hstep_int m).aestronglyMeasurable) (integrable_const M)
      (fun m ↦ .of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hstep_bdd m s).1]; exact (hstep_bdd m s).2)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        tendsto_dyadic_step_of_leftContinuous hs (hf_lc s hs))

private lemma lintegral_sq_poisson_Iic_bdd_le {ℋ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    {g : ℝ≥0 → Ω → ℝ} (hg_ad : Adapted (ℋ.ambientNullAugmentation P) g)
    (hg_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ g s ω) (Set.Iio t) t)
    {M : ℝ} (hM_nn : 0 ≤ M) (hg_nn : ∀ s ω, 0 ≤ g s ω) (hg_le : ∀ s ω, g s ω ≤ M) (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal ((∫ s in Set.Iic T, g s ω ∂(Nγ ω)) ^ 2) ∂P ≤
      ENNReal.ofReal (2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ))) *
        ∫⁻ ω, ENNReal.ofReal (∫ s in Set.Ioc 0 T, (g s ω) ^ 2 ∂nnvolume) ∂P := by
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hg_bdd : ∀ s ω, |g s ω| ≤ M := fun s ω ↦ by rw [abs_of_nonneg (hg_nn s ω)]; exact hg_le s ω
  let grid (m k : ℕ) : ℝ≥0 := ((k : ℝ≥0) * T) / ((2 ^ m : ℕ) : ℝ≥0)
  have hgrid_mono (m : ℕ) : Monotone (grid m) := fun j k hjk ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) T.coe_nonneg)
      (by positivity)
  have hgrid_step (m k : ℕ) : ((grid m (k + 1) - grid m k : ℝ≥0) : ℝ) =
      (T : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
    rw [NNReal.coe_sub (hgrid_mono m (Nat.le_succ k))]; dsimp [grid]; push_cast; ring
  let Im_N (m : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (2 ^ m),
    g (grid m k) ω * (Nγ ω).real (Set.Ioc (grid m k) (grid m (k + 1)))
  let Im_sq (m : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (2 ^ m),
    (g (grid m k) ω) ^ 2 * ((grid m (k + 1) - grid m k : ℝ≥0) : ℝ)
  have hterm_sq_int (m k : ℕ) : Integrable
      (fun ω ↦ (g (grid m k) ω) ^ 2 * ((grid m (k + 1) - grid m k : ℝ≥0) : ℝ)) P :=
    Integrable.of_bound
      (((((hg_ad (grid m k)).pow_const 2).mono ((ℋ.ambientNullAugmentation P).le _)
        le_rfl).mul measurable_const).stronglyMeasurable).aestronglyMeasurable
      (M ^ 2 * ((grid m (k + 1) - grid m k : ℝ≥0) : ℝ)) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (grid m (k + 1) - grid m k).coe_nonneg]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hg_nn _ _) (hg_le _ _) 2) (grid m (k + 1) - grid m k).coe_nonneg)
  have hIm_sq_int (m : ℕ) : Integrable (Im_sq m) P :=
    integrable_finsetSum _ fun k _ ↦ hterm_sq_int m k
  have hIm_bound (m : ℕ) :
      MemLp (Im_N m) 2 P ∧
        ∫ ω, (Im_N m ω) ^ 2 ∂P ≤
          2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ)) * ∫ ω, Im_sq m ω ∂P := by
    let Z (k : ℕ) (ω : Ω) : ℝ :=
      (Nγ ω).real (Set.Ioc (grid m k) (grid m (k + 1))) -
        (γ : ℝ) * ((grid m (k + 1) - grid m k : ℝ≥0) : ℝ)
    let Sm (ω : Ω) : ℝ := ∑ k ∈ Finset.range (2 ^ m), g (grid m k) ω * Z k ω
    let Dm (ω : Ω) : ℝ := ∑ k ∈ Finset.range (2 ^ m),
      (γ : ℝ) * (g (grid m k) ω * ((grid m (k + 1) - grid m k : ℝ≥0) : ℝ))
    have hsplit (ω : Ω) : Im_N m ω = Sm ω + Dm ω := by
      dsimp only [Im_N, Sm, Dm, Z]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    obtain ⟨hSm_lp2, hSm_sq⟩ :=
      integral_sq_dyadic_compensated_poisson_eq hSetup hg_ad hM_nn hg_bdd T m
    have hDm_meas : Measurable Dm :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
        (((hg_ad (grid m k)).mono ((ℋ.ambientNullAugmentation P).le _) le_rfl).mul measurable_const)
    have hDm_lp2 : MemLp Dm 2 P :=
      MemLp.of_bound hDm_meas.aestronglyMeasurable ((γ : ℝ) * M * (T : ℝ)) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg γ.coe_nonneg
          (mul_nonneg (hg_nn _ _) (grid m (k + 1) - grid m k).coe_nonneg))]
        calc Dm ω
            ≤ ∑ _k ∈ Finset.range (2 ^ m), (γ : ℝ) * (M * ((T : ℝ) / ((2 ^ m : ℕ) : ℝ))) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (by rw [hgrid_step]; exact mul_le_mul_of_nonneg_right (hg_le _ _) (by positivity))
                γ.coe_nonneg
          _ = (γ : ℝ) * M * (T : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp [(by positivity : (((2 ^ m : ℕ) : ℝ)) ≠ 0)])
    have hIm_lp2 : MemLp (Im_N m) 2 P := (funext hsplit : Im_N m = Sm + Dm) ▸ hSm_lp2.add hDm_lp2
    have hDm_cs (ω : Ω) : (Dm ω) ^ 2 ≤ (γ : ℝ) ^ 2 * (T : ℝ) * Im_sq m ω := by
      let Δt : ℝ := (T : ℝ) / ((2 ^ m : ℕ) : ℝ)
      have hΔt_nn : 0 ≤ Δt := by positivity
      have hcs : (∑ k ∈ Finset.range (2 ^ m), g (grid m k) ω * Δt) ^ 2 ≤
          (∑ k ∈ Finset.range (2 ^ m), (g (grid m k) ω) ^ 2 * Δt) * (T : ℝ) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ m))
          (fun k ↦ g (grid m k) ω * Real.sqrt Δt) (fun _ ↦ Real.sqrt Δt)
        refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
        · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc, Real.mul_self_sqrt hΔt_nn]
        · rw [show (∑ _k ∈ Finset.range (2 ^ m), Real.sqrt Δt ^ 2) = (T : ℝ) by
            simp_rw [Real.sq_sqrt hΔt_nn]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp [Δt]; field_simp [(by positivity : (((2 ^ m : ℕ) : ℝ)) ≠ 0)]]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt hΔt_nn]
      rw [show Dm ω = (γ : ℝ) * ∑ k ∈ Finset.range (2 ^ m), g (grid m k) ω * Δt by
          dsimp only [Dm]; rw [← Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hgrid_step],
        show Im_sq m ω = ∑ k ∈ Finset.range (2 ^ m), (g (grid m k) ω) ^ 2 * Δt from
          Finset.sum_congr rfl fun k _ ↦ by rw [hgrid_step], mul_pow]
      linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg (γ : ℝ))]
    have hSm_sq_rw : ∫ ω, (Sm ω) ^ 2 ∂P = (γ : ℝ) * ∫ ω, Im_sq m ω ∂P := by
      rw [hSm_sq]; dsimp only [Im_sq]
      rw [integral_finsetSum (f := fun k ω ↦
          (g (grid m k) ω) ^ 2 * ((grid m (k + 1) - grid m k : ℝ≥0) : ℝ)) _
          (fun k _ ↦ hterm_sq_int m k), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_mul_const]; ring
    refine ⟨hIm_lp2, ?_⟩
    calc ∫ ω, (Im_N m ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Sm ω) ^ 2 + 2 * ((γ : ℝ) ^ 2 * (T : ℝ) * Im_sq m ω)) ∂P :=
          integral_mono hIm_lp2.integrable_sq
            ((hSm_lp2.integrable_sq.const_mul 2).add
              (((hIm_sq_int m).const_mul ((γ : ℝ) ^ 2 * (T : ℝ))).const_mul 2))
            (fun ω ↦ by rw [hsplit ω]; nlinarith [sq_nonneg (Sm ω - Dm ω), hDm_cs ω])
      _ = 2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ)) * ∫ ω, Im_sq m ω ∂P := by
          rw [integral_add (f := fun ω ↦ 2 * (Sm ω) ^ 2)
            (g := fun ω ↦ 2 * ((γ : ℝ) ^ 2 * (T : ℝ) * Im_sq m ω))
            (hSm_lp2.integrable_sq.const_mul 2)
            (((hIm_sq_int m).const_mul ((γ : ℝ) ^ 2 * (T : ℝ))).const_mul 2),
            integral_const_mul, integral_const_mul, integral_const_mul, hSm_sq_rw]; ring
  have hIm_sq_step (ω : Ω) := tendsto_dyadic_left_step_measure (μ := nnvolume) (T := T)
    (M := M ^ 2) (sq_nonneg M) (fun s ↦ sq_nonneg (g s ω))
    (fun s ↦ pow_le_pow_left₀ (hg_nn s ω) (hg_le s ω) 2)
    (fun s _ ↦ (hg_lc ω s).pow 2)
  have hIm_sq_rw (m : ℕ) (ω : Ω) : (∑ k ∈ Finset.range (2 ^ m),
      (g (grid m k) ω) ^ 2 * nnvolume.real (Set.Ioc (grid m k) (grid m (k + 1)))) = Im_sq m ω :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal]
  have hIm_sq_tendsto (ω : Ω) :
      Tendsto (fun m ↦ Im_sq m ω) atTop (𝓝 (∫ s in Set.Ioc 0 T, (g s ω) ^ 2 ∂nnvolume)) :=
    (hIm_sq_step ω).2.congr fun m ↦ hIm_sq_rw m ω
  have hIm_sq_bdd (m : ℕ) (ω : Ω) : ‖Im_sq m ω‖ ≤ M ^ 2 * (T : ℝ) := by
    have hb := (hIm_sq_step ω).1 m
    rw [hIm_sq_rw m ω, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] at hb
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
  have hlim_rhs : Tendsto (fun m ↦ ∫ ω, Im_sq m ω ∂P) atTop
      (𝓝 (∫ ω, (∫ s in Set.Ioc 0 T, (g s ω) ^ 2 ∂nnvolume) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2 * (T : ℝ))
      (fun m ↦ (hIm_sq_int m).aestronglyMeasurable) (integrable_const _)
      (fun m ↦ .of_forall (hIm_sq_bdd m)) (.of_forall hIm_sq_tendsto)
  have hint_lim_rhs : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, (g s ω) ^ 2 ∂nnvolume) P :=
    Integrable.mono' (integrable_const (M ^ 2 * (T : ℝ)))
      (aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hIm_sq_int m).aestronglyMeasurable)
        (.of_forall hIm_sq_tendsto))
      (.of_forall fun ω ↦ le_of_tendsto'
        (continuous_norm.continuousAt.tendsto.comp (hIm_sq_tendsto ω)) (fun m ↦ hIm_sq_bdd m ω))
  have hIm_N_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun m ↦ Im_N m ω) atTop (𝓝 (∫ s in Set.Iic T, g s ω ∂(Nγ ω))) := by
    filter_upwards [hSetup.ae_isGoodPoissonPath hγ] with ω hgood
    have : IsLocallyFiniteMeasure (Nγ ω) := hgood.isLocallyFiniteMeasure
    have hae_z : (Set.Ioc 0 T : Set ℝ≥0) =ᵐ[Nγ ω] (Set.Iic T : Set ℝ≥0) := by
      rw [ae_eq_set]
      refine ⟨by rw [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Iic_self, measure_empty], ?_⟩
      rw [show Set.Iic T \ Set.Ioc 0 T = {0} by
        ext s; by_cases hs : s = 0 <;> simp [hs, pos_iff_ne_zero], hgood.singleton_zero]
    rw [← Measure.restrict_congr_set hae_z]
    exact (tendsto_dyadic_left_step_measure (μ := Nγ ω) (T := T) hM_nn (fun s ↦ hg_nn s ω)
      (fun s ↦ hg_le s ω) (fun s _ ↦ hg_lc ω s)).2
  rw [lintegral_congr_ae (hIm_N_tendsto.mono fun _ hlim ↦
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim.pow 2)).liminf_eq.symm)]
  refine (lintegral_liminf_le' fun m ↦
    ((hIm_bound m).1.integrable_sq.aestronglyMeasurable.aemeasurable).ennreal_ofReal).trans ?_
  let C : ℝ := 2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ))
  have hC_nn : 0 ≤ C := by positivity
  have hseq_le (m : ℕ) : ∫⁻ ω, ENNReal.ofReal ((Im_N m ω) ^ 2) ∂P ≤
      ENNReal.ofReal (C * ∫ ω, Im_sq m ω ∂P) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hIm_bound m).1.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hIm_bound m).2
  have hlim_ennreal : Tendsto (fun m ↦ ENNReal.ofReal (C * ∫ ω, Im_sq m ω ∂P)) atTop
      (𝓝 (ENNReal.ofReal C *
        ∫⁻ ω, ENNReal.ofReal (∫ s in Set.Ioc 0 T, (g s ω) ^ 2 ∂nnvolume) ∂P)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lim_rhs
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _), ← ENNReal.ofReal_mul hC_nn]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hlim_rhs)
  rw [← hlim_ennreal.liminf_eq]
  exact liminf_le_liminf (.of_forall hseq_le)

/-- Compensated-Poisson `L^2` estimate in `ℝ≥0∞`: for any `H` adapted to the ambient null
augmentation of `ℋ` with almost surely left-continuous sample paths, the second moment of
`\int_{[0, T]} |H_s| dN^\gamma_s` is bounded by `2(\gamma + \gamma^2 T)` times the space-time `L^2`
energy of `H` on `(0, T]`. -/
theorem lintegral_sq_poisson_Iic_abs_le {ℋ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    {H : ℝ≥0 → Ω → ℝ} (hH_ad : Adapted (ℋ.ambientNullAugmentation P) H)
    (hH_lc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ H s ω) (Set.Iio t) t)
    (T : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal ((∫ s in Set.Iic T, |H s ω| ∂(Nγ ω)) ^ 2) ∂P ≤
      ENNReal.ofReal (2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ))) *
        ∫⁻ ω, (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal ((H s ω) ^ 2) ∂nnvolume) ∂P := by
  classical
  obtain ⟨N_lc, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hH_lc
  let gM (M : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := N_lcᶜ.indicator (fun ω' ↦ min |H s ω'| (M : ℝ)) ω
  have hgM_ad (M : ℕ) : Adapted (ℋ.ambientNullAugmentation P) (gM M) := fun t ↦ by
    let : MeasurableSpace Ω := ℋ.ambientNullAugmentation P t
    exact ((continuous_abs.measurable.comp (hH_ad t)).min measurable_const).indicator
      (ℋ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null).compl
  have hgM_lc (M : ℕ) (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s ↦ gM M s ω) (Set.Iio t) t := by
    by_cases hω : ω ∈ N_lcᶜ
    · simp only [gM, indicator_of_mem hω]
      exact (continuous_abs.continuousAt.comp_continuousWithinAt
        ((not_not.mp fun hc ↦ hω (hN_sub hc)) t)).min continuousWithinAt_const
    · simp only [gM, indicator_of_notMem hω]; exact continuousWithinAt_const
  have hgM_nn (M : ℕ) (s : ℝ≥0) (ω : Ω) : 0 ≤ gM M s ω :=
    indicator_nonneg (fun _ _ ↦ le_min (abs_nonneg _) (Nat.cast_nonneg M)) ω
  have hgM_le (M : ℕ) (s : ℝ≥0) (ω : Ω) : gM M s ω ≤ (M : ℝ) := by
    by_cases hω : ω ∈ N_lcᶜ <;> simp [gM, hω]
  have hstep (M : ℕ) :
      ∫⁻ ω, ENNReal.ofReal ((∫ s in Set.Iic T, gM M s ω ∂(Nγ ω)) ^ 2) ∂P ≤
        ENNReal.ofReal (2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ))) *
          ∫⁻ ω, (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal ((H s ω) ^ 2) ∂nnvolume) ∂P := by
    refine (lintegral_sq_poisson_Iic_bdd_le hγ hSetup (hgM_ad M) (hgM_lc M) (Nat.cast_nonneg M)
      (hgM_nn M) (hgM_le M) T).trans (mul_le_mul_of_nonneg_left (lintegral_mono fun ω ↦ ?_) zero_le)
    by_cases hint : IntegrableOn (fun s ↦ (gM M s ω) ^ 2) (Set.Ioc 0 T) nnvolume
    · rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
      exact setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ENNReal.ofReal_le_ofReal <| by
        rw [← sq_abs (H s ω)]
        refine pow_le_pow_left₀ (hgM_nn M s ω) ?_ 2
        by_cases hω : ω ∈ N_lcᶜ <;> simp [gM, hω]
    · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le
  have hae_tendsto : ∀ᵐ ω ∂P, Tendsto
      (fun M : ℕ ↦ ENNReal.ofReal ((∫ s in Set.Iic T, gM M s ω ∂(Nγ ω)) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal ((∫ s in Set.Iic T, |H s ω| ∂(Nγ ω)) ^ 2))) := by
    filter_upwards [hSetup.ae_isGoodPoissonPath hγ, compl_mem_ae_iff.mpr hN_null]
      with ω hgood hω_lc
    let B : ℝ := ∑ k ∈ Finset.range (⌊(Nγ ω).real (Set.Ioc 0 T)⌋₊ + 1),
      |H (arrivalTime Nγ (k + 1) ω) ω|
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge B
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M₀] with M hM
    congr 2; rw [hgood.integral_Iic_eq_sum, hgood.integral_Iic_eq_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    split_ifs with hle
    · simp only [gM, indicator_of_mem hω_lc]
      exact (min_eq_left ((Finset.single_le_sum
        (f := fun j ↦ |H (arrivalTime Nγ (j + 1) ω) ω|) (fun _ _ ↦ abs_nonneg _) hk).trans
        (hM₀.trans (Nat.cast_le.mpr hM)))).symm
    · rfl
  rw [lintegral_congr_ae (hae_tendsto.mono fun _ hlim ↦ hlim.liminf_eq.symm)]
  have hm_M (M : ℕ) : AEMeasurable
      (fun ω ↦ ENNReal.ofReal ((∫ s in Set.Iic T, gM M s ω ∂(Nγ ω)) ^ 2)) P :=
    ((integral_poisson_eq_gamma_integral hγ hSetup (hgM_ad M) (.of_forall (hgM_lc M))
      ⟨(M : ℝ), fun s ω ↦ by rw [abs_of_nonneg (hgM_nn M s ω)]; exact hgM_le M s ω⟩
      T).1.pow 2).aemeasurable.ennreal_ofReal
  exact (lintegral_liminf_le' hm_M).trans (liminf_le_of_frequently_le' (Frequently.of_forall hstep))

/-- Compensated-Poisson `L^2` maximal bound on `[0, T]` for `dividendProcess Nγ H`. -/
theorem integral_sq_sSup_abs_poisson_le {ℋ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    {H : ℝ≥0 → Ω → ℝ} (hH_ad : Adapted (ℋ.ambientNullAugmentation P) H)
    (hH_lc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ H s ω) (Set.Iio t) t)
    (T : ℝ≥0)
    (hH_energy : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure T).prod P)) :
    ∫⁻ ω, ENNReal.ofReal ((sSup ((fun t ↦ |dividendProcess Nγ H t ω|) '' Set.Icc 0 T)) ^ 2) ∂P ≤
      ENNReal.ofReal
        (2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ)) *
          ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) := by
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hpt : ∀ᵐ ω ∂P,
      ENNReal.ofReal ((sSup ((fun t ↦ |dividendProcess Nγ H t ω|) '' Set.Icc 0 T)) ^ 2) ≤
        ENNReal.ofReal ((∫ s in Set.Iic T, |H s ω| ∂(Nγ ω)) ^ 2) := by
    filter_upwards [hSetup.ae_isGoodPoissonPath hγ] with ω hgood
    have hbound (t : ℝ≥0) (ht : t ∈ Set.Icc 0 T) :
        |dividendProcess Nγ H t ω| ≤ ∫ s in Set.Iic T, |H s ω| ∂(Nγ ω) := by
      rw [dividendProcess_def, hgood.integral_Iic_eq_sum, hgood.integral_Iic_eq_sum]
      have hK : ⌊(Nγ ω).real (Set.Ioc 0 t)⌋₊ + 1 ≤ ⌊(Nγ ω).real (Set.Ioc 0 T)⌋₊ + 1 := by
        have : IsLocallyFiniteMeasure (Nγ ω) := hgood.isLocallyFiniteMeasure
        exact Nat.succ_le_succ (Nat.floor_mono
          (ENNReal.toReal_mono measure_Ioc_lt_top.ne
            (measure_mono (Set.Ioc_subset_Ioc_right ht.2))))
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun _ _ _ ↦ by
          split_ifs <;> positivity))
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans ht.2) h2
      · rw [abs_zero]; exact abs_nonneg _
      · rw [abs_zero]
    have hsup_le : sSup ((fun t ↦ |dividendProcess Nγ H t ω|) '' Set.Icc 0 T) ≤
        ∫ s in Set.Iic T, |H s ω| ∂(Nγ ω) :=
      csSup_le ⟨|dividendProcess Nγ H 0 ω|, 0, ⟨le_rfl, bot_le⟩, rfl⟩ <| by
        rintro _ ⟨t, ht, rfl⟩; exact hbound t ht
    have hsup_nn : 0 ≤ sSup ((fun t ↦ |dividendProcess Nγ H t ω|) '' Set.Icc 0 T) :=
      le_csSup_of_le ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hbound t ht⟩
        ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩ (abs_nonneg _)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hsup_nn hsup_le 2)
  refine (lintegral_mono_ae hpt).trans ((lintegral_sq_poisson_Iic_abs_le hγ hSetup hH_ad hH_lc
    T).trans ?_)
  have hC_nn : 0 ≤ 2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ)) := by positivity
  have htm_eq : timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
    rw [timeMeasure_def, ← nnvolume_def]
  have : IsFiniteMeasure (timeMeasure T) := by
    rw [htm_eq]; exact isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  rw [ENNReal.ofReal_mul hC_nn,
    ofReal_integral_eq_lintegral_ofReal hH_energy (.of_forall fun _ ↦ sq_nonneg _),
    lintegral_prod_symm _ hH_energy.aestronglyMeasurable.aemeasurable.ennreal_ofReal, htm_eq]

end PoissonL2Bounds

end Papers.arxiv_2312_17131

end
