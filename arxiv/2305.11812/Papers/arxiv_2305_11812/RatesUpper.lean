module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Khan, Martin Saveski, Johan Ugander,
   "Off-policy evaluation beyond overlap: partial identification through smoothness",
   arXiv:2305.11812 (v1), https://arxiv.org/abs/2305.11812. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11812.RatesUpperLemmas

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.ProductMeasure

/-!
# Upper Bounds on Mean-Squared Error: Literal Counterexample, Repaired Rate, and Witness

Formalization of the MSE upper-bound decomposition (`eq:mse_decomp`) in Khan, Saveski, and
Ugander (2023), "Off-policy evaluation beyond overlap: partial identification through smoothness"
(`arXiv:2305.11812v1`), comprising:

- `Papers.«arxiv-2305.11812».theorem3_literal_counterexample_factors`: counterexample showing the
  literal `(2, 4, 1)` constant decomposition fails on a 1D uniform covariate distribution even
  with $L = 0$ and density lower bound $b = 1$.
- `Papers.«arxiv-2305.11812».mse_decomp_repaired`: sharp repaired finite-sample MSE upper bound
  with constants `(4, 32, 2)` and empty-overlap tail term for all $d \ge 1$ and $n \ge 2$,
  together with the $n / 2$ corollary `mse_decomp_repaired_half_n`.
- `Papers.«arxiv-2305.11812».unifLipRates_nonvacuity`: joint non-degenerate instantiation of all
  hypotheses of `mse_decomp_repaired` on $\mathrm{Unif}([0, 1])$.

## Source correspondence

- `contents/rates.tex`: Section 5.1 (`\label{eq:mse_decomp}`).
- `contents/proofs.tex`: Appendix A.3 (`\label{eq:oracle_split}`, `\label{eq:cs_sum}`).

## Formalization notes

- Section 5.1 (`contents/rates.tex:12-22`) drops factor-of-$2$ constants from quadratic splits,
  yielding `(2, 4, 1)` instead of the sound `(4, 32, 2)` constants plus the empty-overlap tail
  term, and inherits the missing cone regularity, diameter, and overlap-restriction hypotheses of
  Appendix A.5 (`\label{lem:expected_dist}`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2305_11812

public section

/-! ### Erratum 2b: Counterexample to the literal MSE decomposition constants -/

section Theorem3Counterexample

/-- Literal `(2, 4, 1)` MSE bound counterexample: on $X_i \sim \mathrm{Unif}([0, 1])$ in dimension
$d = 1$ with $n = 4$, behavior policy $\pi_b = \mathbf{1}_{[0, 1/2]}$, $\pi_e \equiv 1$, $L = 0$,
$\mu_0 \equiv 1$, and $\hat{\mu}(\omega) \equiv 1 + \frac{1}{4}(\hat{\psi}_2^{-,\mathrm{oracle}} -
1/2)$, all hypotheses hold yet
$\mathbb{E}[(\hat{\psi}_2^- - \psi_2^-)^2] = \frac{581}{8192} > \frac{9}{128}$. -/
theorem theorem3_literal_counterexample_factors :
    let P_X : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (unitCube 1)
    let P₀ : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) := P_X.map (fun x ↦ (x, (1 : ℝ)))
    let π_b : EuclideanSpace ℝ (Fin 1) → ℝ := halfCubePolicy 1
    let π_e : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let μ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let L : ℝ := 0
    let μ_hat : (Fin 4 → EuclideanSpace ℝ (Fin 1) × Bool × ℝ) →
        EuclideanSpace ℝ (Fin 1) → ℝ := fun ω _ ↦
      1 + (1 / 4 : ℝ) * (((4 : ℝ)⁻¹ * ∑ i : Fin 4, noOverlapInd π_b (ω i).1) - 1 / 2)
    let P_obs : Measure (Fin 4 → EuclideanSpace ℝ (Fin 1) × Bool × ℝ) :=
      Measure.pi fun _ ↦ obsLaw π_b P₀
    IsProbabilityMeasure P₀ ∧
      (∀ s, MeasurableSet s → s ⊆ unitCube 1 → P_X s = volume s) ∧
      LipschitzWith L.toNNReal μ₀ ∧ HasCondMean P₀ μ₀ ∧
      psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e = 1 / 2 ∧
      mcShaneOracleVar P₀ π_b π_e μ₀ L = 1 / 4 ∧
      (∫ ω, supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂P_obs = 1 / 256) ∧
      (∫ ω, (psi2HatLip π_b π_e (μ_hat ω) L (fun i ↦ (ω i).1) -
          psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2 ∂P_obs = 581 / 8192) ∧
      2 * (∫ ω, supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂P_obs) +
        4 * L ^ 2 * (unitBallVol 1 * 1 * 4) ^ (-(2 : ℝ) / 1) +
        mcShaneOracleVar P₀ π_b π_e μ₀ L / 4 <
      ∫ ω, (psi2HatLip π_b π_e (μ_hat ω) L (fun i ↦ (ω i).1) -
          psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2 ∂P_obs := by
  intro P_X P₀ π_b π_e μ₀ L μ_hat P_obs
  have hPX_prob : IsProbabilityMeasure P_X := isProbabilityMeasure_volume_restrict_unitCube 1
  have hP₀_map : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, (1 : ℝ))) :=
    measurable_id.prodMk measurable_const
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff hP₀_map.aemeasurable).mpr inferInstance
  have hdens : ∀ s, MeasurableSet s → s ⊆ unitCube 1 → P_X s = volume s := fun s hs hsub ↦ by
    rw [Measure.restrict_apply hs, Set.inter_eq_left.mpr hsub]
  have hLip₀ : LipschitzWith L.toNNReal μ₀ := by
    simp only [L, Real.toNNReal_zero]
    exact LipschitzWith.const 1
  have hcm₀ : HasCondMean P₀ μ₀ := by
    have hsnd_ae : Prod.snd =ᵐ[P₀] fun _ : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (1 : ℝ) := by
      change ∀ᵐ z : EuclideanSpace ℝ (Fin 1) × ℝ ∂P₀, z.2 = (1 : ℝ)
      dsimp only [P₀]
      rw [ae_map_iff hP₀_map.aemeasurable
        (measurableSet_eq_fun measurable_snd measurable_const)]
      exact Eventually.of_forall fun _ ↦ rfl
    have hsnd_int : Integrable (Prod.snd : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) P₀ :=
      (integrable_const (1 : ℝ)).congr hsnd_ae.symm
    have hce_eq : P₀[Prod.snd | covarSigma (EuclideanSpace ℝ (Fin 1))] =ᵐ[P₀] fun z ↦ μ₀ z.1 := by
      refine (condExp_congr_ae hsnd_ae).trans ?_
      rw [condExp_const covarSigma_le (1 : ℝ)]
    exact (hasCondMean_def P₀ μ₀).symm ▸ ⟨measurable_const, hsnd_int, hce_eq⟩
  have hπb_meas : Measurable π_b := measurable_halfCubePolicy 1
  have hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1 := halfCubePolicy_mem_Icc 1
  have hπb_nn : ∀ x, 0 ≤ π_b x := fun x ↦ (hπb_Icc x).1
  have h0_ov : (0 : EuclideanSpace ℝ (Fin 1)) ∈ overlapSet π_b := by
    rw [mem_overlapSet_iff]
    dsimp only [π_b]
    rw [halfCubePolicy_apply]
    have hcond : (∀ i : Fin 1, (0 : EuclideanSpace ℝ (Fin 1)) i ∈ Set.Icc (0 : ℝ) 1) ∧
        (0 : EuclideanSpace ℝ (Fin 1)) 0 ≤ 1 / 2 :=
      ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by norm_num⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    exact zero_lt_one
  have hfst_P₀ : P₀.map Prod.fst = P_X := by
    rw [show P₀ = P_X.map (fun x ↦ (x, (1 : ℝ))) from rfl,
      Measure.map_map measurable_fst hP₀_map,
      show (Prod.fst ∘ fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, (1 : ℝ))) = id from rfl,
      Measure.map_id]
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he1_vol : MeasurePreserving e1 volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hcube_pre : e1 ⁻¹' Set.Icc (0 : ℝ) 1 = unitCube 1 := by
    ext x
    simp only [Set.mem_preimage, mem_unitCube_iff, Fin.forall_fin_one, e1,
      MeasurableEquiv.trans_apply, MeasurableEquiv.funUnique_apply]
    rfl
  have hPX_Icc (s : Set ℝ) (hs : MeasurableSet s) :
      P_X (e1 ⁻¹' s) = volume (s ∩ Set.Icc (0 : ℝ) 1) := by
    dsimp only [P_X]
    rw [Measure.restrict_apply (hs.preimage e1.measurable), ← hcube_pre, ← Set.preimage_inter,
      he1_vol.measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet]
  let φ : EuclideanSpace ℝ (Fin 1) → Bool := fun x ↦ decide (1 / 2 < x 0)
  have hφ_meas : Measurable φ := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | 1 / 2 < x 0} :=
      measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ (0 : Fin 1)).measurable
    rw [show φ = fun x ↦ if 1 / 2 < x 0 then true else false from funext fun x ↦ by
      dsimp only [φ]; split_ifs with hx
      · exact decide_eq_true hx
      · exact decide_eq_false hx]
    exact Measurable.ite hset measurable_const measurable_const
  let q : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  have hq_prob : IsProbabilityMeasure q := ⟨by
    simp only [q, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hPX_map_φ : P_X.map φ = q := by
    refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
    rw [Measure.map_apply hφ_meas (measurableSet_singleton b)]
    cases b
    · have hpre : φ ⁻¹' {false} = e1 ⁻¹' Set.Iic (1 / 2 : ℝ) := by
        ext x; simp [φ, e1, decide_eq_false_iff_not]
      have hinter : Set.Iic (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 2) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, by linarith⟩⟩
      rw [hpre, hPX_Icc _ measurableSet_Iic, hinter, Real.volume_Icc]
      simp [q, add_apply, smul_apply]
    · have hpre : φ ⁻¹' {true} = e1 ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
        ext x; simp [φ, e1]
      have hinter : Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (1 / 2 : ℝ) 1 := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
      rw [hpre, hPX_Icc _ measurableSet_Ioi, hinter, Real.volume_Ioc,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      simp [q, add_apply, smul_apply]
  have hno_ae : ∀ᵐ x ∂P_X, noOverlapInd π_b x = if φ x then (1 : ℝ) else 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_unitCube 1)] with x hx
    have hx0 := mem_unitCube_iff.mp hx 0
    by_cases hgt : 1 / 2 < x 0
    · have h0 : π_b x = 0 := by
        dsimp only [π_b]
        rw [halfCubePolicy_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hgt)
      have hφ_t : φ x = true := decide_eq_true hgt
      simp [hφ_t, h0]
    · have hpos : π_b x ≠ 0 := by
        dsimp only [π_b]
        rw [halfCubePolicy_apply]
        have hc : (∀ i : Fin 1, x i ∈ Set.Icc (0 : ℝ) 1) ∧ x 0 ≤ 1 / 2 :=
          ⟨fun i ↦ by rw [Fin.eq_zero i]; exact hx0, not_lt.mp hgt⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
        exact one_ne_zero
      have hφ_f : φ x = false := decide_eq_false hgt
      simp [hφ_f, hpos]
  have hmc_const (x : EuclideanSpace ℝ (Fin 1)) : mcShaneLower π_b μ₀ L x = 1 := by
    have hL0 : (0 : ℝ) ≤ L := le_rfl
    have hLipOn₀ : ∀ y ∈ overlapSet π_b, ∀ z ∈ overlapSet π_b, |μ₀ y - μ₀ z| ≤ L * dist y z :=
      fun _ _ _ _ ↦ by simp [μ₀, L]
    have hge := le_mcShaneLower ⟨0, h0_ov⟩ hL0 hLipOn₀ (x := x)
      (y := (0 : EuclideanSpace ℝ (Fin 1))) h0_ov
    simp only [μ₀, L, zero_mul, sub_zero] at hge
    exact le_antisymm (mcShaneLower_le ⟨0, h0_ov⟩ fun y _ ↦ by simp [μ₀, L]) hge
  have hcone_unif : ∀ x ∈ overlapSet π_b, OverlapConeLowerBound (P₀.map Prod.fst) π_b x
      ((unitBallVol 1)⁻¹ * ((2 * √(1 : ℝ)) ^ 1)⁻¹) 1 (1 / 2) := fun x hx ↦ by
    rw [hfst_P₀]
    convert unifCube_overlapConeLowerBound 1 hx
    norm_num
  have hpsi2_val : psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e = 1 / 2 := by
    have hdiam : ∀ᵐ z ∂P₀, ∀ᵐ w ∂P₀, dist z.1 w.1 ≤ (1 : ℝ) := by
      have hae_x : ∀ᵐ x ∂P_X, x ∈ unitCube 1 := ae_restrict_mem (measurableSet_unitCube 1)
      have hae_z : ∀ᵐ z ∂P₀, z.1 ∈ unitCube 1 := by
        dsimp only [P₀]
        rw [ae_map_iff hP₀_map.aemeasurable ((measurableSet_unitCube 1).preimage measurable_fst)]
        exact hae_x
      filter_upwards [hae_z] with z hz
      filter_upwards [hae_z] with w hw
      rw [PiLp.dist_eq_of_L2, Fin.sum_univ_one]
      have hz0 := mem_unitCube_iff.mp hz 0
      have hw0 := mem_unitCube_iff.mp hw 0
      rw [Real.sqrt_sq dist_nonneg, Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [hz0.1, hw0.2], by linarith [hz0.2, hw0.1]⟩
    have hα_pos : (0 : ℝ) < (unitBallVol 1)⁻¹ * ((2 * √(1 : ℝ)) ^ 1)⁻¹ := by
      have := unitBallVol_pos 1
      positivity
    have hpsi := psi2Inf_lipschitzFamily_eq_of_cone (le_rfl : (0 : ℝ) ≤ L) hπb_meas hπb_nn
      measurable_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩) hLip₀ hcm₀ ⟨0, h0_ov⟩
      hα_pos zero_lt_one (by norm_num) hdiam hcone_unif
    have hfn : (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        π_e z.1 * mcShaneLower π_b μ₀ L z.1 * noOverlapInd π_b z.1) =
        fun z ↦ noOverlapInd π_b z.1 := by
      ext z; simp [π_e, hmc_const]
    rw [hpsi, hfn, integral_comp_fst_eq (measurable_noOverlapInd hπb_meas), hfst_P₀,
      integral_congr_ae hno_ae, ← integral_map (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)
        hφ_meas.aemeasurable (measurable_of_countable _).aestronglyMeasurable, hPX_map_φ,
      integral_fintype (Integrable.of_finite), Fintype.sum_bool]
    simp only [q, smul_eq_mul]
    norm_num [measureReal_def]
  have hvar_val : mcShaneOracleVar P₀ π_b π_e μ₀ L = 1 / 4 := by
    rw [mcShaneOracleVar_def]
    have hfn : (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        π_e z.1 * mcShaneLower π_b μ₀ L z.1 * noOverlapInd π_b z.1) =
        fun z ↦ noOverlapInd π_b z.1 := by
      ext z; simp [π_e, hmc_const]
    rw [hfn, variance_eq_integral (X := fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        noOverlapInd π_b z.1)
      ((measurable_noOverlapInd hπb_meas).comp measurable_fst).aemeasurable]
    have hexp : ∫ z : EuclideanSpace ℝ (Fin 1) × ℝ, noOverlapInd π_b z.1 ∂P₀ = 1 / 2 := by
      rw [integral_comp_fst_eq (measurable_noOverlapInd hπb_meas), hfst_P₀,
        integral_congr_ae hno_ae, ← integral_map (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)
          hφ_meas.aemeasurable (measurable_of_countable _).aestronglyMeasurable, hPX_map_φ,
        integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp only [q, smul_eq_mul]
      norm_num [measureReal_def]
    rw [hexp]
    have hm_sq : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (noOverlapInd π_b x - 1 / 2) ^ 2) :=
      ((measurable_noOverlapInd hπb_meas).sub measurable_const).pow_const 2
    rw [integral_comp_fst_eq hm_sq, hfst_P₀]
    have hno_sq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (noOverlapInd π_b x - 1 / 2) ^ 2) =ᵐ[P_X]
        fun x ↦ ((if φ x then (1 : ℝ) else 0) - 1 / 2) ^ 2 :=
      hno_ae.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hno_sq,
      ← integral_map (f := fun b : Bool ↦ ((if b then (1 : ℝ) else 0) - 1 / 2) ^ 2)
        hφ_meas.aemeasurable (measurable_of_countable _).aestronglyMeasurable, hPX_map_φ,
      integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [q, smul_eq_mul]
    norm_num [measureReal_def]
  have hobs_prob : IsProbabilityMeasure (obsLaw π_b P₀) :=
    isProbabilityMeasure_obsLaw hπb_meas hπb_Icc
  let Φ : (Fin 4 → EuclideanSpace ℝ (Fin 1) × Bool × ℝ) → (Fin 4 → Bool) :=
    fun ω i ↦ φ (ω i).1
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun i ↦
    hφ_meas.comp (measurable_fst.comp (measurable_pi_apply i))
  have hobs_map :
      (obsLaw π_b P₀).map (fun w : EuclideanSpace ℝ (Fin 1) × Bool × ℝ ↦ φ w.1) = q := by
    rw [show (fun w : EuclideanSpace ℝ (Fin 1) × Bool × ℝ ↦ φ w.1) = φ ∘ Prod.fst from rfl,
      ← Measure.map_map hφ_meas measurable_fst, obsLaw_map_fst hπb_meas hπb_Icc, hfst_P₀,
      hPX_map_φ]
  have hpi_map : P_obs.map Φ = Measure.pi fun _ : Fin 4 ↦ q := by
    dsimp only [P_obs, Φ]
    rw [Measure.pi_map_pi (f := fun _ (w : EuclideanSpace ℝ (Fin 1) × Bool × ℝ) ↦ φ w.1)
      fun _ ↦ (hφ_meas.comp measurable_fst).aemeasurable]
    simp_rw [hobs_map]
  have hunit_ae : ∀ᵐ ω ∂P_obs, ∀ i : Fin 4, (ω i).1 ∈ unitCube 1 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hi_px : ∀ᵐ x ∂(obsLaw π_b P₀).map Prod.fst, x ∈ unitCube 1 := by
      rw [obsLaw_map_fst hπb_meas hπb_Icc, hfst_P₀]
      exact ae_restrict_mem (measurableSet_unitCube 1)
    have hi : ∀ᵐ w ∂obsLaw π_b P₀, w.1 ∈ unitCube 1 :=
      (ae_map_iff measurable_fst.aemeasurable (measurableSet_unitCube 1)).mp hi_px
    exact (measurePreserving_eval (fun _ ↦ obsLaw π_b P₀) i).quasiMeasurePreserving.ae hi
  let boolScore : (Fin 4 → Bool) → ℝ := fun b ↦
    (4 : ℝ)⁻¹ * ∑ i : Fin 4, if b i then (1 : ℝ) else 0
  let boolErrSq : (Fin 4 → Bool) → ℝ := fun b ↦
    ((1 / 4 : ℝ) * |boolScore b - 1 / 2|) ^ 2
  let boolHatSq : (Fin 4 → Bool) → ℝ := fun b ↦
    ((if ∃ i : Fin 4, !b i then
        (1 + (1 / 4 : ℝ) * (boolScore b - 1 / 2)) * boolScore b
      else 0) - 1 / 2) ^ 2
  have hsup_eq :
      (fun ω ↦ supOverlapErr π_b (μ_hat ω) μ₀ ^ 2) =ᵐ[P_obs] fun ω ↦ boolErrSq (Φ ω) := by
    filter_upwards [hunit_ae] with ω hω
    have hconst_err (x : EuclideanSpace ℝ (Fin 1)) :
        |μ_hat ω x - μ₀ x| =
          (1 / 4 : ℝ) * |((4 : ℝ)⁻¹ * ∑ i : Fin 4, noOverlapInd π_b (ω i).1) - 1 / 2| := by
      simp only [μ_hat, μ₀, add_sub_cancel_left, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hsup_val : supOverlapErr π_b (μ_hat ω) μ₀ =
        (1 / 4 : ℝ) * |((4 : ℝ)⁻¹ * ∑ i : Fin 4, noOverlapInd π_b (ω i).1) - 1 / 2| := by
      rw [supOverlapErr_def]
      refine le_antisymm
        (csSup_le ⟨_, ⟨0, h0_ov, rfl⟩⟩ fun _ ⟨x, _, hx⟩ ↦ by
          dsimp only at hx; rw [← hx]; exact (hconst_err x).le)
        (le_csSup ⟨_, fun _ ⟨x, _, hx⟩ ↦ by
          dsimp only at hx; rw [← hx]; exact (hconst_err x).le⟩ ⟨0, h0_ov, hconst_err 0⟩)
    have hsc : (4 : ℝ)⁻¹ * ∑ i : Fin 4, noOverlapInd π_b (ω i).1 = boolScore (Φ ω) := by
      dsimp only [boolScore, Φ]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx0 := mem_unitCube_iff.mp (hω i) 0
      by_cases hgt : 1 / 2 < (ω i).1 0
      · have h0 : π_b (ω i).1 = 0 := by
          dsimp only [π_b]
          rw [halfCubePolicy_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hgt)
        have hφ_t : φ (ω i).1 = true := decide_eq_true hgt
        simp [hφ_t, h0]
      · have hpos : π_b (ω i).1 ≠ 0 := by
          dsimp only [π_b]
          rw [halfCubePolicy_apply]
          have hc : (∀ j : Fin 1, (ω i).1 j ∈ Set.Icc (0 : ℝ) 1) ∧ (ω i).1 0 ≤ 1 / 2 :=
            ⟨fun j ↦ by rw [Fin.eq_zero j]; exact hx0, not_lt.mp hgt⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
          exact one_ne_zero
        have hφ_f : φ (ω i).1 = false := decide_eq_false hgt
        simp [hφ_f, hpos]
    rw [hsup_val, hsc]
  have hhat_eq : (fun ω ↦ (psi2HatLip π_b π_e (μ_hat ω) L (fun i ↦ (ω i).1) -
      psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2) =ᵐ[P_obs] fun ω ↦ boolHatSq (Φ ω) := by
    filter_upwards [hunit_ae] with ω hω
    rw [hpsi2_val, psi2HatLip_def]
    have hno_eq (i : Fin 4) : noOverlapInd π_b (ω i).1 = if Φ ω i then (1 : ℝ) else 0 := by
      have hx0 := mem_unitCube_iff.mp (hω i) 0
      dsimp only [Φ]
      by_cases hgt : 1 / 2 < (ω i).1 0
      · have h0 : π_b (ω i).1 = 0 := by
          dsimp only [π_b]
          rw [halfCubePolicy_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hgt)
        have hφ_t : φ (ω i).1 = true := decide_eq_true hgt
        simp [hφ_t, h0]
      · have hpos : π_b (ω i).1 ≠ 0 := by
          dsimp only [π_b]
          rw [halfCubePolicy_apply]
          have hc : (∀ j : Fin 1, (ω i).1 j ∈ Set.Icc (0 : ℝ) 1) ∧ (ω i).1 0 ≤ 1 / 2 :=
            ⟨fun j ↦ by rw [Fin.eq_zero j]; exact hx0, not_lt.mp hgt⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
          exact one_ne_zero
        have hφ_f : φ (ω i).1 = false := decide_eq_false hgt
        simp [hφ_f, hpos]
    have hov_iff : (∃ j : Fin 4, 0 < π_b (ω j).1) ↔ (∃ j : Fin 4, !Φ ω j) := by
      refine exists_congr fun i ↦ ?_
      have hx0 := mem_unitCube_iff.mp (hω i) 0
      dsimp only [Φ]
      by_cases hgt : 1 / 2 < (ω i).1 0
      · have h0 : π_b (ω i).1 = 0 := by
          dsimp only [π_b]
          rw [halfCubePolicy_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hgt)
        have hφ_t : φ (ω i).1 = true := decide_eq_true hgt
        simp [hφ_t, h0]
      · have hpos : 0 < π_b (ω i).1 := by
          dsimp only [π_b]
          rw [halfCubePolicy_apply]
          have hc : (∀ j : Fin 1, (ω i).1 j ∈ Set.Icc (0 : ℝ) 1) ∧ (ω i).1 0 ≤ 1 / 2 :=
            ⟨fun j ↦ by rw [Fin.eq_zero j]; exact hx0, not_lt.mp hgt⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
          exact zero_lt_one
        have hφ_f : φ (ω i).1 = false := decide_eq_false hgt
        simp [hφ_f, hpos]
    have hsc : (4 : ℝ)⁻¹ * ∑ i : Fin 4, noOverlapInd π_b (ω i).1 = boolScore (Φ ω) := by
      dsimp only [boolScore]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hno_eq i
    by_cases hex : ∃ i : Fin 4, !Φ ω i
    · have hov : ∃ j : Fin 4, 0 < π_b (ω j).1 := hov_iff.mpr hex
      rcases hov with ⟨j₀, hj₀⟩
      have hlp (i : Fin 4) : lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i =
          1 + (1 / 4 : ℝ) * (boolScore (Φ ω) - 1 / 2) := by
        have hlo := le_lpPointwiseLower (π_b := π_b) (μ_hat := μ_hat ω) (L := L)
          (X := fun k ↦ (ω k).1) (i := i) hj₀
        have hlo' : 1 + (1 / 4 : ℝ) * (boolScore (Φ ω) - 1 / 2) ≤
            lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i := by
          refine le_trans (le_of_eq ?_) hlo
          simp [μ_hat, L, hsc]
        exact le_antisymm
          (lpPointwiseLower_le ⟨j₀, hj₀⟩ fun j _ ↦ by simp [μ_hat, L, hsc]) hlo'
      simp only [boolHatSq, hex, ↓reduceIte, π_e, one_mul, hlp, hno_eq]
      rw [← Finset.mul_sum]
      simp only [boolScore]
      norm_num
      ring
    · have hno_ov : ¬ ∃ j : Fin 4, 0 < π_b (ω j).1 := fun h ↦ hex (hov_iff.mp h)
      have hlp (i : Fin 4) : lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i = 0 := by
        rw [lpPointwiseLower_def]
        have hemp : {j : Fin 4 | 0 < π_b (ω j).1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun j hj ↦ hno_ov ⟨j, hj⟩
        rw [hemp, Set.image_empty, Real.sSup_empty]
      dsimp only [boolHatSq]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex]
      simp only [π_e, hlp, mul_zero, zero_mul, Finset.sum_const_zero]
  have hpi_q_real (b : Fin 4 → Bool) :
      (Measure.pi fun _ : Fin 4 ↦ q).real {b} = 1 / 16 := by
    have hsing : ({b} : Set (Fin 4 → Bool)) = Set.univ.pi fun i ↦ {b i} := by
      ext c; simp [funext_iff]
    rw [measureReal_def, hsing, Measure.pi_pi]
    have hq_b (i : Fin 4) : q {b i} = ENNReal.ofReal (1 / 2) := by
      cases b i <;> simp [q, add_apply, smul_apply]
    simp_rw [hq_b, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  let e4 : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun b ↦ (b 0, b 1, b 2, b 3)
      left_inv := fun ⟨a, b, c, d⟩ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  have hsum_eq (F : (Fin 4 → Bool) → ℝ) :
      ∫ ω, F (Φ ω) ∂P_obs = (1 / 16 : ℝ) * ∑ p : Bool × Bool × Bool × Bool, F (e4 p) := by
    rw [← integral_map hΦ_meas.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      hpi_map, integral_fintype Integrable.of_finite]
    simp_rw [hpi_q_real, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    exact (Fintype.sum_equiv e4 _ F fun _ ↦ rfl).symm
  have hsup_int : ∫ ω, supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂P_obs = 1 / 256 := by
    rw [integral_congr_ae hsup_eq, hsum_eq]
    simp only [boolErrSq, boolScore, e4, Equiv.coe_fn_mk, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  have hbool_ex (f : Fin 4 → Bool) :
      (∃ i : Fin 4, (!f i) = true) ↔
        (f 0 = false ∨ f 1 = false ∨ f 2 = false ∨ f 3 = false) := by
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp_all
    · rintro (h | h | h | h)
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
      · exact ⟨2, by simp [h]⟩
      · exact ⟨3, by simp [h]⟩
  have hhat_int : ∫ ω, (psi2HatLip π_b π_e (μ_hat ω) L (fun i ↦ (ω i).1) -
      psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2 ∂P_obs = 581 / 8192 := by
    rw [integral_congr_ae hhat_eq, hsum_eq]
    simp only [boolHatSq, hbool_ex, boolScore, e4, Equiv.coe_fn_mk, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  refine ⟨hP₀_prob, hdens, hLip₀, hcm₀, hpsi2_val, hvar_val, hsup_int, hhat_int, ?_⟩
  rw [hsup_int, hvar_val, hhat_int]
  norm_num [L]

end Theorem3Counterexample

/-! ### Repaired finite-sample MSE upper bound -/

section Theorem3Repaired

/-- Sharp repaired finite-sample MSE upper bound for the Lipschitz LP estimator `psi2HatLip`
for all $d \ge 1$ and $n \ge 2$, under overlap cone regularity, bounded covariate support diameter,
bounded empty-overlap target error, and bounded-error estimator hypotheses. -/
theorem mse_decomp_repaired {d n : ℕ} [NeZero d] (hn : 2 ≤ n)
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P₀]
    {π_b π_e μ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ_hat : (Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {L α b r₀ D M_err : ℝ}
    (hL : 0 ≤ L) (hπb : Measurable π_b) (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hπe : Measurable π_e) (hπe_Icc : ∀ x, π_e x ∈ Set.Icc (0 : ℝ) 1)
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hov : (overlapSet π_b).Nonempty)
    (hα : 0 < α) (hb : 0 < b) (hr₀ : 0 < r₀) (hr₀D : r₀ ≤ D)
    (hdiam : ∀ᵐ z ∂P₀, ∀ᵐ w ∂P₀, dist z.1 w.1 ≤ D)
    (hcone : ∀ x ∈ overlapSet π_b, OverlapConeLowerBound (P₀.map Prod.fst) π_b x α b r₀)
    (hM_err : ∀ᵐ z ∂P₀, π_b z.1 = 0 → |mcShaneLower π_b μ₀ L z.1| ≤ M_err)
    (hsup_bdd : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n ↦ obsLaw π_b P₀),
      BddAbove ((fun x ↦ |μ_hat ω x - μ₀ x|) '' overlapSet π_b))
    (hsup_memLp : MemLp (fun ω ↦ supOverlapErr π_b (μ_hat ω) μ₀) 2
      (Measure.pi fun _ : Fin n ↦ obsLaw π_b P₀))
    (hhat_asm : ∀ j : Fin n, AEStronglyMeasurable
      (fun ω : Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ ↦ μ_hat ω (ω j).1)
      (Measure.pi fun _ : Fin n ↦ obsLaw π_b P₀)) :
    ∫ ω : Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ,
        (psi2HatLip π_b π_e (μ_hat ω) L (fun i ↦ (ω i).1) -
          psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2
        ∂(Measure.pi fun _ ↦ obsLaw π_b P₀) ≤
      4 * (∫ ω : Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ,
          supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂(Measure.pi fun _ ↦ obsLaw π_b P₀)) +
        32 * L ^ 2 * (α * unitBallVol d * b * ((n - 1 : ℕ) : ℝ)) ^ (-(2 : ℝ) / d) +
        2 * (mcShaneOracleVar P₀ π_b π_e μ₀ L / n) +
        (16 * L ^ 2 * D ^ 2 + 4 * M_err ^ 2) *
          (1 - α * unitBallVol d * b * r₀ ^ d) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 1 ≤ m := by omega
  have hm_sub : m + 1 - 1 = m := Nat.succ_sub_one m
  rw [hm_sub]
  let 𝒳 := EuclideanSpace ℝ (Fin d)
  let P_X := P₀.map Prod.fst
  let P_obs := obsLaw π_b P₀
  let P_pi : Measure (Fin (m + 1) → 𝒳 × Bool × ℝ) := Measure.pi fun _ ↦ P_obs
  have hobs_prob : IsProbabilityMeasure P_obs := isProbabilityMeasure_obsLaw hπb hπb_Icc
  have hfst_obs : P_obs.map Prod.fst = P_X := obsLaw_map_fst hπb hπb_Icc
  have hD_nonneg : 0 ≤ D := hr₀.le.trans hr₀D
  have hLipOn₀ : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y :=
    fun x _ y _ ↦ by simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip₀.dist_le_mul x y
  have hmc_meas : Measurable (mcShaneLower π_b μ₀ L) := measurable_mcShaneLower hov hL hLipOn₀
  have hmc_lip : LipschitzWith L.toNNReal (mcShaneLower π_b μ₀ L) :=
    lipschitzWith_mcShaneLower hov hL hLipOn₀
  let oracleSummand : 𝒳 → ℝ := fun x ↦ π_e x * mcShaneLower π_b μ₀ L x * noOverlapInd π_b x
  have hor_meas : Measurable oracleSummand :=
    (hπe.mul hmc_meas).mul (measurable_noOverlapInd hπb)
  have hpsi2_eq : psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e = ∫ z, oracleSummand z.1 ∂P₀ :=
    psi2Inf_lipschitzFamily_eq_of_cone hL hπb (fun x ↦ (hπb_Icc x).1) hπe hπe_Icc hLip₀ hμ₀ hov
      hα hb hr₀ hdiam hcone
  have ⟨y₀, hy₀⟩ := hov
  have hdist_px (y : 𝒳) (hy : y ∈ overlapSet π_b) : ∀ᵐ x ∂P_X, dist y x ≤ D :=
    ae_dist_le_of_cone_diam hα hb hr₀ hdiam hcone y hy
  have hdist_obs (y : 𝒳) (hy : y ∈ overlapSet π_b) :
      ∀ᵐ w ∂P_obs, dist y w.1 ≤ D := by
    have hm_set : MeasurableSet {x : 𝒳 | dist y x ≤ D} :=
      measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const
    have hpx := hdist_px y hy
    rwa [← hfst_obs, ae_map_iff measurable_fst.aemeasurable hm_set] at hpx
  have hor_bdd_P₀ : ∀ᵐ z ∂P₀, |oracleSummand z.1| ≤ |μ₀ y₀| + L * D := by
    have hpx := hdist_px y₀ hy₀
    have hm_set : MeasurableSet {x : 𝒳 | dist y₀ x ≤ D} :=
      measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const
    rw [ae_map_iff measurable_fst.aemeasurable hm_set] at hpx
    filter_upwards [hpx] with z hz
    have h1 : |mcShaneLower π_b μ₀ L z.1 - mcShaneLower π_b μ₀ L y₀| ≤ L * dist z.1 y₀ := by
      simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hmc_lip.dist_le_mul z.1 y₀
    have h2 : mcShaneLower π_b μ₀ L y₀ = μ₀ y₀ := mcShaneLower_eqOn hL hLipOn₀ hy₀
    have h3 : |mcShaneLower π_b μ₀ L z.1| ≤ |μ₀ y₀| + L * D := by
      have hz' : dist z.1 y₀ ≤ D := by rw [dist_comm]; exact hz
      have h4 := (abs_sub_abs_le_abs_sub (mcShaneLower π_b μ₀ L z.1)
        (mcShaneLower π_b μ₀ L y₀)).trans (h1.trans (mul_le_mul_of_nonneg_left hz' hL))
      rw [h2] at h4
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg (hπe_Icc z.1).1,
      abs_of_nonneg (noOverlapInd_nonneg π_b z.1)]
    calc (π_e z.1 * |mcShaneLower π_b μ₀ L z.1|) * noOverlapInd π_b z.1
        ≤ (1 * (|μ₀ y₀| + L * D)) * 1 := mul_le_mul
          (mul_le_mul (hπe_Icc z.1).2 h3 (abs_nonneg _) zero_le_one)
          (noOverlapInd_le_one _ _) (noOverlapInd_nonneg _ _) (by positivity)
      _ = |μ₀ y₀| + L * D := by ring
  have hor_bdd_obs : ∀ᵐ w ∂P_obs, |oracleSummand w.1| ≤ |μ₀ y₀| + L * D := by
    have hm_set : MeasurableSet {x : 𝒳 | |oracleSummand x| ≤ |μ₀ y₀| + L * D} :=
      measurableSet_le (continuous_abs.measurable.comp hor_meas) measurable_const
    have h1 : ∀ᵐ x ∂P_X, |oracleSummand x| ≤ |μ₀ y₀| + L * D := by
      dsimp only [P_X]
      rw [ae_map_iff measurable_fst.aemeasurable hm_set]
      exact hor_bdd_P₀
    rwa [← hfst_obs, ae_map_iff measurable_fst.aemeasurable hm_set] at h1
  have hor_memLp_obs : MemLp (fun w : 𝒳 × Bool × ℝ ↦ oracleSummand w.1) 2 P_obs :=
    MemLp.of_bound (hor_meas.comp measurable_fst).aestronglyMeasurable (|μ₀ y₀| + L * D)
      (hor_bdd_obs.mono fun w hw ↦ by simpa [Real.norm_eq_abs] using hw)
  let ψ₂Oracle : (Fin (m + 1) → 𝒳 × Bool × ℝ) → ℝ :=
    fun ω ↦ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), oracleSummand (ω i).1
  have hψ₂Oracle_memLp : MemLp ψ₂Oracle 2 P_pi := by
    have hcoord (i : Fin (m + 1)) :
        MemLp (fun ω : Fin (m + 1) → 𝒳 × Bool × ℝ ↦ oracleSummand (ω i).1) 2 P_pi :=
      hor_memLp_obs.comp_measurePreserving (measurePreserving_eval (fun _ ↦ P_obs) i)
    have hsum : MemLp (fun ω : Fin (m + 1) → 𝒳 × Bool × ℝ ↦
        ∑ i : Fin (m + 1), oracleSummand (ω i).1) 2 P_pi :=
      memLp_finsetSum Finset.univ fun i _ ↦ hcoord i
    have hsm : ψ₂Oracle = ((m + 1 : ℕ) : ℝ)⁻¹ •
        fun ω : Fin (m + 1) → 𝒳 × Bool × ℝ ↦ ∑ i : Fin (m + 1), oracleSummand (ω i).1 := by
      ext ω; simp [ψ₂Oracle, smul_eq_mul]
    rw [hsm]
    exact hsum.const_smul (((m + 1 : ℕ) : ℝ)⁻¹)
  let delta : Fin (m + 1) → (Fin (m + 1) → 𝒳 × Bool × ℝ) → ℝ := fun i ω ↦
    π_e (ω i).1 * (lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i -
      mcShaneLower π_b μ₀ L (ω i).1) * noOverlapInd π_b (ω i).1
  have hdelta_asm (i : Fin (m + 1)) : AEStronglyMeasurable (delta i) P_pi :=
    (((hπe.comp (measurable_fst.comp (measurable_pi_apply i))).aestronglyMeasurable.mul
      ((lpPointwiseLower_aestronglyMeasurable hπb L i hhat_asm).sub
        (hmc_meas.comp (measurable_fst.comp (measurable_pi_apply i))).aestronglyMeasurable)).mul
      ((measurable_noOverlapInd hπb).comp (measurable_fst.comp
        (measurable_pi_apply i))).aestronglyMeasurable)
  have hM_obs : ∀ᵐ w ∂P_obs, π_b w.1 = 0 → |mcShaneLower π_b μ₀ L w.1| ≤ M_err := by
    have hm_eq : {x : 𝒳 | π_b x = 0 → |mcShaneLower π_b μ₀ L x| ≤ M_err} =
        {x : 𝒳 | π_b x = 0}ᶜ ∪ {x : 𝒳 | |mcShaneLower π_b μ₀ L x| ≤ M_err} := by
      ext x; simp [imp_iff_not_or]
    have hm_set : MeasurableSet {x : 𝒳 | π_b x = 0 → |mcShaneLower π_b μ₀ L x| ≤ M_err} := by
      rw [hm_eq]
      exact (measurableSet_eq_fun hπb measurable_const).compl.union
        (measurableSet_le (continuous_abs.measurable.comp hmc_meas) measurable_const)
    have h1 : ∀ᵐ x ∂P_X, π_b x = 0 → |mcShaneLower π_b μ₀ L x| ≤ M_err := by
      dsimp only [P_X]
      rw [ae_map_iff measurable_fst.aemeasurable hm_set]
      exact hM_err
    rwa [← hfst_obs, ae_map_iff measurable_fst.aemeasurable hm_set] at h1
  have hdelta_memLp (i : Fin (m + 1)) : MemLp (delta i) 2 P_pi := by
    have hae_dist : ∀ᵐ ω ∂P_pi, ∀ k : Fin (m + 1), dist y₀ (ω k).1 ≤ D :=
      ae_all_iff.mpr fun k ↦
        (measurePreserving_eval (fun _ ↦ P_obs) k).quasiMeasurePreserving.ae (hdist_obs y₀ hy₀)
    have hae_M : ∀ᵐ ω ∂P_pi, π_b (ω i).1 = 0 → |mcShaneLower π_b μ₀ L (ω i).1| ≤ M_err :=
      (measurePreserving_eval (fun _ ↦ P_obs) i).quasiMeasurePreserving.ae hM_obs
    have hdom : MemLp (fun ω ↦ supOverlapErr π_b (μ_hat ω) μ₀ +
        (|μ₀ y₀| + 3 * L * D + |M_err|)) 2 P_pi :=
      hsup_memLp.add (memLp_const _)
    refine hdom.mono (hdelta_asm i) ?_
    filter_upwards [hsup_bdd, hae_dist, hae_M] with ω hbdd hdk hMi
    have hsup_nn : 0 ≤ supOverlapErr π_b (μ_hat ω) μ₀ := by
      rw [supOverlapErr_def]
      exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg hsup_nn (by positivity))]
    by_cases hno : π_b (ω i).1 = 0
    · have hdelta_le : |delta i ω| ≤ |lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i -
          mcShaneLower π_b μ₀ L (ω i).1| := by
        dsimp only [delta]
        rw [noOverlapInd_of_eq_zero hno, mul_one, abs_mul, abs_of_nonneg (hπe_Icc _).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hπe_Icc _).2
      by_cases hov_s : ∃ j : Fin (m + 1), 0 < π_b (ω j).1
      · rcases exists_eq_lpPointwiseLower (μ_hat := μ_hat ω) (L := L)
            (X := fun k ↦ (ω k).1) hov_s i with ⟨j, hj, hj_eq⟩
        have hj_sup : |μ_hat ω (ω j).1 - μ₀ (ω j).1| ≤ supOverlapErr π_b (μ_hat ω) μ₀ := by
          rw [supOverlapErr_def]
          exact le_csSup hbdd ⟨(ω j).1, mem_overlapSet_iff.mpr hj, rfl⟩
        have hj_lip : |μ₀ (ω j).1 - μ₀ y₀| ≤ L * D := by
          have h1 : |μ₀ (ω j).1 - μ₀ y₀| ≤ L * dist (ω j).1 y₀ := by
            simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip₀.dist_le_mul (ω j).1 y₀
          exact h1.trans (mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact hdk j) hL)
        have hdist_ij : dist (ω i).1 (ω j).1 ≤ 2 * D := by
          calc dist (ω i).1 (ω j).1 ≤ dist (ω i).1 y₀ + dist y₀ (ω j).1 :=
                dist_triangle _ y₀ _
            _ = dist y₀ (ω i).1 + dist y₀ (ω j).1 := by rw [dist_comm (ω i).1 y₀]
            _ ≤ D + D := add_le_add (hdk i) (hdk j)
            _ = 2 * D := by ring
        have hlp_abs : |lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i| ≤
            supOverlapErr π_b (μ_hat ω) μ₀ + |μ₀ y₀| + 3 * L * D := by
          rw [hj_eq]
          have h1a := abs_sub_le (μ_hat ω (ω j).1) (μ₀ (ω j).1) (μ₀ y₀)
          have h1b := abs_sub_le (μ_hat ω (ω j).1) (μ₀ y₀) 0
          simp only [sub_zero] at h1b
          have h1 : |μ_hat ω (ω j).1| ≤ |μ_hat ω (ω j).1 - μ₀ (ω j).1| +
              |μ₀ (ω j).1 - μ₀ y₀| + |μ₀ y₀| := by linarith
          have h2 : |L * dist (ω i).1 (ω j).1| ≤ 2 * L * D := by
            rw [abs_of_nonneg (mul_nonneg hL dist_nonneg)]
            nlinarith
          linarith [abs_sub (μ_hat ω (ω j).1) (L * dist (ω i).1 (ω j).1)]
        exact hdelta_le.trans ((abs_sub _ _).trans (by linarith [hMi hno, le_abs_self M_err]))
      · have hemp : {j : Fin (m + 1) | 0 < π_b (ω j).1} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦ hov_s ⟨j, hj⟩
        have hlp0 : lpPointwiseLower π_b (μ_hat ω) L (fun k ↦ (ω k).1) i = 0 := by
          rw [lpPointwiseLower_def, hemp, Set.image_empty, Real.sSup_empty]
        have hMi' := hMi hno
        exact hdelta_le.trans (by
          rw [hlp0, zero_sub, abs_neg]
          linarith [le_abs_self M_err, abs_nonneg (μ₀ y₀), mul_nonneg hL hD_nonneg])
    · have h0 : delta i ω = 0 := by simp [delta, noOverlapInd_of_ne_zero hno]
      rw [h0, abs_zero]
      exact add_nonneg hsup_nn (by positivity)
  have hhat_sub_eq : (fun ω : Fin (m + 1) → 𝒳 × Bool × ℝ ↦
      psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) - ψ₂Oracle ω) =
      fun ω ↦ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), delta i ω := by
    ext ω
    simp only [psi2HatLip_def, ψ₂Oracle, delta]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [oracleSummand]
    ring
  have hdiff_memLp : MemLp (fun ω ↦
      psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) - ψ₂Oracle ω) 2 P_pi := by
    have hsm : (fun ω : Fin (m + 1) → 𝒳 × Bool × ℝ ↦
        psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) - ψ₂Oracle ω) =
        ((m + 1 : ℕ) : ℝ)⁻¹ •
          fun ω : Fin (m + 1) → 𝒳 × Bool × ℝ ↦ ∑ i : Fin (m + 1), delta i ω := by
      ext ω; rw [congrFun hhat_sub_eq ω]; simp [smul_eq_mul]
    rw [hsm]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ hdelta_memLp i).const_smul
      (((m + 1 : ℕ) : ℝ)⁻¹)
  have hor_sub_memLp : MemLp (fun ω ↦ ψ₂Oracle ω - psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e)
      2 P_pi := hψ₂Oracle_memLp.sub (memLp_const _)
  have hsplit_int : ∫ ω, (psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) -
      psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2 ∂P_pi ≤
      2 * ∫ ω, (psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) - ψ₂Oracle ω) ^ 2 ∂P_pi +
        2 * ∫ ω, (ψ₂Oracle ω - psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2 ∂P_pi := by
    have hi1 : Integrable (fun ω ↦
        (psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) - ψ₂Oracle ω) ^ 2) P_pi :=
      hdiff_memLp.integrable_sq
    have hi2 : Integrable (fun ω ↦
        (ψ₂Oracle ω - psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2) P_pi :=
      hor_sub_memLp.integrable_sq
    have h2i1 : Integrable (fun ω ↦
        2 * (psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) - ψ₂Oracle ω) ^ 2) P_pi :=
      hi1.const_mul 2
    have h2i2 : Integrable (fun ω ↦
        2 * (ψ₂Oracle ω - psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2) P_pi :=
      hi2.const_mul 2
    have hi_sum : Integrable (fun ω ↦
        (psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) -
          psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2) P_pi :=
      (hdiff_memLp.add hor_sub_memLp).integrable_sq.congr (Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply]; ring)
    have hpt (ω : Fin (m + 1) → 𝒳 × Bool × ℝ) :
        (psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) -
          psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2 ≤
        2 * (psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) - ψ₂Oracle ω) ^ 2 +
          2 * (ψ₂Oracle ω - psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2 := by
      have hsq : 0 ≤ ((psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) - ψ₂Oracle ω) -
          (ψ₂Oracle ω - psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e)) ^ 2 := sq_nonneg _
      nlinarith
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add h2i1 h2i2]
    exact integral_mono hi_sum (h2i1.add h2i2) hpt
  have hvar_part : ∫ ω, (ψ₂Oracle ω - psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2 ∂P_pi =
      mcShaneOracleVar P₀ π_b π_e μ₀ L / (m + 1 : ℕ) := by
    have hobs_int_eq {g : 𝒳 → ℝ} (hg : Measurable g) :
        ∫ w : 𝒳 × Bool × ℝ, g w.1 ∂P_obs = ∫ z : 𝒳 × ℝ, g z.1 ∂P₀ := by
      have hL1 : ∫ w : 𝒳 × Bool × ℝ, g w.1 ∂P_obs = ∫ x : 𝒳, g x ∂(P_obs.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable).symm
      rw [hL1, hfst_obs, ← integral_comp_fst_eq hg]
    have hexp_oracle : ∫ ω, ψ₂Oracle ω ∂P_pi = psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e := by
      have hcoord_int (i : Fin (m + 1)) :
          Integrable (fun ω : Fin (m + 1) → 𝒳 × Bool × ℝ ↦ oracleSummand (ω i).1) P_pi :=
        (hor_memLp_obs.comp_measurePreserving (measurePreserving_eval _ i)).integrable one_le_two
      have hcoord_eq (i : Fin (m + 1)) :
          ∫ ω : Fin (m + 1) → 𝒳 × Bool × ℝ, oracleSummand (ω i).1 ∂P_pi =
            psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e := by
        have hmp := measurePreserving_eval (fun _ : Fin (m + 1) ↦ P_obs) i
        have h1 : ∫ ω : Fin (m + 1) → 𝒳 × Bool × ℝ, oracleSummand (ω i).1 ∂P_pi =
            ∫ w : 𝒳 × Bool × ℝ, oracleSummand w.1 ∂P_obs := by
          have hm := integral_map (μ := P_pi) (φ := Function.eval i)
            (measurable_pi_apply i).aemeasurable
            (f := fun w : 𝒳 × Bool × ℝ ↦ oracleSummand w.1)
            ((hor_meas.comp measurable_fst).aestronglyMeasurable
              (μ := P_pi.map (Function.eval i)))
          rw [hmp.map_eq] at hm
          exact hm.symm
        rw [h1, hobs_int_eq hor_meas, ← hpsi2_eq]
      rw [show (∫ ω, ψ₂Oracle ω ∂P_pi) =
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∫ ω, ∑ i : Fin (m + 1), oracleSummand (ω i).1 ∂P_pi from
        integral_const_mul _ _, integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
      simp_rw [hcoord_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
    have hvar_obs : Var[fun w : 𝒳 × Bool × ℝ ↦ oracleSummand w.1; P_obs] =
        mcShaneOracleVar P₀ π_b π_e μ₀ L := by
      rw [mcShaneOracleVar_def,
        variance_eq_integral (X := fun w : 𝒳 × Bool × ℝ ↦ oracleSummand w.1)
          (hor_meas.comp measurable_fst).aemeasurable,
        variance_eq_integral (X := fun z : 𝒳 × ℝ ↦
          π_e z.1 * mcShaneLower π_b μ₀ L z.1 * noOverlapInd π_b z.1)
          (hor_meas.comp measurable_fst).aemeasurable]
      have he1 : ∫ w : 𝒳 × Bool × ℝ, oracleSummand w.1 ∂P_obs =
          ∫ z : 𝒳 × ℝ, oracleSummand z.1 ∂P₀ := hobs_int_eq hor_meas
      change ∫ w : 𝒳 × Bool × ℝ,
          (oracleSummand w.1 - ∫ u, oracleSummand u.1 ∂P_obs) ^ 2 ∂P_obs =
        ∫ z : 𝒳 × ℝ, (oracleSummand z.1 - ∫ u, oracleSummand u.1 ∂P₀) ^ 2 ∂P₀
      rw [he1]
      let μ_z : ℝ := ∫ u, oracleSummand u.1 ∂P₀
      have hsq_meas : Measurable (fun x : 𝒳 ↦ (oracleSummand x - μ_z) ^ 2) :=
        (hor_meas.sub measurable_const).pow_const 2
      exact hobs_int_eq hsq_meas
    rw [← hexp_oracle, ← variance_eq_integral (X := ψ₂Oracle)
      hψ₂Oracle_memLp.aestronglyMeasurable.aemeasurable]
    have hψ_fun : ψ₂Oracle = ((m + 1 : ℕ) : ℝ)⁻¹ •
        ∑ i : Fin (m + 1), fun ω : Fin (m + 1) → 𝒳 × Bool × ℝ ↦ oracleSummand (ω i).1 := by
      ext ω; simp [ψ₂Oracle, smul_eq_mul]
    rw [hψ_fun, variance_smul, variance_sum_pi (fun _ ↦ hor_memLp_obs)]
    simp_rw [hvar_obs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  have hhat_sub_pt (ω : Fin (m + 1) → 𝒳 × Bool × ℝ) :
      psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) - ψ₂Oracle ω =
        ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), delta i ω :=
    congrFun hhat_sub_eq ω
  have hcs_sum : ∫ ω, (psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) - ψ₂Oracle ω) ^ 2 ∂P_pi ≤
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), ∫ ω, (delta i ω) ^ 2 ∂P_pi := by
    simp_rw [hhat_sub_pt]
    have hi_lhs : Integrable (fun ω ↦
        (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), delta i ω) ^ 2) P_pi := by
      simpa only [← hhat_sub_pt] using hdiff_memLp.integrable_sq
    have hi_rhs : Integrable (fun ω ↦
        ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), (delta i ω) ^ 2) P_pi :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        (hdelta_memLp i).integrable_sq).const_mul _
    calc ∫ ω, (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), delta i ω) ^ 2 ∂P_pi
        ≤ ∫ ω, ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), (delta i ω) ^ 2 ∂P_pi := by
          refine integral_mono hi_lhs hi_rhs fun ω ↦ ?_
          have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (m + 1))))
            (f := fun i ↦ delta i ω)
          rw [Finset.card_univ, Fintype.card_fin] at hcs
          have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          calc (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), delta i ω) ^ 2
              = ((m + 1 : ℕ) : ℝ)⁻¹ ^ 2 * (∑ i : Fin (m + 1), delta i ω) ^ 2 := by ring
            _ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ ^ 2 * (((m + 1 : ℕ) : ℝ) * ∑ i : Fin (m + 1), delta i ω ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
            _ = ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), delta i ω ^ 2 := by
                field_simp
      _ = ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), ∫ ω, (delta i ω) ^ 2 ∂P_pi := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
            (hdelta_memLp i).integrable_sq]
  have hcone_r₀ : 0 ≤ 1 - α * unitBallVol d * b * r₀ ^ d := by
    have hr₀_bd := (overlapConeLowerBound_iff.mp (hcone y₀ hy₀)) r₀ ⟨hr₀.le, le_rfl⟩
    have hle1 : P_X.real {y | dist y₀ y ≤ r₀ ∧ 0 < π_b y} ≤ 1 := measureReal_le_one
    linarith [hr₀_bd.trans hle1]
  have hsingle (i : Fin (m + 1)) :
      ∫ ω, (delta i ω) ^ 2 ∂P_pi ≤
        2 * ∫ ω, supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂P_pi +
          16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
          (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m :=
    mse_decomp_coord_sq_le hm i hL hπb hπb_Icc hπe_Icc hLip₀ hov hα hb hr₀ hr₀D hdiam hcone
      hM_err hsup_bdd hsup_memLp (fun _ ↦ rfl) (hdelta_memLp i)
  have hcs_bd : ∫ ω, (psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) - ψ₂Oracle ω) ^ 2 ∂P_pi ≤
      2 * ∫ ω, supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂P_pi +
        16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
        (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m := by
    refine hcs_sum.trans ?_
    have hsum_le : ∑ i : Fin (m + 1), ∫ ω, (delta i ω) ^ 2 ∂P_pi ≤
        ∑ _ : Fin (m + 1),
          (2 * ∫ ω, supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂P_pi +
            16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
            (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m) :=
      Finset.sum_le_sum fun i _ ↦ hsingle i
    calc ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), ∫ ω, (delta i ω) ^ 2 ∂P_pi
        ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (m + 1),
            (2 * ∫ ω, supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂P_pi +
              16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
              (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp
  have hM_tail : 2 * M_err ^ 2 * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m ≤
      4 * M_err ^ 2 * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m := by
    have hnn : 0 ≤ M_err ^ 2 * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m :=
      mul_nonneg (sq_nonneg _) (pow_nonneg hcone_r₀ m)
    linarith
  calc ∫ ω, (psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) -
        psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2 ∂P_pi
      ≤ 2 * ∫ ω, (psi2HatLip π_b π_e (μ_hat ω) L (fun k ↦ (ω k).1) - ψ₂Oracle ω) ^ 2 ∂P_pi +
          2 * ∫ ω, (ψ₂Oracle ω - psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2 ∂P_pi :=
        hsplit_int
    _ ≤ 2 * (2 * ∫ ω, supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂P_pi +
            16 * L ^ 2 * (α * unitBallVol d * b * (m : ℝ)) ^ (-(2 : ℝ) / d) +
            (8 * L ^ 2 * D ^ 2 + M_err ^ 2) * (1 - α * unitBallVol d * b * r₀ ^ d) ^ m) +
          2 * (mcShaneOracleVar P₀ π_b π_e μ₀ L / (m + 1 : ℕ)) := by
        gcongr
        exact hvar_part.le
    _ ≤ _ := by
        push_cast
        linarith

/-- Corollary of `mse_decomp_repaired` replacing `n - 1` by `n / 2` in the distance rate for
$n \ge 2$, incurring a $2^{2/d}$ constant factor. -/
theorem mse_decomp_repaired_half_n {d n : ℕ} [NeZero d] (hn : 2 ≤ n)
    {P₀ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P₀]
    {π_b π_e μ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ_hat : (Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {L α b r₀ D M_err : ℝ}
    (hL : 0 ≤ L) (hπb : Measurable π_b) (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hπe : Measurable π_e) (hπe_Icc : ∀ x, π_e x ∈ Set.Icc (0 : ℝ) 1)
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hov : (overlapSet π_b).Nonempty)
    (hα : 0 < α) (hb : 0 < b) (hr₀ : 0 < r₀) (hr₀D : r₀ ≤ D)
    (hdiam : ∀ᵐ z ∂P₀, ∀ᵐ w ∂P₀, dist z.1 w.1 ≤ D)
    (hcone : ∀ x ∈ overlapSet π_b, OverlapConeLowerBound (P₀.map Prod.fst) π_b x α b r₀)
    (hM_err : ∀ᵐ z ∂P₀, π_b z.1 = 0 → |mcShaneLower π_b μ₀ L z.1| ≤ M_err)
    (hsup_bdd : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n ↦ obsLaw π_b P₀),
      BddAbove ((fun x ↦ |μ_hat ω x - μ₀ x|) '' overlapSet π_b))
    (hsup_memLp : MemLp (fun ω ↦ supOverlapErr π_b (μ_hat ω) μ₀) 2
      (Measure.pi fun _ : Fin n ↦ obsLaw π_b P₀))
    (hhat_asm : ∀ j : Fin n, AEStronglyMeasurable
      (fun ω : Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ ↦ μ_hat ω (ω j).1)
      (Measure.pi fun _ : Fin n ↦ obsLaw π_b P₀)) :
    ∫ ω : Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ,
        (psi2HatLip π_b π_e (μ_hat ω) L (fun i ↦ (ω i).1) -
          psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2
        ∂(Measure.pi fun _ ↦ obsLaw π_b P₀) ≤
      4 * (∫ ω : Fin n → EuclideanSpace ℝ (Fin d) × Bool × ℝ,
          supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂(Measure.pi fun _ ↦ obsLaw π_b P₀)) +
        32 * 2 ^ ((2 : ℝ) / d) * L ^ 2 *
          (α * unitBallVol d * b * (n : ℝ)) ^ (-(2 : ℝ) / d) +
        2 * (mcShaneOracleVar P₀ π_b π_e μ₀ L / n) +
        (16 * L ^ 2 * D ^ 2 + 4 * M_err ^ 2) *
          (1 - α * unitBallVol d * b * r₀ ^ d) ^ (n - 1) := by
  have hbase := mse_decomp_repaired hn hL hπb hπb_Icc hπe hπe_Icc hLip₀ hμ₀ hov hα hb hr₀ hr₀D
    hdiam hcone hM_err hsup_bdd hsup_memLp hhat_asm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    have : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  have ha : 0 < α * unitBallVol d * b := mul_pos (mul_pos hα (unitBallVol_pos d)) hb
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < (n - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpow_le : (α * unitBallVol d * b * ((n - 1 : ℕ) : ℝ)) ^ (-(2 : ℝ) / d) ≤
      2 ^ ((2 : ℝ) / d) * (α * unitBallVol d * b * (n : ℝ)) ^ (-(2 : ℝ) / d) := by
    have hmul_le : α * unitBallVol d * b * ((n : ℝ) / 2) ≤
        α * unitBallVol d * b * ((n - 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hhalf ha.le
    have hrpow_le : (α * unitBallVol d * b * ((n - 1 : ℕ) : ℝ)) ^ (-(2 : ℝ) / d) ≤
        (α * unitBallVol d * b * ((n : ℝ) / 2)) ^ (-(2 : ℝ) / d) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hmul_le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le)
    have hsplit : (α * unitBallVol d * b * ((n : ℝ) / 2)) ^ (-(2 : ℝ) / d) =
        2 ^ ((2 : ℝ) / d) * (α * unitBallVol d * b * (n : ℝ)) ^ (-(2 : ℝ) / d) := by
      rw [show α * unitBallVol d * b * ((n : ℝ) / 2) =
          (2 : ℝ)⁻¹ * (α * unitBallVol d * b * (n : ℝ)) by ring,
        Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_neg_one,
        ← Real.rpow_mul (by norm_num)]
      simp [neg_div]
    exact hrpow_le.trans_eq hsplit
  have h32 : 32 * L ^ 2 * (α * unitBallVol d * b * ((n - 1 : ℕ) : ℝ)) ^ (-(2 : ℝ) / d) ≤
      32 * 2 ^ ((2 : ℝ) / d) * L ^ 2 * (α * unitBallVol d * b * (n : ℝ)) ^ (-(2 : ℝ) / d) := by
    have h := mul_le_mul_of_nonneg_left hpow_le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (sq_nonneg L))
    linarith
  linarith

end Theorem3Repaired

/-! ### Joint intended-domain non-vacuity witness -/

section Theorem3NonVacuity

/-- Non-degenerate intended-domain witness inhabiting every hypothesis of `mse_decomp_repaired`
simultaneously on `Unif[0, 1]` ($d = 1, n = 4, L = 1, \mu_0(x) = x_0, \pi_b = \frac{1}{2}
\mathbf{1}_{[0, 1/2]}, \pi_e \equiv 1, \hat{\mu}(x) = x_0 + 1/8$). -/
theorem unifLipRates_nonvacuity :
    let P_X : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (unitCube 1)
    let P₀ : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) := P_X.map (fun x ↦ (x, x 0))
    let π_b : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * halfCubePolicy 1 x
    let π_e : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let μ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let μ_hat : (Fin 4 → EuclideanSpace ℝ (Fin 1) × Bool × ℝ) →
        EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0 + 1 / 8
    let L : ℝ := 1
    let α : ℝ := (unitBallVol 1)⁻¹ * ((2 * √(1 : ℝ)) ^ 1)⁻¹
    let b : ℝ := 1
    let r₀ : ℝ := 1 / 2
    let D : ℝ := 1
    let M_err : ℝ := 2
    IsProbabilityMeasure P₀ ∧ (overlapSet π_b).Nonempty ∧
      LipschitzWith L.toNNReal μ₀ ∧ HasCondMean P₀ μ₀ ∧
      (∀ x ∈ overlapSet π_b, OverlapConeLowerBound (P₀.map Prod.fst) π_b x α b r₀) ∧
      (∀ᵐ z ∂P₀, ∀ᵐ w ∂P₀, dist z.1 w.1 ≤ D) ∧
      (∀ᵐ z ∂P₀, π_b z.1 = 0 → |mcShaneLower π_b μ₀ L z.1| ≤ M_err) ∧
      ∫ ω : Fin 4 → EuclideanSpace ℝ (Fin 1) × Bool × ℝ,
          (psi2HatLip π_b π_e (μ_hat ω) L (fun i ↦ (ω i).1) -
            psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2
          ∂(Measure.pi fun _ ↦ obsLaw π_b P₀) ≤
        4 * (∫ ω : Fin 4 → EuclideanSpace ℝ (Fin 1) × Bool × ℝ,
            supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂(Measure.pi fun _ ↦ obsLaw π_b P₀)) +
          32 * L ^ 2 * (α * unitBallVol 1 * b * ((4 - 1 : ℕ) : ℝ)) ^ (-(2 : ℝ) / 1) +
          2 * (mcShaneOracleVar P₀ π_b π_e μ₀ L / 4) +
          (16 * L ^ 2 * D ^ 2 + 4 * M_err ^ 2) *
            (1 - α * unitBallVol 1 * b * r₀ ^ 1) ^ (4 - 1) := by
  intro P_X P₀ π_b π_e μ₀ μ_hat L α b r₀ D M_err
  have hPX_prob : IsProbabilityMeasure P_X := isProbabilityMeasure_volume_restrict_unitCube 1
  have hμ₀_lip : LipschitzWith L.toNNReal μ₀ := by
    refine LipschitzWith.of_le_add_mul' 1 fun x y ↦ ?_
    have h1 : |x 0 - y 0| ≤ dist x y := by
      rw [PiLp.dist_eq_of_L2, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq (abs_nonneg _)]
    have h2 : μ₀ x - μ₀ y ≤ |x 0 - y 0| := le_abs_self _
    linarith
  have hμ₀_meas : Measurable μ₀ := hμ₀_lip.continuous.measurable
  have hP₀_map : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, x 0)) :=
    measurable_id.prodMk hμ₀_meas
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff hP₀_map.aemeasurable).mpr inferInstance
  have hfst_P₀ : P₀.map Prod.fst = P_X := by
    rw [show P₀ = P_X.map (fun x ↦ (x, x 0)) from rfl,
      Measure.map_map measurable_fst hP₀_map,
      show (Prod.fst ∘ fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, x 0)) = id from rfl,
      Measure.map_id]
  have hπb_meas : Measurable π_b := measurable_const.mul (measurable_halfCubePolicy 1)
  have hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    have hc := halfCubePolicy_mem_Icc 1 x
    dsimp only [π_b]
    exact ⟨mul_nonneg (by norm_num) hc.1, by nlinarith [hc.2]⟩
  have hπe_meas : Measurable π_e := measurable_const
  have hπe_Icc : ∀ x, π_e x ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hov_eq : overlapSet π_b = overlapSet (halfCubePolicy 1) := by
    ext x
    simp only [mem_overlapSet_iff, π_b]
    exact mul_pos_iff_of_pos_left (by norm_num)
  have h0_ov : (0 : EuclideanSpace ℝ (Fin 1)) ∈ overlapSet π_b := by
    rw [mem_overlapSet_iff]
    dsimp only [π_b]
    rw [halfCubePolicy_apply]
    have hcond : (∀ i : Fin 1, (0 : EuclideanSpace ℝ (Fin 1)) i ∈ Set.Icc (0 : ℝ) 1) ∧
        (0 : EuclideanSpace ℝ (Fin 1)) 0 ≤ 1 / 2 :=
      ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by norm_num⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    norm_num
  have hcone : ∀ x ∈ overlapSet π_b, OverlapConeLowerBound (P₀.map Prod.fst) π_b x α b r₀ := by
    intro x hx
    rw [hfst_P₀, overlapConeLowerBound_iff]
    intro r hr
    have h1 := (overlapConeLowerBound_iff.mp
      (unifCube_overlapConeLowerBound 1 (hov_eq ▸ hx))) r hr
    have hα_eq : α * unitBallVol 1 * b * r ^ 1 =
        (unitBallVol 1)⁻¹ * ((2 * √((1 : ℕ) : ℝ)) ^ 1)⁻¹ * unitBallVol 1 * 1 * r ^ 1 := by
      dsimp only [α, b]; norm_num
    rw [hα_eq]
    refine h1.trans_eq ?_
    congr 1; ext y
    exact and_congr_right fun _ ↦
      (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2)).symm
  have hcube_z : ∀ᵐ z ∂P₀, z.1 ∈ unitCube 1 := by
    dsimp only [P₀]
    rw [ae_map_iff hP₀_map.aemeasurable ((measurableSet_unitCube 1).preimage measurable_fst)]
    exact ae_restrict_mem (measurableSet_unitCube 1)
  have hdiam : ∀ᵐ z ∂P₀, ∀ᵐ w ∂P₀, dist z.1 w.1 ≤ D := by
    filter_upwards [hcube_z] with z hz
    filter_upwards [hcube_z] with w hw
    rw [PiLp.dist_eq_of_L2, Fin.sum_univ_one]
    have hz0 := mem_unitCube_iff.mp hz 0
    have hw0 := mem_unitCube_iff.mp hw 0
    rw [Real.sqrt_sq dist_nonneg, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hz0.1, hw0.2], by linarith [hz0.2, hw0.1]⟩
  have hsnd_ae : Prod.snd =ᵐ[P₀] fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ μ₀ z.1 := by
    change ∀ᵐ z : EuclideanSpace ℝ (Fin 1) × ℝ ∂P₀, z.2 = (μ₀ ∘ Prod.fst) z
    dsimp only [P₀]
    rw [ae_map_iff hP₀_map.aemeasurable (measurableSet_eq_fun measurable_snd (hμ₀_meas.comp
      measurable_fst))]
    exact Eventually.of_forall fun _ ↦ rfl
  have hsnd_int : Integrable (Prod.snd : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) P₀ := by
    have hbdd : ∀ᵐ z ∂P₀, |z.2| ≤ (1 : ℝ) := by
      filter_upwards [hcube_z, hsnd_ae] with z hz hze
      rw [hze]
      have hz0 := mem_unitCube_iff.mp hz 0
      exact abs_le.mpr ⟨by linarith [hz0.1], hz0.2⟩
    refine (integrable_const (1 : ℝ)).mono measurable_snd.aestronglyMeasurable ?_
    filter_upwards [hbdd] with z hz
    simpa [Real.norm_eq_abs] using hz
  have hcm₀ : HasCondMean P₀ μ₀ := by
    have hfst_m : Measurable[covarSigma (EuclideanSpace ℝ (Fin 1))]
        (Prod.fst : EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 1)) := by
      rw [covarSigma_def]
      exact comap_measurable Prod.fst
    have hsm : StronglyMeasurable[covarSigma (EuclideanSpace ℝ (Fin 1))]
        (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ μ₀ z.1) :=
      (hμ₀_meas.comp hfst_m).stronglyMeasurable
    have hce : P₀[Prod.snd | covarSigma (EuclideanSpace ℝ (Fin 1))] =ᵐ[P₀] fun z ↦ μ₀ z.1 :=
      (condExp_congr_ae hsnd_ae).trans
        (EventuallyEq.of_eq (condExp_of_stronglyMeasurable covarSigma_le hsm
          (hsnd_int.congr hsnd_ae)))
    exact (hasCondMean_def P₀ μ₀).symm ▸ ⟨hμ₀_meas, hsnd_int, hce⟩
  have hLipOn₀ : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y :=
    fun x _ y _ ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal L zero_le_one] using hμ₀_lip.dist_le_mul x y
  have hM_err : ∀ᵐ z ∂P₀, π_b z.1 = 0 → |mcShaneLower π_b μ₀ L z.1| ≤ M_err := by
    filter_upwards [hcube_z] with z hz _
    have hz0 := mem_unitCube_iff.mp hz 0
    have hdist0 : dist z.1 0 ≤ 1 := by
      rw [PiLp.dist_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq,
        PiLp.zero_apply, sub_zero]
      exact abs_le.mpr ⟨by linarith [hz0.1], hz0.2⟩
    have hmc_lip := lipschitzWith_mcShaneLower ⟨0, h0_ov⟩ zero_le_one hLipOn₀
    have h1 : |mcShaneLower π_b μ₀ L z.1 - mcShaneLower π_b μ₀ L 0| ≤ L * dist z.1 0 := by
      simpa [L, Real.dist_eq] using hmc_lip.dist_le_mul z.1 0
    have h2 : mcShaneLower π_b μ₀ L 0 = 0 := by
      rw [mcShaneLower_eqOn zero_le_one hLipOn₀ h0_ov]; rfl
    have h3 := (abs_sub_abs_le_abs_sub (mcShaneLower π_b μ₀ L z.1)
      (mcShaneLower π_b μ₀ L 0)).trans h1
    rw [h2, abs_zero, sub_zero] at h3
    linarith
  have hsup_bdd : ∀ᵐ ω ∂(Measure.pi fun _ : Fin 4 ↦ obsLaw π_b P₀),
      BddAbove ((fun x ↦ |μ_hat ω x - μ₀ x|) '' overlapSet π_b) :=
    Eventually.of_forall fun _ ↦ ⟨1 / 8, by
      rintro _ ⟨x, _, rfl⟩
      simp [μ_hat, μ₀]⟩
  have hsup_memLp : MemLp (fun ω ↦ supOverlapErr π_b (μ_hat ω) μ₀) 2
      (Measure.pi fun _ : Fin 4 ↦ obsLaw π_b P₀) := by
    have heq : (fun ω : Fin 4 → EuclideanSpace ℝ (Fin 1) × Bool × ℝ ↦
        supOverlapErr π_b (μ_hat ω) μ₀) = fun _ ↦ (1 / 8 : ℝ) := by
      ext ω
      rw [supOverlapErr_def]
      refine le_antisymm (csSup_le ⟨_, ⟨0, h0_ov, rfl⟩⟩ fun _ ⟨x, _, h⟩ ↦ by
        rw [← h]; norm_num [μ_hat, μ₀]) (le_csSup ⟨1 / 8, by
        rintro _ ⟨x, _, h⟩; rw [← h]; norm_num [μ_hat, μ₀]⟩ ⟨0, h0_ov, by norm_num [μ_hat, μ₀]⟩)
    rw [heq]
    have : IsProbabilityMeasure (obsLaw π_b P₀) := isProbabilityMeasure_obsLaw hπb_meas hπb_Icc
    exact memLp_const _
  have hhat_asm : ∀ j : Fin 4, AEStronglyMeasurable
      (fun ω : Fin 4 → EuclideanSpace ℝ (Fin 1) × Bool × ℝ ↦ μ_hat ω (ω j).1)
      (Measure.pi fun _ : Fin 4 ↦ obsLaw π_b P₀) := fun j ↦
    (by fun_prop : Continuous fun ω : Fin 4 → EuclideanSpace ℝ (Fin 1) × Bool × ℝ ↦
      (ω j).1 0 + 1 / 8).aestronglyMeasurable
  have hα_pos : 0 < α := by
    have := unitBallVol_pos 1
    positivity
  have hmse := mse_decomp_repaired (by norm_num : 2 ≤ 4) zero_le_one hπb_meas hπb_Icc hπe_meas
    hπe_Icc hμ₀_lip hcm₀ ⟨0, h0_ov⟩ hα_pos zero_lt_one (by norm_num) (by norm_num)
    hdiam hcone hM_err hsup_bdd hsup_memLp hhat_asm
  have hmse' : ∫ ω : Fin 4 → EuclideanSpace ℝ (Fin 1) × Bool × ℝ,
      (psi2HatLip π_b π_e (μ_hat ω) L (fun i ↦ (ω i).1) -
        psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e) ^ 2
      ∂(Measure.pi fun _ ↦ obsLaw π_b P₀) ≤
    4 * (∫ ω : Fin 4 → EuclideanSpace ℝ (Fin 1) × Bool × ℝ,
        supOverlapErr π_b (μ_hat ω) μ₀ ^ 2 ∂(Measure.pi fun _ ↦ obsLaw π_b P₀)) +
      32 * L ^ 2 * (α * unitBallVol 1 * b * ((4 - 1 : ℕ) : ℝ)) ^ (-(2 : ℝ) / 1) +
      2 * (mcShaneOracleVar P₀ π_b π_e μ₀ L / 4) +
      (16 * L ^ 2 * D ^ 2 + 4 * M_err ^ 2) *
        (1 - α * unitBallVol 1 * b * r₀ ^ 1) ^ (4 - 1) := by
    simpa [L, b] using hmse
  exact ⟨hP₀_prob, ⟨0, h0_ov⟩, hμ₀_lip, hcm₀, hcone, hdiam, hM_err, hmse'⟩

end Theorem3NonVacuity

end

end Papers.arxiv_2305_11812
