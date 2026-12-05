module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.MomentsAndSelfDecomp
public import Papers.arxiv_2305_18634.ShotNoiseConvergence
public import Papers.arxiv_2305_18634.ShotNoisePoisson
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.LevyProcess.PoissonIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.CDF
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Shot Noise Marginal Laws, Lévy Property, and Exponential–Uniform Duality

Characteristic-function evaluation, finite-dimensional marginal laws, the `IsLevyProcessOn`
property on `[0, T]`, and the $\alpha = 1$ product-of-uniforms correspondence for the shot noise
series `shotNoiseSeries` and `prodUniformShotNoiseSeries`.

## Main declarations

- `Papers.«arxiv-2305.18634».charFun_shotNoiseSeries_sub_eq_exp`,
  `Papers.«arxiv-2305.18634».hasLaw_shotNoiseSeries_sub`,
  `Papers.«arxiv-2305.18634».hasLaw_shotNoiseSeries`,
  `Papers.«arxiv-2305.18634».isLevyProcessOn_shotNoiseSeries`: shot noise process law and
  Lévy property.
- `Papers.«arxiv-2305.18634».hasLaw_exp_neg_of_hasLaw_expMeasure`,
  `Papers.«arxiv-2305.18634».hasLaw_neg_log_of_hasLaw_uniformMeasure`,
  `Papers.«arxiv-2305.18634».ae_prodUniformShotNoiseSeries_eq_shotNoiseSeries`,
  `Papers.«arxiv-2305.18634».ae_tendstoUniformlyOn_prodUniformShotNoiseSeries`,
  `Papers.«arxiv-2305.18634».hasLaw_prodUniformShotNoiseSeries`,
  `Papers.«arxiv-2305.18634».isLevyProcessOn_prodUniformShotNoiseSeries`: $\alpha = 1$
  exponential–uniform duality and product-of-uniforms process.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 172–182 (`thrm: series rep gen Vervaat`,
  `eq: shot noise for Levy meas`, `eq: shot noise for Levy meas alpha=1`).
- `GrabchakZhangArXiv.tex` lines 424–453 (Proof of Theorem 2).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-! ### 1. Characteristic function, marginal laws, and Lévy property of `shotNoiseSeries` -/

private lemma isPoissonRandomMeasure_poissonLaw {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] :
    TauCeti.Probability.IsPoissonRandomMeasure ℓ.poissonLaw id ℓ :=
  TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Measure.laplaceFunctional_poissonLaw ℓ hf

private lemma map_eq_poissonLaw {Ω L : Type*} [MeasurableSpace Ω] [MeasurableSpace L]
    {P : Measure Ω} {N : Ω → Measure L} {ℓ : Measure L} [SigmaFinite ℓ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N ℓ) : P.map N = ℓ.poissonLaw := by
  simpa only [Measure.map_id] using (h.identDistrib (isPoissonRandomMeasure_poissonLaw ℓ)).map_eq

/-- Characteristic function of an increment `X t - X s` (`0 ≤ s ≤ t ≤ T`) of `shotNoiseSeries`. -/
theorem charFun_shotNoiseSeries_sub_eq_exp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β T θ s t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (γ z : Vec d)
    {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hν' : IsFiniteBDLM α (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}))
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ν₁ P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hE_VY_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P) :
    let ν' : Measure (Vec d) := ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}
    charFun (P.map fun ω ↦
        shotNoiseSeries α β T θ γ (partialSumSeq E) V Y t ω -
          shotNoiseSeries α β T θ γ (partialSumSeq E) V Y s ω) z =
      Complex.exp (finVarInfDivCgf (bdlmMeasure α (ENNReal.ofReal ((α / β) * (t - s)) • ν'))
        ((t - s) • γ) z) := by
  intro ν'
  have hP := hE_indep.isProbabilityMeasure
  have hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞ :=
    lintegral_log_rpow_lt_top_of_isFiniteBDLM_smul_restrict_pos hθ hν'
  let E' : ℕ → Ω → ℝ≥0 := fun k ω ↦ Real.toNNReal (E k ω)
  let N : Ω → Measure (ℝ≥0 × ℝ × Vec d) :=
    markedArrivalMeasure E' (fun k ω ↦ (V k ω, Y k ω))
  let Λ : Measure (ℝ≥0 × ℝ × Vec d) :=
    TauCeti.nnvolume.prod ((TauCeti.Probability.uniformMeasure 0 1).prod ν₁)
  have hN := isPoissonRandomMeasure_shotNoise hE_meas hE_indep hE_law hV_meas hV_indep hV_law
    hY_meas hY_indep hY_law hVY_indep hE_VY_indep
  let strip : Set (ℝ≥0 × ℝ × Vec d) := {p | p.2.1 ∈ Ioc (s / T) (t / T)}
  have hstrip_meas : MeasurableSet strip :=
    measurableSet_Ioc.preimage (measurable_fst.comp measurable_snd)
  let C_R : ℕ → Set (ℝ≥0 × ℝ × Vec d) := fun R ↦ {p | p.1 ≤ (R : ℝ≥0) ∧ p ∈ strip}
  have hCR_meas : ∀ R, MeasurableSet (C_R R) := fun R ↦
    (measurableSet_le measurable_fst measurable_const).inter hstrip_meas
  let Φ : (ℝ≥0 × ℝ × Vec d) → Vec d :=
    fun p ↦ Real.exp (-((β * (p.1 : ℝ) / (T * θ)) ^ α⁻¹)) • p.2.2
  have hΦ_meas : Measurable Φ :=
    ((((measurable_coe_nnreal_real.comp measurable_fst).const_mul β).div_const (T * θ)).pow_const
      α⁻¹).neg.exp.smul (measurable_snd.comp measurable_snd)
  let f_z : (ℝ≥0 × ℝ × Vec d) → ℝ := fun p ↦ ⟪z, Φ p⟫
  have hf_z_meas : Measurable f_z := (continuous_const.inner continuous_id).measurable.comp hΦ_meas
  let X := shotNoiseSeries α β T θ γ (partialSumSeq E) V Y
  have hX_meas : ∀ u, Measurable (X u) := fun u ↦
    measurable_shotNoiseSeries α β T θ γ (measurable_partialSumSeq hE_meas) hV_meas hY_meas u
  let Z : Ω → Vec d := fun ω ↦ X t ω - X s ω
  have hZ_meas : Measurable Z := (hX_meas t).sub (hX_meas s)
  let Z_R : ℕ → Ω → Vec d := fun R ω ↦ (t - s) • γ + ∑' m : ℕ,
    if TauCeti.Probability.arrival E' (m + 1) ω ≤ (R : ℝ≥0) then
      shotNoiseTerm α β T θ (partialSumSeq E) V Y t m ω -
        shotNoiseTerm α β T θ (partialSumSeq E) V Y s m ω
    else 0
  have hZR_meas : ∀ R, Measurable (Z_R R) := fun R ↦ by
    refine measurable_const.add (Measurable.tsum fun m ↦ ?_)
    have hm1 : Measurable (shotNoiseTerm α β T θ (partialSumSeq E) V Y t m) :=
      measurable_shotNoiseTerm α β T θ (measurable_partialSumSeq hE_meas) hV_meas hY_meas t m
    have hm2 : Measurable (shotNoiseTerm α β T θ (partialSumSeq E) V Y s m) :=
      measurable_shotNoiseTerm α β T θ (measurable_partialSumSeq hE_meas) hV_meas hY_meas s m
    have hE'_meas : ∀ k, Measurable (E' k) := fun k ↦ measurable_real_toNNReal.comp (hE_meas k)
    exact Measurable.ite
      ((TauCeti.Probability.measurable_arrival hE'_meas (m + 1)) measurableSet_Iic)
      (hm1.sub hm2) measurable_const
  have hchar_R : ∀ R : ℕ,
      ∫ ω, Complex.exp ((⟪Z_R R ω, z⟫ : ℂ) * Complex.I) ∂P =
        Complex.exp (((⟪(t - s) • γ, z⟫ : ℂ) * Complex.I) +
          ∫ p in C_R R, (Complex.exp ((⟪z, Φ p⟫ : ℂ) * Complex.I) - 1) ∂Λ) := by
    intro R
    have hΛ_R : Λ (C_R R) < ∞ := by
      have hsub : C_R R ⊆ (Iic (R : ℝ≥0)) ×ˢ (Set.univ : Set (ℝ × Vec d)) := fun _ hp ↦ ⟨hp.1, ⟨⟩⟩
      calc Λ (C_R R) ≤ Λ ((Iic (R : ℝ≥0)) ×ˢ (Set.univ : Set (ℝ × Vec d))) := measure_mono hsub
        _ = TauCeti.nnvolume (Iic (R : ℝ≥0)) *
              ((TauCeti.Probability.uniformMeasure 0 1).prod ν₁) Set.univ := Measure.prod_prod _ _
        _ = ((R : ℝ≥0) : ℝ≥0∞) * 1 := by rw [TauCeti.nnvolume_Iic, measure_univ]
        _ < ∞ := by simp
    let ℓ_R : Measure (ℝ≥0 × ℝ × Vec d) := Λ.restrict (C_R R)
    have _ : IsFiniteMeasure ℓ_R := ⟨by simpa [ℓ_R] using hΛ_R⟩
    have hN_R : TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ (N ω).restrict (C_R R)) ℓ_R :=
      hN.restrict (hCR_meas R)
    have hmap_R : P.map (fun ω ↦ (N ω).restrict (C_R R)) = ℓ_R.poissonLaw :=
      map_eq_poissonLaw hN_R
    have hf_R : IsPoissonIntegrable f_z ℓ_R := isPoissonIntegrable_of_isFiniteMeasure hf_z_meas
    have hpois := integral_exp_I_mul_poissonIntegral ℓ_R hf_R 1
    simp only [Complex.ofReal_one, mul_one] at hpois
    let b_R : ℝ := ∫ p, ({y | |f_z y| ≤ 1}.indicator f_z) p ∂ℓ_R
    let c_R : ℂ := Complex.exp (Complex.I * (b_R : ℂ) + ((⟪(t - s) • γ, z⟫ : ℂ) * Complex.I))
    have hLHS_mul : c_R * ∫ μ, Complex.exp (Complex.I *
          (poissonIntegral ℓ_R f_z μ : ℂ)) ∂ℓ_R.poissonLaw =
        ∫ ω, Complex.exp ((⟪Z_R R ω, z⟫ : ℂ) * Complex.I) ∂P := by
      have hmeas_int : Measurable fun μ : Measure (ℝ≥0 × ℝ × Vec d) ↦
          Complex.exp (Complex.I * (poissonIntegral ℓ_R f_z μ : ℂ)) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (measurable_poissonIntegral ℓ_R f_z)))
      rw [← hmap_R, integral_map hN_R.measurable.aemeasurable hmeas_int.aestronglyMeasurable,
        ← integral_const_mul]
      refine integral_congr_ae ?_
      have hae_pi : ∀ᵐ ω ∂P, poissonIntegral ℓ_R f_z ((N ω).restrict (C_R R)) =
          (∫ p, f_z p ∂((N ω).restrict (C_R R))) - b_R :=
        ae_of_ae_map hN_R.measurable.aemeasurable
          (hmap_R ▸ poissonIntegral_ae_eq_of_isFiniteMeasure ℓ_R hf_R)
      filter_upwards [ae_shotNoise_good hα hβ hT hθ hfin hE_meas hE_indep hE_law hV_law hY_law,
        hae_pi] with ω ⟨hE_pos, hV_mem, harr, _⟩ hpi
      have hV_pos : ∀ k, 0 < V k ω := fun k ↦ (hV_mem k).1
      obtain ⟨M, hM_gt, hM⟩ :=
        markedRenewal_restrict_eq_finsetSum harr (hCR_meas R) (fun _ hp ↦ hp.1)
      let q := fun m : ℕ ↦ (TauCeti.Probability.arrival E' (m + 1) ω, (V m ω, Y m ω))
      have hint_dir : ∀ m ∈ Finset.range M,
          Integrable f_z ((Measure.dirac (q m)).restrict (C_R R)) :=
        fun m _ ↦ by
          rw [restrict_dirac' (hCR_meas R)]
          by_cases hm : q m ∈ C_R R <;> simp [hm, integrable_dirac]
      have hsum_int : ∫ p, f_z p ∂((N ω).restrict (C_R R)) =
          ∑ m ∈ Finset.range M, if q m ∈ C_R R then f_z (q m) else 0 := by
        have hN_eq : (N ω).restrict (C_R R) =
            ∑ m ∈ Finset.range M, (Measure.dirac (q m)).restrict (C_R R) := hM
        rw [hN_eq, integral_finsetSum_measure hint_dir]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [restrict_dirac' (hCR_meas R)]
        by_cases hm : q m ∈ C_R R <;> simp [hm, integral_dirac]
      have hZR_eq : Z_R R ω = (t - s) • γ + ∑ m ∈ Finset.range M,
          if q m ∈ C_R R then Φ (q m) else 0 := by
        dsimp only [Z_R]
        congr 1
        rw [tsum_eq_sum (s := Finset.range M)]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [shotNoiseTerm_sub_eq_Ioc hT hE_pos hV_pos hst m]
          have h1 : (TauCeti.Probability.arrival (fun k ω' ↦ Real.toNNReal (E k ω')) (m + 1) ω :
              ℝ≥0) = TauCeti.Probability.arrival E' (m + 1) ω := rfl
          have h2 : Real.exp (-((β * (TauCeti.Probability.arrival E' (m + 1) ω : ℝ) / (T * θ)) ^
              α⁻¹)) • Y m ω = Φ (q m) := rfl
          simp only [h1, h2]
          by_cases hR : TauCeti.Probability.arrival E' (m + 1) ω ≤ (R : ℝ≥0) <;>
            by_cases hB : V m ω ∈ Ioc (s / T) (t / T) <;>
            simp only [C_R, strip, q, mem_ofPred_eq, hR, hB, and_true, and_false, ↓reduceIte]
        · intro m hm
          have hgt := hM_gt m (not_lt.mp (Finset.mem_range.not.mp hm))
          simp [E', hgt.not_ge]
      have hinner_eq :
          ⟪Z_R R ω, z⟫ = ⟪(t - s) • γ, z⟫ + ∫ p, f_z p ∂((N ω).restrict (C_R R)) := by
        rw [hZR_eq, inner_add_left, hsum_int, sum_inner]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with hm
        · exact real_inner_comm _ _
        · simp
      dsimp only [c_R]
      rw [← Complex.exp_add, hpi, hinner_eq]
      congr 1
      push_cast
      ring
    have hRHS_mul : c_R * Complex.exp (∫ p, (Complex.exp (Complex.I * (f_z p : ℂ)) - 1 -
          Complex.I * (({y | |f_z y| ≤ 1}.indicator f_z p : ℝ) : ℂ)) ∂ℓ_R) =
        Complex.exp (((⟪(t - s) • γ, z⟫ : ℂ) * Complex.I) +
          ∫ p in C_R R, (Complex.exp ((⟪z, Φ p⟫ : ℂ) * Complex.I) - 1) ∂Λ) := by
      let g₁ : (ℝ≥0 × ℝ × Vec d) → ℂ := fun p ↦ Complex.exp ((⟪z, Φ p⟫ : ℂ) * Complex.I) - 1
      let g₂ : (ℝ≥0 × ℝ × Vec d) → ℂ :=
        fun p ↦ Complex.I * (({y | |f_z y| ≤ 1}.indicator f_z p : ℝ) : ℂ)
      have hg₁_int : Integrable g₁ ℓ_R := by
        refine Integrable.of_bound
          ((Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp hf_z_meas).mul
              measurable_const)).sub measurable_const).aestronglyMeasurable
          2 (Eventually.of_forall fun p ↦ (norm_sub_le _ _).trans (by
            rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
      have hg₂_int : Integrable g₂ ℓ_R := by
        have hm_ind : Measurable ({y | |f_z y| ≤ 1}.indicator f_z) :=
          hf_z_meas.indicator (measurableSet_le (continuous_abs.measurable.comp hf_z_meas)
            measurable_const)
        have hg₂_meas : Measurable g₂ :=
          measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm_ind)
        refine Integrable.of_bound hg₂_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        by_cases hp : |f_z p| ≤ 1 <;> simp [hp]
      have hg₂_val : ∫ p, g₂ p ∂ℓ_R = Complex.I * (b_R : ℂ) := by
        simp only [g₂, integral_const_mul, integral_complex_ofReal, b_R]
      have hrew : (fun p ↦ Complex.exp (Complex.I * (f_z p : ℂ)) - 1 -
          Complex.I * (({y | |f_z y| ≤ 1}.indicator f_z p : ℝ) : ℂ)) =
          fun p ↦ g₁ p - g₂ p := funext fun p ↦ by
        simp only [g₁, g₂, f_z, mul_comm Complex.I]
      rw [hrew, integral_sub hg₁_int hg₂_int, hg₂_val]
      dsimp only [c_R]
      rw [← Complex.exp_add]
      congr 1
      simp only [g₁, ℓ_R]
      ring
    rw [← hLHS_mul, hpois, hRHS_mul]
  have hLHS_tend : Tendsto (fun R : ℕ ↦ ∫ ω, Complex.exp ((⟪Z_R R ω, z⟫ : ℂ) * Complex.I) ∂P)
      atTop (𝓝 (charFun (P.map Z) z)) := by
    have hcont : Continuous (fun x : Vec d ↦ Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)
    have heq : charFun (P.map Z) z = ∫ ω, Complex.exp ((⟪Z ω, z⟫ : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply, integral_map hZ_meas.aemeasurable hcont.aestronglyMeasurable]
    rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun R ↦ (hcont.measurable.comp (hZR_meas R)).aestronglyMeasurable) (integrable_const 1)
      (fun R ↦ Eventually.of_forall fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [ae_shotNoise_good hα hβ hT hθ hfin hE_meas hE_indep hE_law hV_law hY_law]
      with ω ⟨_, _, _, hsum⟩
    refine hcont.continuousAt.tendsto.comp ?_
    have hZ_eq : Z ω = (t - s) • γ + ∑' m : ℕ,
        (shotNoiseTerm α β T θ (partialSumSeq E) V Y t m ω -
          shotNoiseTerm α β T θ (partialSumSeq E) V Y s m ω) := by
      dsimp only [Z, X]
      simp only [shotNoiseSeries_def]
      rw [sub_smul, (summable_shotNoiseTerm hsum t).tsum_sub (summable_shotNoiseTerm hsum s)]
      abel
    rw [hZ_eq]
    exact tendsto_const_nhds.add (tendsto_truncated_sub_series hsum s t)
  obtain ⟨hint_strip, hcgf_eq⟩ :=
    integrableOn_and_integral_strip_eq hα hβ hT hθ hs hst ht γ z hν'
  have hRHS_tend : Tendsto (fun R : ℕ ↦ Complex.exp (((⟪(t - s) • γ, z⟫ : ℂ) * Complex.I) +
        ∫ p in C_R R, (Complex.exp ((⟪z, Φ p⟫ : ℂ) * Complex.I) - 1) ∂Λ))
      atTop (𝓝 (Complex.exp (finVarInfDivCgf (bdlmMeasure α (ENNReal.ofReal ((α / β) * (t - s)) •
        ν')) ((t - s) • γ) z))) := by
    rw [← hcgf_eq]
    refine Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.add ?_)
    let h₁ : (ℝ≥0 × ℝ × Vec d) → ℂ := fun p ↦ Complex.exp ((⟪z, Φ p⟫ : ℂ) * Complex.I) - 1
    have h₁_meas : Measurable h₁ :=
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp hf_z_meas).mul measurable_const)).sub
        measurable_const
    simp_rw [← integral_indicator (hCR_meas _)]
    rw [← integral_indicator hstrip_meas]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖strip.indicator h₁ p‖)
      (fun R ↦ (h₁_meas.indicator (hCR_meas R)).aestronglyMeasurable)
      (hint_strip.integrable_indicator hstrip_meas).norm
      (fun R ↦ Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ C_R R
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp.2]
        · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _)
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ strip
    · rw [Set.indicator_of_mem hp]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨R₀, hR₀⟩ := exists_nat_ge (p.1 : ℝ)
      filter_upwards [eventually_ge_atTop R₀] with R hR
      have hpR : p ∈ C_R R := ⟨by
        rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
        exact hR₀.trans (Nat.cast_le.mpr hR), hp⟩
      rw [Set.indicator_of_mem hpR]
    · rw [Set.indicator_of_notMem hp]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun R ↦ ?_)
      have hnot : p ∉ C_R R := fun hpR ↦ hp (mem_ofPred_eq.mp hpR).2
      dsimp only
      rw [Set.indicator_of_notMem hnot]
  exact tendsto_nhds_unique hLHS_tend (hRHS_tend.congr fun R ↦ (hchar_R R).symm)

/-- Increment distribution of `shotNoiseSeries` on `[0, T]`:
$X_t - X_s \sim L^*_\alpha((\alpha / \beta)(t - s)\nu', (t - s)\gamma)$ for `0 ≤ s ≤ t ≤ T`. -/
theorem hasLaw_shotNoiseSeries_sub {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β T θ s t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (γ : Vec d)
    {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hν' : IsFiniteBDLM α (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}))
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ν₁ P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hE_VY_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P) :
    let ν' : Measure (Vec d) := ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}
    HasLaw (fun ω ↦ shotNoiseSeries α β T θ γ (partialSumSeq E) V Y t ω -
        shotNoiseSeries α β T θ γ (partialSumSeq E) V Y s ω)
      (alphaStarLaw α (ENNReal.ofReal ((α / β) * (t - s)) • ν')
        (hasFiniteVarLevyMeasure_bdlmMeasure hα (isFiniteBDLM_smul hν')) ((t - s) • γ)) P := by
  intro ν'
  have hP := hE_indep.isProbabilityMeasure
  have hm : Measurable fun ω ↦ shotNoiseSeries α β T θ γ (partialSumSeq E) V Y t ω -
      shotNoiseSeries α β T θ γ (partialSumSeq E) V Y s ω :=
    (measurable_shotNoiseSeries α β T θ γ (measurable_partialSumSeq hE_meas) hV_meas hY_meas t).sub
      (measurable_shotNoiseSeries α β T θ γ (measurable_partialSumSeq hE_meas) hV_meas hY_meas s)
  refine ⟨hm.aemeasurable, ?_⟩
  have _ : IsFiniteMeasure (P.map fun ω ↦ shotNoiseSeries α β T θ γ (partialSumSeq E) V Y t ω -
      shotNoiseSeries α β T θ γ (partialSumSeq E) V Y s ω) :=
    Measure.isFiniteMeasure_map _ _
  rw [alphaStarLaw_def]
  exact finVarInfDivDist_eq_of_charFun
    (hasFiniteVarLevyMeasure_bdlmMeasure hα (isFiniteBDLM_smul hν')) fun z ↦
      charFun_shotNoiseSeries_sub_eq_exp hα hβ hT hθ hs hst ht γ z hν' hE_meas hE_indep hE_law
        hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep hE_VY_indep

/-- Marginal distribution of `shotNoiseSeries` at `t ∈ [0, T]`:
$X_t \sim L^*_\alpha((\alpha / \beta) t \nu', t \gamma)$. -/
theorem hasLaw_shotNoiseSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β T θ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (γ : Vec d)
    {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hν' : IsFiniteBDLM α (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}))
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ν₁ P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hE_VY_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P) :
    let ν' : Measure (Vec d) := ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}
    HasLaw (shotNoiseSeries α β T θ γ (partialSumSeq E) V Y t)
      (alphaStarLaw α (ENNReal.ofReal ((α / β) * t) • ν')
        (hasFiniteVarLevyMeasure_bdlmMeasure hα (isFiniteBDLM_smul hν')) (t • γ)) P := by
  have hP := hE_indep.isProbabilityMeasure
  have hsub := hasLaw_shotNoiseSeries_sub hα hβ hT hθ le_rfl ht0 htT γ hν' hE_meas hE_indep hE_law
    hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep hE_VY_indep
  simp only [sub_zero] at hsub
  have hae : shotNoiseSeries α β T θ γ (partialSumSeq E) V Y t =ᵐ[P] fun ω ↦
      shotNoiseSeries α β T θ γ (partialSumSeq E) V Y t ω -
        shotNoiseSeries α β T θ γ (partialSumSeq E) V Y 0 ω := by
    filter_upwards [ae_shotNoiseSeries_zero γ (partialSumSeq E) hV_law] with ω h0
    rw [h0, sub_zero]
  exact hsub.congr hae

/-- `shotNoiseSeries` is a càdlàg Lévy process on `[0, T]` (`IsLevyProcessOn`). -/
theorem isLevyProcessOn_shotNoiseSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β T θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ) (γ : Vec d)
    {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hν' : IsFiniteBDLM α (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}))
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ν₁ P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hE_VY_indep : IndepFun (fun ω i ↦ E i ω) (fun ω i ↦ (V i ω, Y i ω)) P) :
    IsLevyProcessOn P T (shotNoiseSeries α β T θ γ (partialSumSeq E) V Y) := by
  have hP := hE_indep.isProbabilityMeasure
  have hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞ :=
    lintegral_log_rpow_lt_top_of_isFiniteBDLM_smul_restrict_pos hθ hν'
  have hcadlag := ae_cadlagOn_shotNoiseSeries (V := V) hα hβ hT hθ γ hfin hE_meas hE_indep
    hE_law hY_law
  rw [isLevyProcessOn_iff]
  refine ⟨hP, fun t _ ↦ measurable_shotNoiseSeries α β T θ γ (measurable_partialSumSeq hE_meas)
      hV_meas hY_meas t,
    ae_shotNoiseSeries_zero γ (partialSumSeq E) hV_law,
    fun n t hmono _ ↦ iIndepFun_shotNoiseSeries_sub hα hβ hT hθ γ hfin hE_meas hE_indep hE_law
      hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep hE_VY_indep hmono,
    ?_, fun t _ ε hε ↦ tendsto_measure_norm_sub_shotNoiseSeries hα hβ hT hθ γ hfin hE_meas hE_indep
      hE_law hV_meas hV_law hY_meas hY_law t hε,
    hcadlag.1, hcadlag.2⟩
  intro s t hs hst htT
  have hsub := hasLaw_shotNoiseSeries_sub hα hβ hT hθ hs hst htT γ hν' hE_meas hE_indep hE_law
    hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep hE_VY_indep
  have hm := hasLaw_shotNoiseSeries hα hβ hT hθ (sub_nonneg.mpr hst) (by linarith) γ hν'
    hE_meas hE_indep hE_law hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep hE_VY_indep
  rw [hsub.map_eq, hm.map_eq]

/-! ### 2. Exponential–uniform duality and $\alpha = 1$ product-of-uniforms series -/

/-- If $E \sim \mathrm{Exp}(1)$, then $e^{-E} \sim U(0, 1)$. -/
theorem hasLaw_exp_neg_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → ℝ} (hE : HasLaw E (expMeasure 1) P) :
    HasLaw (fun ω ↦ Real.exp (-E ω)) (TauCeti.Probability.uniformMeasure 0 1) P := by
  have _ : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  let f : ℝ → ℝ := fun y ↦ Real.exp (-y)
  have hf_meas : Measurable f := Real.measurable_exp.comp measurable_neg
  have _ : IsProbabilityMeasure ((expMeasure 1).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  have hmap : (expMeasure 1).map f = TauCeti.Probability.uniformMeasure 0 1 := by
    refine Measure.eq_of_cdf _ _ ?_
    ext x
    rw [cdf_eq_real, Measure.real_def, Measure.map_apply hf_meas measurableSet_Iic,
      ← Measure.real_def, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    by_cases hx0 : x ≤ 0
    · simp only [hx0, ↓reduceIte]
      have hpre : f ⁻¹' Iic x = ∅ := by
        ext y; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le, f]
        exact hx0.trans_lt (Real.exp_pos _)
      rw [hpre, measureReal_empty]
    · push Not at hx0
      by_cases hx1 : 1 ≤ x
      · simp only [hx0.not_ge, ↓reduceIte, hx1]
        have hsub : Ioi (0 : ℝ) ⊆ f ⁻¹' Iic x := fun y hy ↦
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)).le.trans hx1
        have hIoi : (expMeasure 1).real (Ioi 0) = 1 := by
          rw [TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one 0]
          simp
        have hle : (expMeasure 1).real (Ioi 0) ≤ (expMeasure 1).real (f ⁻¹' Iic x) :=
          measureReal_mono hsub (measure_ne_top _ _)
        rw [hIoi] at hle
        exact le_antisymm measureReal_le_one hle
      · push Not at hx1
        simp only [hx0.not_ge, ↓reduceIte, hx1.not_ge, sub_zero, div_one]
        have hpre : f ⁻¹' Iic x = Ici (-Real.log x) := by
          ext y; simp only [mem_preimage, mem_Iic, mem_Ici, f]
          rw [← Real.le_log_iff_exp_le hx0, neg_le]
        have hsing : (expMeasure 1).real {-Real.log x} = 0 := by
          simp [Measure.real_def, measure_singleton]
        have hunion : {-Real.log x} ∪ Ioi (-Real.log x) = Ici (-Real.log x) := by
          ext y; simp [le_iff_lt_or_eq, eq_comm]
        have hdisj : Disjoint {-Real.log x} (Ioi (-Real.log x)) :=
          disjoint_singleton_left.mpr (by simp)
        rw [hpre, ← hunion,
          measureReal_union hdisj measurableSet_Ioi (measure_ne_top _ _) (measure_ne_top _ _),
          hsing, zero_add,
          TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one (-Real.log x)]
        have hpos : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1.le)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), one_mul, neg_neg, Real.exp_log hx0]
  exact hmap ▸ (hasLaw_map hf_meas.aemeasurable).fun_comp hE

/-- If $U \sim U(0, 1)$, then $-\log U \sim \mathrm{Exp}(1)$. -/
theorem hasLaw_neg_log_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ -Real.log (U ω)) (expMeasure 1) P := by
  have _ : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  let g : ℝ → ℝ := fun u ↦ -Real.log u
  have hg_meas : Measurable g := Real.measurable_log.neg
  have _ : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
  have hmap : (TauCeti.Probability.uniformMeasure 0 1).map g = expMeasure 1 := by
    refine Measure.eq_of_cdf _ _ ?_
    ext x
    rw [cdf_eq_real, Measure.real_def, Measure.map_apply hg_meas measurableSet_Iic,
      ← Measure.real_def, cdf_expMeasure_eq zero_lt_one]
    by_cases hx : 0 ≤ x
    · simp only [hx, ↓reduceIte, one_mul]
      have hae : (g ⁻¹' Iic x : Set ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
          Ici (Real.exp (-x)) := by
        filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)]
          with u hu
        simp only [mem_preimage, mem_Iic, mem_Ici, g]
        rw [neg_le, Real.le_log_iff_exp_le hu.1]
      rw [measureReal_congr hae, measureReal_def,
        TauCeti.Probability.uniformMeasure_Ici zero_lt_one (Real.exp_pos _).le,
        sub_zero, div_one, ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr hx)))]
    · push Not at hx
      simp only [hx.not_ge, ↓reduceIte]
      have hae : (g ⁻¹' Iic x : Set ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
          (∅ : Set ℝ) := by
        filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)]
          with u hu
        have hnn : 0 ≤ g u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)
        exact ⟨fun h ↦ absurd (hnn.trans h) hx.not_ge, False.elim⟩
      rw [measureReal_congr hae, measureReal_empty]
  exact hmap ▸ (hasLaw_map hg_meas.aemeasurable).fun_comp hU

/-- Almost surely, `prodUniformShotNoiseSeries` agrees with `shotNoiseSeries` for `α = 1, β = 1`
and `E_k = -log(U_k)`. -/
theorem ae_prodUniformShotNoiseSeries_eq_shotNoiseSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (T θ : ℝ) (hT : 0 < T) (hθ : 0 < θ) (γ : Vec d) {U V : ℕ → Ω → ℝ}
    (Y : ℕ → Ω → Vec d) (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, prodUniformShotNoiseSeries T θ γ U V Y t ω =
      shotNoiseSeries 1 1 T θ γ (partialSumSeq (fun k ω' ↦ -Real.log (U k ω'))) V Y t ω := by
  have hU_mem : ∀ᵐ ω ∂P, ∀ k : ℕ, U k ω ∈ Ioc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    exact (hU_law k).ae_iff measurableSet_Ioc.mem |>.mpr
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  filter_upwards [hU_mem] with ω hω t
  rw [prodUniformShotNoiseSeries_def, shotNoiseSeries_def]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [shotNoiseTerm_def]
  split_ifs with hv
  · congr 1
    have hpos : ∀ k, 0 < U k ω := fun k ↦ (hω k).1
    have hle1 : ∀ k, U k ω ≤ 1 := fun k ↦ (hω k).2
    have hnn_sum : 0 ≤ partialSumSeq (fun k ω' ↦ -Real.log (U k ω')) i ω := by
      rw [partialSumSeq_def]
      exact Finset.sum_nonneg fun k _ ↦ neg_nonneg.mpr (Real.log_nonpos (hpos k).le (hle1 k))
    have hprod_pos : 0 < ∏ k ∈ Finset.range (i + 1), U k ω :=
      Finset.prod_pos fun k _ ↦ hpos k
    have hprod_max : ∏ k ∈ Finset.range (i + 1), max 0 (U k ω) =
        ∏ k ∈ Finset.range (i + 1), U k ω :=
      Finset.prod_congr rfl fun k _ ↦ max_eq_right (hpos k).le
    have hlog_prod : partialSumSeq (fun k ω' ↦ -Real.log (U k ω')) i ω =
        -Real.log (∏ k ∈ Finset.range (i + 1), U k ω) := by
      rw [partialSumSeq_def, Finset.sum_neg_distrib,
        Real.log_prod fun k _ ↦ (hpos k).ne']
    rw [hprod_max, max_eq_right hnn_sum, hlog_prod, one_mul, inv_one, Real.rpow_one,
      Real.rpow_def_of_pos hprod_pos]
    congr 1
    have hTT : T * θ ≠ 0 := (mul_pos hT hθ).ne'
    ring
  · rfl

private lemma neg_log_exp_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hU_meas : ∀ k, Measurable (U k)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P) :
    (∀ k, Measurable (fun ω ↦ -Real.log (U k ω))) ∧
      iIndepFun (fun k ω ↦ -Real.log (U k ω)) P ∧
      (∀ k, HasLaw (fun ω ↦ -Real.log (U k ω)) (expMeasure 1) P) :=
  ⟨fun k ↦ (Real.measurable_log.comp (hU_meas k)).neg,
    hU_indep.comp (fun _ u ↦ -Real.log u) fun _ ↦ Real.measurable_log.neg,
    fun k ↦ hasLaw_neg_log_of_hasLaw_uniformMeasure (hU_law k)⟩

private lemma neg_log_indepFun_prod {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {U : ℕ → Ω → ℝ} {Z : Ω → ℕ → β}
    (hUZ : IndepFun (fun ω i ↦ U i ω) Z P) :
    IndepFun (fun ω i ↦ -Real.log (U i ω)) Z P :=
  hUZ.comp (measurable_pi_iff.mpr fun _ ↦ Real.measurable_log.neg.comp (measurable_pi_apply _))
    measurable_id

/-- Almost-sure uniform convergence of `prodUniformShotNoiseSeries` on `[0, T]`. -/
theorem ae_tendstoUniformlyOn_prodUniformShotNoiseSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) (γ : Vec d) {ν₁ : Measure (Vec d)}
    (hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal (Real.log ‖y‖) ∂ν₁) < ∞)
    {U V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hU_meas : ∀ k, Measurable (U k)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_law : ∀ i, HasLaw (Y i) ν₁ P) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun N t ↦ t • γ + ∑ i ∈ Finset.range N,
        if V i ω ∈ Icc (0 : ℝ) (t / T) then
          ((∏ k ∈ Finset.range (i + 1), max 0 (U k ω)) ^ (T * θ)⁻¹) • Y i ω
        else 0)
      (fun t ↦ prodUniformShotNoiseSeries T θ γ U V Y t ω)
      atTop (Icc 0 T) := by
  let E : ℕ → Ω → ℝ := fun k ω ↦ -Real.log (U k ω)
  obtain ⟨hE_meas, hE_indep, hE_law⟩ := neg_log_exp_seq hU_meas hU_indep hU_law
  have hfin1 : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ (1 : ℝ)) ∂ν₁) <
      ∞ := by simpa only [Real.rpow_one] using hfin
  have hU_mem : ∀ᵐ ω ∂P, ∀ k : ℕ, U k ω ∈ Ioc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    exact (hU_law k).ae_iff measurableSet_Ioc.mem |>.mpr
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  filter_upwards [ae_tendstoUniformlyOn_shotNoiseSeries (V := V) zero_lt_one zero_lt_one hT hθ γ
      hfin1 hE_meas hE_indep hE_law hY_law,
    ae_prodUniformShotNoiseSeries_eq_shotNoiseSeries T θ hT hθ γ Y hU_law, hU_mem]
    with ω hconv hpeq hω
  refine (hconv.congr_right fun t _ ↦ (hpeq t).symm).congr (Eventually.of_forall fun N t _ ↦ ?_)
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shotNoiseTerm_def]
  split_ifs with hv
  · congr 1
    have hpos : ∀ k, 0 < U k ω := fun k ↦ (hω k).1
    have hle1 : ∀ k, U k ω ≤ 1 := fun k ↦ (hω k).2
    have hnn_sum : 0 ≤ partialSumSeq E i ω := by
      rw [partialSumSeq_def]
      exact Finset.sum_nonneg fun k _ ↦ neg_nonneg.mpr (Real.log_nonpos (hpos k).le (hle1 k))
    have hprod_pos : 0 < ∏ k ∈ Finset.range (i + 1), U k ω :=
      Finset.prod_pos fun k _ ↦ hpos k
    have hprod_max : ∏ k ∈ Finset.range (i + 1), max 0 (U k ω) =
        ∏ k ∈ Finset.range (i + 1), U k ω :=
      Finset.prod_congr rfl fun k _ ↦ max_eq_right (hpos k).le
    have hlog_prod : partialSumSeq E i ω = -Real.log (∏ k ∈ Finset.range (i + 1), U k ω) := by
      rw [partialSumSeq_def, Finset.sum_neg_distrib,
        Real.log_prod fun k _ ↦ (hpos k).ne']
    rw [hprod_max, max_eq_right hnn_sum, hlog_prod, one_mul, inv_one, Real.rpow_one,
      Real.rpow_def_of_pos hprod_pos]
    congr 1; ring
  · rfl

/-- Marginal law of `prodUniformShotNoiseSeries` at `t ∈ [0, T]`:
$X_t \sim L^*_1(t\nu', t\gamma)$. -/
theorem hasLaw_prodUniformShotNoiseSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T θ t : ℝ} (hT : 0 < T) (hθ : 0 < θ) (ht0 : 0 ≤ t) (htT : t ≤ T) (γ : Vec d)
    {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hν' : IsFiniteBDLM 1 (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}))
    {U V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hU_meas : ∀ k, Measurable (U k)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ν₁ P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hU_VY_indep : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ (V i ω, Y i ω)) P) :
    let ν' : Measure (Vec d) := ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}
    HasLaw (prodUniformShotNoiseSeries T θ γ U V Y t)
      (alphaStarLaw 1 (ENNReal.ofReal t • ν')
        (hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one (isFiniteBDLM_smul hν')) (t • γ)) P := by
  obtain ⟨hE_meas, hE_indep, hE_law⟩ := neg_log_exp_seq hU_meas hU_indep hU_law
  have hlaw := hasLaw_shotNoiseSeries zero_lt_one zero_lt_one hT hθ ht0 htT γ hν' hE_meas hE_indep
    hE_law hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep
    (neg_log_indepFun_prod hU_VY_indep)
  simp only [div_self one_ne_zero, one_mul] at hlaw
  refine hlaw.congr ?_
  filter_upwards [ae_prodUniformShotNoiseSeries_eq_shotNoiseSeries T θ hT hθ γ Y hU_law] with ω hω
  exact hω t

/-- `prodUniformShotNoiseSeries` is a càdlàg Lévy process on `[0, T]`. -/
theorem isLevyProcessOn_prodUniformShotNoiseSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) (γ : Vec d)
    {ν₁ : Measure (Vec d)} [IsProbabilityMeasure ν₁]
    (hν' : IsFiniteBDLM 1 (ENNReal.ofReal θ • ν₁.restrict {y : Vec d | 0 < ‖y‖}))
    {U V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hU_meas : ∀ k, Measurable (U k)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) ν₁ P)
    (hVY_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ Y i ω) P)
    (hU_VY_indep : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ (V i ω, Y i ω)) P) :
    IsLevyProcessOn P T (prodUniformShotNoiseSeries T θ γ U V Y) := by
  obtain ⟨hE_meas, hE_indep, hE_law⟩ := neg_log_exp_seq hU_meas hU_indep hU_law
  have hlevy := isLevyProcessOn_shotNoiseSeries zero_lt_one zero_lt_one hT hθ γ hν' hE_meas
    hE_indep hE_law hV_meas hV_indep hV_law hY_meas hY_indep hY_law hVY_indep
    (neg_log_indepFun_prod hU_VY_indep)
  refine hlevy.congr_ae
    (fun t _ ↦ measurable_prodUniformShotNoiseSeries T θ γ hU_meas hV_meas hY_meas t) ?_ hT.le
  filter_upwards [ae_prodUniformShotNoiseSeries_eq_shotNoiseSeries T θ hT hθ γ Y hU_law]
    with ω hω t _
  exact (hω t).symm

end

end Papers.arxiv_2305_18634
