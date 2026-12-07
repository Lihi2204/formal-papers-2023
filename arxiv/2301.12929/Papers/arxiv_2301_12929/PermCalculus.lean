module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anson Bastos, Kuldeep Singh, Abhishek
   Nadgeri, Johannes Hoffart, Toyotaro Suzumura, Manish Singh, "Can Persistent Homology provide
   an efficient alternative for Evaluation of Knowledge Graph Completion Methods?",
   arXiv:2301.12929 (v2), https://arxiv.org/abs/2301.12929. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12929.Defs
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Expected Ranking (`ER`), `PERM`, Gaussian `W_2` Closed Form, and Monotone Correspondence

Formalizes Definitions 4.1 and 4.2 (`Expected Ranking (ER)` and `PERM`), the univariate Gaussian
quadratic Wasserstein (`W_2`) closed-form formula for `knowledgePersistence`, exact partial
derivatives with respect to Gaussian means and variances, Lemma 4.1 / Lemma 7.1
(`lm_corr_kp_perm_main` / `lm_corr_kp_perm_apndx`), and genuine Gaussian counterexamples
documenting the half-space orientation and variance-invariance boundary conditions.

## Main declarations

- **Definitions 4.1 and 4.2 (`ER` and `PERM`)**: `expectedRanking`, `expectedRankingDensity`,
  `expectedRankingDensity_gaussianPDFReal`, `expectedRanking_gaussianReal_eq_cdf`, `perm`,
  `permDensity`, `permDensity_gaussianPDFReal`, `perm_eq_prod_measureReal_lt`,
  `perm_gaussianReal`, `gaussianPermVal`.
- **Univariate Gaussian `W_2` (`KP`) closed form**: `wassersteinEDist_two_gaussianReal`,
  `knowledgePersistence_gaussianReal`, `knowledgePersistence_gaussianReal_sq`.
- **Exact partial derivatives (`main.tex`, lines 908–919)**:
  `hasDerivAt_perm_gaussianReal_mean_neg`, `deriv_perm_gaussianReal_mean_neg_pos`,
  `hasDerivAt_gaussianPermVal_var_neg`, `hasDerivAt_gaussianPermVal_var_pos`,
  `hasDerivAt_kp_gaussianReal_sq_mean_neg`, `hasDerivAt_gaussianKPSq_var_neg`.
- **Lemma 4.1 / Lemma 7.1 (`lm_corr_kp_perm_main` / `lm_corr_kp_perm_apndx`)**:
  `strictMonoOn_kp_mean_neg_Ici`, `strictAntiOn_kp_mean_neg_Iic`, `strictMono_perm_mean_neg`,
  `lm_corr_kp_perm_upper`, `lm_corr_kp_perm_lower`.
- **Statement-boundary counterexamples (`README.md#formalization-notes`)**:
  `counterexample_lm_corr_kp_perm_lower_direction`,
  `counterexample_lm_corr_kp_perm_varying_variance`.

## Source correspondence

- `main.tex` (`arXiv:2301.12929v2`):
  - Definition `Expected Ranking(ER)` (lines 443–446): `expectedRanking`,
    `expectedRankingDensity`.
  - Definition `PERM` (lines 448–451): `perm`, `permDensity`, `perm_gaussianReal`.
  - `\label{lm_corr_kp_perm_main}` (lines 456–458) & `\label{lm_corr_kp_perm_apndx}`
    (lines 892–932): `wassersteinEDist_two_gaussianReal`, partial derivative theorems,
    `lm_corr_kp_perm_upper`, `lm_corr_kp_perm_lower`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1): on the lower half-line `m_ν ≤ m_μ` (where
positive triple scores exceed negative triple scores in expectation), `KP` increases while `PERM`
strictly decreases (`1 - PERM` strictly increases) as `m_ν` deviates further from `m_μ`, and
`∂PERM/∂Σ_ν > 0` for `m_ν < m_μ`; moreover, one-to-one correspondence requires fixed variances
(`counterexample_lm_corr_kp_perm_lower_direction`,
`counterexample_lm_corr_kp_perm_varying_variance`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12929

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Expected Ranking (`ER`) and Proxy Expected Ranking Metric (`PERM`) -/

section ExpectedRankingAndPerm

/-- **Expected Ranking (`ER`)** (`main.tex`, lines 443–446) on a general negative-score measure `ν`:
the upper-tail mass `ν(x > a)`. -/
def expectedRanking (ν : Measure ℝ) (a : ℝ) : ℝ :=
  ν.real (Set.Ioi a)

theorem expectedRanking_def (ν : Measure ℝ) (a : ℝ) :
    expectedRanking ν a = ν.real (Set.Ioi a) := by rfl

/-- Density-integral formulation `ER(a) = ∫_{x = a}^∞ D⁻(x) dx` matching `main.tex`, line 445. -/
def expectedRankingDensity (dNeg : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x in Set.Ioi a, dNeg x

theorem expectedRankingDensity_def (dNeg : ℝ → ℝ) (a : ℝ) :
    expectedRankingDensity dNeg a = ∫ x in Set.Ioi a, dNeg x := by rfl

/-- `expectedRanking` is nonnegative for every measure `ν` and threshold `a`. -/
theorem expectedRanking_nonneg (ν : Measure ℝ) (a : ℝ) : 0 ≤ expectedRanking ν a := by
  rw [expectedRanking_def]
  exact measureReal_nonneg

/-- For a probability measure `ν`, `expectedRanking ν a ≤ 1`. -/
theorem expectedRanking_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (a : ℝ) :
    expectedRanking ν a ≤ 1 := by
  rw [expectedRanking_def]
  exact measureReal_le_one

/-- `expectedRanking` is antitone in the positive-triple score `a`. -/
theorem antitone_expectedRanking (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Antitone (expectedRanking ν) := by
  intro a b hab
  rw [expectedRanking_def, expectedRanking_def]
  exact measureReal_mono (Set.Ioi_subset_Ioi hab)

/-- Closed-form Gaussian `ER(a)` via the standard normal CDF `Φ((m_ν - a) / √v_ν)`. -/
theorem expectedRanking_gaussianReal_eq_cdf (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    expectedRanking (gaussianReal m v) a = cdf (gaussianReal 0 1) ((m - a) / √(v : ℝ)) := by
  rw [expectedRanking_def, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m hv a]

/-- Exact equivalence between the Lebesgue density integral `expectedRankingDensity` and
`expectedRanking` for non-degenerate Gaussian negative-score laws. -/
theorem expectedRankingDensity_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    expectedRankingDensity (gaussianPDFReal m v) a = expectedRanking (gaussianReal m v) a := by
  rw [expectedRankingDensity_def, TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf m hv a,
    expectedRanking_gaussianReal_eq_cdf m hv a]

/-- For non-degenerate Gaussian negative scores, `0 < ER(a) < 1` at every threshold `a`. -/
theorem expectedRanking_gaussianReal_mem_Ioo (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    expectedRanking (gaussianReal m v) a ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [expectedRanking_gaussianReal_eq_cdf m hv a]
  exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

/-- For non-degenerate Gaussian negative scores, `a ↦ ER(a)` is strictly decreasing. -/
theorem strictAnti_expectedRanking_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    StrictAnti (expectedRanking (gaussianReal m v)) := by
  intro a b hab
  rw [expectedRanking_gaussianReal_eq_cdf m hv a, expectedRanking_gaussianReal_eq_cdf m hv b]
  have hv_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    (div_lt_div_of_pos_right (sub_lt_sub_left hab m) hv_pos)

/-- For fixed threshold `a` and variance `v ≠ 0`, `m_ν ↦ ER(a)` is strictly increasing. -/
theorem strictMono_expectedRanking_gaussianReal_mean {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    StrictMono (fun m ↦ expectedRanking (gaussianReal m v) a) := by
  intro m₁ m₂ hm
  dsimp only
  rw [expectedRanking_gaussianReal_eq_cdf m₁ hv a, expectedRanking_gaussianReal_eq_cdf m₂ hv a]
  have hv_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    (div_lt_div_of_pos_right (sub_lt_sub_right hm a) hv_pos)

/-- **Proxy of the Expected Ranking Metrics (`PERM`)** (`main.tex`, lines 448–451): the expectation
of `expectedRanking ν` under the positive-score distribution `μ`. -/
def perm (μ ν : Measure ℝ) : ℝ :=
  ∫ x, expectedRanking ν x ∂μ

theorem perm_def (μ ν : Measure ℝ) :
    perm μ ν = ∫ x, expectedRanking ν x ∂μ := by rfl

/-- Density-integral formulation `PERM = ∫_{-∞}^∞ D⁺(x) ER(x) dx` matching `main.tex`, line 450. -/
def permDensity (dPos dNeg : ℝ → ℝ) : ℝ :=
  ∫ x, dPos x * expectedRankingDensity dNeg x

theorem permDensity_def (dPos dNeg : ℝ → ℝ) :
    permDensity dPos dNeg = ∫ x, dPos x * expectedRankingDensity dNeg x := by rfl

/-- Exact equivalence between the density integral `permDensity` and `perm` on non-degenerate
Gaussian positive and negative score distributions. -/
theorem permDensity_gaussianPDFReal (mμ mν : ℝ) {vμ vν : ℝ≥0} (hvμ : vμ ≠ 0) (hvν : vν ≠ 0) :
    permDensity (gaussianPDFReal mμ vμ) (gaussianPDFReal mν vν) =
      perm (gaussianReal mμ vμ) (gaussianReal mν vν) := by
  rw [permDensity_def, perm_def, gaussianReal_of_var_ne_zero mμ hvμ]
  simp_rw [expectedRankingDensity_gaussianPDFReal mν hvν]
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF mμ vμ)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  congr 1 with x
  simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg mμ vμ x), smul_eq_mul]

/-- `expectedRanking ν` is integrable under every finite measure `μ` when `ν` is finite. -/
theorem integrable_expectedRanking (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (expectedRanking ν) μ := by
  have hmeas : Measurable (expectedRanking ν) :=
    (antitone_expectedRanking ν).measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable (ν.real Set.univ) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (expectedRanking_nonneg ν x), expectedRanking_def]
  exact measureReal_mono (Set.subset_univ _)

/-- **Joint tail-probability representation of `PERM`**: for finite measures `μ, ν`, `perm μ ν`
equals the product-measure mass `(μ.prod ν).real {z | z.1 < z.2}`. -/
theorem perm_eq_prod_measureReal_lt (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    perm μ ν = (μ.prod ν).real {z : ℝ × ℝ | z.1 < z.2} := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} := measurableSet_lt measurable_fst measurable_snd
  rw [perm_def, measureReal_def, Measure.prod_apply hs]
  have hlin : ∫⁻ x, ν (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 < z.2}) ∂μ =
      ∫⁻ x, ENNReal.ofReal (expectedRanking ν x) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [expectedRanking_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    rfl
  rw [hlin, ← ofReal_integral_eq_lintegral_ofReal (integrable_expectedRanking μ ν)
    (ae_of_all _ (expectedRanking_nonneg ν))]
  exact (ENNReal.toReal_ofReal (integral_nonneg (expectedRanking_nonneg ν))).symm

/-- Real-parameter formula `Φ((m_ν - m_μ) / √(σ_μ² + σ_ν²))` for Gaussian `PERM`, used for smooth
differentiation with respect to both means and variances. -/
def gaussianPermVal (mμ mν σμSq σνSq : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) ((mν - mμ) / √(σμSq + σνSq))

theorem gaussianPermVal_def (mμ mν σμSq σνSq : ℝ) :
    gaussianPermVal mμ mν σμSq σνSq =
      cdf (gaussianReal 0 1) ((mν - mμ) / √(σμSq + σνSq)) := by rfl

/-- **Closed-form Gaussian `PERM` theorem**: when `v_μ + v_ν ≠ 0`, `PERM(N(m_μ, v_μ), N(m_ν, v_ν))`
equals `Φ((m_ν - m_μ) / √(v_μ + v_ν))`. -/
theorem perm_gaussianReal (mμ mν : ℝ) {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0) :
    perm (gaussianReal mμ vμ) (gaussianReal mν vν) =
      cdf (gaussianReal 0 1) ((mν - mμ) / √((vμ : ℝ) + (vν : ℝ))) := by
  rw [perm_eq_prod_measureReal_lt]
  let φ : ℝ × ℝ → ℝ := fun z ↦ z.2 - z.1
  have hφ_meas : Measurable φ := measurable_snd.sub measurable_fst
  have hmap : ((gaussianReal mμ vμ).prod (gaussianReal mν vν)).map φ =
      gaussianReal (mν - mμ) (vν + vμ) := by
    let addPair : ℝ × ℝ → ℝ := fun w ↦ w.1 + w.2
    have hadd : Measurable addPair := measurable_fst.add measurable_snd
    have hneg_map : Measurable (Prod.map (id : ℝ → ℝ) (Neg.neg : ℝ → ℝ)) :=
      measurable_id.prodMap measurable_neg
    have hcomp : φ = addPair ∘ Prod.map id Neg.neg ∘ Prod.swap := by
      ext ⟨x, y⟩
      simp [φ, addPair, sub_eq_add_neg]
    rw [hcomp, ← Measure.map_map hadd (hneg_map.comp measurable_swap),
      ← Measure.map_map hneg_map measurable_swap,
      Measure.prod_swap, ← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
      gaussianReal_map_neg]
    change (gaussianReal mν vν ∗ gaussianReal (-mμ) vμ) = _
    rw [gaussianReal_conv_gaussianReal, ← sub_eq_add_neg]
  have hpre : {z : ℝ × ℝ | z.1 < z.2} = φ ⁻¹' Set.Ioi 0 := by
    ext ⟨x, y⟩
    simp [φ, sub_pos]
  have hv' : vν + vμ ≠ 0 := by rwa [add_comm]
  rw [hpre, measureReal_def, ← Measure.map_apply hφ_meas measurableSet_Ioi, hmap,
    ← measureReal_def,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf (mν - mμ) hv' 0]
  simp [add_comm]

theorem perm_gaussianReal_eq_gaussianPermVal (mμ mν : ℝ) {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0) :
    perm (gaussianReal mμ vμ) (gaussianReal mν vν) = gaussianPermVal mμ mν vμ vν := by
  rw [perm_gaussianReal mμ mν hv, gaussianPermVal_def]

end ExpectedRankingAndPerm

/-! ### 2. Univariate Gaussian `W_2` (`KP`) Closed Form -/

section GaussianWasserstein

private lemma centered_second_moment_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, (x - m) ^ 2 ∂gaussianReal m v = (v : ℝ) := by
  have hvar := variance_fun_id_gaussianReal (μ := m) (v := v)
  rwa [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar

private lemma wasserstein_sq_le_gaussianReal (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    TauCeti.wassersteinEDist 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((m₁ - m₂) ^ 2 + (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2) := by
  let σ₁ : ℝ := √(v₁ : ℝ)
  let σ₂ : ℝ := √(v₂ : ℝ)
  let γ : Measure ℝ := gaussianReal 0 1
  let f₁ : ℝ → ℝ := fun z ↦ m₁ + σ₁ * z
  let f₂ : ℝ → ℝ := fun z ↦ m₂ + σ₂ * z
  let π : Measure (ℝ × ℝ) := γ.map (fun z ↦ (f₁ z, f₂ z))
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by fun_prop
  have hmap₁ : γ.map f₁ = gaussianReal m₁ v₁ := by
    have hcomp : f₁ = (m₁ + ·) ∘ (σ₁ * ·) := by ext z; rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add m₁) (measurable_const_mul σ₁),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext
      simp [σ₁, Real.sq_sqrt (NNReal.coe_nonneg v₁)]
  have hmap₂ : γ.map f₂ = gaussianReal m₂ v₂ := by
    have hcomp : f₂ = (m₂ + ·) ∘ (σ₂ * ·) := by ext z; rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add m₂) (measurable_const_mul σ₂),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext
      simp [σ₂, Real.sq_sqrt (NNReal.coe_nonneg v₂)]
  have hπ : TauCeti.IsCoupling π (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) := by
    refine ⟨?_, ?_⟩
    · change (γ.map (fun z ↦ (f₁ z, f₂ z))).map Prod.fst = gaussianReal m₁ v₁
      rw [Measure.map_map measurable_fst (hf₁.prodMk hf₂)]
      exact hmap₁
    · change (γ.map (fun z ↦ (f₁ z, f₂ z))).map Prod.snd = gaussianReal m₂ v₂
      rw [Measure.map_map measurable_snd (hf₁.prodMk hf₂)]
      exact hmap₂
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral (X := ℝ) measurable_edist
    two_ne_zero ENNReal.ofNat_ne_top hπ
  simp only [ENNReal.toReal_ofNat] at hle
  have hint_id : Integrable (fun z : ℝ ↦ z) γ :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint_sq : Integrable (fun z : ℝ ↦ z ^ 2) γ := by
    simpa using (memLp_id_gaussianReal 2).integrable_sq
  have hlin : ∫⁻ q, edist q.1 q.2 ^ (2 : ℝ) ∂π =
      ENNReal.ofReal ((m₁ - m₂) ^ 2 + (σ₁ - σ₂) ^ 2) := by
    rw [lintegral_map (by fun_prop) (hf₁.prodMk hf₂)]
    have heq : (fun z : ℝ ↦ edist (f₁ z) (f₂ z) ^ (2 : ℝ)) =
        fun z ↦ ENNReal.ofReal (((m₁ - m₂) + (σ₁ - σ₂) * z) ^ 2) := by
      ext z
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        Real.rpow_two, sq_abs]
      congr 1
      dsimp [f₁, f₂]
      ring
    rw [heq]
    let p0 : ℝ → ℝ := fun _ ↦ (m₁ - m₂) ^ 2
    let p1 : ℝ → ℝ := fun z ↦ 2 * (m₁ - m₂) * (σ₁ - σ₂) * z
    let p2 : ℝ → ℝ := fun z ↦ (σ₁ - σ₂) ^ 2 * z ^ 2
    have hp0 : Integrable p0 γ := integrable_const _
    have hp1 : Integrable p1 γ := hint_id.const_mul _
    have hp2 : Integrable p2 γ := hint_sq.const_mul _
    have hp01 : Integrable (fun z ↦ p0 z + p1 z) γ := hp0.add hp1
    have hexp : (fun z : ℝ ↦ ((m₁ - m₂) + (σ₁ - σ₂) * z) ^ 2) =
        fun z ↦ (p0 z + p1 z) + p2 z := by
      ext z
      dsimp [p0, p1, p2]
      ring
    have hint_poly : Integrable (fun z : ℝ ↦ ((m₁ - m₂) + (σ₁ - σ₂) * z) ^ 2) γ := by
      rw [hexp]
      exact hp01.add hp2
    rw [← ofReal_integral_eq_lintegral_ofReal hint_poly (ae_of_all _ fun _ ↦ sq_nonneg _)]
    congr 1
    have hz2 : ∫ z, z ^ 2 ∂γ = 1 := by
      simpa [γ] using centered_second_moment_gaussianReal 0 1
    rw [hexp, integral_add hp01 hp2, integral_add hp0 hp1]
    dsimp [p0, p1, p2]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_id_gaussianReal, mul_zero, add_zero,
      integral_const_mul, hz2, mul_one]
  exact hle.trans_eq hlin

private lemma le_wasserstein_sq_gaussianReal (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    ENNReal.ofReal ((m₁ - m₂) ^ 2 + (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2) ≤
      TauCeti.wassersteinEDist 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ^ (2 : ℝ) := by
  rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp,
    TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top]
  refine TauCeti.le_transportCost fun π hπ ↦ ?_
  have : IsProbabilityMeasure π := ⟨by
    calc π Set.univ = π.fst Set.univ :=
          (Measure.map_apply measurable_fst MeasurableSet.univ).symm
      _ = 1 := by rw [hπ.fst_eq, measure_univ]⟩
  have hμ₁ : MemLp id 2 (gaussianReal m₁ v₁) := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hμ₂ : MemLp id 2 (gaussianReal m₂ v₂) := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hid₁ : Integrable (fun x : ℝ ↦ x) (gaussianReal m₁ v₁) := hμ₁.integrable one_le_two
  have hid₂ : Integrable (fun y : ℝ ↦ y) (gaussianReal m₂ v₂) := hμ₂.integrable one_le_two
  have hfst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 π :=
    hμ₁.comp_measurePreserving hπ.measurePreserving_fst
  have hsnd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 π :=
    hμ₂.comp_measurePreserving hπ.measurePreserving_snd
  have hsub : MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) 2 π := hfst.sub hsnd
  have hint_diff : Integrable (fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hlin : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal ∂π =
      ENNReal.ofReal (∫ z, (z.1 - z.2) ^ 2 ∂π) := by
    have h1 := TauCeti.lintegral_edist_sq_eq_ofReal_integral hint_diff
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.norm_eq_abs, sq_abs] at h1 ⊢
    exact h1
  rw [hlin]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm₁ : ∫ z, (z.1 - m₁) ∂π = 0 := by
    rw [hπ.integral_comp_fst (f := fun x : ℝ ↦ x - m₁) (by fun_prop),
      integral_sub hid₁ (integrable_const _),
      integral_id_gaussianReal, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hm₂ : ∫ z, (z.2 - m₂) ∂π = 0 := by
    rw [hπ.integral_comp_snd (f := fun y : ℝ ↦ y - m₂) (by fun_prop),
      integral_sub hid₂ (integrable_const _),
      integral_id_gaussianReal, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hv₁_eq : ∫ z, (z.1 - m₁) ^ 2 ∂π = (v₁ : ℝ) := by
    rw [hπ.integral_comp_fst (f := fun x : ℝ ↦ (x - m₁) ^ 2) (by fun_prop)]
    exact centered_second_moment_gaussianReal m₁ v₁
  have hv₂_eq : ∫ z, (z.2 - m₂) ^ 2 ∂π = (v₂ : ℝ) := by
    rw [hπ.integral_comp_snd (f := fun y : ℝ ↦ (y - m₂) ^ 2) (by fun_prop)]
    exact centered_second_moment_gaussianReal m₂ v₂
  have hU_lp : MemLp (fun z : ℝ × ℝ ↦ z.1 - m₁) 2 π := hfst.sub (memLp_const m₁)
  have hW_lp : MemLp (fun z : ℝ × ℝ ↦ z.2 - m₂) 2 π := hsnd.sub (memLp_const m₂)
  have hU1 : Integrable (fun z : ℝ × ℝ ↦ z.1 - m₁) π := hU_lp.integrable one_le_two
  have hW1 : Integrable (fun z : ℝ × ℝ ↦ z.2 - m₂) π := hW_lp.integrable one_le_two
  have hU2 : Integrable (fun z : ℝ × ℝ ↦ (z.1 - m₁) ^ 2) π := by
    simpa using hU_lp.integrable_sq
  have hW2 : Integrable (fun z : ℝ × ℝ ↦ (z.2 - m₂) ^ 2) π := by
    simpa using hW_lp.integrable_sq
  have hdiff_int : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) π := by
    simpa [Real.norm_eq_abs, sq_abs] using hint_diff
  rcases eq_or_ne v₁ 0 with rfl | hv₁_ne
  · have hU_ae : ∀ᵐ z ∂π, (z.1 - m₁) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hU2).mp
        (by simpa using hv₁_eq)
    let c0 : ℝ × ℝ → ℝ := fun _ ↦ (m₁ - m₂) ^ 2
    let c1 : ℝ × ℝ → ℝ := fun z ↦ 2 * (m₁ - m₂) * (z.2 - m₂)
    let c2 : ℝ × ℝ → ℝ := fun z ↦ (z.2 - m₂) ^ 2
    have hc0 : Integrable c0 π := integrable_const _
    have hc1 : Integrable c1 π := hW1.const_mul _
    have hc01 : Integrable (fun z ↦ c0 z - c1 z) π := hc0.sub hc1
    have hcongr : (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) =ᵐ[π] fun z ↦ (c0 z - c1 z) + c2 z := by
      filter_upwards [hU_ae] with z hz
      have hz0 : z.1 = m₁ := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
      dsimp [c0, c1, c2]
      rw [hz0]
      ring
    rw [integral_congr_ae hcongr, integral_add hc01 hW2, integral_sub hc0 hc1]
    dsimp [c0, c1, c2]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hm₂, mul_zero, sub_zero, hv₂_eq]
    simp [Real.sq_sqrt (NNReal.coe_nonneg v₂)]
  rcases eq_or_ne v₂ 0 with rfl | hv₂_ne
  · have hW_ae : ∀ᵐ z ∂π, (z.2 - m₂) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hW2).mp
        (by simpa using hv₂_eq)
    let c0 : ℝ × ℝ → ℝ := fun _ ↦ (m₁ - m₂) ^ 2
    let c1 : ℝ × ℝ → ℝ := fun z ↦ 2 * (m₁ - m₂) * (z.1 - m₁)
    let c2 : ℝ × ℝ → ℝ := fun z ↦ (z.1 - m₁) ^ 2
    have hc0 : Integrable c0 π := integrable_const _
    have hc1 : Integrable c1 π := hU1.const_mul _
    have hc01 : Integrable (fun z ↦ c0 z + c1 z) π := hc0.add hc1
    have hcongr : (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) =ᵐ[π] fun z ↦ (c0 z + c1 z) + c2 z := by
      filter_upwards [hW_ae] with z hz
      have hz0 : z.2 = m₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
      dsimp [c0, c1, c2]
      rw [hz0]
      ring
    rw [integral_congr_ae hcongr, integral_add hc01 hU2, integral_add hc0 hc1]
    dsimp [c0, c1, c2]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hm₁, mul_zero, add_zero, hv₁_eq]
    simp [Real.sq_sqrt (NNReal.coe_nonneg v₁)]
  · let σ₁ : ℝ := √(v₁ : ℝ)
    let σ₂ : ℝ := √(v₂ : ℝ)
    have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁_ne))
    have hσ₂ : 0 < σ₂ := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂_ne))
    let t0 : ℝ × ℝ → ℝ := fun _ ↦ (m₁ - m₂) ^ 2
    let t1 : ℝ × ℝ → ℝ := fun z ↦ 2 * (m₁ - m₂) * (z.1 - m₁)
    let t2 : ℝ × ℝ → ℝ := fun z ↦ 2 * (m₁ - m₂) * (z.2 - m₂)
    let t3 : ℝ × ℝ → ℝ := fun z ↦ (1 - σ₂ / σ₁) * (z.1 - m₁) ^ 2
    let t4 : ℝ × ℝ → ℝ := fun z ↦ (1 - σ₁ / σ₂) * (z.2 - m₂) ^ 2
    have ht0 : Integrable t0 π := integrable_const _
    have ht1 : Integrable t1 π := hU1.const_mul _
    have ht2 : Integrable t2 π := hW1.const_mul _
    have ht3 : Integrable t3 π := hU2.const_mul _
    have ht4 : Integrable t4 π := hW2.const_mul _
    have ht01 : Integrable (fun z ↦ t0 z + t1 z) π := ht0.add ht1
    have ht012 : Integrable (fun z ↦ (t0 z + t1 z) - t2 z) π := ht01.sub ht2
    have ht0123 : Integrable (fun z ↦ ((t0 z + t1 z) - t2 z) + t3 z) π := ht012.add ht3
    let g : ℝ × ℝ → ℝ := fun z ↦ (((t0 z + t1 z) - t2 z) + t3 z) + t4 z
    have hg_int : Integrable g π := ht0123.add ht4
    have hpw : ∀ z : ℝ × ℝ, g z ≤ (z.1 - z.2) ^ 2 := fun z ↦ by
      have hsq : 0 ≤ σ₁ * σ₂ * ((z.1 - m₁) / σ₁ - (z.2 - m₂) / σ₂) ^ 2 :=
        mul_nonneg (mul_nonneg hσ₁.le hσ₂.le) (sq_nonneg _)
      have hid : (z.1 - z.2) ^ 2 - g z =
          σ₁ * σ₂ * ((z.1 - m₁) / σ₁ - (z.2 - m₂) / σ₂) ^ 2 := by
        dsimp [g, t0, t1, t2, t3, t4]
        field_simp [hσ₁.ne', hσ₂.ne']
        ring
      linarith
    have hint_le : ∫ z, g z ∂π ≤ ∫ z, (z.1 - z.2) ^ 2 ∂π :=
      integral_mono hg_int hdiff_int hpw
    have hg_eval : ∫ z, g z ∂π = (m₁ - m₂) ^ 2 + (σ₁ - σ₂) ^ 2 := by
      dsimp only [g]
      rw [integral_add ht0123 ht4, integral_add ht012 ht3, integral_sub ht01 ht2,
        integral_add ht0 ht1]
      dsimp [t0, t1, t2, t3, t4]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul, hm₁, mul_zero, add_zero,
        integral_const_mul, hm₂, mul_zero, sub_zero,
        integral_const_mul, hv₁_eq, integral_const_mul, hv₂_eq]
      have hsq₁ : (v₁ : ℝ) = σ₁ ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg v₁)).symm
      have hsq₂ : (v₂ : ℝ) = σ₂ ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg v₂)).symm
      rw [hsq₁, hsq₂]
      field_simp [hσ₁.ne', hσ₂.ne']
      ring
    linarith

/-- **Closed-form univariate Gaussian `W_2` theorem** (`main.tex`, line 899): for all `m₁, m₂ : ℝ`
and `v₁, v₂ : ℝ≥0`, `W_2(N(m₁, v₁), N(m₂, v₂)) = √((m₁ - m₂)² + (√v₁ - √v₂)²)`. -/
theorem wassersteinEDist_two_gaussianReal (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    TauCeti.wassersteinEDist 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ENNReal.ofReal (√((m₁ - m₂) ^ 2 + (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2)) := by
  have hsq : TauCeti.wassersteinEDist 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ^ (2 : ℝ) =
      ENNReal.ofReal ((m₁ - m₂) ^ 2 + (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2) :=
    le_antisymm (wasserstein_sq_le_gaussianReal m₁ m₂ v₁ v₂)
      (le_wasserstein_sq_gaussianReal m₁ m₂ v₁ v₂)
  have hnn : 0 ≤ (m₁ - m₂) ^ 2 + (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2 := by positivity
  calc TauCeti.wassersteinEDist 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)
      = (TauCeti.wassersteinEDist 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
    _ = ENNReal.ofReal ((m₁ - m₂) ^ 2 + (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [hsq]
    _ = ENNReal.ofReal (√((m₁ - m₂) ^ 2 + (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2)) :=
        (ENNReal.ofReal_rpow_of_nonneg hnn (by positivity : (0 : ℝ) ≤ 1 / 2)).trans
          (congrArg ENNReal.ofReal (Real.sqrt_eq_rpow _).symm)

/-- Closed-form univariate Gaussian Knowledge Persistence (`KP`). -/
theorem knowledgePersistence_gaussianReal (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    knowledgePersistence (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      √((m₁ - m₂) ^ 2 + (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2) := by
  rw [knowledgePersistence_def, wassersteinEDist_two_gaussianReal,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Squared univariate Gaussian Knowledge Persistence `KP² = (m₁ - m₂)² + (√v₁ - √v₂)²`. -/
theorem knowledgePersistence_gaussianReal_sq (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    knowledgePersistence (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ^ 2 =
      (m₁ - m₂) ^ 2 + (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2 := by
  rw [knowledgePersistence_gaussianReal, Real.sq_sqrt (by positivity)]

end GaussianWasserstein

/-! ### 3. Partial Derivatives of `PERM` and `KP` (`main.tex`, lines 908–919) -/

section Derivatives

/-- Exact derivative of Gaussian `PERM` with respect to the negative-score mean `m_ν`:
`∂PERM/∂m_ν = φ((m_ν - m_μ)/√(v_μ + v_ν)) / √(v_μ + v_ν)` (`main.tex`, lines 908–909). -/
theorem hasDerivAt_perm_gaussianReal_mean_neg (mμ mν : ℝ) {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0) :
    HasDerivAt (fun m ↦ perm (gaussianReal mμ vμ) (gaussianReal m vν))
      (gaussianPDFReal 0 1 ((mν - mμ) / √((vμ : ℝ) + (vν : ℝ))) /
        √((vμ : ℝ) + (vν : ℝ))) mν := by
  have heq : (fun m ↦ perm (gaussianReal mμ vμ) (gaussianReal m vν)) =
      fun m ↦ cdf (gaussianReal 0 1) ((m - mμ) / √((vμ : ℝ) + (vν : ℝ))) := by
    ext m
    exact perm_gaussianReal mμ m hv
  rw [heq]
  have hinner : HasDerivAt (fun m : ℝ ↦ (m - mμ) / √((vμ : ℝ) + (vν : ℝ)))
      (1 / √((vμ : ℝ) + (vν : ℝ))) mν := by
    simpa only [id_eq] using ((hasDerivAt_id mν).sub_const mμ).div_const √((vμ : ℝ) + (vν : ℝ))
  have hcomp := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    ((mν - mμ) / √((vμ : ℝ) + (vν : ℝ)))).comp mν hinner
  simpa only [Function.comp_def, mul_one_div] using hcomp

/-- `∂PERM/∂m_ν` is strictly positive for all means `m_μ, m_ν` when `v_μ + v_ν ≠ 0`. -/
theorem deriv_perm_gaussianReal_mean_neg_pos (mμ mν : ℝ) {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0) :
    0 < deriv (fun m ↦ perm (gaussianReal mμ vμ) (gaussianReal m vν)) mν := by
  rw [(hasDerivAt_perm_gaussianReal_mean_neg mμ mν hv).deriv]
  have hsum_pos : 0 < (vμ : ℝ) + (vν : ℝ) := by
    exact_mod_cast pos_iff_ne_zero.mpr hv
  exact div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (Real.sqrt_pos.mpr hsum_pos)

/-- Exact partial derivative of `gaussianPermVal` with respect to the negative variance `σ_ν²`:
`∂PERM/∂(σ_ν²) = -(m_ν - m_μ) / (2 (σ_μ² + σ_ν²)^{3/2}) * φ(...)` (`main.tex`, lines 910–911). -/
theorem hasDerivAt_gaussianPermVal_var_neg (mμ mν σμSq σνSq : ℝ) (hsum : 0 < σμSq + σνSq) :
    HasDerivAt (fun s ↦ gaussianPermVal mμ mν σμSq s)
      (-(mν - mμ) / (2 * (σμSq + σνSq) * √(σμSq + σνSq)) *
        gaussianPDFReal 0 1 ((mν - mμ) / √(σμSq + σνSq))) σνSq := by
  have hsqrt_pos : 0 < √(σμSq + σνSq) := Real.sqrt_pos.mpr hsum
  have hlin : HasDerivAt (fun s : ℝ ↦ σμSq + s) 1 σνSq := by
    simpa only [id_eq] using (hasDerivAt_id σνSq).const_add σμSq
  have hsqrt_deriv : HasDerivAt (fun s : ℝ ↦ √(σμSq + s)) (1 / (2 * √(σμSq + σνSq))) σνSq := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_sqrt hsum.ne').comp σνSq hlin
  have hquot : HasDerivAt (fun s : ℝ ↦ (mν - mμ) / √(σμSq + s))
      (-(mν - mμ) / (2 * (σμSq + σνSq) * √(σμSq + σνSq))) σνSq := by
    have hd := (hasDerivAt_const σνSq (mν - mμ)).div hsqrt_deriv hsqrt_pos.ne'
    refine hd.congr_deriv ?_
    have hsq : √(σμSq + σνSq) ^ 2 = σμSq + σνSq := Real.sq_sqrt hsum.le
    field_simp [hsqrt_pos.ne', hsum.ne']
    rw [hsq]
    ring
  have hcomp := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    ((mν - mμ) / √(σμSq + σνSq))).comp σνSq hquot
  have heq : (fun s ↦ gaussianPermVal mμ mν σμSq s) =
      (cdf (gaussianReal 0 1)) ∘ (fun s ↦ (mν - mμ) / √(σμSq + s)) := by
    ext s
    exact gaussianPermVal_def mμ mν σμSq s
  rw [heq]
  refine hcomp.congr_deriv ?_
  ring

/-- Exact partial derivative of `gaussianPermVal` with respect to the positive variance `σ_μ²`:
`∂PERM/∂(σ_μ²) = ∂PERM/∂(σ_ν²)` (`main.tex`, line 912). -/
theorem hasDerivAt_gaussianPermVal_var_pos (mμ mν σμSq σνSq : ℝ) (hsum : 0 < σμSq + σνSq) :
    HasDerivAt (fun s ↦ gaussianPermVal mμ mν s σνSq)
      (-(mν - mμ) / (2 * (σμSq + σνSq) * √(σμSq + σνSq)) *
        gaussianPDFReal 0 1 ((mν - mμ) / √(σμSq + σνSq))) σμSq := by
  have hsymm : (fun s ↦ gaussianPermVal mμ mν s σνSq) = fun s ↦ gaussianPermVal mμ mν σνSq s := by
    ext s
    simp [gaussianPermVal_def, add_comm]
  rw [hsymm]
  have hsum' : 0 < σνSq + σμSq := by linarith
  refine (hasDerivAt_gaussianPermVal_var_neg mμ mν σνSq σμSq hsum').congr_deriv ?_
  simp [add_comm]

/-- Exact derivative of `KP²` with respect to `m_ν`: `∂(W_2²)/∂m_ν = 2 (m_ν - m_μ)` (signed,
matching `2 |m_μ - m_ν|` on `m_ν ≥ m_μ` and negative on `m_ν < m_μ`; cf. `main.tex`, line 916). -/
theorem hasDerivAt_kp_gaussianReal_sq_mean_neg (mμ mν : ℝ) (vμ vν : ℝ≥0) :
    HasDerivAt (fun m ↦ knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m vν) ^ 2)
      (2 * (mν - mμ)) mν := by
  have heq : (fun m ↦ knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m vν) ^ 2) =
      fun m ↦ (m - mμ) ^ 2 + (√(vμ : ℝ) - √(vν : ℝ)) ^ 2 := by
    ext m
    rw [knowledgePersistence_gaussianReal_sq]
    ring
  rw [heq]
  have hsub : HasDerivAt (fun m : ℝ ↦ m - mμ) 1 mν := by
    simpa only [id_eq] using (hasDerivAt_id mν).sub_const mμ
  have hsq : HasDerivAt (fun m : ℝ ↦ (m - mμ) ^ 2) (2 * (mν - mμ)) mν := by
    simpa only [Function.comp_def] using
      ((hasDerivAt_pow 2 (mν - mμ)).comp mν hsub).congr_deriv (by ring)
  exact hsq.add_const ((√(vμ : ℝ) - √(vν : ℝ)) ^ 2)

/-- Exact derivative of `(m_μ - m_ν)² + (√v_μ - √s)²` with respect to `s = σ_ν² > 0`:
`1 - √v_μ / √s` (`main.tex`, line 918). -/
theorem hasDerivAt_gaussianKPSq_var_neg (mμ mν : ℝ) (vμ : ℝ≥0) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun t ↦ (mμ - mν) ^ 2 + (√(vμ : ℝ) - √t) ^ 2) (1 - √(vμ : ℝ) / √s) s := by
  have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs
  have hsub : HasDerivAt (fun t : ℝ ↦ √(vμ : ℝ) - √t) (-(1 / (2 * √s))) s :=
    (Real.hasDerivAt_sqrt hs.ne').const_sub √(vμ : ℝ)
  have hsq : HasDerivAt (fun t ↦ (√(vμ : ℝ) - √t) ^ 2) (1 - √(vμ : ℝ) / √s) s := by
    simpa only [Function.comp_def] using
      ((hasDerivAt_pow 2 (√(vμ : ℝ) - √s)).comp s hsub).congr_deriv (by
        field_simp [hsqrt_pos.ne']
        ring)
  exact hsq.const_add ((mμ - mν) ^ 2)

end Derivatives

/-! ### 4. Lemma 4.1 / Lemma 7.1: Monotone Correspondence and Boundary Counterexamples -/

section MonotoneCorrespondence

/-- `m_ν ↦ perm (gaussianReal m_μ v_μ) (gaussianReal m_ν v_ν)` is strictly increasing on all of `ℝ`
whenever `v_μ + v_ν ≠ 0`. -/
theorem strictMono_perm_mean_neg (mμ : ℝ) {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0) :
    StrictMono (fun mν ↦ perm (gaussianReal mμ vμ) (gaussianReal mν vν)) := by
  intro m₁ m₂ hm
  dsimp only
  rw [perm_gaussianReal mμ m₁ hv, perm_gaussianReal mμ m₂ hv]
  have hsum_pos : 0 < √((vμ : ℝ) + (vν : ℝ)) :=
    Real.sqrt_pos.mpr (by exact_mod_cast pos_iff_ne_zero.mpr hv)
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    (div_lt_div_of_pos_right (sub_lt_sub_right hm mμ) hsum_pos)

/-- On the upper half-line `Set.Ici m_μ`, `m_ν ↦ KP(N(m_μ, v_μ), N(m_ν, v_ν))` is strictly
increasing as `m_ν` deviates above `m_μ`. -/
theorem strictMonoOn_kp_mean_neg_Ici (mμ : ℝ) (vμ vν : ℝ≥0) :
    StrictMonoOn (fun mν ↦ knowledgePersistence (gaussianReal mμ vμ) (gaussianReal mν vν))
      (Set.Ici mμ) := by
  intro m₁ hm₁ m₂ hm₂ hlt
  dsimp only
  rw [knowledgePersistence_gaussianReal, knowledgePersistence_gaussianReal]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have h₁ : 0 ≤ m₁ - mμ := sub_nonneg.mpr hm₁
  have h₂ : m₁ - mμ < m₂ - mμ := sub_lt_sub_right hlt mμ
  have hsq : (m₁ - mμ) ^ 2 < (m₂ - mμ) ^ 2 :=
    pow_lt_pow_left₀ h₂ h₁ two_ne_zero
  linarith [show (mμ - m₁) ^ 2 = (m₁ - mμ) ^ 2 by ring,
    show (mμ - m₂) ^ 2 = (m₂ - mμ) ^ 2 by ring]

/-- On the lower half-line `Set.Iic m_μ`, `m_ν ↦ KP(N(m_μ, v_μ), N(m_ν, v_ν))` is strictly
decreasing in `m_ν` (equivalently, strictly increasing in the deviation `m_μ - m_ν ≥ 0`). -/
theorem strictAntiOn_kp_mean_neg_Iic (mμ : ℝ) (vμ vν : ℝ≥0) :
    StrictAntiOn (fun mν ↦ knowledgePersistence (gaussianReal mμ vμ) (gaussianReal mν vν))
      (Set.Iic mμ) := by
  intro m₁ hm₁ m₂ hm₂ hlt
  dsimp only
  rw [knowledgePersistence_gaussianReal, knowledgePersistence_gaussianReal]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have h₂ : 0 ≤ mμ - m₂ := sub_nonneg.mpr hm₂
  have hlt' : mμ - m₂ < mμ - m₁ := sub_lt_sub_left hlt mμ
  have hsq : (mμ - m₂) ^ 2 < (mμ - m₁) ^ 2 :=
    pow_lt_pow_left₀ hlt' h₂ two_ne_zero
  linarith

/-- **Lemma 4.1 / Lemma 7.1 (`lm_corr_kp_perm_main` / `lm_corr_kp_perm_apndx`, upper half-line)**:
for fixed variances with `v_μ + v_ν ≠ 0` and negative means `m₁, m₂ ≥ m_μ`, `KP` has a strictly
monotone increasing one-to-one correspondence with `PERM`. -/
theorem lm_corr_kp_perm_upper (mμ : ℝ) {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0)
    {m₁ m₂ : ℝ} (hm₁ : mμ ≤ m₁) (hm₂ : mμ ≤ m₂) :
    (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
        knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
      perm (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
        perm (gaussianReal mμ vμ) (gaussianReal m₂ vν)) ∧
      (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
        perm (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          perm (gaussianReal mμ vμ) (gaussianReal m₂ vν)) := by
  have hkp := strictMonoOn_kp_mean_neg_Ici mμ vμ vν
  have hperm := (strictMono_perm_mean_neg mμ hv).strictMonoOn (Set.Ici mμ)
  refine ⟨?_, ?_⟩
  · exact (hkp.lt_iff_lt hm₁ hm₂).trans (hperm.lt_iff_lt hm₁ hm₂).symm
  · constructor
    · intro h
      have h12 : m₁ = m₂ := by
        rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
        · exact absurd h (hkp hm₁ hm₂ hlt).ne
        · rfl
        · exact absurd h (hkp hm₂ hm₁ hgt).ne'
      rw [h12]
    · intro h
      have h12 : m₁ = m₂ := (strictMono_perm_mean_neg mμ hv).injective h
      rw [h12]

/-- **Lemma 4.1 / Lemma 7.1 (`lm_corr_kp_perm_main` / `lm_corr_kp_perm_apndx`, lower half-line)**:
for fixed variances with `v_μ + v_ν ≠ 0` and negative means `m₁, m₂ ≤ m_μ` (the KGE regime where
positive scores exceed negative scores in expectation), `KP` has a strictly monotone decreasing
one-to-one correspondence with `PERM` (equivalently, strictly monotone increasing with
`1 - PERM`). -/
theorem lm_corr_kp_perm_lower (mμ : ℝ) {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0)
    {m₁ m₂ : ℝ} (hm₁ : m₁ ≤ mμ) (hm₂ : m₂ ≤ mμ) :
    (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
        knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
      perm (gaussianReal mμ vμ) (gaussianReal m₂ vν) <
        perm (gaussianReal mμ vμ) (gaussianReal m₁ vν)) ∧
      (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
        perm (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          perm (gaussianReal mμ vμ) (gaussianReal m₂ vν)) := by
  have hkp := strictAntiOn_kp_mean_neg_Iic mμ vμ vν
  have hperm := (strictMono_perm_mean_neg mμ hv).strictMonoOn (Set.Iic mμ)
  refine ⟨?_, ?_⟩
  · exact (hkp.lt_iff_gt hm₁ hm₂).trans (hperm.lt_iff_lt hm₂ hm₁).symm
  · constructor
    · intro h
      have h12 : m₁ = m₂ := by
        rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
        · exact absurd h (hkp hm₁ hm₂ hlt).ne'
        · rfl
        · exact absurd h (hkp hm₂ hm₁ hgt).ne
      rw [h12]
    · intro h
      have h12 : m₁ = m₂ := (strictMono_perm_mean_neg mμ hv).injective h
      rw [h12]

/-- **Counterexample (`README.md#formalization-notes` Item 1a)**: on the lower half-line `m_ν < m_μ`
(`m_μ = 0`,
`m_{ν,1} = -1`, `m_{ν,2} = -2`, unit variances), deviating `m_ν` further from `m_μ` strictly
increases `KP` (`1 < 2`) while strictly *decreasing* `PERM`, and the negative-variance partial
derivative `∂PERM/∂(σ_ν²)` at `σ_ν² = 1` is strictly *positive* (contrary to `≤ 0` in line 911). -/
theorem counterexample_lm_corr_kp_perm_lower_direction :
    let μ := gaussianReal 0 1
    let ν₁ := gaussianReal (-1) 1
    let ν₂ := gaussianReal (-2) 1
    knowledgePersistence μ ν₁ < knowledgePersistence μ ν₂ ∧
      perm μ ν₂ < perm μ ν₁ ∧
      0 < deriv (fun s ↦ gaussianPermVal 0 (-1) 1 s) 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact strictAntiOn_kp_mean_neg_Iic 0 1 1 (by norm_num : (-2 : ℝ) ≤ 0)
      (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (-2 : ℝ) < -1)
  · exact strictMono_perm_mean_neg 0 (by norm_num : (1 : ℝ≥0) + 1 ≠ 0)
      (by norm_num : (-2 : ℝ) < -1)
  · rw [(hasDerivAt_gaussianPermVal_var_neg 0 (-1) 1 1 (by norm_num)).deriv]
    have hpdf : 0 < gaussianPDFReal 0 1 ((-1 - 0) / √((1 : ℝ) + 1)) :=
      gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hcoef : 0 < -((-1 : ℝ) - 0) / (2 * (1 + 1) * √((1 : ℝ) + 1)) := by positivity
    exact mul_pos hcoef hpdf

/-- **Counterexample (`README.md#formalization-notes` Item 1b)**: even on `m_μ < m_ν` with equal
positive and negative
variances (`σ_μ² = σ_ν²`), allowing the common variance to change destroys global one-to-one
correspondence between `KP` and `PERM`: `(N(0, 1), N(1, 1))` and `(N(0, 4), N(1, 4))` both have
`KP = 1`, whereas their `PERM` values are strictly unequal. -/
theorem counterexample_lm_corr_kp_perm_varying_variance :
    knowledgePersistence (gaussianReal 0 1) (gaussianReal 1 1) =
        knowledgePersistence (gaussianReal 0 4) (gaussianReal 1 4) ∧
      perm (gaussianReal 0 4) (gaussianReal 1 4) <
        perm (gaussianReal 0 1) (gaussianReal 1 1) := by
  refine ⟨?_, ?_⟩
  · rw [knowledgePersistence_gaussianReal, knowledgePersistence_gaussianReal]
    norm_num
  · rw [perm_gaussianReal 0 1 (by norm_num), perm_gaussianReal 0 1 (by norm_num)]
    refine TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero ?_
    have hlt : √((1 : ℝ) + 1) < √((4 : ℝ) + 4) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos : 0 < √((1 : ℝ) + 1) := Real.sqrt_pos.mpr (by norm_num)
    simpa using one_div_lt_one_div_of_lt hpos hlt

end MonotoneCorrespondence

end Papers.arxiv_2301_12929
